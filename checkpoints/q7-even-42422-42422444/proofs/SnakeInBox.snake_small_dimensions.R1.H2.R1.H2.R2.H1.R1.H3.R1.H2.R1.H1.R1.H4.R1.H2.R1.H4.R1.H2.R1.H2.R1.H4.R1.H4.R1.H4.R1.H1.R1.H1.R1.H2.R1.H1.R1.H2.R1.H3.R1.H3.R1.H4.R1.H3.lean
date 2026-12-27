import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s29616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 1417349) (lf 7527091331768779194412) (lf 1417349) (lf 1417349)) (node (lf 129207314784459) (lf 972878684514615316) (lf 129207314784459) (lf 129207314784459)) (lf 13355938164705535475754)) (node (node (lf 221195) (lf 954863185621057590) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9150620998433449492552) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 891813892429758502) (lf 1712209) (lf 1712209)) (lf 16510632146)) (node (node (lf 1812111379) (lf 119852807553048) (lf 1812111379) (lf 1812111379)) (node (lf 4094009373) (lf 6124994647185017716744) (lf 4094009373) (lf 4094009373)) (lf 1108007568621060246) (lf 3195157)) (node (node (lf 33537051025421) (lf 8486403079600620503068) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670170696942895236) (lf 6493920523659648335884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 6376005665) (lf 3457357))) (node (node (node (lf 1335431) (lf 119855827861528) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8486457131592242069548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 7305658333195195957270) (lf 59928551661581) (lf 59928551661581)) (lf 7315742821)) (node (node (lf 6346382602072256233604) (lf 954875280248963148) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 9150639015030982262860) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 7969876238833885413418) (lf 5704933395) (lf 5704933395)) (lf 2023607)) (node (node (lf 117108525670547) (lf 954873077803057176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752191664) (lf 828750301493461000) (lf 12752191664) (lf 12752191664)) (lf 16711885001) (lf 3473693)) (node (node (lf 121506572181645) (lf 9150566931048665137180) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 7969687071156861091852) (lf 15503843527) (lf 15503843527)) (lf 15772475619) (lf 3539291))) (node (node (node (lf 9463472261) (lf 1035913685262712860) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7822338321638029361206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 7305631313796454940698) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 3691405331) (lf 9150621013826612281444) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 1071965575314260038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7449862207)) (node (node (lf 819742003734659206) (lf 1117012562409111576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 7231916385199915925512) (lf 15235342531) (lf 15235342531)) (lf 999920078253801626) (lf 3244331)) (node (node (lf 6375858207) (lf 954863182198259752) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 7969876222341210996748) (lf 48933166948361) (lf 48933166948361)) (lf 61029942616103) (lf 3359083))) (node (node (node (lf 1237127) (lf 126450682626059) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410602) (lf 8412634141893413404744) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 6375989323) (lf 7305703374689027883040) (lf 6375989323) (lf 6375989323)) (lf 15906513073)) (node (node (lf 3288604689) (lf 1117019159478976519) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 7969624018563054534664) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564352151) (lf 7969930297422576746566) (lf 14564352151) (lf 14564352151)) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 6715389547731715719196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 8191246156226359771144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 14832853149) (lf 3195205)) (node (node (lf 2214797329) (lf 981901273039798312) (lf 2214797329) (lf 2214797329)) (node (lf 119311039013001) (lf 7969687075554907602964) (lf 119311039013001) (lf 119311039013001)) (lf 1108012517094375590) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 9060024331) (lf 155659) (lf 155659)) (node (lf 125355869618308) (lf 7527172396562072010796) (lf 125355869618308) (lf 125355869618308)) (node (lf 8043708269824413548682) (lf 891794097059708948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 131407546245347)) (node (node (lf 1269899) (lf 1035927976698888203) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8486457149184428113996) (lf 7449468971) (lf 7449468971)) (node (lf 5436448785) (lf 999900283486847014) (lf 5436448785) (lf 5436448785)) (lf 2023543)) (node (node (lf 14161191059) (lf 136347495235608) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 7231799291609604079624) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1777753) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 8412634117704157593628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 7305577262904345001996) (lf 56630151028807) (lf 56630151028807)) (lf 1585318752055656480) (lf 3244369))) (node (node (node (lf 1597579) (lf 128651921014808) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 8486484153190006341676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939107644646129676) (lf 747680008495218710) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693613)) (node (node (lf 253969) (lf 1035940071326973963) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 9150566961834990714964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698586323) (lf 972870984980430890) (lf 14698586323) (lf 14698586323)) (lf 1693419988264583256)) (node (node (lf 14295408773) (lf 1053952271081603096) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 7969714090555602108424) (lf 1597507) (lf 1597507)) (lf 12765570287955625001034) (lf 3277089)) (node (node (lf 990878240020267148) (lf 9150620974244193681436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 7969714092754625363980) (lf 48933166964805) (lf 48933166964805)) (lf 15772442787) (lf 3440993))) (node (node (node (lf 10000375941) (lf 94567328481320) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 9150503894947532996662) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 7305793443383040573466) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 1433759) (lf 1035947770123173978) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 74774643277832) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530389) (lf 7453376422963449479230) (lf 119311307530389) (lf 119311307530389)) (lf 3187075)) (node (node (lf 18143619768329) (lf 1117019159478976536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 972878683709308936) (lf 1613893) (lf 1613893)) (lf 761947) (lf 3522861)) (node (node (lf 14966595743) (lf 918844280247222312) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874249) (lf 8191264172823892541452) (lf 57729796874249) (lf 57729796874249)) (lf 108203214782563847118798886) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 918828887084204039) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577771) (lf 8412670170690432434248) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 101165808025632) (lf 7449862223) (lf 7449862223)) (lf 130857723101360)) (node (node (lf 10805715085) (lf 1117021359509012586) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685179542) (lf 5903624711100845686792) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577667271) (lf 999907975907491910) (lf 16577667271) (lf 16577667271)) (lf 3195149)) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 909801898499457032) (lf 125908377182403) (lf 125908377182403)) (lf 995415378645057692) (lf 3227975)) (node (node (lf 88521290514576) (lf 1117009263874179112) (lf 88521290514576) (lf 88521290514576)) (node (lf 972888033719779464) (lf 7231844334202947633172) (lf 972888033719779464) (lf 972888033719779464)) (lf 57731273498697) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 9060024344) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 7822338316140471222316) (lf 56628003282983) (lf 56628003282983)) (node (lf 1679437) (lf 6493974572352735019030) (lf 1679437) (lf 1679437)) (lf 131407411962027)) (node (node (lf 42334217707533) (lf 954873081225707592) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 8486484170782192386124) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 882796793409601574) (lf 14027448521) (lf 14027448521)) (lf 974951)) (node (node (lf 945840594210685075) (lf 981879282806915096) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819292335) (lf 8191029983444245594120) (lf 12819292335) (lf 12819292335)) (lf 66526426865737) (lf 3490073)) (node (node (lf 88521223397517) (lf 8043735265026314502172) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106405347334) (lf 8191020978444014092300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1859683) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 136348770959384) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8634103141776224976940) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 7305793441184017317910) (lf 130306155323595) (lf 130306155323595)) (lf 15906726093)) (node (node (lf 647215) (lf 1117004866834595916) (lf 647215) (lf 647215)) (node (lf 1369121227708629008) (lf 9150621005030519259220) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728707) (lf 7674737344151785357360) (lf 1728707) (lf 1728707)) (lf 136905708208312)) (node (node (lf 84022336846697872777953286) (lf 1035940071326973976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570617411) (lf 7231871349203642138632) (lf 5570617411) (lf 5570617411)) (lf 122610379350219) (lf 3260711)) (node (node (lf 2214846487) (lf 918828887084204072) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874311) (lf 7969741114352389636108) (lf 57729796874311) (lf 57729796874311)) (lf 13134604257418583777378) (lf 3391845))) (node (node (node (lf 13221666949) (lf 112159246352424) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 8412697182392592056374) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 891797395594592282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943823)) (node (node (lf 1187857) (lf 1117012562409111563) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 5682227753418909384712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 7969885260326791331908) (lf 121510330671253) (lf 121510330671253)) (lf 3318163)) (node (node (lf 48930482233365) (lf 900805692213231644) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 7453367386077380771848) (lf 46734412161093) (lf 46734412161093)) (lf 761941) (lf 3309873)) (node (node (lf 12819095703) (lf 1053952271081603112) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125765) (lf 828744804740546580) (lf 119310502125765) (lf 119310502125765)) (lf 127008828350631) (lf 3482023))) (node (node (node (lf 79791760605869319544422404) (lf 1026915279751708683) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686285) (lf 8412697192288196706376) (lf 11879686285) (lf 11879686285)) (node (lf 16040730831) (lf 7969885240535582031904) (lf 16040730831) (lf 16040730831)) (lf 974931)) (node (node (lf 11879456905) (lf 954848888546885656) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 7231790284410349322248) (lf 16711622839) (lf 16711622839)) (lf 14967005335) (lf 3326221)) (node (node (lf 10671579283) (lf 9150359765465805717532) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 972852293282758664) (lf 117111478853765) (lf 117111478853765)) (lf 778319) (lf 3457353)) (node (node (lf 1400995) (lf 1117012562409111592) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 720657311219318804) (lf 58829174317131) (lf 58829174317131)) (lf 57731273269289) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 8633995055385167888428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 8191075027137100775446) (lf 59928820162629) (lf 59928820162629)) (lf 1071986469458690218)) (node (node (lf 81000834017446539126980612) (lf 1035937872303685643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8634103159368411021388) (lf 11745452199) (lf 11745452199)) (node (lf 14027399313) (lf 891803992664358950) (lf 14027399313) (lf 14027399313)) (lf 2040055)) (node (node (lf 83418980732527781374738436) (lf 954863182198259736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819308721) (lf 7969687068957837836296) (lf 12819308721) (lf 12819308721)) (lf 8120901657) (lf 3277083)) (node (node (lf 121506572230797) (lf 9150539909450900865052) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893181639) (lf 7969669056758351577100) (lf 13893181639) (lf 13893181639)) (lf 15504023779) (lf 3391835))) (node (node (node (lf 4630585349) (lf 900805696441352220) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 9150638997438796218412) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8191246163922941165590) (lf 112713566560397) (lf 112713566560397)) (lf 1941677)) (node (node (lf 1302673) (lf 1035944469373550603) (lf 1302673) (lf 1302673)) (node (lf 1450157) (lf 9150612001129799385178) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 107764488405060) (lf 1744981) (lf 1744981)) (lf 761917)) (node (node (lf 10256632915856606773254) (lf 1053958868151468056) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 8191102041038283653128) (lf 14161584323) (lf 14161584323)) (lf 122610245001371) (lf 3457321)) (node (node (lf 4228112411) (lf 1035922479140667432) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 792710507210866700) (lf 57729259986953) (lf 57729259986953)) (lf 15906676933) (lf 3539301))) (node (node (node (lf 188423) (lf 125353386082344) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 9150611981338590085174) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7305658338692754096160) (lf 5436465223) (lf 5436465223)) (lf 131407411994831)) (node (node (lf 5435957261) (lf 1053967664244621323) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 7231754255613330292744) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 936856481612562500) (lf 990909030104334484) (lf 990909030104334484)) (lf 3383707)) (node (node (lf 10330573015638421438472) (lf 1026906483658653724) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 46734412128261) (lf 8781532959386884407304) (lf 46734412128261) (lf 46734412128261)) (lf 6241820701) (lf 3309887)) (node (node (lf 1318945) (lf 1026932871938015272) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 675621314945531924) (lf 119310502125705) (lf 119310502125705)) (lf 135805189808295) (lf 3375481))) (node (node (node (lf 900799099506311300) (lf 1116987274648551468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 8486529204579442917448) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 828755801064947750) (lf 14966972615) (lf 14966972615)) (lf 13651122103079349665842)) (node (node (lf 14027202705) (lf 94560953106456) (lf 14027202705) (lf 14027202705)) (node (lf 1556634) (lf 7969660047360073564168) (lf 1556634) (lf 1556634)) (lf 16577716375) (lf 3260687)) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 5682263784414951669772) (lf 125908377182341) (lf 125908377182341)) (lf 14967070879) (lf 3244363)) (node (node (lf 15235113123) (lf 1053968763756265512) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8191102047635353419796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66527500509225) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 1876141) (lf 7822239236948668891180) (lf 1876141) (lf 1876141)) (node (lf 129206509461699) (lf 7305793440084505690132) (lf 129206509461699) (lf 129206509461699)) (lf 13355938164705535279146)) (node (node (lf 352267) (lf 981884783385329718) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 9150639012831959007304) (lf 7449485359) (lf 7449485359)) (node (lf 5436465229) (lf 909828290939273254) (lf 5436465229) (lf 5436465229)) (lf 991349)) (node (node (lf 1812127763) (lf 125351036780568) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 6493929528659879837704) (lf 1564735) (lf 1564735)) (lf 1108004269683425430) (lf 3162391)) (node (node (lf 18143888187405) (lf 9150485866255372320796) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172895966150788) (lf 828743704692031500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6241787937) (lf 3490125))) (node (node (node (lf 1597575) (lf 125353386082328) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 8634031084182186917932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 7674593214670058078230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742797)) (node (node (lf 7526974222789667537028) (lf 1026932871938015243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 8412697198885266473044) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 7453376411968333201450) (lf 6107586627) (lf 6107586627)) (lf 2039929)) (node (node (lf 14295408787) (lf 981894675969933336) (lf 14295408787) (lf 14295408787)) (node (lf 12752191648) (lf 7010483398720960593928) (lf 12752191648) (lf 12752191648)) (lf 136354006204616) (lf 3490077)) (node (node (lf 720662262378037388) (lf 8486529180390187106332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 6125039685380314759180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15504007363) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1035913683047514123) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 8043699250522946633782) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510062301325) (lf 7969714100451206758426) (lf 121510062301325) (lf 121510062301325)) (lf 7449960551)) (node (node (lf 1302663) (lf 1117009263874179083) (lf 1302663) (lf 1302663)) (node (lf 1515669) (lf 9150639028225121796196) (lf 1515669) (lf 1515669)) (node (lf 102762974726246480931749908) (lf 114361558171728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 210014640652382)) (node (node (lf 18143619768341) (lf 1035953265466703896) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 7305703361494888349704) (lf 14161633475) (lf 14161633475)) (lf 990912328639266970) (lf 3309867)) (node (node (lf 10805829787) (lf 981884780365135912) (lf 10805829787) (lf 10805829787)) (node (lf 57729259970569) (lf 7674737324360576057356) (lf 57729259970569) (lf 57729259970569)) (lf 57731273252903) (lf 3391851))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 11068532865973856059404) (lf 8486421118188385828936) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449731147) (lf 792721502327144480) (lf 7449731147) (lf 7449731147)) (lf 15973843152)) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 855785096552431766) (lf 630578721601978376) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967054535) (lf 936857581124190278) (lf 14967054535) (lf 14967054535)) (lf 3293449)) (node (node (lf 10404368998033136959498) (lf 7379472334386467536924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853827) (lf 891787499989942280) (lf 117111478853827) (lf 117111478853827)) (lf 14832804045) (lf 3342661)) (node (node (lf 10625473221738958618640) (lf 1026937269984591912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 972891882211819716) (lf 6125039689778361270292) (lf 972891882211819716) (lf 972891882211819716)) (lf 1108016365720617126) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 100064618266635) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 936830093333495828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307900334251)) (node (node (lf 1400971) (lf 1116992772206690358) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8634031101774372962380) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 101166210678822) (lf 5436416017) (lf 5436416017)) (lf 991351)) (node (node (lf 10403111059) (lf 900814488306286616) (lf 10403111059) (lf 10403111059)) (node (lf 1564855) (lf 7305586267904576503816) (lf 1564855) (lf 1564855)) (lf 5973385289) (lf 3293463)) (node (node (lf 85837127663780156267462668) (lf 8486421093999130017820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027628456416746422278) (lf 7453151215494289850380) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1585318752055590944) (lf 3293521))) (node (node (node (lf 1335443) (lf 136347495104519) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8634058105779951190060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 891813891356016662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315497005)) (node (node (lf 647185) (lf 1053954470104891399) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 8486529211176512684116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 101166881767472) (lf 14295916739) (lf 14295916739)) (lf 1693419988130267224)) (node (node (lf 954848892909928580) (lf 1117002666804314136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 8191075019440519381000) (lf 4765294659) (lf 4765294659)) (lf 12765570287955625000986) (lf 3162407)) (node (node (lf 990879889489035404) (lf 9150638988642703196188) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 6494001588452941152268) (lf 57729259987013) (lf 57729259987013)) (lf 8634112179769926238370) (lf 3490145))) (node (node (node (lf 1155205) (lf 100064618266664) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 8412670160794827784246) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 7969876230037792391194) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927727)) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 747674511809495052) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 7674737351848366751806) (lf 121510599237829) (lf 121510599237829)) (lf 3195139)) (node (node (lf 48930482233367) (lf 1117021358502264856) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734143692867) (lf 101164197412872) (lf 46734143692867) (lf 46734143692867)) (lf 6241869909) (lf 3178801)) (node (node (lf 10671579287) (lf 954873077803057192) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745161) (lf 972854492306014220) (lf 57730333745161) (lf 57730333745161)) (lf 108203214755541699262988326) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 918828891043889196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234445) (lf 8486457146985404858440) (lf 11611234445) (lf 11611234445)) (node (lf 14027448523) (lf 7305766425083811184672) (lf 14027448523) (lf 14027448523)) (lf 15973613744)) (node (node (lf 11879456909) (lf 1117021358502264843) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220062870) (lf 6124985639985762959368) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564253847) (lf 972888577166475338) (lf 14564253847) (lf 14564253847)) (lf 3244301)) (node (node (lf 10537361555) (lf 8412490002516081475612) (lf 10537361555) (lf 10537361555)) (node (lf 117111747322053) (lf 7969930263337716285448) (lf 117111747322053) (lf 117111747322053)) (lf 1826911) (lf 3260743)) (node (node (lf 1335331) (lf 1026940568519524392) (lf 1335331) (lf 1335331)) (node (lf 972891882211819656) (lf 7305631310497920057364) (lf 972891882211819656) (lf 972891882211819656)) (lf 57731273498665) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 2684551179) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 8043699245025388494892) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 828750302432985110) (lf 44535388921925) (lf 44535388921925)) (lf 131407411765419)) (node (node (lf 42334217805837) (lf 981894678989979720) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 8634058123372137234508) (lf 11879702695) (lf 11879702695)) (node (lf 14027432137) (lf 7674737338654227218470) (lf 14027432137) (lf 14027432137)) (lf 974903)) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 12819292319) (lf 675614717875765256) (lf 12819292319) (lf 12819292319)) (lf 66526426865689) (lf 3162395)) (node (node (lf 121506840682651) (lf 8412670146501176623132) (lf 121506840682651) (lf 121506840682651)) (node (lf 12027736546106338197510) (lf 666609717644263436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6913040483) (lf 3424597))) (node (node (node (lf 1089541) (lf 85770966990876) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 9150611975841031946284) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 882787997316579350) (lf 114912724082829) (lf 114912724082829)) (lf 15906726061)) (node (node (lf 81605370723245044590002182) (lf 1117004865827602443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 9150639019429028773972) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 891809490222497840) (lf 1728659) (lf 1728659)) (lf 16711876792)) (node (node (lf 10256524826167014998022) (lf 1117004865827602456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6644359235) (lf 7305658325498614562824) (lf 6644359235) (lf 6644359235)) (lf 122610379350171) (lf 3309863)) (node (node (lf 4228128799) (lf 954857684640038952) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 747674510937079820) (lf 44535120453641) (lf 44535120453641)) (lf 13134604255219359170628) (lf 3424613))) (node (node (node (lf 1613957) (lf 116557292929064) (lf 1613957) (lf 1613957)) (node (lf 15771984035) (lf 8634058111277509328950) (lf 15771984035) (lf 15771984035)) (node (lf 8707854109071898083468) (lf 972862188887408666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943791)) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 5903588682303826657288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217476) (lf 8191246189211708604484) (lf 990910679573217476) (lf 990910679573217476)) (lf 3350935)) (node (node (lf 48929945329673) (lf 918820090991149084) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505183301) (lf 7674728314962298044424) (lf 55530505183301) (lf 55530505183301)) (lf 761933) (lf 3359031)) (node (node (lf 14966579351) (lf 1117002666804314152) (lf 14966579351) (lf 14966579351)) (node (lf 110514274869385) (lf 7674521155976508391444) (lf 110514274869385) (lf 110514274869385)) (lf 135805726941383) (lf 3359091))) (node (node (node (lf 79791760605869320014209030) (lf 1026915282369413164) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906250925) (lf 8486484168583169130568) (lf 15906250925) (lf 15906250925)) (node (lf 13893198023) (lf 891800694129475616) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 14026940553) (lf 981870486713761816) (lf 14026940553) (lf 14026940553)) (node (lf 2039993) (lf 7305577260705321746440) (lf 2039993) (lf 2039993)) (lf 14161600663) (lf 3162383)) (node (node (lf 14698143899) (lf 7379517370382741323804) (lf 14698143899) (lf 14698143899)) (node (lf 125907571875973) (lf 999873891047030792) (lf 125907571875973) (lf 125907571875973)) (lf 778271) (lf 3490121)) (node (node (lf 1859747) (lf 1035953265466703912) (lf 1859747) (lf 1859747)) (node (lf 50032947060803) (lf 6494001592850987663380) (lf 50032947060803) (lf 50032947060803)) (lf 66527500738633) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 109960223064088) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9150503889449974857772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 720658410730946582) (lf 44535388872717) (lf 44535388872717)) (lf 1071986469458493610)) (node (node (lf 112711552868493) (lf 1053952273028038728) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 9150611993433217990732) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 936839988938145830) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130743)) (node (node (lf 10182981044251920580612) (lf 981884780365135896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819308705) (lf 693629116385280008) (lf 12819308705) (lf 12819308705)) (lf 66526426767385) (lf 3326235)) (node (node (lf 88521223348365) (lf 8412697168098940895260) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 7231817308207136849932) (lf 127007486189767) (lf 127007486189767)) (lf 15772459235) (lf 3440987))) (node (node (node (lf 1409392645) (lf 954848891969896476) (lf 1409392645) (lf 1409392645)) (node (lf 58827026571307) (lf 7527172402059630149686) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 891795196571336726) (lf 130305886871693) (lf 130305886871693)) (lf 15906676941)) (node (node (lf 1433745) (lf 1053958868151468039) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 8634112174264247173210) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 936857586492899398) (lf 46734814781461) (lf 46734814781461)) (lf 1711431637323710524)) (node (node (lf 10671546515) (lf 1117009263874179096) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 747672311913824264) (lf 15235326147) (lf 15235326147)) (lf 120410684874907) (lf 3522857)) (node (node (lf 6375596059) (lf 1053936877918584872) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852101) (lf 936849886958714892) (lf 48933703852101) (lf 48933703852101)) (lf 129757741859012) (lf 3359079))) (node (node (node (lf 319495) (lf 125351036780555) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 9150620988537844842550) (lf 33538124898317) (lf 33538124898317)) (node (lf 6376005711) (lf 8191102054232423186464) (lf 6376005711) (lf 6376005711)) (lf 1076488969238724782)) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 7305541231908302716936) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573102740) (lf 972885278631592004) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178761)) (node (node (lf 1269787) (lf 1035913683047612444) (lf 1269787) (lf 1269787)) (node (lf 55530505150469) (lf 7453376393276635529224) (lf 55530505150469) (lf 55530505150469)) (lf 6241755165) (lf 3350935)) (node (node (lf 2214846493) (lf 1035940071326973992) (lf 2214846493) (lf 2214846493)) (node (lf 119311039013061) (lf 5903651739295679725588) (lf 119311039013061) (lf 119311039013061)) (lf 1108016365720846534) (lf 3408249))) (node (node (node (lf 109960357789828) (lf 1116987273641295883) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 8634103157169387765832) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 828759099599880230) (lf 16040714439) (lf 16040714439)) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 109955994943512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12752076954) (lf 8191020976244990836744) (lf 12752076954) (lf 12752076954)) (lf 16577519767) (lf 3293455)) (node (node (lf 18143888236565) (lf 7822320292945868685340) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 5903624713299868942348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 122610177917086) (lf 3342667)) (node (node (lf 1417379) (lf 1117019159478976552) (lf 1417379) (lf 1417379)) (node (lf 99740291233317385788735498) (lf 747678908983590932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1925227) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 9059893259) (lf 286725) (lf 286725)) (node (lf 15369347205) (lf 8043600165833586163756) (lf 15369347205) (lf 15369347205)) (node (lf 129207314800843) (lf 882786897804951572) (lf 129207314800843) (lf 129207314800843)) (lf 13355929156955920744490)) (node (node (lf 614411) (lf 1026920777309929483) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8043735291414593568844) (lf 3154468903) (lf 3154468903)) (node (lf 5436465225) (lf 936849888703545382) (lf 5436465225) (lf 5436465225)) (lf 958565)) (node (node (lf 10134659219) (lf 126450682626072) (lf 10134659219) (lf 10134659219)) (node (lf 4228309039) (lf 828744803935240200) (lf 4228309039) (lf 4228309039)) (lf 1108007568620961942) (lf 3211543)) (node (node (lf 85837127537679366701088780) (lf 7822338307344378200092) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412670172896167501956) (lf 7010429357724455305228) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 5973352481) (lf 3178833))) (node (node (node (lf 1204363) (lf 126452897726488) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 9150539918246993887276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 7969741119849947774998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315742765)) (node (node (lf 7527046280383705464964) (lf 1026932874555457612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8486484175180238897236) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 7674737340853250474026) (lf 6107586579) (lf 6107586579)) (lf 13872496543863466164312)) (node (node (lf 10537312389) (lf 1026930672914726936) (lf 10537312389) (lf 10537312389)) (node (lf 12752126112) (lf 7231844327605877866504) (lf 12752126112) (lf 12752126112)) (lf 1794139) (lf 3522845)) (node (node (lf 990879889489084564) (lf 8634103132980131954716) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 7231844329804901122060) (lf 1646665) (lf 1646665)) (lf 15504007331) (lf 3375457))) (node (node (node (lf 1122437) (lf 1116978478555529244) (lf 1122437) (lf 1122437)) (node (lf 10994736874783047434250) (lf 8412634131997808754742) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306155323533) (lf 720660609754202138) (lf 130306155323533) (lf 130306155323533)) (lf 7449960527)) (node (node (lf 1433735) (lf 1026940568519524363) (lf 1433735) (lf 1433735)) (node (lf 1507476) (lf 9150639029324633423974) (lf 1507476) (lf 1507476)) (node (lf 102762974726248130400518164) (lf 122058139566174) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 210014640652350)) (node (node (lf 13745439023113) (lf 1117018059967332376) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 882806691161735176) (lf 15235375299) (lf 15235375299)) (lf 999919527894007962) (lf 3457325)) (node (node (lf 10805829783) (lf 1026920777309929512) (lf 10805829783) (lf 10805829783)) (node (lf 57730333810761) (lf 891789699013197836) (lf 57730333810761) (lf 57730333810761)) (lf 61029808136231) (lf 3441003))) (node (node (node (lf 1630343) (lf 136347495235595) (lf 1630343) (lf 1630343)) (node (lf 11068532865974057410572) (lf 8633995070778330677320) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6375989319) (lf 891813892027105312) (lf 6375989319) (lf 6375989319)) (lf 15973843120)) (node (node (lf 5436219409) (lf 1117019159478976523) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287311014) (lf 5534689829625983565832) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577716441) (lf 8191327255104513048646) (lf 16577716441) (lf 16577716441)) (lf 3326217)) (node (node (lf 87421711769747) (lf 7527046286976412385308) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 7674755336560062316552) (lf 125907571876035) (lf 125907571876035)) (lf 14832803997) (lf 3162439)) (node (node (lf 10805829789) (lf 1035944469373550632) (lf 10805829789) (lf 10805829789)) (node (lf 7969930299079227113608) (lf 6493974571253223391252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9076870067985174806694) (lf 3539321)))) (node (node (node (node (lf 548875) (lf 126452897726475) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 8412616112101741101100) (lf 30239321546787) (lf 30239321546787)) (node (lf 8634058124478226456714) (lf 972858890352525332) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 130307900137643)) (node (node (lf 1663115) (lf 1116992771199516683) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 9150539935839179931724) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 1071957877524906022) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147495)) (node (node (lf 14161207443) (lf 918828887084204056) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 7674521149379438624776) (lf 1564847) (lf 1564847)) (lf 8120901717) (lf 3326231)) (node (node (lf 85837127663781805736230924) (lf 8633995046589074866204) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 7674512144379207122956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1585318751787155488) (lf 3342673))) (node (node (node (lf 1597587) (lf 136348502523928) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 9150566939844758159404) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 972878684648833046) (lf 114912724082885) (lf 114912724082885)) (lf 1941739)) (node (node (lf 385055) (lf 1053954470104891403) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 8634103163766457532500) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916691) (lf 7305766433879904206896) (lf 14295916691) (lf 14295916691)) (lf 16712122584)) (node (node (lf 1237015) (lf 954875276826345496) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 720650714149552136) (lf 5033730115) (lf 5033730115)) (lf 12765570287955624935450) (lf 3211559)) (node (node (lf 1302559) (lf 819749693805658152) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 828753600296828940) (lf 40136939708425) (lf 40136939708425)) (lf 1876069) (lf 3514795))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 8634031089679745056822) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 882790196339834906) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 1053962168632688730) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 101166210785318) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 891817186803892286) (lf 121510599237781) (lf 121510599237781)) (lf 3227907)) (node (node (lf 48929945346057) (lf 774704900767809564) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412128323) (lf 7305766411889671651336) (lf 46734412128323) (lf 46734412128323)) (lf 6241869901) (lf 3211569)) (node (node (lf 12819095707) (lf 1026930672914726952) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485861384) (lf 5903633724897170210836) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 131407143526599) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 918828887084204043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15906218155) (lf 8634031099575349706824) (lf 15906218155) (lf 15906218155)) (node (lf 14027448519) (lf 7305793446681575456800) (lf 14027448519) (lf 14027448519)) (lf 15839396016)) (node (node (lf 14026940557) (lf 85764591550488) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 6493920521460625080328) (lf 1515703) (lf 1515703)) (node (lf 16577667223) (lf 972891875701358672) (lf 16577667223) (lf 16577667223)) (lf 3260685)) (node (node (lf 120407060603027) (lf 8486276978811053899804) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840344261) (lf 936823496263729160) (lf 125907840344261) (lf 125907840344261)) (lf 6376087631) (lf 3293511)) (node (node (lf 2886000675) (lf 1035947767908483112) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211803272) (lf 7969714097152671875092) (lf 972891882211803272) (lf 972891882211803272)) (lf 66527500755017) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328459800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 8412634126500250615852) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921869) (lf 7305631311597431685142) (lf 44535388921869) (lf 44535388921869)) (lf 129207851638955)) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9150566957436944203852) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 7969885243834116915238) (lf 114912724066449) (lf 114912724066449)) (lf 7986798647)) (node (node (lf 46731190542357) (lf 1116987273641295896) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292335) (lf 5903651732698609958920) (lf 12819292335) (lf 12819292335)) (lf 8120901705) (lf 3195163)) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986883) (lf 8781316788803793485836) (lf 113812943986883) (lf 113812943986883)) (lf 7181475939) (lf 3490133))) (node (node (node (lf 872488965) (lf 85771235426332) (lf 872488965) (lf 872488965)) (node (lf 1333122667527872550) (lf 8634112148975479734316) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 121509793849541) (lf 7674737329858134196246) (lf 121509793849541) (lf 121509793849541)) (lf 1941733)) (node (node (lf 1187979) (lf 981901276059746388) (lf 1187979) (lf 1187979)) (node (lf 1450159) (lf 8486529214475047567450) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 972874283515314224) (lf 14698569923) (lf 14698569923)) (lf 893021)) (node (node (lf 10256632912558071889926) (lf 1026937269984591896) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 7674593206973476683784) (lf 13356277955) (lf 13356277955)) (lf 121510733373595) (lf 3326247)) (node (node (lf 6375612447) (lf 981879282806915112) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745223) (lf 7969759128750899150860) (lf 57730333745223) (lf 57730333745223)) (lf 13134604257418382426180) (lf 3457381))) (node (node (node (lf 1105927) (lf 119855827861544) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 9150566945342316298294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 6494001599448057430048) (lf 1695823) (lf 1695823)) (lf 16040911055)) (node (node (lf 2214731789) (lf 1035953267681312868) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 6124949611188743929864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217428) (lf 891820485338775620) (lf 990910679573217428) (lf 990910679573217428)) (lf 3514795)) (node (node (lf 48930482233353) (lf 954848888546983964) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 7969876220142187741192) (lf 55531042054213) (lf 55531042054213)) (lf 761885) (lf 3522871)) (node (node (lf 14966841503) (lf 954875276826345512) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013063) (lf 7969669061156398088212) (lf 119311039013063) (lf 119311039013063)) (lf 135805726941351) (lf 3424627))) (node (node (node (lf 79174032212100) (lf 1035922479140667403) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 8634058121173113978952) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 972865487422292000) (lf 14966972619) (lf 14966972619)) (lf 811091)) (node (node (lf 11879587985) (lf 1026906483658555416) (lf 11879587985) (lf 11879587985)) (node (lf 12819194011) (lf 7453151213295266594824) (lf 12819194011) (lf 12819194011)) (lf 16577716423) (lf 3211535)) (node (node (lf 14698111123) (lf 8412535038512355262492) (lf 14698111123) (lf 14698111123)) (node (lf 125908377247941) (lf 1071931485487693832) (lf 125908377247941) (lf 125908377247941)) (lf 6376087631) (lf 3162443)) (node (node (lf 11476983971) (lf 1053967664244621352) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 828753600833699860) (lf 58829979623499) (lf 58829979623499)) (lf 66527500738601) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 112159246352408) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 8043735273822407524396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 828753600967917590) (lf 51132727140365) (lf 51132727140365)) (lf 1062978719843958954)) (node (node (lf 112710479093893) (lf 1117002666804314119) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 8634112166567665778764) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 972868785957175334) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 10182981046450943836164) (lf 1116992771199516696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243169) (lf 6125039683181291503624) (lf 12819243169) (lf 12819243169)) (lf 14564368585) (lf 3375389)) (node (node (lf 121506840682645) (lf 8486484144393913319452) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503794375) (lf 7305604284502109274124) (lf 15503794375) (lf 15503794375)) (lf 15369789635) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1026906483658555403) (lf 4630618117) (lf 4630618117)) (node (lf 58826892337187) (lf 8412616117599299239990) (lf 58826892337187) (lf 58826892337187)) (node (lf 121510062301381) (lf 936831192845123606) (lf 121510062301381) (lf 121510062301381)) (lf 15906676909)) (node (node (lf 1695889) (lf 1053958870097805396) (lf 1695889) (lf 1695889)) (node (lf 1450129) (lf 9150621008329054142554) (lf 1450129) (lf 1450129)) (node (lf 48933972254741) (lf 972886383511928902) (lf 48933972254741) (lf 48933972254741)) (lf 1941725)) (node (node (lf 12282159251) (lf 1026940568519524376) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 7305676339897124077576) (lf 13624729795) (lf 13624729795)) (lf 999920078253867210) (lf 3162411)) (node (node (lf 4228112407) (lf 1116987273641295912) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 7969849200743446724620) (lf 57729796874309) (lf 57729796874309)) (lf 1892455) (lf 3408231))) (node (node (node (lf 581639) (lf 125353654517800) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 9150639002936354357302) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449747535) (lf 747685506053357600) (lf 7449747535) (lf 7449747535)) (lf 16040960177)) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 7453115184498247565320) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054547) (lf 999906876395864132) (lf 14967054547) (lf 14967054547)) (lf 3211529)) (node (node (lf 50029859676187) (lf 1053928081825529884) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042021381) (lf 7674737322161552801800) (lf 55531042021381) (lf 55531042021381)) (lf 14832853205) (lf 3547567)) (node (node (lf 2214846489) (lf 1053954470104891432) (lf 2214846489) (lf 2214846489)) (node (lf 114912455598217) (lf 7231817312605183361044) (lf 114912455598217) (lf 114912455598217)) (lf 1108016365720846502) (lf 3424633))) (node (node (node (lf 1138699) (lf 900819990092513334) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 9150611991234194735176) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 855785095410728998) (lf 16040845519) (lf 16040845519)) (lf 2023635)) (node (node (lf 1204243) (lf 112155286634520) (lf 1204243) (lf 1204243)) (node (lf 1392794) (lf 666607518621007880) (lf 1392794) (lf 1392794)) (lf 1108007568621060294) (lf 3326223)) (node (node (lf 18143888236557) (lf 8043681221830785957916) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 6124985642184786214924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6376071249) (lf 3391821)) (node (node (lf 15369347235) (lf 1117021358502264872) (lf 15369347235) (lf 15369347235)) (node (lf 120410416455883) (lf 792714905257377812) (lf 120410416455883) (lf 120410416455883)) (lf 61030076604459) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 85770966892555) (lf 548869) (lf 548869)) (node (lf 1876101) (lf 8412535047308448284716) (lf 1876101) (lf 1876101)) (node (lf 129207314768067) (lf 7674737328758622568468) (lf 129207314768067) (lf 129207314768067)) (lf 13355938164155175485482)) (node (node (lf 1155211) (lf 1035927978913873974) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 8412670172889455689804) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 972878685722574886) (lf 5436448841) (lf 5436448841)) (lf 958549)) (node (node (lf 10403094675) (lf 128649974317080) (lf 10403094675) (lf 10403094675)) (node (lf 4228309023) (lf 7010438362724686807048) (lf 4228309023) (lf 4228309023)) (lf 1108007568218308758) (lf 3227927)) (node (node (lf 85837127663781805736280084) (lf 8043699236229295472668) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (lf 1585318752055656528) (lf 3211601))) (node (node (node (lf 1335435) (lf 126450682494987) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 8412697176895033917484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 8191102048734865047574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315693645)) (node (node (lf 7527046286980775231620) (lf 1035940073541779532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055115281) (lf 8634058127770183745620) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 8191264189316566958122) (lf 1745107) (lf 1745107)) (lf 1693419988264583272)) (node (node (lf 14295474325) (lf 1035937872303685656) (lf 14295474325) (lf 14295474325)) (node (lf 12349472928) (lf 7305631303900850290696) (lf 12349472928) (lf 12349472928)) (lf 52232909840411) (lf 3244321)) (node (node (lf 990879889489084556) (lf 9150611967044938924060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120453701) (lf 7305631306099873546252) (lf 44535120453701) (lf 44535120453701)) (lf 15772442819) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1116978477548142603) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8633995060882726027318) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 828753601236353050) (lf 130305886822541) (lf 130305886822541)) (lf 7449960495)) (node (node (lf 1695879) (lf 1026940571136852058) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 630578722474393608) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7305793463174249873470) (lf 119311307530437) (lf 119311307530437)) (lf 210014640521278)) (node (node (lf 48929945346069) (lf 1053968763756265496) (lf 48929945346069) (lf 48929945346069)) (node (lf 8338874188302428700867) (lf 891813890416492552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1810525) (lf 3506477)) (node (node (lf 12819112095) (lf 1035927976698888232) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852041) (lf 7969903243938975268876) (lf 48933703852041) (lf 48933703852041)) (lf 108203214782563847118798918) (lf 3457387))) (node (node (node (lf 1122313) (lf 900814492534374444) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 8043735289215570313288) (lf 11879686315) (lf 11879686315)) (node (lf 7449731143) (lf 972878685319921696) (lf 7449731143) (lf 7449731143)) (lf 130857723101360)) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974287310998) (lf 5682263782215928414216) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14967054487) (lf 972886378143219782) (lf 14967054487) (lf 14967054487)) (lf 3178765)) (node (node (lf 10671595675) (lf 7822194192156302082076) (lf 10671595675) (lf 10671595675)) (node (lf 125907840311491) (lf 7969903241739952013320) (lf 125907840311491) (lf 125907840311491)) (lf 14832738461) (lf 3211591)) (node (node (lf 10805813393) (lf 1053958868151468072) (lf 10805813393) (lf 10805813393)) (node (lf 936859236700815496) (lf 7010483405318030360596) (lf 936859236700815496) (lf 936859236700815496)) (lf 66527500755045) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 85770966892568) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 8486403088396713525292) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 6125039690877872898070) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411962059)) (node (node (lf 1155085) (lf 918844284206678088) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 8412697194487219961932) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 7305793449980110340134) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 14161240211) (lf 954857684640038936) (lf 14161240211) (lf 14161240211)) (node (lf 1564831) (lf 7969669054559328321544) (lf 1564831) (lf 1564831)) (lf 5973385241) (lf 3424537)) (node (node (lf 88521223397525) (lf 9150503880653881835548) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027736542807803314182) (lf 7969660049559096819724) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1585317652275527712) (lf 3375445))) (node (node (node (lf 1597603) (lf 136347495104523) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 8486529189186280128556) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510062301387) (lf 101165136936982) (lf 121510062301387) (lf 121510062301387)) (lf 15906726117)) (node (node (lf 647199) (lf 1053954472319729740) (lf 647199) (lf 647199)) (node (lf 1369121227842846736) (lf 9150611997831264501844) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1794259) (lf 7453376415266868084784) (lf 1794259) (lf 1794259)) (lf 16712122552)) (node (node (lf 30238650343447) (lf 1026932871938015256) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033746499) (lf 828753600028393480) (lf 5033746499) (lf 5033746499)) (lf 12765561280206010400794) (lf 3227943)) (node (node (lf 2214846491) (lf 900814488306286632) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 7305658327697637818380) (lf 48933703852103) (lf 48933703852103)) (lf 107598678076773038304280644) (lf 3375461))) (node (node (node (lf 1220741) (lf 112155286634503) (lf 1220741) (lf 1220741)) (node (lf 129204361715875) (lf 9150539923744552026166) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898132620) (lf 7674737332057157451802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943847)) (node (node (lf 7600842271574581133446) (lf 1117012563415990362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 5460866824533992112136) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 7674737355146901635140) (lf 119311307415701) (lf 119311307415701)) (lf 3252619)) (node (node (lf 18143619751945) (lf 819740897712603164) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505150531) (lf 7305793433487435923464) (lf 55530505150531) (lf 55530505150531)) (lf 6241869853) (lf 3244337)) (node (node (lf 14966579355) (lf 1035937872303685672) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614661) (lf 6493929535256949604372) (lf 114912455614661) (lf 114912455614661)) (lf 131407143526567) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 918828891312324652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 9150539933640156676168) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 882793494874718240) (lf 14966989007) (lf 14966989007)) (lf 974947)) (node (node (lf 10805715081) (lf 900805692213133336) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 828743704423596040) (lf 16711622839) (lf 16711622839)) (node (lf 14967005383) (lf 999917871512141912) (lf 14967005383) (lf 14967005383)) (lf 3293453)) (node (node (lf 14698127515) (lf 8633850931400998748188) (lf 14698127515) (lf 14698127515)) (node (lf 125908377215173) (lf 8191327221019652587528) (lf 125908377215173) (lf 125908377215173)) (lf 778331) (lf 3342663)) (node (node (lf 1368227) (lf 1053962166686400552) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8191075026037589147668) (lf 1663051) (lf 1663051)) (lf 66527500754985) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 94567060045848) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 8486421102795223040044) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 7969714098252183502870) (lf 42336231399437) (lf 42336231399437)) (lf 1071986469458690250)) (node (node (lf 81000833945388945089052676) (lf 1035937874518523976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8486529206778466173004) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 8191246172719034187814) (lf 14027432081) (lf 14027432081)) (lf 16712130791)) (node (node (lf 10182728842672787832836) (lf 918834384642424856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819292319) (lf 7305604282303086018568) (lf 12819292319) (lf 12819292319)) (lf 5973286937) (lf 3244315)) (node (node (lf 121506572230805) (lf 8634031075386093895708) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490512067) (lf 6124994649384040972300) (lf 13490512067) (lf 13490512067)) (lf 7181492323) (lf 3359067))) (node (node (node (lf 1409359877) (lf 819740903148535836) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667058085896) (lf 9150620983040286703660) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 130305886871749) (lf 7969885235038023893014) (lf 130305886871749) (lf 130305886871749)) (lf 1941709)) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 8634103167064992415834) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 891820490707484740) (lf 14698569875) (lf 14698569875)) (lf 892989)) (node (node (lf 10256632915856673923078) (lf 1035944469373550616) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 7969741112153366380552) (lf 13624713411) (lf 13624713411)) (lf 122610245066955) (lf 3408169)) (node (node (lf 2080595991) (lf 1026915279751708712) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 765688909446594572) (lf 48933166964745) (lf 48933166964745)) (lf 13134604257418583777348) (lf 3506533))) (node (node (node (lf 73735) (lf 125351036780551) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 828753601639006240) (lf 5436465227) (lf 5436465227)) (lf 16040911023)) (node (node (lf 3288473613) (lf 1035953265466703883) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 6493884492663606050824) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 7969903274725300846660) (lf 972894631594852500) (lf 972894631594852500)) (lf 3547567)) (node (node (lf 10330573015638421454868) (lf 981870486713860124) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042086981) (lf 882780300735184904) (lf 55531042086981) (lf 55531042086981)) (lf 6241820749) (lf 3244351)) (node (node (lf 8191210140627843104918) (lf 981896874993221672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614601) (lf 8191029990041315360788) (lf 114912455614601) (lf 114912455614601)) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906218125) (lf 9150566955237920948296) (lf 15906218125) (lf 15906218125)) (node (lf 16040714443) (lf 1071944679627227168) (lf 16040714443) (lf 16040714443)) (lf 679987)) (node (node (lf 14027071633) (lf 1116978477548142616) (lf 14027071633) (lf 14027071633)) (node (lf 1556650) (lf 7674512142180183867400) (lf 1556650) (lf 1556650)) (lf 14966907031) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 9150404801462079504412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311429) (lf 5534689831825006821388) (lf 125907840311429) (lf 125907840311429)) (lf 14967070927) (lf 3195211)) (node (node (lf 15235080355) (lf 1117018059967332392) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 7674593213570546450452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 57731139051561) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 116557292929048) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 8412670155297269645356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928820162573) (lf 7231871356900223533078) (lf 59928820162573) (lf 59928820162573)) (lf 1941613)) (node (node (lf 112711552966797) (lf 1117002667811340360) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 9150621000632472748108) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7305703380186586021930) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 10537312403) (lf 918844280247222296) (lf 10537312403) (lf 10537312403)) (node (lf 12416589985) (lf 6493974564656153624584) (lf 12416589985) (lf 12416589985)) (lf 16711885013) (lf 3391773)) (node (node (lf 121506840682637) (lf 8634058096983858167836) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893165251) (lf 7453178237092054122508) (lf 13893165251) (lf 13893165251)) (lf 15369789603) (lf 3490139))) (node (node (node (lf 4630683653) (lf 1026906486276390940) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 8486403093894271664182) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323589) (lf 7231844337501482516506) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 1302667) (lf 1053958868151468043) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 9150639022727563657306) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632900) (lf 108864000032838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1933532)) (node (node (lf 12282224791) (lf 1053962166686400536) (lf 12282224791) (lf 12282224791)) (node (lf 14161600707) (lf 828759097586614280) (lf 14161600707) (lf 14161600707)) (lf 999920078253867162) (lf 3195179)) (node (node (lf 6375596055) (lf 900819985864507432) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 7305793435686459179020) (lf 44535120437257) (lf 44535120437257)) (lf 61029942616135) (lf 3457383))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 7822338331533634011208) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214727) (lf 7969759139746015428640) (lf 5302214727) (lf 5302214727)) (lf 16040730801)) (node (node (lf 5435957257) (lf 1053968763756265483) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 7674476113383164837896) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352199) (lf 909835983359918150) (lf 14564352199) (lf 14564352199)) (lf 3227913)) (node (node (lf 10404098780955983101962) (lf 1116978477548240924) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926090784102505085681668) (lf 7969885227341442498568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 14832853197) (lf 3178821)) (node (node (lf 2214830105) (lf 1117004865827602472) (lf 2214830105) (lf 2214830105)) (node (lf 119310502109321) (lf 7305604288900155785236) (lf 119310502109321) (lf 119310502109321)) (lf 1071983720075411622) (lf 3449251))) (node (node (node (lf 106507) (lf 918834388602028086) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8634112164368642523208) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 882806693175001126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795)) (node (node (lf 1543675923) (lf 116553870016536) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 5903633718300100444168) (lf 12752076954) (lf 12752076954)) (lf 999917878626533526) (lf 3178773)) (node (node (lf 15944730714125) (lf 8412616103305648078876) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 6272559594774731063308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6376071201) (lf 3440973)) (node (node (lf 1876131) (lf 7379517379178834346028) (lf 1876131) (lf 1876131)) (node (lf 120410282221763) (lf 891813891221798932) (lf 120410282221763) (lf 120410282221763)) (lf 13355938164705535475786) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p29616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3542725c0f908da033a70dc0f90e0f11bc06746f780ae02cc02b86f70fae1c1c70d81309c93020c6f24e278eca1b6a379c0b31c4e1bca723c7150ecd3916034893e8deb02cc3bb86f49c3b0cbc70e4d018d0634026e5cdcb016536761428d9c9c8703e471f4e418ece1dde3f487769c7f022c14880ce881b02342064e3d80ae02cc37987e70db601bc0028da085770aec0674e3b81ea07a26e6c0b31b9a04ca3b4c0b30de61bdc3f387d70db61da403680070715103e046840e9c73018c14980ce9c6706e40408e329c6f1ff43614e35859a1cca719c1031c630b346f24e259c4a103a717c0350131385e06e845f1c2d38ae22b8057065e38aa716c0571c570ecc1c64e2981ba11942e18e169c47388c0594e278fce1e142464e258046033a711c6f70dbe01ba37ec6fd0165388626785229c3f015c0a481329c3b17f41fd4e1b858e088a70cc6df0f11385e11983b90d9f015c36746d18da20e42393c1490e4d385637980b29b43368410d4e13824e1362708c52712ad383e36f874e9c1b052406d822d04fe1cca6d8c05700720f0c036473380ae375c3d187330432003c0028db09baf015c371870b1bad372e6e5821e8e2f373c38b4db5802a02cc6da86ca8e871e8c3a14e0b852e196a3b7c75b0edd1b4e36980b29c131bd40594db7816636dc0af4e07852e198a702c03700ae036c0bd806d0e02045a701c3651a21379e6f381e29b7f07bc6df4e0180ae034c04a806d1bff1b7c3754dfd820604c26c9c0631b2508fe041823e9bf737c411a87390fc137c63418df08e4f015c06d81b103c604c46e787269b17017c0218d8a9bf31e343ad86f08ddf1d0c3d186ee9bb7021c07582711bb537de14982229beb1a9c35d87db0fde1fb239cc7d10e711aa6341849f0a26152c35446d58daa1e526c9c2931b2537ce6ae85889be31a2c3534def8ffa1e663f787988fbb1f7c3ee46fb8df602ca3c8c7ef0f2137b62f38d089b8303a46e047018e021fa436e4deb88e2033a6f4c47d0af5365e05c80bf1b2d368e03081d11b451cf63f3873c8e5f1f5c3974de78e4e1b7e3eb86de9bc7016c1168de280eb039c03a4de580b202cc6e6813880ef010c03b4de3806e01aa374c7e90dd137866cd82aa9a171b1c3fcc6bb1a161fe26d4c6791b521eba6edc04b01411cfe3f4873e9b97372c3974dc380b6376a395c1af02fa02cc04b86d38de61f9c37346d18ede02cc36986fc8d931cac39986c90da21b6c3b68dc29bbf1bdc05946cf81661bcc37b86c90d9e1b6c3b48dc39b8601ba6eec7d70ed1376e0f6821a9bb30cbc1c94dd780d6000c0984dd5808601d26e9c08d08d6033a6e8cdcd016537266e480b29b9f1f5c3834dcd8e0e372e3eb86f69b931be469f81309b8f02cc37d82ad0ea31b443a84dc59a3a19a26e1c00707193706043819b1b2d1c0e3f387029b3301ac0598d990db536fe14f806305ae088a38cc7cb0e3136b66d6872a9b7b06dc0984dbb8fce1caa38ac7e90e291d963f387649b7302cc6dbc7151b6b1fa437a4db3820a0502384c7090f961cc26d8c13100d636be3818dad8fce1b6a6d5c7e90e0136a63fd87d29a6f023469b4da78da21cca6d2c7fd0f871fbc3e14da385b205026d0c73301661b4437d4d9f87be01ea6cec1ed0431366e059874b1b331f9c3794d97809202826cac063053e364e0f7822280f7017c03d4d9185e61aba177c2ef0d5d363e031829f03de08926c6c68b0d8a33f43524d17808e345a6c5c0ef00e934063458d008eab0dac2b184d28daf1b5c3aa4d8983ee1a02354c4c10f2a1aa436ac6d50fc5361e2aa81df0b11361634685ed0d491b663ec86d90ff2360e34586c685e31a6c17886b09b0307cc0184d7f83e2012c1044d7d8d261b1a6bdc4a70aca049c26a47538ff61d4a6bcc5871aef1e443f787a69aeb1a0c3544d738c6e35c62af86be9adf159c6b6c6370d7d1f563ea86788f271f7c3c947118daa1c423cbc7fb0f2d35ae1928d69857a0ad40674d6783f20a7412a4d65853209526b1c5630c760dd42244d618c62157c20084489abf161c6aec7dd0fbe1ea26adc019005a0df26acc1f105f9355e17c82fd1aab022c0f8829b04a9354e27b84ef0221354602f80f100e9141619e85049a9f0234239833d081d35364ea8a8d0bea2a1a6a5cd4b16d60ec45af4d4b9a8a2db41da8b5c9a9302e405e857a9a8f02f406581e89a8b0f141d78b629a87019434e83a280ef017c07780769a831dac69fc7cb0e1134f604582fc9a77030406380309a731aec3d987df0fe107ce0f986809a6f11d42074d358d321ab2699c47d019d34c633d867f0a0134be0778d2d838a07a2695c0ef1a53017c03a4d2781de017c1ef80769a4b04140954d2380be03c403c4505811a11cc20444ff8a0a19f427f4d21839207a268ac08d066e345268fc46d00ca0f3c19a83a29a3b072468dc46f0af5346602f846d07ae0e8a68bc05f01e60f7403b4d15885a11ac2044d13896212cc688c20703fe00c2687c68f0a321aa2686c5670d7d15362a683f50c4614a435d87971a171fec3f54d098d061a9c2d88d078fb61ec63f787b09a0b1aec3a287d10fe533c62eb8cf09a0715242954d018d4e33fe3628cfd8fb233ee3fd87f899f3043c0bb4cf78cfe19f42f085db0542088a67ac6830d1e1aa2679c4ab095a00c2678c1f5053208aa352c6830d49) (ReplayFast.packedGroup 6 0x3cd44658f250b023cc44218f379b0e209a79ac081010a3bf424f879b1e671e4c2604f318b021434796c68b02de3cb46ba441986920214041841906ae181446b86351e5f3aa446f4f2d8d161f6467d86c71e570c0c17c4f258a1a3c942c44f2383163c8a794c50d1e4f1a2c6ba4f258ade232c286868b1e4a1f6c6ba4f25895e15ac089808100fe1c7c0c28f2390863c862b08f1f82de14fa78ec7a70f521e443ee84c10ce235d278dc59f0b3a00c278cc7c10fd53c5e24085869e2b12a429e42bb85660aea77ec54b1df93c4e2848d749e03187c7804f1184961862787c08500fe15842af884311520c04213887509023c3615c866c9e17092c17b4f0983e20952783c08501063bfa782c79b1e071f746ba4f01810a020c31a862d11ae237c77fc5950c093bf624f852e9df7016c3b68ddd1b4e377c005821a9df3021423187ac9def021c07480ce9deb01340514ef384660cbc1dc8ef1871a389c0374eef839203dc38347f580b21fd46a081389ddb1c0c3734eeb85020c22774c03901ba08cc1e1806e9dcf168430b4ee585021bec3acc75906113b8e06b8417007a0262770c039075a0e3476fce2700d93b762bb84af0a793b6e31f84509db316fc3264ed78396050276ac1bd059a04c2769c0d9007a106c04c465d8cba1afa768c3e10df1399e2d48e669d9f17342e986809d9b16ac3404ecb8aca1afa764c56701493b1e1a0833f0d013b0e6e0804904ea3b0a762c76f071536de04182871b6d36b66d6821a9bfb0b346fe870904313b0e74486be9d830ce41be4ebf88da0e8a75ec49f0a513aee1ec80789d7301840e880ce9d6f00d41df841b1d6b01b4759cdff012d3ac60e981409d5f18c430e4e918c5a3a42756cda31d5700646944ea98b3616ea72ac0611ca9198633086be9d4f033424d4ea58a4a058a751c5630d7d3a8618780ce9d3f0a540ea8e1a9d3b07546994e9b8b42187274cc51d094e1d5274bc32b07153a5632880ce9cdb07440308e6c9bcf00d40be8de685c30b843404e9384fe17043264d33854634ca748c59b0c393a3e316861c9d1b106c04b4e8b88da126a744c0ed0342110c0514117807e045a743c02f06fd3a160f982089d07001c1c54e818e6a1dbc1c74e7f82661c5c0b04e7d88f60cd41d14e1d81ba0f1c70e4e7b808a34a273cc5c31cef0cac1c64e7583a236ca739c2a31ce311ec0674e59892619b2725c3d70df138ce69c85b49c5f18ec6864e2d8e0636f2714c103035e1b9c389815e888f03dc0f4433986760ce43404277809609dc22380a49c3f01ac6d78dbc9c3b11742464e17808634a270ac0f7093538363718e058ea20aba700c1491b79376635082e48def018c37b4da180b636826e5c05b1b951cae06a872a9bab021470b4d4584fe38a2364c05d0d9134f614082ae8ff7021470e47f7851638ca3fac4611bb11fce0808e048fdf01fc70047ed811234f23f4c1b11cb11f9e0328e4a8fbf06c470f47d7836238323eac4591c591f4603f8e2e8f9f0f1c6a2406f80ae01ba035c05700d501c602b807080db015c036407380ae01ca2d9c6850b6516d634285b482bf02040af421980b6086204cc07f01310906041824082c302040b041638102058a1c7c05d071d0e3602e838c812b01fc04a43f9810a0fe21c5c05d07150e4e02e8392872301741c8421d80b60872110c05b0441086e02d821a843f016c10f413980b204e2099c059026504d602c8134826f016409b413180b204c21fbc08507ed025e03f8096898b1a1c26244c38d0e130a260c68709810916041824487f702141fd46a78d061a9a355c6830d5512fe34384be8487020c12145b78d0a16da2d7c6850b5d16c634285b08f9b01846ea47cb8fbe1f52387c7df0e1d1ece3ef87b28f931fbc3f6477d8fde1df238fc7ef0e3d00563eb80148f5b1f9c70a47758fce1f223aec7e70ee91d263ae87488e771d7439d47258eba1c923d5c7ad0f551e7e3d6879e8f2b1eb43ca47838f5a1e0a3b9c7ad0ee51c8e3d687228f8f1f443e347bf8fa21efa3c0c7d10f011dc63e887708f6b1f443da46798ff619e23e0c7fb0f811eee3fd87ba8eb71d6c3e7478d8eb61e323b1c75b0ec51e8e3d187cc8e531f2c39446cb8fd21b2a3b0c7e90ec11aee3fb86ba8fe31fd435d47ed8fda1aea3f5c7eb0d751f4e3f986ba8d9b1fc435d46798fa619e200ac6cd00291b2e36580149bcf036c02b8de69b3b016c6ce4dbd820601646de4e69835e39a26fbc0631bed359e0458d669acb022c6b24409811a1022053c087014d029604380a499e3018c678422380c6088a205c08d081508ae031822a844f018c113422580c60892114c063045109560458254874701941d1414180c20502051c0870145028604380a080f3017c03c4cf9811233e20bbc08902ed39be34b86ac9a4701146914d27808e349a736c2a31bd5379e6f3806a9cd707146d9c0611b6539a6040810102f6057a733c5a700611d163e887449bc703746f14d3580c207140a045218a4234d2732c2571b8137f60dc805b059a37f2731cdcf0ead39862bd8e5f895e150a72ec63304f11d663d187588ef71d6c3bd4e5b89261122389c7e70e25396607f81430261395e04481cf1c3539560e280ce9ca707bc1044e51873a140a727c29d0cb51be602f804500f102ce37c80b280eb010402f80749a5701146954e4d808a)) (q (ReplayFast.packedGroup 6 0x3e963e9878108553e8e35084fc9f4315242b785289f3f0d941b980309d3702340458e9a9f3b2cbc63f83ad19011abe32185c88d2f1a5c3574dad9b5a01ba7cdc6830a2a15547c74f998d321aba6f3c1af1bcd3cee79d85889f2f159c22746d78c561b5a7cac6410d893e4e3e487db0d5521de20d84c490e7023404586270c4621cc7488876914b021c04582b911493e4635e82789ca31a747284f8f9e061b327c6c5950b613e2e36687dd1e4d1b5e046808b0c4a18a436b4f898a1e3e1e24f84c09f070234044855d1f053e165f18ae904622fc2302c3f50c093e0e25485429e3300d403548a58c7209e23fccf190c011f963fc86c48daf22bc74888a485a71a3c1698d750dae1f927c0c56f0a553dfe01a806d1bfe1f42799cf330d99226644c84be975305fc5d44f7d853207d41124f7b9b623de66d781309eef0a4c7b64f7593c627541a989ca9ee71a040fc82fc9ee31e643d385889edf020c13e86fa9edb07bc1124f6b88be0cbc1c98e4107f53da6231832f0b8a0e4a7b3c1031b993d96205840f0abe2f1a7b1c08508c21eb27b0c23319153d7e14581c11bbd3d760a681369eb71a443624f5981ea3d5e0e380ce9eab03d47a9c1c9019d3d4631686169e9301847a44f1f895e3c7a7a7c5950b693d3620a8413170d3b7e76f838a9e972e3c0a68b769e93019427f4f4781ee03a45c64f45806a105404b4f4387660e427a0c52707ed1bbe12c80950dde08fa79fc5d704553cf638c86ed012d386670c848c9e771eac3f84f3981be115c6e64f3781160a6c0674f359a9e14143188618897b34545c54119878212f408c806c8e0303fc0818b7882331c0408c4f31888a18e40524f2f8d961b726e6c0591b993ca607f817f02bf06dc0af871702653c960f6823e9e47014c01842b78b461a7c340409b856e18fc04d82789e3b119c2df838c9ba3033405e8225003601e25d8c47317611ea60d88dd1026d19c62a885870f4e1ea43c887dd098a13041d586710d493c4e3008f0f860608e417b427584ea3c1e07580a49e030c8c0ce86be9dfb0c2c17b45758aea19143614d9799f61b0a6c8c1d90b11335e2c985b099431eec3d74c5f8b121eac4014c4b8f261ffa5e3c4af0a7d239615c8326830b06144728bc18d3236425dec4a909a52ed631686be97630cf41d146b18d321ac246bc6390d7d232e44c84c4870b18d4336437b86f600741c248b981da0292454c33706f922663ca87f0901b15bc2a485888ccf157425484d4830b199c3ed8df1030a203446b48898c423c1a333c799030a235c04080850cce1ad431388a91112157c79248898f863c0435f46678f863c0433386be908705bc17e46678f321df43418081010a151c3e48f0f1e4910963c887b10b5e19d425f44198c6a1afa1ffc4a909b1061644487db0f861e643be8185084a22e431a889906920ffc45484190c463cba20cc3490aa218d4042807f084e16ec2c8841887ff021444487db0f3202040c2877d084a22e477e88cb0abe0ffc3338301108605bc16281a510eb0c6c17c43ff91320d2444487db0f3206143be84251172154431a86830f920ffc43a86251e5d0ffe04288890fb61e6404081850efa109445c8efd11961c7c1ff8bb110850ffe2a8808100fe0ffc0c44899810a22243ed8799010206143be842511723bf44658635113235c44544bb18abe027c0b781a89133061444487db0efa1e6421288b90aa2021403f84290c56199e1018874884b0204042807f1762199c6b088cb0aba13641a4836f06ea2264454848708492ec62a385490aa6232c45484a917330dd426c48899112226434585151ae9237e350850691131a2c78981850d1635d428688b910c30dbc413c4a709ad1d5625384d4830b06143aa8551117120362fa88608eab049c42185550309181e12582fc8a77166c30b44c986060f8e0b782f8830b0f8c45c850d02263c74089818507c622e428684c91e6a232c042807f0106161c2b5853b0fb61c7c3be87910f86130433a86070d6e109c30288a911be157c200853c8c0f020403f8f228a770f8c79488b889933cd425788ca87c70f8c093884307ff077c41343e3830a1a2c41385190b1e35746ba4185830a146441341858c0e22e434583e30d4a1f6c3f187ab030a3cdc1ff41858c0e22e438f8113010201fc2c0818507ff049c42143e38c0e22e4406807d00fe020c1f18bc111962f1c2b5858107fe1574254853f0a7a01442678337020e00c42648bb5175207e40fa868117620bd43508bbd111239ac1668b9889930cdc02881950872028c05e80e90816094c62f43ff8902203403e8081010a01fc04187550a76132429f853d020e147444c84870be622a446b863708a60ffc2dd80490b3e00c25e3c4810d1635d43ed87d90f8633ec36186411e02198a5e0c68b010202142b78f050a5914ee6508cd71782312c2698049032a14ec6798cf90492365a3aac08100fe13342ae85630aca2f0462580490146041c05c817687c7181c45c8481010a01fc1a483bd11323cc41f683e30086129c26987550aba15942828bc701ce028a798c3bd1132181c28e88b89e4b232c6b0c56f0a59199e0408085093a12a429788ca8c0f120408980850106143479a88cb1e4a1e9c3c887c30982131433a8349083222a42af8d6111be181c30286250c82187c43a866704e2114a792c1130a1a) (ReplayFast.packedGroup 6 0xf2c66a48d58782235281bc3ad07720edc66d4ced876e33b2813c06500be352c5b84ced87660ee4676502383da36826e1c2851b8540160de8e34a0071b646f84ce18046005c6704b65899e40cc2678ce695bf2d9420b8ade9b2f152c7c34ce78046005c1c0863b06f933861c0837d0c7640ca620c6a51b2e1f6257acb5507562dc246ac3c319cd1b5635082ea8cf30b34665433386660f1c1e48ce6866733841e58ce2859f2bcc1e48c08859717141468ddf1bba0e4c00883330662379416782cb0d4a19e43ec46718daa1a922f1c05f0916178c5e090030ce22bdc57d88d515f1238e3b58ddd1a7e377c004813291ab0e9406380b70936104402f85230ac62e6425384d9085a2bd402f806315d601945798afd1882170c46a88e28ce3400c5e085e309160e94032805f0ce22d748118b5ea0072f042f180c701860194031806100be142428a850b200a230447184ff200615ec3508667111619c4599821310c519c65e09027058619c27f1c64100ca018c2df85df11c617e442f4b7587562d4a5accb7507562d62338c5e300be19c45a54b458b2a18842d84671874a017c2f1848b1692018c5978bc10046005c1d585c3168a133c1c08fdb11c619c445b4d85905a35d46c286ab0d1220942f98fe291ab17b42f988d4a06b19fc33d8502a067007c00b8d0d02551cae040872aa05f164c2d7501f851638d2802c5150a162304710c69d2005178e2f1848b074a031c05b8065200a407c1e583c31c42334465c8ce09c432f040328e21199e408e2918ff11fe5407e1d28bc1204e01946718ff11782339c7f98522a00b122c1d28bc1018e02dc1d683b9076e401466d8cd909363fc480bcea30a4540161db8bc1074a178c71083b9018e02dc2458cb919d9331e7f886be8bc7122c1d280c7016e178c1d683b91816301465cc49b196f3fc47f44c41865e117c06380c30b7a15ec29290170725178e24583a5018e02dc0328c071812126c7f883c31fd2300a2efc5e30cf6177a615c5630ea92e9e0d88b76905320a41e183ad197d20a665b83b91971122e1d28bc100ca017c80f848b168e0f1c8028cbd105238845ff4829a03e017c032848b168e018461581451051083e03f8035012e1bac37386df1b9e1eb4035820f02612e765ce8c4102fe2e9a5cec18302f62e72638c7030261122e81183bf078e407c242848b074a2f040328061205e40cc6638c711c4230c40a48c6c998f030c05b806500c60184011801703d2063c0ce831b08321afc31b837f1862323c66387f7189140ce81790230792407c03280612066051461d5033a03e408c1e48065181140c60328061182a05145f5502fa04620a61df83c9078e407c24383a517820194416881d0d561f6c3ec87b119f620a481788229733129c2b18b98a05f339c66a83750a453f6e34e8fda905340ac41288290c8240b634586c2a057164c2d9482980ca018c34e85e50b2216842d78621105140a62008616a0472f0481190278a2a145c41650258a7215ea811c065203e017c0318b3300c22c2c242848b018602dc8118b2703d20c6c5a681bd059a0a2c3fb8b170322063c56d8af300fe03fc6f25023874a2f04032901f00be2d7c29180611616121c5b183bd169e38845798143105a20742f983751045408631f809f08a5407e1d983b1075e0e945e0805f16e2148c02f83b1075e0ecc5b883a716ae407626583a520371afc80cc023002e18dc31a837ea02f39041fb50158aca384a7b3c0c70046404a58ac32f07ed2b9e0db8f669017157435f47a980aa0b34145880b0f512b4e5688ae9159e05f45734ad195a22b4c0bf8b1495a3060c0bd8ad0a02718dc316840aa023019402f8afd07622bca778c013000a3bc2807c06500c2017c58983b11615403661d814918e5402e032805f165a0ec459350098c6a16ea1b0c3610ec21b72803c6290b6d40068008852a00b0ecc1df8cb68d371b6c3b2838a85df1a6c1774c7180ca01841d98c37029231c2770c32b1dc1383e70782aa9ffb031c061806500c23ff42bd500380ca01842538502a00322dc10988809fff05247f5c8111fd620627fec4af0a053fee5a4814b16093fe6030805f02862c127fbc2210e1204e27facd0d10813fce26686be9fe3031c05b8b2b8c6e126a588c06100be2c44595814315f53fbe0cb82f89fdb15840b781a497a705240a78bd297cf0b345f34feb842620927f4c43d0d7d3f9e35f85650ace0df27f2c06500c60ee41188c929fc73f6c4114fe197c60b345e64fdf963a08bc58f4c55846208cc62a4fdd8ac21afa7c2c06300be3e125fecbfd15da08c45f94fdb80ca018c7ecc5990bc13f5e370876b07660e2c003806c9fab184c30a85da9dd706cc7754fd384fe3682364c6c904350ea619583a907153f46146821a9b3f011c6cf4029803a008c014802f19e6135a7e7c47b0745318e631822d18b93f3605e80bb0cb53f2e19b84089f930a0c06b8dde9f8f36241114fc5814234340524fc38a4e058a377c27d0ddd3f0602c81bf0df53efe18d82f69f7b14e42824fbb850a08827dcc05106fe0e0c26783ea9f6f06f409c43fd8abe0ff476e4e7f836e040c0bd81431cfd3ed623b860f068a102a7d9c7c70f393ec60318225004e033a7d7c7db0f6216ba7d6c4a71f571a843404fa9838e3cda25dc675097616d27d3c5990b7522a62dd80531151))) (q (q (ReplayFast.packedGroup 6 0x113a3acc53902ed1c9e0d880e11b9910e61d68cd88713149c73f403f830605ec5d04015802a00fc1678145041f2f044164015874a031c05b83890936104408b803f076e0b3c0a283b9076603fc089806300aa1aac3f187ab206e327421c872719d62f2c22f832f01a600542c6858f037e1554107438999a2045a01fc2cf007e051c5e08515105900fe16780ff022e044c1d2805f0eb21ea459481b10fd211641c4845f16d620940998b671c421c1421c881f0dd22d541a8803f103a20142198ae08fd31d6402f82cf02261ea45948063166e045c1d280c7016e01543f48b7107562d5421c872716ce2b8419780150822126a3f4c05f1652122c5b547a9822e33441d2834a8eb3017c08b8af500be0b3c0a18b29074a030c05b8023002e07a47f383a52031085607f8132802b00ec03f80ff0362201406a86eb0dce373c00a87ad042a04c2393c0c7016e110424d4679885a126a106c1bf0265045e0328117041a20a408b8065041a0e9406380b7197e0f2465c8cba8873008c00b842d1a2a199c1be420d874a0b3c08b820d06960c7c21c8145063610e403280630cf232646718cb3199a09fc06f822d200919e6032806307923f946498cb1199609fc06e90048873019403084388697031c06180b71fe207a4686849a847f300c1df83c319c5083608b82cf00ca0834632823f18c201940308c1501fe018c62c811320620c6463581bd05160b3476a87590e1508fe1678117041a0194089806318b208b48188810841b0d2c106823e887330d41e48c3a847f045c167814f00ca018c030848b192630d465880ff1bc61b6c38187de841b122c106834b022e0b3c032806300c232ec6498c3501fe0c6433c8726841b0d2c08b82cf029e036c05b806500c2005c0bc818302f6083461a8bc3189e06c405082571bb601840328c3500c6324c658823f1bc608b471a86db19961cf417a8f251949083608b806500c20f2461d8117079201940318c99059e05e408b83c90f52060c0328bc5022e0b3c6ed81b10792053c06d8065047e10e43f4820d08ae337a21cc0b7002e028c061801f02ee0efc03284390a72160466947e9810602146518caf05ea08b471a8cc8847f019413f828b050a32b417a8c9e841b02dc00b80a104ae06c407f814f01b600dc03280550f5a38246e486db0e7e01ac6f1820d15e208fc64f47a982f6019462844438dd202521a5c117059e00dc1d280c7018602dc032801f09363fc420887a908861afc2b185670abe10f40bb8b9d100e20ec56d83c306961fa4375880517891fa60a780db006e019403080550dbe01ac61d8dcf01fe1fa4106801495b701940308bbf1862312471488048887031c05b83a51fe2126c22186be8f53031c05b83a50936045c03282cf00c61ea45d78441191e0f0c64c47a980c201940318c2101fe031c05b849b082200dc40286eb1b9e1f7a365c2031045045e02f806500c22c2c1678b470f522c9c0d880ff028604cc38283a5022e2d74245c5810915045e02f8065164e031c05b849b022e1b2c01d803f15b611045a746cb88221ba402f806500c22c2c07f8063166601544028adb08822d3c2198af116b62cf419686ca900b060c4024af1816e005c13580a0822f10446d586e900be01940308b0b164e050c07f817915e22b6c2208117169d1b2e04181ed0d952bc601d880581aa025a3d4c06500be018458580ff074a031c05b87a9100a2d7424d8ff11a19201602f806500c22c2c18d8b4d037a018c599831f168609fc16687a901ca20146f287f700fe2c5c0c88ada900b017c03280c70186116c22b8b6116b615ec2988f670d7d1ea606180b703d1178e20b8096859f0e9406380b700ca017c2f19027059e1ea4670849b1fe2201466a8af2900b0e947f880c7016e126c031806100be11948088af116622c245ab8805037e2c9481e8b410cbe40cc5ac851f1fc540f62e1822f04fe038477d8393001a004c7e95011874a031c05b849b1fe2017c1d58cd515f93fce2b184a709b1338616787a91813019402f8c0b18122d3a605cb7516ae0e9c5b64c0996ba0ef45b14c0780ca018c34e85e096eb0ec45ba4bff96120eac58947a9980e0e946058bff07861ea481380651812031c05b849b19ab3fcc8194c0797fe0efc3d4806519760b0c6034ccf859a1f5a65bc4cd0a4531b634e850698172ffc1e183bf0f520e940328ff119c52ffe3d482cf00ca2ffc601cccf079233525ffc065059e1ea46018063191e018461883a51fe233541188811029220146364b658c6a3e9a3d4c3b9075a0b3c3d482c31809201681e86be8f53019441442cb80aa036c0a48805105a1ea416542cfa04e0e9406380b70046005c1678b6506fa133c5ff83b30772126c6054bff80be0e94011801706fa133c06380b72022126c57b4b6597fe0b0c5b282cf074a33841dc8cb71815338602f8cb715ed2d96167805f07660ec457e42cf80ca017c6708b65059e301a5b2d027074a008c00b84cf16ca0df281fc06500c219fc33d850699c30e9406380b719712ffe1d2901b074a409c03284cb208240fc6708bfea083017c2658ce115dd40fe1d28023002e409c265837d087a0ecc1dc8cc2a07b030c05b819d03d140ee06e822d04fe40e63d68dcd0db6000c03550278bc615ac7a442cb85963632668c06500be33b46a59027075e2db246ac8d519a2) (ReplayFast.packedGroup 6 0x3e2a807c5f712bd402e34e8680a00b1884312896a9ff315542a9898e9feb154c2aa8988900f1a7c4034ff38aba12a4029804f09b13fc62b7879b0ffe30f47f3cd831fcb056c7954cd18c7233424c8c5490aaa26426d2cd5f0d5517fe2ff8da51fad3f8e31487c89fb71e8c3b64fd78c861a443614fd186ae109277fce071dfd3f2623b86628f771eec3ec4ded8b261a346f64f9b8c4a3e6a7d1c6411f45381e703866c9c17382c33648998d0e22627e1c4930cc53eee2408faf8c8219a27d3c04b014d3e8e152866a9ebf18847af45ff8b2e190c2ff4f898f662bd27b3c30b05f12a6654c86290c4e286254cca310c562a627afc6250c4628527acc6bb01261c940c64f4f9a0a098a3c1c0930fe21e0c21449858aa215542a989849e7f012c0514f318c46188454d4f2588d611dc3344f1f88d6102a782c33d08e6102a77fc4770cb53bce0bb82fc9db30bdc0e681769daf34e42d84e8981723a225a3cb4709fd27ce2fc85ed13e53b2634e85e49d6f023467984d309aa0cdc09080309d1b145428c89249d1305dc05e802d081d227e00a889e9137005444d4e7f81e601e272cc30305a136de0118db69c5312c40184dff8c423bfa6fec68f0d4d36de063840e8987130c3ca87b69b571a2c2868f051a65335666a87fe9b0b19fc33d84fc9acf0db47d34d6585ce35860e5810b02ed35763d5858e9a97056c17c4d3d9f6634ce24f8fa09a1f00c43e7c4b30d010cce19987ce91bf12cc09e88de99fb15bc55f4ced81ca1bca675c7970f49339e28684c499c3357435546d98db235d2338c671097d337e029845299b31f1c40086c499ab1f746f84cd38386033a668c2b90cd133363e487db1be120162e188049997165465d4cc98a16143453e4cc78a1614345414cbb8d16342265cc7db0d4932c614e866a9073005441c4891802a2242657c29d0cc932b61818324994b117c7794ca3837236da3f4c4770fd10b3e2f382ce98c7037c7eb46ef81ae1bba62acc5518c5327e03f8fc8993703941574c9380b63d7a3fac1bf0fe931ae2338ed898cb0a2c6fe4af58c422bd2579c48115e520ee043883a96eb0ee45ba48d5a06e2352630c54b1f11313e0dd8fc2989303b47984c4381b23a32620c2951eb1057e081815e987b15246b04c3b8c6e396261ac0d91d6d30c60708d3c8ff7117c3fd47f3829e1fca3f7c0350fdd2e862b08ba08bb7073c2ed4759839e1d6260ac5672041302e0a78ff8980718847a74bff85423cfa5e1c5611e3d2efe0858ed68fa3034c3e84baf8d06343a29dc62f0a7521ce315887296d70124744443b8c22359a137c60d087609bc5b580a50036007412a80cd08152ea62e286c8974305bc2a04b6b817602f412a802f08152d8623e8b5b853a033a5acc2f506492d360f78222968f3e8c7354b438a3a134a5a0c5eb0c52335a114c29304512cf62f586290e6f08dc66b87b10e6d1da63b48001001a3b7a59ac1ef044d2cce3d6800d07152cc66ff806e843b3bc410e4b278292407a592c0dd0d933bc43644b0d88fa07542bd4b0983da3eea57ac3571e9d00fe01f8ba918852bce1d9823e86670ccc6a54af185fa099c6ab47cf86662db43e78b70866733b41994ae186ae0d544e44adb95620d5c54f483b80be039c699482983e20822411c4a90a7d201e34083390b4b169401848058d1631023f4c6131ec91c5e0fa8d648bb711d4812458d8216368a263c69d0bb5122e38b8162887b013405043bb8776106c01e845906560ea43b387610a1e0d7a1a5c6270b5d0b3e34685931f5e1a9a165c6271a11083e286820e822f17147e8408f816e005c76480a0802b018402f8015022e0e9416582cf15fe0d2c04742cf874a0ee403084c70696306a165c061002a045c1d282cb075a0ecc1dc82cf087a331c61e443d80c2122c21e8c32898f0ee41d9848b80c230f2167c3a507720ecc03080c7016e126c61e42cb802a0e9406380b700c2017c165849b09162c32165c01500c2017c08b83a509162c347f886bf087a2ffa047d00f1619005608b82cb075a0ecc1dc808f19b20b3c047801502260e9406380b709363fcc2c642cb859e045c04782cb02860e9402f8c0b09020d2c26383ab16490b2e0478015059e0e94165858d9782148a165c113018602dc02f801f002e129c26c85650ac615740f4880f02ee028c568411b8a96127c25f408f811e0e9400a8117059e046c1659019028a0e942c687a989961afa2c6c023002e0e041be8ce71fb6018c02f84c70b1a170c59a834b1639163645b81151fe9131e02f8b6d06962cb2165cbc1074a0054291811b011e005428484cb1b0a1f8c3d5858d0b1e15ac2aa8549101e3c7c410411b811e0d2400a8509059e03fc08983a5028606c45e08523105a361425c87e102661dc43828dab05962e6441185f3079a00dc08d42cb859e050c00a8509178236143f187ab0fc21dc44168683074a148c26381b1011e0d2408b80c7016e01940318061093620742a985870ad6119481f8507180e1a8441285ed079a0b2c64d463d8d8633f46ba408f8916045c1d883b3074a0054047900b018602dc02f8023002e07a43d4837d06fe132c35f863d014a2b8a3d4c5672035023e08b8015203a0e941d98ce70046023c3d4801706fa10d621a86be8f530e94011801706fa120406180b70f52159c0f4900a8f53008c00b837d19ce)) (q (ReplayFast.packedGroup 6 0xbdc0f88255056a0c921aaca75149e17fc5e08355157e29744a5850f0aea1e3c08d83571ade2a822bac56f0aa233ec3cb8f031af90d565e08a4f0aa229cc66386850b2a1dc46ab815b02ce3e040a0879b0f3a1e7c3d987c710062bd460188891e260d546838a490aa23e043cd879318c215bc3cc87a70a1e16240a181e103ba161c3cf8803093e1a4c65387cb0aea0c0c18282c90de60bdc02e889d11c21c5c1ce8c209a0f35bc4994a499ade29223b8c0271782293c2ff855114e6331c4a0850f1aae059c0a08d6f152a0d5c57a87af0f6e33ec3e087951e2612fc55e849d0d3a07cc3b882090a46014c022839d07ce141c248857a99ff12c42d1900a99b312c415b4cc78c52188451c4ca78aa215bc7c08def1af9317e2b78940949f2f042ff8aa918be293c53ac30b05da1a8453a4c5f9566355c0ad8c5f06060bdc11c8d6f151a0fd461e8fb31bfd317e0ad856f1afa1ff43cc8c3d07ea35bc5464bc98eba1b9a3b9c6850ee52a66314862114452a2e3528d071f1929de1ce85de94eb40741724a738056414a537c08d1c49299e0ad81a49417317c36349e7838e0be248dccd90c03165430049119ee6406a3a4c7490f7123a610985c8872b0e541a348bd80ca39c2458d0751a051dce7c486cc879b1edc3b983cc90f30ce41bf477d9ebe2a623b8c5010a0611e42bd467186924022013c0270bff05bc6ab442399fe35d21f8c7950fc63c9a12dc51714dd0246065849a804f02442ff8026811f12c41cb8346804f023c0488e13004e0fc445e87ff1199009e709808f040e009c048863507e2355c010802302b6416417b830304b622d4345850d0d7e3bf40cb8883058a33d418c87d90cca33ec7ca425b8ade1ffc6c188a10ffa0fd43cc8c3c811f023c048867111d20fc2047c08f012219c446783f0811f38bc0488e130ce2108c24f86870ce2081c01380910ade18d41f886bf0042008c06180c7116221e46db808f20b215ec1fa854d1792096c65346718a4202422ffc56706da18ec24984491b6e0fc2211c8c107e3009c10390551aae40240b58e028123384c5e0809107e2108c5538a7513de331c34585f90d4a1f843b88e2f14ea41a454984871c8a0f32211c3f10122384c2a4856f0ffe279c53685f90a2a1aac3f187ab1c5e161c2438a8a87e302445e08e1315662a0c55f85511c5e15bc6bc40918bfe29dc7178e1314161454103802705a6411c04889e1116a17e482a86ab0fb61f643e18cfb1e262a9434e8681096641da048d047141614543458683004e18d435f8d57032e05ac16282ed1aea1f6c3ec877d0f221f0c67d8f1312360d442438423097e13141f88675094219c404286770bf226d404889c28ce314543458d750fc61eac243858f0fb61e441a884c50fc21dc433883cd029e244248dd077152119c628a868b1aea1f8c3d587e10ee21f6c3c8877d0d060d442438671084612fc26283cd0b1e02141f886750942053c048891a9417299c2868a0b0c4a1a2c0138d5702d635d43ed87d90f8633ec789907714e529de2ff8bc114ee384c554850b13e2081c31a86bf1aae065c0c9816b02ce0b141768523128201ec0a08069161e2be40a18b28981312c43404a5f88d610322ffc5ff1c5e384c169868b040e009c709856f0ffe41b452f85151aae056c4488d7520aa1f6c3ec87dd0f321f0c67d8ff10a563c4c1fa849d20162a2252fce130ffe41b42b7802714be2d946ad90768bff38bc5e08e1305a6412c0138e1318122a345378d5702b605ac2ff4c09a096009c6ab815b02d63e043ce879f0f8e200c7898635181241dc5404f039fca3e023ffc56f0aa21a2c2868f030f361ffc7f38f809813142c2b78551040e009c6ab815b1f021e6c3cc87930f4e046c2c38349077e12042dd8c0920a935e66bc8aa08bff15bc1fa84870bfe416c28a8ab120ef166434e8c070d0241162588d1094bf29b452f904514d535e61a884870a1635e408d50758f361e4c08d507383de178271bc7c91c6d41c623a840a88571a742154f8f873a0faa542c1f120a1191e1ce84c688570e742f042d38aa22a12048c68f1f1e35d43ed87e30efa1f0c3d5842b0b0e163c048825b0ae6180432386c105a6050c6e6506f82ce064c6b54d5f9abe35d2836d06d0c56188c511506d951618945084d03893e340a835c1a5035203a40524a858aa615245425047a08e188c3128a129f03127c7c05067a0ce17b42f789caa0ab167c2ce9054a0d32a4c1a88a748ce7143c83046718cee19cc338506794d617e44f250659a9e13f2831c69d0af613bc23e85e4a0c324ac285893aa0bf005440d4ce78aa2339a82cd05920a9009e04480272035384e70985650b721afa82ec6831f1d416e2a4858719d614b282cc0c504a9384e2b286350b7619fc70950578112022c17d50558062414e0b5901a9e73021479c50518522095221dc2f708761a02827c3370815413669d80bf0af53c4e2cb86431e263d6a825d04b0c46189450d504b947218ac550504983ce0c92823ca2b0c562a4a822c3f50bfd410e0ea82f89acf18ec6b3452f82b614ba820c3450b7540de2a88549154d40ce2aa8553131940c60ef8f3aa04f077c0c350258c8219924b7c9a50c5225ba075c04901d60282810c5490aaa268280ec71705ed406e17e82f90536095280cc6371d4537ce6f98d74a02315544224f8b8d06) (ReplayFast.packedGroup 6 0x16842ee509b99e6134a792cf250ca2185a84cc7bf1001425e3208cd0a12b12cc28142fb85f60c940e18e0aa1270bb4162506585720c9269bcd3720c942460298bd4a11f018417c810b00612c9613f8b24a11b2b0c3138aa0a1173bbc23684fca11309441238026a10f03942465085832a05da711c0571c451c1e079805f03aa1c1a841c45f065e0e2a75ac3c1082e3ad2840c10b0eb1046601b8118a0ff06fc09c4bcf829e05245e74c198b361862411c55d10452fbe06e806e97af1b840364b1180c22c4460c8bef02922f5a60cc145029e3062402c805190d41f61f78616a0f7184c205507991ae009a402c5c5100941de1b790089a7334e41a54df38aa214346f95075828a050c596506f80c6018433d82e8a0db32842e54f2f9e5e01ba572c06100be2f641188ae4a0d318e415c866485d7018c030869f05d5419e1818f0a9e2318cc788503789020f9a66ac5d719a9318e22c8c6299370a0c64d4ee58c5a40da539c09f14e522262b088888c03188430049c18ac627024c8c551132120ee0ea883a977b15745de4dc980b23722471c1b31dc9113602c88e28897113435e844aa0c30efc01c806ca0b71cc4370806b000a086a76fc14918c60ecc69f87df0022000c76f4ae781022b9a82cc0451b013f8e3428fe2a0ab010c03c4e0b81ee37aa600c2971ea92d7e7058662969330045a4814518592d562b78d7c88a3021c046845091ab23545aa8b5f16e133be09e82e899cb33bc67283b916dd414e33e8110814b039c05243698b3a0da42dd4a718ac229c2581c14f02862c0a76ec5d50d0129c653885431dba073c0675047828a057a822c03102d60be2604c6a1181140ee83a8d32a06f193c30c501d8d3a1f3a803c5510aa62a325eac08d17a93f9e2a8858e9f6715ac5e34f97895e3eaa7c9c291052e18627c6ce150cd93e2631a8f5e9ee7011c03d4091817202427afcd4d1f9a1992621c50d20cd068631a8ecb0341305e01e8c42834318d435f81a11037064c0ce88750589068610185610342009c40d850904b6143460b8e910a7619447af87ed03460bd4448906e9037009c2b081a10a46081c03d8c171d2214ec328881b1ebf0b0c1918327061e2c3415e8f491c7d206e04581a3058a059c0b582f505da41bc00a814115f2206a60bc59b0ace18d44544bd5866e00c2594c3371e4a102257ccb0f17da2be40a48bd4834318d435f8d6f040e06840cc82c505f2080c18c88b90cd92c3e5948b0f029e305a594c143028a2ca2781c34308113b6e7d58cbb20892a2e3638d7d15153b2614f82249d430a8c32d4e7188f20e8a72dcfcd0cd539163418f929c5f18d47544e258a4613fa5afc3ab16bd380e259811082d305a429f440d9e4a10326a6c66d1a9a19926f7cd11023e0b126dbc11f006135e627684e10d013536238849a9a9711bc24d4d078cb619aa426c0151099335615082249243143428c892088471a2c211463d8d1618f2339c05b2075096e339825b20c132ae5a58cab045a322a0b2c165034532ee35087ce89ab159467980310242135259fc56f11612a9e04f8f9695171a4452d476980ba1da253ac1090d0129be5378c7b04622cfa539c5671db529c62b0853c910f221c42585ef111529be1178233165d29b666a902c94a70c347504a4d8a1a29b428d893894971a742ee4a499e120bda4f7c5031d6213f2433c01510cd22260b785428e9311dc53745ff84aa0bda212c74904c90d561a985f7200d009e01389ef004e2f04212835515862ab42ff87ff156d0d564448425004e0d542a8855314990d5653a85ff06aa10940138a4b14a62a8c2868a4894a71ffc49a8baf0fba3fc41fa8a4d9ade2a1a524c027084a0d542ff8a4b149a189452487db0fb21f0c67d8f13156a355c0b38a530ad615ec23e84791afa033418182f70e2e09540fc8ec894a729cc01385ff084a0d5452487db149a18943e187d919f63c4c55a869d1aae059c0a08bc114a612742808507073a148a529ca73004e17fc2128aa306aa29243ed8791149a18943e187d919f63c4c55a869d1aae059c0a084bf14e213fc5458a530a0d2a2e6ca901c94e30e7453883511ade2a3a529c67f0d3a137c2f04a4f8a1a146449a4a4d943e1ffc5134a4b94961ffc5284a4994a22ebc49e4355804e0d544f7c1270aca40643aa49e19ad20c9a4e1c69d0d0216962d185a4938318dc1b58e5a927f0c0c6a5852a91c31a3c2ba4755894e1d5426c851d117f014c1bf88bb805e08223b8c49f0db31f6c3ec879919f63f9c29545758b2a18842ba44a38d161b62212c88906aa128c3ff85ff14ea1dc4515893f14a62ebc3ed89ef0c5214342a885f5084a0d5c6b78a92913b18845454889824e159401384a70eaa136428e8053041200bc6b7837e8f4b14743aa479d80a63a123b8c50d0bfe1ffc3458621151629d42fa89c3120235bc5d789d70fb60d5c3d88c0289470d5454c85ff14ea1dc455388bb117e40dc49c8a4d0ade14645d787db0fb21f8c3ee879919f61eac7f88d83205a16242c38303060a0c1c22e80e305f2382437e815b0eee1d6c29584a307f2104c167864c8ee317fc1aa8bc1004e1dc42ca8a9919751dc653a85f513c2270447f8baf1ade1f746a683f51fe115d62fa8d0886ab009c5e08355155e17fc55c856f0aa229d44a28a590a1e15d43d2858903b2355c0ad8ca70606)))) (q (q (q (ReplayFast.packedGroup 6 0x3c8e19c8f22a2972e0c16d8b76a29303941d387891fbd451e2738b8ea28b16145c75143874e2e1c02383a500f545062e18b9283ef07dc63380ef01e644fe5c78b8d227b16145bd513b81be01ba693c31f1705279e0e189e6875f0ecc1d783a7159e2e3c6938b86a273184c32d513785b62e0a89ad0b122670b5c5c150238106408a891c0f322460e9437c5123a24603846958b7aa2470a34898912f224544c61178b92a25f17142338ddd0e5e0e340098116a25b0394146822d07662ea2827c42d209d44ae07081b5224144a63f68e9ca24f10b45c3512585ea2dfc6e187350eb619342fd85fd17161e2e29c8d4e8e0f02a42e0822f1b861cd43ad87070bf617f45c5878b1a9d1c1e11787ed04fe3a4c22e8469171a2e44892800503da2dfc14d8707159e383403751258b8208bc13f821b0e5e448e3a782aea24317041179117223f020c040911d96fe446e17a8b78a23317ec326511784fe016c6d086fb1bc207ac0f687a304ae2dfc32682f50bf6406a6fcc5c11b5a37e23c5c1ad015e1e2c24091111e8e2dec0d781b5222d444623980650b8208bc13f8f3716fe370c39a8dbb0eb61b6c32685fb1e0a10b45c38ee91c962b3a3c5c0af171a0ab45c4878b223244445c25119838206e488bcb910a722de23c5c33d08e6141420784110bf6123474987a30f1544465c682ad171244445bc81b7037644565bb911389ee2e42888c539172206fc5bb910f8b1a2e0a6d6c001001636b2886c08508ae38f271acb771e9638d264dd109170531ae5c982ad8506039422c805d0762443464d8233045e2b3c5c18b7d1a5636fc5bd8b8503660ab478e8329001a0cbc37e86f317161d6c2c0841118d62e442fd9070855b443464d8233159e2e0c6958b7b045e2df46df8b850366039414182ad04ae116402e876d1bba1e8c6ef8c6b010617ec38b8b7ea21b16fc1d884590e9e37741c843b589ce2e3c1da8b92a21344245bd8d3502162de40dc910b86362e12884c1af177e2de2883c4f7220b1b045c849218b8a0cac233839284b7096c28a892091e323c428688f6a2070b14880c04f025543fe48990fd8c5624ba486c6271219435625390d498cf13a426f8680982713bc27a8d889643319c590814d182513ee27d8680a1f71a8428041698ac205a287cc149026d43de1958f1ca1eb00741d150a380a60e0a7bfc0d31efd1e1e24687870eee0fe27efc413214537e614682311c79272e28689ca995737e42464c5582e60be25dcc64f21392ece6e6844d175700441c54ad785fa073417b4ad597662eac56b822f15a92eae118823317552ece5dc8bb315c52ff65378caa97f731547ef8b2c97bf14cc17c4aeb8d02184417e46ad97fa1ab457e822d17f51ab65ef822f15d51a6607990548a3f1a6428f86ac9f2718b47c986530cc928263138a089897312c08d50f387660e9c5ab50f191520dea5f0c4a72015114631d8450807f00fc5f044518ac60dd42284fc386de2d0a5f9c6371f852f7e118823317e51a5e1798696847f0ee411f4b9d973a2f7a877c08d01163a3a876cddd0719430e3b790c29c8f391c62750eb8c7616ea874c6230ab61f22873c03102ea0be25accb5904f13a46045808d1d214396162804f21a53f6e18085550f91378e06e822d1bc609fc7064e279fb60e426d4ce27210516be6d485aea1c71b6c03550e19c4e01c277ac4411de9437e06f9060999307c48484a69999229a286ec47b0cc524de28c8936a1b7126433650d98cae382a86bc6570cc9366e0728d9aa1ab141c280851d1f9d434e1258253041123a634a88e8a1a3070c71d4e87868614dc207401b80363a1a867c0ef03d142d665d8030980311f46004ba188022e82821c1cf2085426e06e8233216940b62b7902c814b159484d40418082029245cc04b11713b962d08ee4a19b159426c4b43894e2d0a865c64f1dcd4326045829d1c15431e145821e9753119c5d4436180720cb420b8361218b034c03750c38366038c37e4c3f8ac6136a5d2c35306952e6e34385590f9105fe5cd817f02f62e925cdcb9b030630fa5efcbdf17112fb600e807897c32e3c5f0817d17d92f7e5f5817d17bd31160c1817f18892ece1168bb29ff708cc0394c2d9ff605540a48c2ca18308b482d50bf806a025285ec10302650dfe23a8fca8553096413e82a886770cec1bf4b17962e42f41db83b5163542f658c83b918a542ee01a806ca09f11ac82750b9812624525e7c01921712c0e71f82f695db2f3c5818aec9b370a0c6cd8c9aa17300b41bf50b782862e0a85ac27d055d1bc63b186f09da303cc768497d8ade25f2859c1d31a3542c60fa8299044542be5a68045017634a2729ce53215b0bb402782c4a1573bec1c690a9801a004c6d050a7866e41c27edcfdb0c994296234845d0b0d30663178c188bcb164434e839d0bc9383e06e8e0f00dd428e22b848c9e77155479d486b8ab2045426243f190d621bc4d890a52146429c50d85f50bf228545048b6506920d941b78def142225942ac82c50226243428983f10989429e85186972149428e852869d214a26c48518a0105e6286c2fa85f9142a28242cc8b6506de0d24508890d0a2615445d787db0f2212fc24e8680a14b26c450b85ef0be2286c2908a08a147428c1778a1aa14721ac43789b10bde17d450b8a150b323b6a850c4750811427e0938666a13b) (ReplayFast.packedGroup 6 0x2f54632870b1a7e00146d386e119aa16f4863475b8e7a03745c08dd70cbe2e5239ec73d025a2df411881ad0eb62e242e183b921560a2c5c28ea515062c9e6d780728eb704b45be8231164e2e4439e81ad1a9e2e2c042875b1ef63a945c28c930e5e461c2758b76a30f0a2c1668219001e3792752c1c703a22dec0a48b768eb7353c5c58085025a2df41188b2717221cf40d6875b172a460c5c78ea51b622e1c68f91858d3a137c2e686809d4b04b45be805b035a1b6c7528f62a30704b45be8231164e2e441e580730db61b7c3818c9315062e126a7c12d16fa08c439e81ad1a9e0e941ea83cf170e00e48c08b95039a3a9613f81d6839b3dec0968b7d00b606b46cc808116f2072c0e68ea4a30308c41468df89a9f0cf40968b7d04622c9c0658bb11a8616f48c08b8700720f0c03786db1b76370c5bf8f5d1a9e05cc7b24f5d8b42184c2ee473d825a2df411880ab164e2e442308b8b0e7a0e941e191828e7b3d745ca80ab164e2e442328b890e7a1b6c2308b8b00e601bc7bd803907aa460e5c39181885a0242593c12d16fa06b40e981d503922ddc5938b849ebb02ac058812d16fa06b42348e011722074c0ea8ea59c6a2e1210fc0b1025a2df42e18465043e2e440e981d516ee0b345c2473d9b761c4c38180b1025a2df439e85bd1b86086c10f8b7f001e3a945bb82cd170a071c3ef8b7a9d4b06b406581cb03a62de45c8846117160cf43098ea5081d1cf6381873d015604b45be81ad23022e147ae8b9103a607245bb8b27964e2dea8c0c1c703a207345bd8b770e021f7a7aec0ab016204b45be81ad019615ac2308b8b17620cf41ea8e3503963d943f485fb16fe07b41224e1f8d7a19b2702c0e101ba36f65bd8d2b159d2a0e0d681d1039a2a0c5bb4d4185060aba66ac06b00e2037c1e183b9171a2e1c68f8b8897ab07140e18b771b7a2de237bc1c703a207345bd8e0516ed04b637b918117aa04b225ed133170904b666a8b9516ee04b40d68acf1bae387c06d84bd171e3d7469f86e100e60f2c5c94cd596ee02e406481ef044635041638e7b159e05245bd81c303921c045c8907f0e1a1dbc0f7822519aa16f45c48b9308ca0ee41c84e1f96f6071c5c281c91722387c6a091709c3f2dec0e381c303ea0bfa25ecacf029212f45ca81ef1a812a0e3808132897b2b3c0a480db035a38045ea8e1f0002000c6e48283150612f270fc149025a2f5406d81ad1c3e01ac0048f789c3f375c02b812d035a036c5ea8e1f1b322de414781cd170904b60968b770def03245c182db169904b606486f7058e4604567812d1bae05240348b9516f6070c0e481ef1eda1c045c88cd50b7a2e2483f846521c5460605c8e7a825b2e4c56780c904662e0c5c08b4d05b60b5c5bb812d22ff0c7c5bd4d41819208945c98cd51712088c16385bd035a02e473d8acf077245fc5c88465226e2ddc1c88d41026d45fe0e981d503922ddc0968b7aa2fb07440ea84fea22336bc09950e38e1a1dbc1c84f7b971e3d2c0aa81c516f5375e6eb814916ee07445c281d32209380623384691712138c5c84dd796f6071c5c281c922092f5616386f781922d3225ecb93025b2b3c06d8b85035a032406180bf025a2e546eb8b8303de2d347bb8bd505ba0b1c2de85cf17121a041dc86f71722073c5bc87011c023dec3868d3f170e1dbc3708f2300da12dc00387d5071a2e3422f84bc9fa71b6c38190f89c0b38045bc4dd7959e036c5c281ad01922e041408233169a0b1c7028dd6825b2b3c06d8b85025a2de40e7910497ab03242eb8f6c8def036c0d683b908ca1da476f828f05022e345ca81d78cbe2e02096cfd3159e04b45c4846703de1bda096c1d9025a056c0eb8c1302063f4c56786f708ba118c5c68b8b035a03240618acf169a0b1c7bd8b8700a6347c5ea85d119751bde0818081035a032437b4fd3851e0a0c5c28a8395062e02749c2c704452a0e18b8d928eb7015c14685c11b421eb400290e28e0f01943f680cf1e6e09ec14f829516fe2df45c0808303da2a0c10d80dd1fa61cd4383875b07923a4c5c685fd22222e2a886c28d046211e4236847317222e345c583c901be15cc886517b81be388a8bccd29159d44d63f69177170a45e489a8b7ea2ef0a041479176a2f309f4144917797022e5407c84711c7108761dc82310b8608728bac581172145ce5c182db1b25395607a8e5487f3115c19683f8a2e31b045ca4d1987ae2fb468c516f8d822e1279ace4d170139ce1d283c307460cd45c34a838fda170c2e08b891ce62e52072cb9508ba03942de827b073a441c5bb8059037a3fdc5be82990ba22dfc7b787a30c9a17f43608b8b17223cd42718a829fef06f402c82cd1cde377c6f2872f001e0882737c00900163fda368c5bd074a0e745c4805d0da12a0e3338b8f1cde096a526cb9508ce11a42318b8917222e2c2718b8f1dca138c1ce8f05185639bc3228a4d1506142c559516d836206cc16fcb7705be2e128b5c0f9171a116422d9113171145a60a4916782822dda8b2c29f005645943408cbb0d3a08aa8b2c02b053e173c899822aa2c70e441dc8b92a2c31604889515f9b7e2e0a8aec0ef16f603cc5c6915b87b245128acc5c11725455e007821aa2ab03cc37c515380be03c4067515183660a043d6514f81060a1c6ef4e4384fe0a145c08e4316fd45365c182db16f9)) (q (ReplayFast.packedGroup 6 0x6bc0dc8b9116f62e1474e8d2b18820a7c5ca8acf17022df4116853117122ea429fc3b7228d14c609683fb8e0e2e4a1dac10b16f214fc5c483b50376444a1dac025003e04b43ea80cf076a2dec7a38531172a39545c0845d221a03442ec8b8507f62df40858b7901022bac88b43b58a7e2e242988b95076a11a48894aeb8a622e541fd915916f90ed60858b79035e0fec5be8531172a45641fd8b7d00b6042c5bc8081050a009400f812d0faa033c06886fb0f4602cc38c83b5171614c45ca80fd005a058c2929119081d14fe2988b95221a009400f812d0faa033c06883fb16fa042c5bc8081050a1714233853f16f606bc77d8da10e9b004c1c9453f81a234ac7a383af17522b3a1dac531172a118c012801f025a1f5406780d107f62df402d810b16f2020414280fd076a2e246a98ead17210ed62988b9507f62df42e283b48a63042c086853115d61f54096810b0a6214fc5c5910d004a007c06780d116f20a1407e8d6917020abc3a68715189e13e45c8453f8c260bf2298c7d50bb22e14086810b005a3a842de8ecf17120ed45c5853f081e404c29886be876b4434012801f025a1f5406780d107f62df40858b79050a03f422f910f17220ed40d78b7b1a563d1c1d786c9159d0ed61da90aaa21f016c0408eaca21b00943ea83fb22132df4876cf6517251fa616c8b828fab042c3f487d505f93ab60dd80b30e32313a3f4c0bd0bb22e141fd8b7d021604341088f2b171a11bc23585450fd22de41088b8d08d62e2c2378b910a4e11b45ca85df16fa08445c6846d171217144f647e98dee2b3c7568b828fab17645c287d517060b6488447d588aa0fec5be805b02162de40408285003202cc37d8ddf0e32369c3d18ddd0fd22e54886847308d62e245c685c50faa004c08b913117024464015826704a91f5622a80bd071a1f54876510d82162de4040828508aa0fec5be805b01661c643f48b951bbe377405e80fd00322e2c6278b9108f211bc5c48b8d0b8a0cbc715838d21db2b3c1d280788fd303f423e84770fd22e427b2c12d045e08c45c09153159d14fe207840b0abe14fa27dcf6509f53cae00f8025025a034410880cf08e22e3276ec10b08d2119c5c88d53171117660858f2a87f744dc1fd45d18ba217643404c9b85762e5423385bd01022e4c1dc8c9b0d9d391e015822497ff00ac5ff860f19750fee0158222850b0a1413d802b07f6088a3f4cc4f17150fee14283fb172a0a3c25e45cf8766450c56743fb84f60a1401584b3044a0aee2e78edc850b09ec00f8025005604b45be827f050a2e045bf83fb0fd20aec12a47e996fa0a145bf828b170a0bd40168025003e00641468b95005618443f48b910966343c27c81108fd32df41458b8504fe2e0401283fb003e31045bd87e91c8716045c643fb96fa0a345ca8477171611ec5c4832f08fa2e441428b7f04fe2e041458b85016203f417a8b790a4e313c38d877b07f617ec57847e9851a2e5409684711c8516362b5858d1b462de407e84eb17120ecc3f48b8b1c8e420a3f4cda3005a16343f4903786322e027b2c4770c1e3d923f4c28304fa2e543f48b7e9fa706fc0dd81c116ee2de48878b849ef717048864f4d88ba119c2318b8d17122e2c04687e69d4b06f436f80590422453c5bf86db0eca002400887ad05160a045be8b811c9a2b3c7be85bd0bae1f545c44e79837a05243868fd3042207360e6806c8e1b06f402c82110002001c00181310e1a373c7bb876f0b7a1f545c485d7172a38f622e828f1bbd2fbe1168bee9bd72e1c5c4832b08b2017404683a5042204b423a8deb172a349c5bd903700be03c48a98e391c7e0a545be8b7f170a17140d990ed229d37ae23a8481025a0a5c8a983e69baf11ec09682970fda454a6dec4e322e9353e14b8dea97ab036c0aa806c889b11341c54b279a562dec2718b8f0b0a1d6e8aa8b8c8e7b04b413d828322a62e0210fcda7161104b610f8acf025a0e943ad421f825a087c5c681cd87922e4a096c21f171a04b422d8b910e7a2e240e68a8389c62e3a0e6c21f171a04b422d8b91039244f2096c21f171a2c9c5bd8a83043e2e3410881cd164e2dec0968bd516ed04b60968b7d043e2e34108828b1fed2fb60a58b8e964f087c5c68211039a04b45be81ad1a56070c0e38acf16f22e14040828b1c7a1bde1188b928423037c0718dbc839b16f439e8b89043e2e340e68acf1a562dec8ad873d1712032c05c8bed074507362de873d1712087c5c6812d16fa016c0d680cb042207341d18bb1066a2e2c0428f4d0de508460968b7d0516085c1088b851d4a2c9c37b41cd8b7a04b45be8d4f171e3dec5c98231230600040e64d4f8e7a2e240968b7d035a032c06483d117262e1c118918100722e547118083010a2dfc89c8b8a99ab16045bd4c65874e3a5a39ec21f171a1cf45bb81c516f62f560e991748fef0e941ef8b931cf22e1a39ec21f171a1cf45bd87f715072e140ea91748fef087c5c6873d16f61164071812d16fa0a2c8a08ff68e7b087c5c68459025a2df469581c3038e2b3c5bc8b8501be1fda10fc21f17021cf47268ace843f2e4c39e8acf1a562dec0968b7d035a08bc13f80e115060e941eb83dd17122e1c2e1832b21563a0410f4a838e7a2b3c3adc0b90df11cf65c9812d16fa08c439e80db16f607140e181c716ee2de45c282cd0eb6) (ReplayFast.packedGroup 6 0x2e4a3a6c10d16ee04c41848b7d17060b345c29037026a1d342e685d30f9d1d361428e050e9a04d42de878b159e08b48118b7f021a2ddc09882cd170a2e5488b808122350c2609882c70056088c14f830917091e2e09a839d003201ea3a6c78b0e9a2e123c5c13502620b1c0868b77059a2df42eb90b114991d363a68acf08aa04d400f8025025a1e2c0678f37054629323c5d15d01e62c9c5c6845b17211d3609a810d005a006400f802500561e2c3a68f4b1c022e542e985cd1a1d1e2e22a8131058e0094015812d0f1602ec5c9823304622e0471c8b7c8f17088c5eb474d8e9a02ac05781350b7a04345bb828501fa01cc0998d3f20b62df42eb8b9517263804575474d815e04345bb80fd22210f660868b77003e009409687e6826b04345bb80fd005a04d41d1874d171a0f541eb8acf1e960f6405780ab026636bc5ff43d9805a04d41d1874d171a0f5c56783cf170e00e41ea810d1e962e4c1d28b7701fa007c012812d0f162e440df813307b234fc06880dd0dc2033c5c08071052608c45be478b8e9a2e3409a8131021a2ddc00f8025025a1e2c5c087e79d3e03e45c28e39059a2df23c5c02d026a0e8c3a68b8d07ae2b3c5c9810d16ee007c012812d1c0a08cc1ec81b1037a2dec5c28f471d3a1c1c5ca474d805a04d41d1810d16ee007c012874d1722138c3f38acf1e961e2c0d881bd036e2dec5c28b7918822e0417a8b7f159e08441d28b931ff61b8c3a8909a8f1700b409a874d1722138c08687e7159e3d2c10883a3074a2ddc14280fd02660f6479c8d3f17161b843c5807317af1bdc5be47e78e9a2e442718b8f0fab34ac89e474d842204345bb81bf08b60f645678d2b19a90f66016813507460e940868b77050a03f41ec81331b9a34fc0008bd687b300b409a83a3074a12cc09882c7021a2ddc1428f4b07a22e1c5c9803907b22df41668231170a388c04181110bb30bd45bf43d98056089a09ac131058e04345bb828501fa006401580cd017a115423c847308da11ec1158b9117162e345ca8b7d037e021410882cd170a2e0c6e6813500f20c6c567822182922dea09acb77074a17643ea8ace826304c423c8b91021a2ddc22a81bf08da2e3410880fd050a11cc5c580851bc904c600c83d904422e340988e7f159d04c60988b8104422e3401683d909660e8c0868b7701fa04b409a84e3172206fc09c8d3f0e9a05245bd8f47093635bc0f4474d9c0a16f414290c10fcd04d60988b811c0a00b41ec84b31a8604345c785011e9604d469f86e117260f2c7fd413184422e3401683d90746007c012812d026203e46a78e3f1499088601683d9074616f408682850422313c5c884e3171e2c9c5678d53026a3d2c1e38b810e1634fc3a68da70dc22df403680050441354e6278b9109c62e3c08681351a7e3d2c1e386e11935313e108802d07b20e8c2de84b3021a2ddc14280fd037e116c6f28e6f0fcf17445be43d9821a0e943f38d3f0dc20f645678c4f16fa1d345c08c9b1e960f4408bc117170d326e7028ffb17252ffe1ea83cf1e962e4c6d88b868f17043422e845b172a2e445ff878b1d0e04423a6c02b025a04c4149874c989f0f6456787e71a7e1b843858da7074a0a145f68c4f170202ac09843d99a560f5c1ec913e989f0e9414286f716132c240374bed845a2fbc584c00504311f9e0868b770fce06fc0d88b9116f634ac09a8ace87f70fec5ca4135821a2ddc07e84e31e9604d23f3c10d16ee03f409c47578bae19aa384c2311b5a372a2eccd2b07b22fb45bd4131821a2ddc02c828501fa00b4098829705260a541488b9516fa2e145bf81bd010617646ef8211171a1c241ea8b930b822c246d383d70e162b3c7a58ed48e130e8c2de8fb7039b1c245844131821a2ddc14280fd003e009409680cf0fce454c06880f5171a2b3c5bd8149036204c46e48d3f00021b840e6474d9e9a2e542eb822489f703d45bd8b9302923d943994309876a2de4087802b0e9a2df42e884fb021a2ddc0de828501fa0c223a6c10d16ee06f414280fd059a0c262ec8757061117666e78138876b056c1da453f81fa00ac6f284fb858e089a1dac10d1c050bfe56781179dd22e4a086c28501fa00b4085810d16f202041da85d9022e2e5414b82a117022df4702805b05fe2e2427b8b9109f62e2c62784611b710bfe1da8117172a0a845be82ff053a2dfc0f68285003202ec14b8b810a7e450410d453f845a45e217fc3b5022e2e541508b7d00b6042c5bc829d16fe07b414b8b811c0a17640668081050a03f4016872d0e5e1cfc38a8ddf048a058c22f85fb0a7d045e1da81171702042c14a829105fd14fe292840f1715045e086802b022e2df429f8b890ba204f4113453f822e2df4702853f159e1bec5c1810b16f20434142802b05b6326c11346fb84662e4a29fc3b501763aaa08bd1311c0a17641da810b16f20204142853f172211a408b8acf22b234ac5bd805b1c0a1bec3a8902316fe0a6c6188b84822f176402d810b16f202041428ddf1bba1bec6d38d53171217143a681169aa717643ea8b9309d62bae1e58b8e8fab46045c9453f9dba016c70285d902162de404082850df61d443ea8b850a7e2b3c6958c3116f514fe2ec805b02162de404082851bbe13dc5c4853f225d1f567029121172517661da80cd0176042c5bc8285003e009405480af0376))) (q (q (ReplayFast.packedGroup 6 0x34ac5bd853f015e06cc0d78b85224a2de229fcb930fda1cf46958b7b0a7e2e0470285cf18622e14890845d171a0f5c59345cf80b61fb402f80a90e9e1d2c3978ef904362e2c0f5833d008a00c229fc7ed0e7a017c09680f11c7e2dfc6e1872d0e7e07b412285fb0c8a17f48118b8b04223c145c68493164d12f66958b7b0b0216148a38b90891711641d38e7687b334ac5bd83b588fa45d2115cb8916fa09fc108845518d62e5423b847d17162e442e7822b228242aa115c0a9025a06d40df8b7b16ee34ac56790830eda1dbc6d386e504562c2216fc1b516f50a4e0df81c105bd04de0968479026e0a4c1148fb0826f138c5c783c7170213dc6098b771e96326c36d8703044e0894163829f026e06f45c243098292452a114c22901ea2dec07c8b8d05af2e0c16382db05ae2ddc73c8b84850b08b413f8e05015204b436f872f00e62fb47a5822b858e050210fcb77037a38d20ebcacf039b036c5bd8e051a4e2e020a5c1b51ec504c607c8d4e821b2dec567810d0262075a086c7ed025a043414b8e1a8263018c0328b7d1712333c22f8b851716176c0a5410d96f62b3c5c0813116fa087c1638b7b159e04340578455025a15ec0e685250e022de424590f8843f2b3c0868b4c839b176c5c5845f1712175c6098224826304346678b850262052e3808b79015e2c34292848b0fbd04c622a812d019e176c5c5845f17122c3427784f50a663b3c34086bf0c123f32086c2a105462df46678b84815304c45c483b516f202a4232845f1722176c5c540a9876a2de40868b77050a03f400f8025025a07345c880a9043e2e543c5847d019e052c5c68f471cae03cc5bd8b81159e0524393414b8456052c5bd422b82622e241158b7d075e009400f821f172a07345c88c0117020c246958acf22822c92184c21f172a08ac5be81cd1722007c012814b16f634ac6008acf045a2e020a5c0a9043e2e543c581cd17220c241158b7d02622e240868b7700b20a1407e801903623b7c6e68ddf159e052c6ee87f6843f07345c880a906120ed45bc8131171204345bb8019003e087c5c08e57171a0f645bd8edf1aa22b3a1ecc0a9039a2e4410f8b81021a2ddc1158b7d06120a140988b890b8a3fdc5eb421f82622e241158b7d0b8a07345c880a9061204345bb8285003e0094898874d03622dec6958eef159e44b45c640a984562df40988b89021a2ddc14284bd015214fc5ca85c51fee2e1414a829b17022dfc8988c6b1b862e3439a876f1ed224845c58d15170d02a6066822b16fa07345c88131171204345bb80fd015208447028b8d17020f6414b829102722e545bf870b0b8a087a29fc22b16fa04345bb828501fa0a8c14e8b8516fe06f41668e48897b08ac5be81cd17220ed45bc810d16ee0a1407e85391716021425e853f172a0a8c5c281bd1c6114fe25e83b516f207345c88539171614941158b7d02622e240868b77050a17147fb8f6b170a17f414d8b7e897b03340e68b91021a2ddc07e80a9042238145c68b8107b20a5c1488139172a2dfc3828777097908ae2ec8b7b1a562b3c29f85bd021a2ddc02c822b05262e04702828505322dfc041829f170a06f46ef8ddd0262458c5c445d9845614fc14c8b7f01060a141498b811c0a04345bb8059053e2e140de8ddf1b9e03f400c87df159e1b4403d453f84560a645bf8083050a0a4c5c08e05021a2ddc14f8b85037a14fa25ec3b516f204c45c485250a721fec5c5422b839a2e441da8b79021e04345bb828501fa00ac18484bd172a0aec3c5822b058e37940de9165170912f62ec8131171204345bb80fd00561f9c56783b31c8e16f41c8876b1a7e088c1638fb709791f9e0988b89172639341568b808bb307345c88309021a2ddc00f8025025a2e34777846f16f6033c0d880f3159e05240e68b91076a2de40988b89021a2ddc14280fd1b9a1da404283ad17162e1c29c8d148613007c012812d01a20844067846f1719073601581cd16fa1f9c14f8e93039a2df43f3829f021a2ddc0df83b516f20a1407e83091bca020c2ec430980560c223f3c1cd16fa00ac3f387f51c0a2e041498309861216f411247f5970a03f40868b770fce06fc1428de50f1645c23f3c1cd16fa0b1c08681310ad60ed45bc810f005631b411341cd821a2ddc0e682cd17fe2e120e6c7e7170204c45c487f5172a17140e6810d16ee06fc14280fd061239bc6f24bff8fce2e0418c8b82839b04345bb80fd05220a545bf8b85059a073483f47f58fce2e040868b77037e0a1407e82971e561e2c6f287f5059a2dec5ebc31d17091e2e1da8b79005a020c0428b7f0f162e2a3fac7e717020a5c795810d16ee06fc14280fd1b9a379485b82cd06322e123f3c10d16ee06fc0988b8900b20a1407e80191c0a1f9c5678d2b16f61fd46e686fd02961dbc3fbcb8f0fee01ea3fac0830fea2dfa575c5c522621d323fac3b516f204345bb80fd05ea2e14166907f1cc63baa3f3ce05021a2ddc0df813117120a1411687cfa2821d323c5c4770c2605d4207474d9df642a41c9430982622e240868b7701fa007c012812d01a208440678b8d08de11ac5c887f5171504d633f811082631e2c56781350b7a04c40868b77050a007c012830916fa0b345c2874d015206fc0d881b7025e2e445bd8b7908f20bd46208b7f170207b4116821b1b761b6c03984e315d6) (ReplayFast.packedGroup 6 0x3ba40198b87100e347a110c221015e0a4a097c2c7015204b409791668443016c56780791c0a0a245be827f045a45041108b9285270a54030829708be11945c5829317210a5e03c828916fa09fc02d8acf045a38143e7429385262e34237805b159e04b46e98297074a0eb4893849a852f01e41448b7d04fe016c567822d1c0a2ea45ca8b93053a170c5bf8dc30e6a36ec3b786db071e001c5f7429585262e3403c828916fa09fc02d8acf045a38145bb8b83052a16f414b8b9517260ee411084651722043414c910a853f40d46034299845a0b3486387311b7634fc36d8fb700062fba14bc07905122df413f8e05052d0a5603c828916fa09fc7028295172a0a5e2338aea852b2ddc1498b8d00f20a245be827f00b62b3c1168e05054a04b45c984710b860ee40c28b251baa35145c58b91021a0a545bf8dc31b761b6c0398ee91e962e1c1ed8678852b43243098023112e30ec838429380f20a245be827f00b62b3c1168e05076611648a086c885130a2414f829905ed0a26031812d05122e346e98b8b052a0a4c5c4429585122e34031812d08da0a52149c289171a018c0968293172211bc14ac7ed019d0a4e1448b8d00c62e4c03c805b159e04b43f680cf08e22e542df82831fa63752144c063025a1fb40678f6d172601e424082a505121d5c5c442898b7a016c5678079046638141568b9508ee19645c58e2b0eda1d4484d82b116fe095c38b4079970201e45c9422b970a0b348b3421185ae2dea0ebc3b3227507368b48b7a80f301e42de822b00f21fb409685c10b862e545c48297117901e602d8acf00f2018c5be823110be2e0c03c831900b62b3c0318b7d046201840e68b77015204b45c282eb037a407c8b4917f170501e63f6805b159e02a4096807903ae08c45be8b831c72364c0f782dd1b7e11540e68f23170e08445c48ee1061245fa108cb85172a11e488241d780f22e543f6805b159e04b4144829316fa177c14682111c7e033c5bf81d7052a020c6e18b850e5e36ec36d82a100e6441c5bb8f4b037a0b3470087088543016c56783cb171e138c7008c9317210a4e14487ed025a38e422a83a117120a845c6846b08de44d45c58b911b26016c567808507720a4c0e686ce8543016c56783b90fda02a46c981ef0d3e3c8c5c3848b00721dbc372913a851308ac03c8b950fda016c567812d051a084471f80cf16fe075c14a8dc3170a36ec36d82891712119c110428980b62b3c739805b159e01cc0378039220e2e1c7a5833507a20e8a108c28d00b62b3c22a821104423dec5c4422187721b22108c05b03ad01e63f6805b159e04b40988297171a033c10883c908aa11ec23b847d17122e2c5c88e2b010a1db46ee876f1b4e1b941108f7700f22df2115cf7716f9088609687ed02622e3402d8acf08ee2e2c23d8b891c561dbc372876d1b4e3774042847d172211541e4821100f22df42ea822b22e601b45bb8b83063e0882115c05b159e02a401c821d970e07de0f78f2280f3016c56780a9025a08c4649821d00e62e141639169063a2dea02dc28900b60d045c0405b851208ac2de805b171201e45ca8b930fda017c09681f7171a11c468b80cf170e0a8414e83ab06562df45bf822f1d02370a0fbc28900f22e543f6805f025a07dc15083d9019d0a2611585bd00b62e2403c8b9517261fb402f80a901e203cc5c08b8d08b20ec41448b7d0baa01140f7803105763c8c1948343170e0e345c58ddd22910a2602d8b89172603cc5c683b108b203c45c080d1017a02ec11585bd0fda34ac5bd8f6504fe0cfa115c05b17122e4c3f68d2b16f60a245be85c3045602ec05e80d101e203cc7b28b81171a09fc22c83b1067f12f45d390aa84570a2403c8b950fda34ac5bd805f025a07dc19f8b8083ef2df402d8079172a2e4c3f6805f025a08bc0fb80cf08e208ac5c641f7972608bc02d8b890b8601e45ca8d2b16f60a741518b7f170a07dc6e1434180f22e543f68d2b16f6017c096833f82620a5c5c683b5019d011e0238d28851301e45ca82a11ed9089e19a833d170e2e2c1de8fde80b7016c0798b8d1a562dec6de914480b701e45ca8dd7170211ec5c987ed1a562dec02f812d019e09ec150829d05462df45bf8b85045e07b402d85bd043607de397874f1861016e6958b7b00f22e541518b8503660a745bf80831bae2e045c982a116fa08bc02d827b1c0a0a245c68c310e9e1d2c39787ad1b3a116c166911480f32e4c11385bf171217045be85bd00f202ec0fb822480f32e4c11385bd0b7e2e241448b8d0b822df46958b7b22b601e46e890f4851303cc68c4227867e2e341138b8905122df48918f348513131c0c28341044e2e242338b93067e2e3468b8b8707560cac1c6876f01e601743f68d2b16f604b47be8b7f05122cd48b686fd1c0a14fc5c044c7844e19043f6805f0152177c02281ef0062168c263453f892238e21a0c75b067f089c5c48b93055a2e0469187d5171e089c5c48b93055a2e041d882111a562dec1ef8b87091616046ee8b910f1237ac7ef8b8a844f089c6958b7b08f22e442368e42844f2e4c3f6805f015214fc7268b81045e2df402281ef00620cfc1a085d10d021a84113453f8fda04b429f8b7d0b9e2e040788e388b9f3e8c0798e4a8a7f14fc5c8916f08d22e4c3f68d2b16f604b48958b81052a454a29fc7ed0e7a)) (q (ReplayFast.packedGroup 6 0x8b408b81ef16f9002e03c80d100b62b3c02b801316ee2e140de800b1bbe1cbc6e781f716fa0b340e6800f1f6d07de00481f580f202ec5a640e580b62b3c01c80e4801700245c2801316ee01e405d80b70152020c042800100162dfc5c581f121222e1c08b80e50db636ec0e68b4d16f907361668218822f01e405d805b159e08b41118b7c81cb01e4068805b159e02a4096829700d63d1c0e64009970a01e405b80a901ca2df408b8083010a2dfc5c581f5001242445c34009822e002400082c700262ddc0de807901a2016c56781f7170203e407a8b8d16f60efc0a48f7900d907de03c80d100b62b3c0fb86e30ea22e4c11982ae83ef016c17f4117858e004c5bb81bd00f2034402d8acf00ae1eb436d8211041607dc08b8b80842301e4068805b159e015c5c68f4701f22dec4718b8083ef01e405b80b501522e0c16e81f6841701e402d8acf01ea08420e0c6f7203d0396009820b0da9004e03c80d100b62b3c02b80a9025a004c07c80f5171a2dec10e8765038203948b4815506122e0c5c78b7d05b213ac5c28b8903660a2c1d98b32838301e48b5801281cb07045be805b159e1bdc0e08b7d04520b1c10e8dbb00f2004c07a8b7b01f22e34068805b159e015c07288131b3a1b7c5bf87e9170a06cc863828b1c7a16f43d68b951f9a115c3098b8a8453004c03c805b159e09145be82290d3a08aa122c079002603d45bd8245171203e48b08b8c848b08743b28079002603e45c6805b159e0ecc22c9141072108ae10e876500f2004c07c8b8d0176016c56782290b7a3f1c2798b8922d63d0a10ec0790026016c567822b16fa08a434e821d171e13846c48df70456453210ec07900b62b3c009822b16fa08a434e86db01ea2dec07c8b8d01a202dc05a80a902aa418410e422b8db6016c56786f701cb01e400980f516f603e45c680d100b62b3c0728b8f09d6139c5c48b9108b206d4110828b170616345c240e5878e0554039401380262e2427b8b9109d62e3c072857d171903960098b8909ee2e442758b8f00f203dc2bf8b7a80272e040e08b7d04fe016c567822d04561b6c3b28dbb01ca450410d8013071d039611586db170207045be827f00b62b3c1db8b8f2282139c0728b90845702a4096814100b62b3c5c081c116fa08b403c80d1016e02d405482c70d4208ac5c884f109ce2e3c1db806f007207cc7918b86845709fc02d8acf045a01e42328221036a2dec7a383af03ae2fb40038ec50e69088603c80d10f9d0706054812d226e0502072c4650eca01e4068805b159e015c1c88393076600347a382df0f5901e61108b8901ca01e423c8fd3172101e60e08b8501ca0a4c1108b8900ca016c567807905122df4116812d04562ddc0db81bf16f22e440448e9d07f508ae14a8b8d04422e2427584f7171e15f45c841c181ca08840e08b8881cb0a545c6829304422e24032807905122df413f805b159e08b470280a9025a09145bf80e5170e00e41df82971c461b6c042800b1b762e2c10c8473058e3cdc11540e5848a2dfc0458295171a0a4c1108b8900ca01e41448b7d04fe016c5678e0500ae04b419a82851bbe02145c584731e6e033c5c2829d172a03941448b7d22b20612142c24516fe022c14a8b8d04422e240328079025a0a1414c83a31e6e033c5c2829d01c90a6602d8acf00ae01e4702828916fa09fc1108b8908e62e2c116847917223d8c3a582ae848b0a545c6829304422e2403c828916fa09fc02d8acf045a381402b808303da408c7b78ddf0b7a1d0c36f8297170e0cd41428bb11f9e2e2c5ca85fd04890a1602d8acf00f20a245be822d052a2e3436f8297170e08845c483a507a20a1214bc039077e44ea14ac29304422e24032807905122df413f805b159e08b47028057025a11b414a8b930fda033c14e8b7f01060a5c6ef90230dbe16f47748d1f170d0a5e14a822117120194236812d0fda033c1518296852b2e4c14a8b8b172a08845c4846d052601e41448b7d04fe016c567822d1c0a015c0968707052e3be43a58d40852f2e140e0c1bd0382445214acb95052608845c4807905122df413f805b159e08b47028295170a0a5c5d883a507aa2e4c10f8df909ee07045c842978b7a0a241108b8900f22e5414a8b8505262df413f805b159e08b47028ff716ee13ac27b8b8f172207045c983cb1bf10a561108b8908da0a4c02d8acf00f20a245be822d0a610a4e1108b8900ca01e41448b7d04fe016c567822d1c0a04b422a8293052a087c7a58b851e6e2dfc14b8b8d05320a845ca8d1f170e00e403586db172636ec2e08dc2852f0a5c5c8807905122df413f8e0500b62b3c1168293052a087c5c282211712019422e8457172a2e2c0468e9c854304b41108b8900ca0a6422a807905122df413f8e0500b62b3c1168293052a087c5c28f3714990a6614b8b9100f20a245be827f1c0a016c567822d05260a5410f8b8504422e240329128852f01e41448b7d04fe381402d8acf045a0a4c14a821f170a08845c48065025a116c2348461171a2e545c582a31ba50a561108b8900ca04b47008b95052a2e4422d8461171a2e2c1ea8dd30cae2ec214ac22109c62e22149c2211712019402d8acf00f20a245be822d015204b40a082c709e613ac27b8b8f1722116c2348461171a2e545c58b930fda374c1e5829d16fe36746dd86db17de) (ReplayFast.packedGroup 6 0x421a384c62d1e491c1e1168f608e0b117c58a446d87aa11b2380c41307f11bf622c8c648df709ac6bf46f781a642ea378c03521891bb62ae8f14855b066c156469987c21a62157c18f055d1b5631690ca8da303b477a46cf80be4162364c4af20c51abe6c18a8a8d57188448d469b8c4e1dca33cc5651d6d19ce06e8ca48cb3152c7c046458be627ca236c46d1c2911ee30b861d08f62d6a304c3cf1d1517f60278d808bb306dc85e45d784b242fa2eac29d0c263c221d5c3ab21ed174633e82e88b9f14646708d868b7b158483c45a38c723b2a2c6c2bd0c6a436a2acc56516850f365d28353079914fe31b880a8a57127c7c3852b0226299a298c5571fa1086634382188a530e7434e84a709f913ee3418ccc89e7164c47444c788e2003a25ec4a91fe63a12245cdd9028112162cb86ae880b29c420280cf02d315e40b442658602024c2ad8d0504c911563158fda88a7166c0d0842586da40221fdc59920150fde2a38d6c87b3315c60e8149165d0f1e2b78d86876b00f41af86f1012d0ebe2c8866f1f2a18621d1c5191e4d0e4e7338e8e871b0e340d3816f16190e3e22c8ede871b1584586434b8a2a12142b88da486871a1c465434196a610545a8433f867e27647ba833f06a2273208fc125023e169219fcae11ee90c26229855f081e112a17fc46b08110466080811885d711847a041d783ae116434d427f80ae08b413f8d9885bf042471442dd9c9e3a8417b42d98c72202a16bc10702ed0abe08381c302ed0ab607482a38092028a150c4b7096a344214cc62b0c4e289a14bc58919d614a214ac5490ade3dc429542938c6240a2144c03d01aa05f479e8160850b00ac00c820880f7011403d4245884a16c2115c6270c422a4a114c62d21963b942828fd4844f18e478642218ca63a5210fc3570695087635581570e221f8a10dc39d1fb108662ac81151e65084628689368417023423a8f5283ef2d240fb8bd102a62c120fbc14d028e2bba0fac92d0a1a24ca0e6c2b906410706316853b0676185a09bcc2d164104be180862b0f0504b6180862b0126156c7a7411786d630fa086c16b05fa09ac0d140e58c5e094c7cf8ea8815f190483440ad8606108a054c24b1dc901e600c811f20d501ce319824b0c3901ae2008eae80b718c431f8026802718fc553400f85463d5a005c107210900260218eba800f116c06c84150a4e058438d87190ef61bb41fb8007012d001606d8ede800718c4773400180020b1c00781f516f900060098b7700b62b3c0048b7b0292000403c80d1000a2e0413e828100062dfc5c28b8917260ee47fd82f50db638b45bc400580162e140078004801701e407c8b8d001e2df4005801316ee016c567800916f6052400080b1015a0344147870d172a01ac36d8ea518e1003e5c1800105162e1413f9036801701e405e80bb016a44240048b7b000201e405a805b159e04b48af8b85050245dc5c08b8d05ae364a004c07901ea2e040008281170a09fc002d15f16f9000e0008281170a09f45bf8283172a09fc5be913319e10006009807901a2016c567800100162e2400280031e8e116c0398b9116fa138c10f910b170500160548b8100b62b3c116800516f9000e000805b015201e407d800917162dec0058b8900262ddc56780af16fa000c36d87031b7612645d885bd22ae1f7a004c01316ee016c23184610011000e5bd80af16fa004c5bb805b159e0524054807901f62e04007800100162e24068806b01ca000c5c38d1f0b7a430469f87de815f003c0fa4005800a0002054c001015e004c5bb807901a202f405d80b500b62b3c07c80f5171a2dec039814916fa2e0c18c8b8521da407a007c001015e004c5bb807901a202f405d80b500b62b3c163800f16fa13ec00082c7001e2df4054845b1722002c5c480af00262ddc03c80d100b62b3c5c0822d0e66138c7a540a980262ddc03c805b159e2e347a380f916f61f5c5c0407380162e2402d8acf08b611745c88b950bae04da007c0790176002c5c48b93000a07bc009805b159e08942eb8b9508ba38045c68b8f1e960f2c24c88fa8017004c5bb807900b611642338465171a3d1c004cb95021a2e42002c1ef00f202ec02d8acf044a001437d8b80800b01e405d812d01f23d345c68b9508b2175c5c4400180022df48af80088003002c0098b7700f202dc02d8acf015200040a48b7b1e8e003c36d8297170e001439a8da70ede01cc041808516fe33245c5407380b62b3c03c801316ee05245bd8f471e9603447e08b9109c62e241d98e8303ad0016005807900262ddc02d8acf000205245bd8f47001e1b6c14b8b8700a600143c280f5170200247a580d1043608642de812f04422e4c5c49121044e0f447e78b94800b016c5678297170e01e405b80b5015207ac002803103ae0cd45c4400f8012016c567801316ee0004005807901a2015c6dd911f0f5a04bc0db8d9d22390006005807901a2003c5c08e0d001601e4068805b159e01ac0398001022d01ce03c801316ee06c45bd8f47037e2e44068805b159e01cc1d783c715062e2208bc00f1702004c5bb805b0ce62b3a007c00b0012447c0098b7700f203d45bd81b101a2016c56780572071002e03c80bd017602d4876400980262ddc03c80d100b62b3c5c281bd00122e0407a8b7b029207dc0e08b7c8013002402d8acf0016))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14241d28037090e037c07f8581029e160c416880f103e206403681db19ea1b6c3ed87650e061e4410a8331187103fe02d800d018a0a5424380b7018607a4031823101fe316a118c05b001a031414a80b7018607a481f823081ff01940318061181e31640df80ff028a04cc264cd3f18c5121e05b80c303d240fc03184c90462121c62d42318462301c38d8fea890f0e94032806300c2303c62c81bf01fe0514232848718ba17bc41644c9806e3d24284903f00ca01841d2806301b6053c416880f103201b42aa81db0d1e1b6c6af87650e06085426484dd18420f6c2328e97183d13266038fea852b016c0068061018a007c00b812b016e030c0f4806300be13242e8860b052a1a747f58b111f0a16045e9460b97f22f8c2c08bf68ba32ba457d858115ed1326031805f0cc21ab214ac01f002e04ac05b80c303d240fc118806500c62fc457285e11ffd031681f8294801b016c00f80171516031c061857b095e15ac02d80b700c6018400f801703d204ac006850909ca1a040628845105a2304445901103be04543498fe1141503162b584a306060bdc19280c500421afc133860b04a906960f4832480b7069402d81d9018e030c264856b0af605bc7b388810f1e222a264cbc3207e0a54440888b0ffe220a14ac06300c20bb42e8405b834a076434987f500b623042a8850f09922f0c467856f093e282c7f2829489931a4c06380c30ad615ec2648a0a80b706940ec87f5175e14643f187ab100a1a4c0ec856b1be616242a988a100b61afa402c1a503b21fd428c8baf0fc61eac40687e10f7e1f6c3c8806500c22f0c81f88b50aa22014283869d1192084c2f78485176a2332402c017093a130460381131192084c2f782c5090a3efc46686bf0c5e434a3fac693105a207c6f9856b0ade2f0c410478f8d1637ca37ec4891b6914ae5da802689bb018c0308c270b02308a0f0c06500c6018402f8b3b185205243fa41a5917a003428481a509ba1b1c1d187db0f221e640f088810a562f0c441452b8aa215bc29541e187461f8c3d587db0f221a2c81f8bc305a22c4431e8c0702261e3c2a4880d1abe42940f086fd18c2400237ec06500c6018402f86fc8f1f18f4345806500c6018402f88b5119215446f982130c92357c0f086fd984e325c76f8b3885a30e8c3ec87530fc21efc39c87db0f221a2c2b788b50aa2301c46482130bde1bf426086750cee23a436082d08dfb018c0308237028a053c60746c791821b1c2b78bc3119d1b1e44586931622044c5e188cf18c21e3c67d87970d8e3f9468144dd917a003406380c30af61374137c16f11120bf40d3826f0d7d0cc637e89fb066212fa0d2c82d103e206467a87db0f220694089874d104217165e1856b1e59069667a87db0f3206940ad86591fda2082006c06100be3d242b58ffd0d3a003409b882d103e20941078804801b3d247fe869d0d1215ac1d2806500c6017c567882d103e20644128feb0aa2083c251863d060a192418385c5192a2cdc0068d5e959f2a0c28c850f118122f617688bc954f400c4164a8b8256424a541c06100be0b0c57c429f853e2092391c72303192a062f5902e87ff15741ff471b80c2017c38d4a7180c2017c0a1814f1625299e5fd818315a929363108f1293f711641c549f38a4a102214fc06500c20a7a49bc127112d1716032806300c21714612492d9b5e1762490c06500be0faa48dc6270b2634e2471c113058920160328063100a32f2465d0d305ed22f6837806100c617462e88faa801b037c00645c58b8a30da2f8c25305f917a62548cf8887310e42f48ac10bee2a022f4c5f10bd629f221cc9d313ee17a44fd43b187622db421c8ce287632bcc1d88b62912f159426d4813882a1f42002ccc5197e119465f8c69198630bc0028b4a900f31bc626817b18091fee0448cd28fef15bc55c444d9c5e434a006cbb3001a113229bc07f010a2e7a25bc53708ea3c0a243d0e302650e46233839085bf1a143438aae85b7302485a42bb896e12d4018410f821e42bc16d80451a5202ec7b680b503de017c162810505bd043e0228d2901e6017c72690af016a02ec7b682bb03de1fdc08782de857742bc0228d2901763db405a81ef00be0aec16fccd900610aee0228d2901763db405a805f215e0aec1618cbb0cfe121a15dc0451a5202ec7b680b503de017c3fd82bb05be0b123fdc0451a5203cc726866a8fef0aec335444388861d9a16dc2db215d1fd663b8c730b8a31723f4c07308ee3c423f3c3d117611f7e1258e5c8faf1a0c6fa47d588ee41ea3e7cd3114951e2e0458b608f0b1e144af85e712b51e162f585f513511cc63988d308f0706d40df8c1a8a0312bc280477b88ba33b23bbc5a118cd113e1d6844e8e0b020c13e8dde889f3a5c01c90e088931c147209082887b113c21e84488ee71dcc54d862b14651dce314862714351d6e6638a330c4a2b0a3abc6910ade1b1a3a7c64f17e51d362868d968e9700c42d48fac8e7b1a342f786a68e6b26042f78950867f11dc204422d845a0cfa399c13d02211cc673890348a17034c78c4487822216921a8cb9b0f4e1a1c1a884870a160d0c2c781831f491cbe67d8f5a8e5b2fc438dd07518350a1e145828718f11c5e2c78d7719cd14c63138530898f03dc26344858d2212121d8c3b121e50aa606b82a88e1b03747fd470b88ba) (ReplayFast.packedGroup 6 0x13413a4017802e2b7c209841b15b91c5e1428176801b00343c546cb801a1fea15dc00d05750b6e00682da8d8f00343a545fd801a17f223dc00d08f510160068404898f00342634393801a0e4a072c00d01c90a8600682a08417003410545a5801a1692354c00d1385047e006811e8cf300346b54221801a0882305c00d1ba517460068f228b0f00348484131801a04c2007c00d001d160e00690e68adb003478d453d801a343a298c00d1605029600680a48a5f003486c44dd801a432226ac00d1c151276006908a890f003460042fb801a0bea1d1c00d20890dae0068dee8683003476d4331801a294a168c00d09a90b3e00689e0859b003433c429f801a3e7a14ac00d1f510a2e0068f5484df00346204231801a3bda10ac00d1ddd083e0068e5683ef00346b441e1801a34420eec00d1a25033e00680ce806300340184125801a33ca07fc00d19ed031e02f8f10818b18a450440c38c4e188453240b78a6232e204fc09f14e606a41f7852e814717d42f389ce80cb094c17b406388fa3982030c68100bf00347334055822a061a011c00d024a36da00fc00d0c661f7c125861b15ae04c200bc34115b100365e0800c802b0cac1af400d801a218c40888bd10961a3c00a81130a3221345d787e30f56015442986a910aa007c00b812b0ac21f6c3c8855109821274011826e80ab14747a4856b024e361c4194023801a204443188bd10961a3c00a8113018602dc0ec81e9033a063c011812710a5008e3548df31f66215200ac00d10c621341d28811002a018c03085190146147442982c5063e0c6445e884b00aa1394588856f10aa008c41981df022a2f345f38be280ab22f44258baf0fb61e44347880900ca018406280550ad6141c25780fe80ab154428c806500c6018402f80551abe37cc0a7814316022c2c583833108b20a2c86140c5975e1f8c3d587db0f221a3c2a8851900ca018435484c110aa1274283856b1b0e3fb441940a380c2017c0fb831f15f10056006884d001a218c00a848100ca018c030805f01460bb442588110d1e2ebc28c87db0fc61e443d580c50a3a214c2a8858f1abe06d40ef856b1066008c42a8c610ada044c5388143029e2bb4580903d1615008e2578022818b1204032805f07d20d24062885306de0dac42c88510c4e0b3c710885e818b1464030805f0aa2339c2c781d9161d028e006801510c6120406180b700ca018402f88110a32028c1f4813703ee30b41a481e90226049c42985510e2d028e28e8015001a218c40885190902214c2a888bd10961a3c5d787db0fc6357c3c887ab0ad6163c60584c10d5212740f04015802a248400a851d0146142400680c7041e2044176884b19ea1f8c3d587d919f61f6c3c8868f10120d24030805f00aa214c2a8811b097e131442a849d0226045441980230ad637cc2c386c303ba0312011c5610045083e00a80c706921424051800d0a3a22f4429884b0aa233d43ed879111c61312063c01500be01941f34023818e008c29e90130d7d078600f8017058a04ac790885481ff1ffc42a40c5a14a366c57640a3801a218a02dcfdb0fb50056426800d801a227c02d800d014622442898015117a21f42a8852319ea1f8c3d5806100be3d242b5858903b22a0c61640a380b6005400688bd10fa1a0c5d787db018a219c05186bf1d46159444784551071031631c805b002a003445e887d175e1f8c3d5851905b23b2c44983c71071028e00a800d117a21f400a86350c5a2254470889a80b7417c006c00d018602dc00f801700b620b405188cf0aba158446081e9025621140ef81151f09028e02d882d001a031c06185250ade15ec7a4851d0146206c02d882d0ade031c06185250af63d2428e80a3117a1b1a051c0c3016e007c00b81e902562c4202dc00d0a8e007c00b805b0146031428c83a309461f8c18187ab0b12076407f855d0ac204ac5ef8b1081ff076428c80c7018615ec58880ff099a2a0a07fc01f002e3fbc09540c5818e030c06288210af63d2428e87ff103d031634580c50d0615742af8561103e2074407820f1aea128c3ed830308aa0c9415c88168147016c3458683001a0194030856b0ade03fc05188211e9215742af84af0ac2142440f881d0a0e203c6ba869d0fb6209422a85ef102e14c436540ff801a030c05b81e9032621d2051c8bd001a0e8c3f187ab0fb61e4428c856b0a8e02dc0328061003e005c7a4851d01fe157c25785610146141c095869d052a078444088370462085443f41e18bde0e8c3f08739042608d41528cad0a32108c32081e0852b005c05b80a3116e229c42081df042b04542c78877000103fe2b58f490a3a40fc28c856f01fd016e45e800d003e005c02d856b0ade3d2481f85090a3a0b140958561033a208407fc2d11105016e345800d0a8e016c06283230606128c55385090bde0a7a062c0c3016e07640f48df30aca207a02dc5190746128c3f183030f563644191402186021f5a006c00d0a3a019402f83e906de005c01088d70411003602d80c3016e007c00b800d207e07a409580c5058a0a5407f821504620b34416806300be301c7f588250bde2cea166c06300c2017c0ef81431602084c6038840846320dc0ef8818842b40fc02f8215180e221c596421580c6017c58e806115fe0b34591831917f503fe14a805b001a01940308f49018a)) (q (ReplayFast.packedGroup 6 0x426056868b1aea1f6467d87db0f8610f44c282cf0d6e04242f7888f1e262572447c6b706023c4c4dd4839929e0c044d645ed8bce17bc35b85ec821302b4345843d130a0b3c35b8d750fb6016c3f689730bea0fc431a858d083215a408488bd18aa0bdc0ea81f109220c4a1f8c683145e3f6c4d142cf9f160b3c2f7883907e2277431589ba9073254c311895c8bdb3c4c4fa443d815a016c31b849318762d7c33182bd019611dc320843d103a157c21183030e2e0be22a2c04b119d0b3e46485ed07e22a720eac1e90cf104262c686350fda081c0ff82e9005a0b1408381090d7e15a40ea866316be11f423b854483ab124478f85451a420b3c0ea8322903b0db46ed844a82cb07fc0f0802302c91f2642c88bd0e97079419240ad804e02b22f0cff50bea06962a9855512a502b62f0805b044a1fb46ab884b177e06947848b4d062e0bdc28d80ad0cd51cd6802896e8bc308942f0805a8bff0c642ff41a581760c340d245f98192095456b45e1856a1fb46c98f0907362b5c0fb452fa0e603fa28dc5090d3a0e7481a85e087432104190866d098e0c9a10dca99143e189455640c38d3a086a02dc05b0d46146c29783a100b617e434187350186223c3a585ef135e11543ed8baf116d1d2e02d852f01860e8444787350bf21a0c50784550fb62ebc49343a1844a016c2fc852f07420dd43e4868d0bde207c4d787350e96310c18089628f93207c51f8839103a29ac347850d20b914be02d85f90a5e1a8c28d45f98406028a1bac5630c6e0dd45cc81230f9117b63158623146914be2f685f900b614bc4b9c9b90e370c044ad452f8a5e1a3c02d871a8a5f17b42fc805b0a5d1d2e02d89d10bde29fa1f8c6831aea0fc43ed471b8bda17e44fc89b91f36256a297c225138d146e0d080a28743016c05140c3844a26fc2f78a3e80b7016c1d0851b040618e43f68227057241a444890190186024429788bd064914fe07482788a231904816405b874225ec02d851b01871a8c3a585f50a3223ea02dc51b004e0e843419019018614fc2fa8511141a25fc02d8cf48a7f14fc34783a12032146c01389af12a20c0438d453f8a36089401383a1203227fc4b983010d161c6a28dc53f0406146a1dec0ed04f108fe11f8b75169e0ef45ae45dd81da3cfa28dc53f0be617e4481851b0bb914fe29f83a112f716645f0453f804e0e842f985f9136e14444fa89591206189434783010a3641742a7855b13d614fc4ec49798c7635c2425c0c9061e29221d0c3a116ca1a7402985990fda07fc19c853c8743212c1d0481b8d960be21d0c3a10bbb18e41139069112211c432b88bd05f2419407b86ca8a2308944e285f914790e861d0869d0a22212c18182250fda108c320881b058a0a146ca804f0b4a177240dcf270fb61a2c45e8637004e206c38d897f06022832288c3030d461a7411285110846128c320856b1b2a355c2ee8bbf0a4634c21d0c22505ee42c478481f1074202ec32b82910626210459586be874319541d085de903717cc40f881a86cf0d9c875496d94ea04aa4b1c62520b90de600c83790f9122561488664911f27242f78a62907329fc3128a0e8f930da43f685bb0cfe19ec41c43f18f9243a431283f090cf048486643418b360d02189c255052232c2112c867112a223c11242e98fda0a7c2b685ba844b07fc17690ad0b1a1fb435082e9044a34a40f0829f06260e5c1f349218ca23f2a445c88b0aa2154c2f789d491c708442f788e18a1a146447f48cf8142376c72d42e985da0ba2466c9630c5625e2464c96d0c56262a460cf3f04f1225643386350fda22541b490930246078244ac8670d4606844478894917b0c0c18c9025084522de45b85ef0bf2249a45bc8fb0bda2412112c2e5044a0ad419048b5807e23ba453c1e10b3a0d02450ceff0cc5227e184889b9f92112a44ac6a105da440c174c13d05d1224e2cf8832912323943f69069044e131c0e642e985d2363c17347318b3a1cc2447c8670b321fb41a0488b8aa2154c54448878c4e188454e488386c60b4243bc8770bce17d4440c519120921de28c887690ff00bc00e820890fb11c432f84990d960c92433c30b10cd21de48185ef1285219e17681cd0d42219a402c51d094e2d0c3d28d1f168d05a625781688c8b08442f785e71049028e32280a30c8a20144e6486785da394c172486385da073242fc2bd0cd921663f681f721ae033a40dc5f30bea206a42ac62d0c9e198a189c31306220c5a426c51d09ad17a66ab80270bd112a62548680862f124424c80ce862b0c5418b4833825220ca38dc71b20ba030e42680c314f5214e01182c490a30a148814317862e033a426c0c30c462982425c6a30a2229a42fa89ca8a2317e42f9851113c5211634585490ade357a420c6bd0cc920e62fe84d8873719541cd85de815b19040564837861635947b342658c560992419c123006120b62a98551150d209628c89028d5312c43544821820e04aa1d7c303075d207e2a8855512f520764c08301141d206e4d7881712a1206619882f6818f0804303816b018d205e1808fe29023158c5da480fa162292a04fc567013d14ae2d185650a55202638b8d56900b17bc53c47fb8c5241723fac7af0f8218023c7c4a70d511e2e4c1851911dd1d2e7468a7c8e3715542a9897884eb136425684ab040207ec018404d8356) (ReplayFast.packedGroup 6 0x14c19d40338066351c70a80a78c5a19b2019c2f30066096c29182c305da047410382030b3618bc71788a91d82029c30e8d5b0d1208b41928da305ea2be445a422d86fa0cd46ad898504b6148c199848101220c940a082f509fe2be401f856b1abe23da08ec37b00d22cd40518c9d16e232d41168cda80d31684407403ba03a1aa40184033806618bc01d8d471f1900ee4fd80330c5e0da403487ed03c238bc253859b0d02080c10380a705da2cd416182f300761ea4333832505fe2efc27c811d0d5a2b545fd83530306053c477435395a21e2c4be8b6e823b23ec4e9851902390bfe82984ff05ea2c3430c406997623f3c29d403b80661fb4317836903c203f471784a70b361a041018207014e0bb44fd8b3509720b0c179835309da2efc27c86670666120417f832500760e243568ad517f601a40c188f712de09fa1c4c11d0a2e0edc5ce88ec823b00fc45e895e80770e243568ad517f62b4401d811d0dfe1c4c7348b168713145401f8b1919ca38445b3435385861ea4333833309fe024468d434b935e271c31589c884ff23dc42288f284eb2fa41d68bea80670bb44fd82c30fda00cc33d827f10ce09d431988411a9a19b430883bc84ff169c33d82850eaa12f435e88411a9a19b423880b9028215ec86a403385e60bb416180330c66353433680c581da1f7a019c4a70d0227ec59a88bf0eaa209c1ff8c6709ca13b428485470d7a21fc45f828501461c244208d4d0cda102432080b901da38547478177064a08e42268303006603143568ad5188a09fc4bf8981130623346f6427f8d5a2b546228bfb0a6e21e43c1880706a601a413f834b11ed0d4e58d8b6907122c4a062c81f06a603144e64353900e24a41a98ac912b204b44db49fb8b422f824fcc7ed0c6e1afc420866d08e2125c19849f59c3e13624f0cbb51a0d145628b85151211031606289c693a315942b3837a898f210419384c70641272e83a8b12901f193c4078ee4938f27244d789d312a2156c4ddc30109f524a649483ad201909fe13f8afd15c62c4c7948b1a84ff0eb44e3827f1965201e6198b57180a3134403904687670ecc597414d990e053460e45c3a2f6388c0698bba8b8326ec2e085c3198126ee64085bf191924a61e183ad18e631446f38bc490eb1b2c43a43b399020ecc642481f9b1a277a377c6190c36023402f45ff856a17fa1d8c81f125107b66068ca918ea2dc45e58c9d196a07b40c183b10ddd24a649580ad125223bc485892b060226ea4e3c9c707720f0c64749c799220eb464c49c5809e07cc34085fd0b3a082245dc21314c50e0645d8380938702ec06481e88cfb099c54243b1806e00d4000423f847e0ec2297c67f0cfa14ba4e0c833058926fe16287bb809e349237ec7bb0d4d0d3e1a786fc813f365c08d8113013d26ee3128e44935b15747e1498785fa2b5c16b497386ce07824b7c51511dd258e0278828929f00bc016859d053d246647f80b711f9238e1098484919f0b146ab82071041232610180268493365412448b78c4a3f6a449c549130d1276066849c8e63034c44944398b321cc2063c7ed018d028e05184388baf034c2eb438f81b60e3a1b3c59d06cd14de040853685bf1a0c16f4531866214c2450c0571b31225602b8f2e85f7415c17d427f81ba09fa122c62904890a5e2a48296825f156c097477b85061dea24ec0c10939224e01e8eb48d9319fc3644405895e10120ebc3b303ad039604580e48233054c08c40e181c24542003c1bb000d160e82b8582911f415c847469b8aae1a6a445c301144521e666e8ce9075a2dca43bc33900a20e0a433c20110f1218634e839d094e14744f7485f8fda0b14091878e8fe7314c6068c750fe62dc242cc05b09f520764aa83011365027e1a4809e8f93287c18089928e93365c4068e690cb10fc62b283f08cb709c478345298a3a14a22f6c50d0a3224622f0ca450ab625d2084c1df0b1d016e02d87ed015a042407f82d18aca049c13a837106c607ec16883db044d146e28e882689b70dc402784da8213042402d80ad02e3124c1134109815a089c08480ad00b61204248888b20d21a2c75088e31aea41943f181d91ab9042602d822502e202b411380ad01fe18e402d82250fda126415c90691122216432b81e502124194736851b0f91141e17c82f702ce422406740ff80b603fc24c82270159092685882f6844705dc17c40ff815a016c07f8491044d05c624886550736364c335413b82e6410c2a0410983f6088a07fc0ad01fe1fb4084906881ff02b402d8225073a18e407f8858822312cc09d8171022103fe34e904315ae092407f850703a2167e5df82f88877126442f43098c6a124c1b684251876376c2ce830886f3159483b836f06f219fc433856c853f0a7c80443f1824e1e92056c02701590b3e782904f07d107564d18301145d042632d8ea101920752056c109015a016c167850910ee1fb431a907706d2224c43042cf859e016c08490770b3e19ec33f863506d21fb441982c5117a0bdc21d88951e110b3e08480ad0d16016c3a4877d059e35d43ed87d90f8633ec2f689730bea0fc2167c05b015a04243a485e10d160b3a3a4c637092622844e04109821202b402d86450c6a0ba620c87490ad2081c0ff8d5702ea0ba23a4c4190b1a18d42498c3b0abe381c331881d10961d2221ec1752035))) (q (q (ReplayFast.packedGroup 6 0xb1201fc005000600fc7cc81a0807f1fb4002800310fe0b140118d59007e009a002c0031f32000c4488004802f3a6c07f4005802e42b4849800500061a8406084a7024607cc4e284510411005e00280030c6e35b400b87ed0741005e00182c5002e0ae40028637009a03ac0518ebf06ce21fa051cbb10676112a00bc003058a000c15c87ed0d3a005c056404d802e001400186371ae2013419383210146029c16240a38c6e2c346e2404d80060b1400180170fda043433d82bd0a460134690832322fa07dc23a80a2821b000c00b87ed057202b642881dd138a1a0408285230871005e80c8005800a000c7cc40058006005c15c82bd000a424c85686a1015a030629189bf10a210e44b640ad8d42129c7d6812303e6271410480c10c6a25ec2cd849b16bd029e7358e24800b029c0658005002e0af415c87ed000602b42398851045a233a056c003002e029c00280ad058a148c4df804d206a028a056c003014e001423a804d8a4626fc27f4005809a005c15c87ed0006129c05380cb1a8e0b1402781231b66217c4e2867b000a11cc23c839f0dda270416b8d58800b0014051847f09fe133432e40a3819611f42bb82d71ea22bc2002c47509fe133420c80a30009029e00b8003056a0af43f680cf014e0c8c0e182f8814f005c15e87ed0661013600b82bd0cc2000c16280911b6632dc7458d4b09fd005e0018327002e148c6a38e1513860b1402784cd10be278200bc003064e351c70a838500060c9c6a38e15002d00662b78922802f0c8419381c70cda18e43168851117e2ef44044003800635bc00182f30342005c18f8003003227441bd86bf024e013200cc003002e0c643f682b9057a006474580270a0e18b486e4019857a0ad415c800300320bcc29183190fda0bb401382f705f218b41a98bbf0446198a01fc1971769005e001801705e6068200bc003002e14ac1bd40178006005c17985230033129c80a40178006005c11380a7004d005e00182ed002e41241994017800635ec179825b05da0c6c00b8e8b01da0b0c08e81ab03461af45ac8026802f0c6c0018d7b05e6096c17682c31b2a047405680270d3a14bc08689ee8007006418c87ed05e6005c00181ed041e08fc6b1897306ce18ec4bc837703fe148c01f82c304060cec17b8111111e414427f8d49001a14ea11fc01705e608fc122863f202d091600b800300a640641c0423f802e000c0f682270006005c161805318560e02107c437086907b621f8fe88007005c00c87ed05e6000c4b9836706ea25e471790eb0966148c6ed867b0b3210e469b844b1d7e42cc6c2400380320ae4001801705e609fa001c01700320c641768ddb1b260a14001844b05ee0be45df875903da13fa001c01905da0c642cf8019002e083c43f83190fda088c75f82f705223c243278002844703e427f904308de14c2107c431085e1afa0f6cbb1067a176c239869d1eba14042074017841e07b400b82f30b721afc265852283db005c10180190632005c71781ff20a20bda00bc20f0032005c1bd84cb0d7e09cc45f401780320ae400c82ed1b26083c111887f002e08fc27484df18ce07cc0f68fcf0b5618b433141ed977217fa00bc01905da364c6ed82c306320c7c15282f305ee0be415a8f09177e215431680a30cc60d2c2ea80170292249c48f892511de242c2c983010126091200bcb3b002e07b2111c01905720bcc107801905860c64142852301220ffc111420f8fda083c13a82ff040e07fc10185b9007e0cec00c82ed06321fb415a82bd0cc60bdc1a9cf0905f208845df81cf09fd0cee73e866284eb0bfc3f682ed041e07fc103803f0586006418c86350832402433182750b3a3f3a107c019041e0ae445f420f80320b0c18c82ed041e0bdc13382911e1221fc42a8bb50c5a198c7e78274841f00641768d9306320bdc17c826705222efc107887f0cbe1f3c75f84fe86673a2c6a5859f09fd0bfe00c831905da03e474582f705f20a445df820f09fd09d6413856905f22efc29984fe803309d400c86370cda270c6a3849710e909d613a832482931cb40a7814917b109fe80c852284eb27e400c422d8b3618bc23d41ed917628ea0bfcd5710961c5a07fc5a1007500ce53386ac8037240c48c8908803300cc00c8d471c2a270c11382fe80330bcc00c852304b600cc16182ed00362cd47c480ad814631d45b88c0d196a32740a78de280371fb400d820703fe00fe2cc803a80370bcc00c852304b600cc16187ed05da0dec00d81fb0402089c8348639007611c424d85cd01da23545ac803f0fe603fc4c1401b9f4e0a1412d8523064a36546aa8da315f20ec40f680ad121217dc4a240198032351c70a8385003600646a38e1500660b0c11387550d7a2d7a00dc0191a8e38541618227094e351c4bd8e15117e27d200cc01912f600cc7c4401980660b0c00c801b0c723d7a00dc7550d7a3d7a00cc7ed0d3a00645e7801b0ba1006616184a700660ffc26c86bd064a05fc00c82011aaa353405c8ef282ff0b0c2538be10b220bb41928d950d3a07cc11682f30412136419283030d7a0ffc2848d4d0cda199407684810c823b3c5ac842304ea05fc3568ad517f6060c0a7827e82ff274c0bf895e84eb2b4c4d38983201e09d217fcf091f7d09d64d383cd131d05fe5ce8ad3075a05fc000827502fa2f72116c4d70d02) (ReplayFast.packedGroup 6 0x1efc39c8a29136a084c27986410cd20a9411a40af92c2280c502850d00e71d3432c817b1019006e2d68073003617cc2f385f500b6272415e89da803702bc00d86b71bda16b415d820103f601cc3458d090b221654457803b153902be15d801b0d6e1a2c6f883af1a11006e00d82ff0a8e2ed421a401b8576095c2d680730d6a188400d89dd0d1622b44558a47131a16ac35388870fc21f8c10985930e721efc3d585c9046a08dc32086490c9603746688dc7090215cc0ed858a80370aec054801b0b5a01cc15d8df10fb233ec09c81fb040204443ed87b10c3e0ae408482d90586087405785090a32135c4988349205502be15c8df10fb233ec30f80af096a2a4210ec9170976290a09cc61f11fa0ae416c8519096a275a00dc01b0b5a37c430f80030576095c039835d027208740578a88843b37c43f187ab0fb61e4438f86b5074a095c28682d7015e24c408a81df098a06342c780d919563b4a057c7e10f7e164c05788e8827337c43f187ab0fb61e4438f86b5122e17b452081151b0e077c813821d098a15cc0c6858f020604e47768ed286bb0ae4452800304021a8c1ba8430803737c43f187ab0e221f6c38f87b10d161ad42d68003074a0aec12b86a300e6254c4ed89d50b2614342d9801b06ba04540ef818d02b2163c06c8b311da510c623a8502857716b403982bb0bce17d402d806913b50aee2d68073086216b43be843505760bfa21acccb206510c62d6806900e610d4218847b09f637b428b447b80e618a423d811d12ca157426585ce886b1adc6f685768863261403984311be213ec3f087e30c5210d40d587390f7e1eac4b2886910da285c28684f304260b5c3258dfb046e037408e8dc70ae6361a218c953034a26c421889ba80e701cc2d781fb040214542fa85e700b60b6411380a913da12044828519108914562ff8f270fc61eac2fa85e700b6089c0548481120a279428a895a8bff016c00b86448b5f000c03985f50bce016c3f685af08fe17de38d847c8b5f000c03985f5034a189c2d785f50bce016c7c589fb110116be03985f5034a016c3138f8b057a19121d7c7d919f6028a084c1cd11ca0ae40e389c31a8e08c43ef40a38c663c2c12583ae80e7028c03981088b57229400182cb844e41a432b8317061e21f401f41098006189c3458df105961f6c3f185950f621eac81985b706920d5c084859f8b3e22422d0cabb0976251a084c997044e24e4240810880e72ed4313868b1bda0b2c2c885a10aba01ca2d0c0a90572229431c8003042215d623a8f0a8147028c00186270d1637c416587db0b2a1ec481985b709f60d241ab85751096355c38b855d1685028e5da85470c5a000c3138df109f637b43ed87b10b6e0d241ab80a310160e24872859f8586146a051c7ed000611fc0514577942e0c044c542bb8d160aec68483010b2a2862039c24b0c0e01cc56b802d02ed15d644589968a870b1487289868a7b335c39787ae8a670fbc11c861c8a631a843f6806085771a2c4c6857512a50a6e31680c905360aea28bc555131514560ef8fe68a0f0cc483245038406232a1bdc59306f513ce2f584f28a03154c44944e98a961dc226cc6850b5d0d462ab835082cb02fc0b244cd8a522012144c1af0511132e26684cb0c4e15bc50944cd8c52132e2b782748987129c5a344bd80be05ac30344bb8a3212d2039c0730fd2102225ad02d1f762112254c1df03190bfe17f87d688ff168436a8855081e3e4c5da83170a6a00fa23ec9b70bce26e223dcbb50ef911d6181830f061a108c18b8fae885f10c421743a19e4e1f6c3c883a10bce17d44f6811b13c90e861d085ef1556046c55a44739fba18b42de411da1fe047448644518c8241f21d1c59b0c5e18744908c1885c73bf47b38f7d1ac20b8a1b9c37306ca0e8a226c4711c9d10a62ad842888731a7429e4437936618ac4ea424d849a206221ac6270c522802218c6270c5226c2217c9b70c562762207c64f1dca1b5485885050bbd101e19c816c802f18cc00b43ff9b160faa1e6c33921450ef64a083f512650ec65d88fcf0c350eb64af89df012626f21d0c9e3023627aa1cfc7f516890e2617e8ad70e2d05b60f98ecc80f315840b68078870b154c2a88a108703012c32d437d9e6242321bdc695042617ac8368b4086ef2a34287893286eb146447841098a320422116cf83177a08b4333436986ae246a14fc1ff053d0d4e50980b714390a7e2b6829e864b270c192434b9c5e016a1a3c55513550d0e1258986867715544d343338d0a38ca193c5b51806164c56243238a1e2aba190caed17ca2c7c0a28c108577088430c41dd8576077218fc031080e0e4a122cf8304890bfe33780ea85af42942b8863c857b193c2d0864684ff04544c4427585322a3a139d01b0bf20b5a122c05f095108fe2aa88f6843f0d5c261821e83a3074417c422d86c620ca0a4c14913962bf2111ca911bda2a3a107c16f0ac212d4203854283db1f4c1a188990f6a12ea0d5c1ab0c4e18a450841dd880e0d1a0d5ca1f0c562a1a092c6d710e621ba08ec62921f9044633f90ef0249043618b866281ff43bc11086ee81d71a1476b40c1977e39d417c40ad94720c044d540a79292143c55840a3932a0c04510407b953e04b44d4404d82ce00fe18782f8800701ec00140059d8e140a001c005000600fc46b88e5033a)) (q (ReplayFast.packedGroup 6 0xb8607b8c5705c20c860da81b11912139c60e42e185ba320423380f918f60a0c0798b2f01da2eb401a807f01ee034405c80b505c222841ec816f09c213b409e81f30ba10b860798b2f01f21c1c63d42dd81f231ec14180f301da2eb403f80f718ae02f405a83cf066a350c16e84e309d6137c6448c1d07b211a439380fd03e60b8216ec3cf017a0cd46a18d1f01f231ec141864101e62cbc0768bad00fe03dc62b8c8702aa0b7427b8c1d0642118c641909d209d0c8619a80b50e4e03f419082e085bb03dc62b8c8705a715fc644416f98ae2cbc1ec814f1b662fd2031c16f00c6151c20c882d04f30894047416f9ade09e2031c2d300c6151c13c82d30d7e0b7412b802702de0bcc31790e505f9018e16e825704f2018c80342d385a618dc13c8d0d05a5018e031802685bb151c46b82791ade0e1213cc3f71309099622983a31c5d031615c822720d211c419880c51d41029e123827880f701ec31c807b0612296c1328ac105ba0de41818d6f0b463f7455880a715b610e455e437985ba01ec1aecf0b08620be216ec07b06ba0be478582b920ca070c22386691a8e0b721aec07b0006239c186830f02f50c7e0ba831e84cb080c03d422983be08a20bdc317044d05c61bc81a080f70d7403d9019153d01ee1ae81711352155451b830111ce10443158093000625240ef846515820a1434287d30d76099403d87b50e4a0a9411c818d0226147428d87a50cce0d241b886bd165205ea232c8e708a30dbc83b81ff0cfe1674419884c86bb029c558868702e226a42aa8a370602252408a81df06ba2af46b98a9f0c563d6221ac7f1022a077c3914171804e000c0b883f11562029c21a8ac10c5e166c2288fdd15791146228815b013a0bf2228c56f0ce222c221acab115b6029c21a830307c60be455e815b167d10d61848a5b086a10e66258b54886b2af42b08bb482e305c401343098d420c22218c02720ca064c46b43099dfa0c2c1768f7d05c9028631a849306da0c24050889a881b0274772417f894e05fc87d44038a7242821c0c32d082e0bac5e4809686e7077c2aa858e86a320ec1c64341804e0a5677e87ed05da0d0487241118d420442149c30b05da0a4a137c05b1a0108a6287835c840b1ef43df87c310023c4a0fec20503fa00c20a0cf970281079e1378635045238bc0f381ff079e0f6c2c382f9021613fa137c1ff0c6a08a42cd8e2f08d63f2c87881e7104605d42c342299e3e413c82041e788d638bc7e5853905f107961b490648347068c804859d0b363c7c1f341a39c5e3c120b3c2290d3e103a02ac99b154624f40ef8054813b07c400180230c6e124c04e8829084a166c189408b957a295410989f08047008c414804f0096000c01390890c5a022c0f281a305ea059c33c83170ca2198a0f2c1e503ce0d420b2c4910575008e00181f10116009c7178365004622e424c849121120dcc18b829502c9008e00180271c5e07c40458373004e000c31a808b03e238bc1b282f50cc61944336838104de008c0d143af87de14b21d0c639057209e4668861b086617721cfc4f109f207ca190c4f509de07ca06bc0d70e0904de09b88fa84671c0c3b28465175608320bbc5f902ee406a117c0bb1d4d052619081490d5a2fec119822f02862c021cacc8108ca32221bacf7d1d920bda1b4c53f11810d764068d771b2d0d4e3508cee8143012c0504351862e0aea17fc6430c4a38da17dc5970ff10b8e315835085c3014c01842d786920cca15dc62d0442198a149c2e30d3e20da009cc1500260d241f7903a83db1a140f6422b91fa0d5c47f422389c20b8210ec6430d6e14f4787839e8423100c1b1839483eb1a142ab836882ff04f4363417b87260c9a0b8c567176904ee2aa8500827312cc399411186160b92052c883014902762b3809d19bd02de0b582fc80c704ec33f8062811f006c2d6808f0bce17d402d8bb50ac215942b3840f0c8a27944ed83570741023e00d852b011e006c6b781390bda189c3478ded1a1205c4108859103f60804452803a811f006c2958003003635bc0478bb50c5a1584207868b0d4a1f6c3ec87b10f3233ec05b8111057222942ba41118c5216b40d587ff06a502de2d685b119ae164433a8111044602dc552408f803635bc6f887d919f6009c15c86391fba023c25a822a811f006c6b780030d16227401382b90c723f7420688a5040207ec6f887d919f61f6c3d885b10b6e335c2c883490b42023c21c41718a1216b400d8285000608441ce869d13de013412481410d9213fa09dc4011111018e2b3840105262e840b7813b00c504e6351851903e902be31480ea803702bc02d801b000617d42f387ed0b5a35cc09c874f20322644345864508fa17dc3fd41398572089c834848f092e194c198824b05f502be057801b021305c400140af815e006c2d68d7302fd02be001801b09260424057801b0c621adc6f887d919f61f6c3d887dd027205ec2c885b082f740b4320861707de3fc209ccdf1003635cc05786b70d72000c3a78139060237b451441398fb61ec409c856f0db219d42d8413992d2255c5a0899c822340b42288fa0815f37c43ed801b1ada000c2a384931fc61d3c057810999a219048338d00815f37c43ed87910f321f8c3d5801b1ae635b42b180af0006124c318810912ce28742b785cf121d04263ff8df10fc2) (ReplayFast.packedGroup 6 0x2fd402880b9020a017a076c41101ae01b464284151906106c63f90a70bf602d405e80bb01ea315c1458c7b01de2cbc03780ed18f209f412c824301f21d0205cc0b9020a050207ac043190e03c60368585190903be0218c8700da321407780e78b0a315a021c0d701ea32040738bad030606c463f806d01e219ac02e806d190a116420d81b718fa010c58641b781de315c0788c7b00fe01bc0368c8501a20a040d986f2808701b4642841b0656116402e806f0a4a010c62385390892320a021c03d00da321420d80ef18ae03c463d806f01a205f43958289076a0a0407e8101097231f45fa8351008604aa0d8cd9f0307039c5d6806d190a03d4640845901ae02f405d80b5165e060c62b828b18f6042c05a80bd01ae02ec07a8c8101ce060c62b828b18f62cbc5d6806f01f2104406b80e7175a01b464284151906106c63f83370806311c85384b7016a02f405d80f51902060c62b828b18f6116402e84e509ce1a0460e860f036e327c6464183965e01b408c8c8481cf01b464280d701ea32040738b2f01d2315c08cc4e7071e307207ac4e301af01b464280bd017202ec644845b0b02315c077823101ea2cbc5d68c7b01ae042e037806d190a034470c80e081af035c64080b9017602f40368c851912160462b8231175a15f46438411082a106c6418c7f1e0a1ddc3f340d7817202ec05e806d190a32242c08c5704622eb407a810b1906046406b866a8233042c64180b9017602f40368c850b02315c1188bad00fe03bc597805701ea31ec037811904ae096463c85d5191a15cc3bd4119817202ec05e806d190a160462b8231175a03bc597845b00de034465587d0821701b4642858118ae03d463d80b9017602f41188bad01de2cbc22d806f065e042c40986eb1bba420a085c06d190a105403780d10176095c12c8c791e1217ec3c340d781ea31ec0778b2f00fe01740368c8508b601bc06880bd0172104420d80ed1f6a31fc63c83371f9609f420585fb01ae1cfc3a18e091f8206ec60e8c470216050206bc25904fa017412081eb0b0e03e406b81bb037e311c0858c1c81f31b7c07040ed8822106c3ea833718fd038638386f080df01b4642806f190e0f14645406f80da32140378c8b07922cbc07784e318ae160464440998d8231f2037c3a500da32141d98c81074e3dcc63f406d81f203b40798c7b175a2cbc037806d0e0e142a036c06f00da32340798b2f01ee315c0768bad01a202d404c80e10306321c1118bf5023206c468f83350ba6173426f82e08233046459741b198fe0f0c64541838796322a070c1b503620c846448c1d190e0edc09b40998dba1ba40368c8d01e62cbc0768bad006a03dc62b80f918f6034407081b5036606bc0d88c8918fa311c60e838d21020264641841706f231fa09bc4f719010386370872900de03dc62b80ed175a0344070818317e90386070806f00da32340798b2f01da2eb407b8c5701f231ec06881e3026e0aa420882d30dba1ba436f8b2f00ae0fa41678d150c2631e438285d7072a05f429c8c4685a703e40798bfd00de23ea154cf7f04ae09642ea8c78826f038407980f701f20aa45fe813685530cf4371875100da323407980ed175a03e463d849517fa1f541548c7883c71b7437480f3165e03b45d680f918f6320c6d48c8103c60f3c5fe8c7f1dc60d8412b82590b5a258c63c41e3990636a464080e101e62cbc07c8c7b0e0e03cc07b8137990e315c09b814b89ee0b4a070c0f718ae0c8407081e31906052c1e041e381ee315c0368c8d064203841ea91851761052e07b8c570642034407c8c7b01da2eb40798b2f00de1b8439486db00ae052c140827d18fa31e40f1817d05ea311a111c6e10e52060e0c181e281c3320436d870300de01b464680f3165e015c0768bad01f231ec070845f072a320c2738c1d0bb207e62ed8c4681c31b6c3b286df01ae31e41c58e9721060ca463f8c83085a1f52037c0f3165e015c0768bad006a01fc07b8c5701f231ec05c80b502aa0f640a7816f190e2fd408284eb09ce32041ca8c89036a0b7403786db0dbe1d9407080d71d2e0e2c63e8c7918fe0ca411181f900a200c216ec0f3165e03dc62b8155190e0f64275811999020ee4645406f81a21c1c037406d81e62cbc0768bad006a03dc06882dd0232321c1d18c8907ee3e741c2806d0863139c1ec438587ee320423383a3191203e463d828301e62cbc02b80ed175a01fc07b8c5701a21b6c1c287ad035e311a1fbc119190e0e8c1e0c4e319110e8e16e8c7f01f231ec0798b2f00ae03b45d680f718ae11a40da8c9f0dbe3ba4645411985ba31fc07c8c7b050603cc597805701da2eb401a807f01ee315c06883c117aa1b6c08c8c8908d206d43d6411981a203e407980ed175a03dc62b82dd18fe2cbc01a83c117aa1b74374815518f602ec1c28c4702fa1cc42eb80950232320c63c825717ea3c2402786150c1a16ec41443858dba1ba436d82dd18fe03e463d828301e62cbc02b80ed175a00d403f80f718ae03441c280e10f5a31f40d88c1d0132105c641908102f2175c1d14099813209641d1c2f518f10e162318c830a723522170ca750bf90b7607c8c7b050603cc597805701da2eb401a807f01ee315c06882dd1902119c1708c87076e2f5436d87ad036a06bc0d88c89188e30741bcc10b016a3ac4350839f0ba1)))) (q (q (q (ReplayFast.packedGroup 6 0x2ff418e8c7d0d82322415a8214804701045d68059165e00d40698007190a002c62b865f08e231ec70a80e108223aca007c041175a01645978035000e32140058c5700860e941ea83db0fda124c248805d0cbe003c63d8bfd18fa0a04707825704b2008c63c405d800e32142498c7f1902322c1d2817900822eb402c8b2f006a034c0058c57191a170423383ab0ece1db43b786e90f461b9404b809501c2105c12b8c7b19060c7404e81a318fa0a1c43f864d0bf63c7a02cc007190a3b440058c5700b2362c5fa4059990e001c6428d1718fe002c62b8113028e30740e28d2f112e01642b3805d1906023423581f7098d01766438041175a105c28c86b106ed0166089800b18ae321c0a38c1d1a5e01040d48111177d01060038c85008211140058c5700b2067c35f40418016315c02c819b17ea067c0038c85008601045978153006e321c2368c8100ba126c23584710cc2320c6468c8b18f616fc339405d8016315c02c819b17ea01045978145183a054c6438007190a139c64481c5010e0174098831d0132323202ec007190a002c62b805903362fd40208b2f02a6321c2368c8107b631fc1958c8b074a051460e84e7072a06446238089038a00dc0408101010e31ec5fe80dd112a388c778827b09aa1702020c891008101660058c57008607a403a8b2f00ae001c64286d118fe002c62b81ad038607240e381c5188e322463e8c1d010205145fa8ec3055a31ec208843301ba0a04641832d08c21bd41754007800e01d40058c57008601640f481c5183a071c0038b2f028a2fd40e68dc080b30164640845900ba001c240800b18ae05e40cd8191033e2fd4623810100de2cbc1d980df028a054c60e8c87038a022403b8c7f0656139c64480b518fa0e2c04087671bba1c546ef8e3d02c209ec6468527046211dc64140b5806e0c745fe81d6811306ec2738c8880ef1afc021827680df01d40034059800e01d4003800b18ae01645fa819b008634b4003800b18ae01645fa8dc104ae066c59780df00ae010c60e8d211912116c0df81e90386071c6238c7d0102376c63d8bfd0502378202ccb2f028a054c60e84eb190d001e0058c5713ce001a006c043008d001e05a8c1d00de022463f8bad0016315c0038c87029a051c5978bf500ee322c1d283d3001a0c7463e400d99021fb402c80d900fe06f42be8c89090e32342e08e3d1bba0e42003c06f0016315c05a8c1d0086022463f8d9f165e05145fa831d18fa06f402c8bad01b207a40bc818f1e02311c081800d1912116c0038ca3190631e43068269004d003606c807f0086138c6408459194631e4148800d04163234641828f0da63d1205ac0b500de002c62b8bbf063a0be205ac06f0016315c18e83530016315c0e2848a80df010c0448c7f008e2cbc03783c9191501be0378179175a010c0448c7f008e2cbc63d80b51906023419b80e10dba1ba42eb80b918f102d60378179175a010c0448c7f008e2cbc01a841508ae02d205cc1f110a501be6458043011231fc0238b2f18f62eb406c800b18ae29bc03783c901c2254437186e50ea21e346908c8908b6123404982b080df0e9463d808918fe2eb403f84810016315c0218b2f14de00d40378d2107a20e540f481ad038e170c1408c7c80df2cbc2408c8707d615f40378c88816b036465580968113010c04483a5077e1be45974089975a002c62b8089016a0c7482b40b58016315c033841b01b202d40bc8cab182d02d60058c571c76434401f408981122cbc63d8bad01f2106c37587790f121f44385825704b2323463c81f10baa0a7412a8c830bf60fe2044c0450111019e22e845b191a121c644400b8086002c5978067183a050c70b8bf48113010c694406780162cbc0338bf502a2321c2738c89016a0f8404440b580861be2033c00b165e010c3e6400b83b2019c0aa83d9190e13ac00540898b023212005c06703b20f6400581d10016019c0ec8155190e10c41ca8c89036a053c5fa83d9020a036c02b816f0d4213846bc8089175a021c024856d010e32040f986fb1d0a09c42e88c7918f631fc7ce80b50e0902260828d7909c21a846238c8901b600d40be8c470fda07cc2fe85d1068a31fc1c08c828017019c0ec8155190e10c41ca814f17ea0f6408280db0086072c5df848b00162eb40ef80b8801702240ca800b062a0ff415140b989c22efc0828067006a1a840448c8103e6013c45385d11d0a31fc7ce825708863a5a05acddd1d2d01be27184f7029901b627181191901010e0218c8700da2eb407480f118ad01b60778b2f0086321c06b806d190a034463f806f029a0eec09b406f81a231fc05c80b5017a035c05d80f518ae0a2c63d80ef165e010c643806f00da321437b8f7f0db61b9412b82590eba1e3463c8e1d1e1232342fd86130e02320a068c0b9016a02f406b80bb01ea315c1458c7b01de2cbc0218c8700de01b464280d10dee3dfc372825704b21e3463c8e1d1e123234309810b08ae320a068c0b501ae03bc5978043190e05340a98bf5020a13e427883390bf902e605a80bd01ae02ec07a8c57051631ec0778b2f00fe015c2b5806f00da32140688acd0822105420e841f0836320c63f8337214e0dfc20185fb188e03b4646845d050602e437b86db0eea1eb432681b90d22342c12e81810fdd02e60778b2f0086321c05a814d02a6) (ReplayFast.packedGroup 6 0x13fc2ed815f188d00d60ec83d50a0a321c2b0857f19123ef40d34023802a01245b58c490d7d004600580150086004421982a28023010c0088bad006a008a01cc22b120500d60838c47003a0e9400386f70db61c0c082800c80470024880400b8012002c0829101003231fc021800b0f9a2cbc01c8c83003a0e94003817900462eb437b80d3082e3aca011c00b0046321c2738c891906005400e83d51902117c64580430f9a2cbc00c8c7f000e2dac0cd819518ae311c2a080db0a4e3b8448085c10cbe2ff2011c023175a002400580350086002c3e680190a1200741f48023175a066c0a58c56806b012469240238086002400587cd00322cbc63f8c83000e1cc40bc87ba80173074641800b190e013c011400b803231fc00a801d074a001c34c83d5165e320422f800b2106113c5d6876b17fa34fc01a8dda80473074641801918fe005400e83a5000e008c1eb8c8121061d9c3b586e91a7e1764623804102f2063c0ca8c57175a00f406a85e28083001c00e83a5002a0f5c64090830ed634fc2ec8c4700122082011cc1d1906006463f801d074a00240038b2f0072008c02086db0e0617644108c4680832cbc00380710dee2ff46ed8bac8047006463f8039003a0e9400381790e622eb40cd819518ae311c4968bd48033005400e83a50012001c02883db07ba0f3c5978c810046307400c8c830016420c5d6876b0da234fc01ac195001d00665978c81190e0064645904f066e11ac1c181e722fa0172011c0150fda01440048043020a008c827842d066e11ac02f838303ce0a6c75c4023803a00541e78c8107ba2cbc1d280071906008c02081950069010600386d1006b002c5d640238086002400e80150fda008c62b8c47035e0f3c6408c8308be0f7459780db07b6321c1d280070afe322423781d3019e09ec3b4402380a23494735818f1ecd00560048c85006a321c00a8c7f00a2008c644858518ae072402081051a4a39ac0c7819d0d420e7c19c85871a763982020c7ed183a00d46438041003a32142c283ff18ad010600e8c85002a31fc01a8c870b0a315c02083a5000e02c4055845d08b2115c2418067191a32046418c7b07a6322c5fe8b2f0e1a1b8c3a882a9055639945d64041804632240e4801518fe0144642801d000e010c19a83d308f22cbc3f680df019e09ec5738c47020e09340184023990a00d42be8c86802b00d46438c85002a010462b8d8b0086010462b81c9190a2cbc01181e88083321401a8585190d00d66428043006a004462b858100da322201acc85003a0e9400480070086010463f805107be0f445978c81006a34840958d25191203f460e84c9041900d63f68c85165e037c003817903362eb401a86f70dba1ba404b8f450822320c19b836b1f7101060208d8b165d0106021802313ce07a2011c00702f2066c011401d9f320072011cc351759007600e80090a45007664380090d66096a00cc007088210b45d68023190500562be8c8880130024001400d8bb23072004c0190012321c642800d008616142be8c571a423222006c0090d66006474c801506c60dbc0288c8b0fda321c64280070242029400683eb1f1e0e6400e8041190610545d682ad01cd01063f680430a0a3c140b4840500be093c80980fe801b002400c800d0029007649789330bce24c200acc87190a0fb42c2857d18ae32240e48559219d002628e80088023385c59740098032321400484110039002600c8c85099e31fc00484b9000e010c82a8b2f0072437c36d86dd0e061d8400a835f1902004427184eb191215cc0998c1c8013010c1d383bf19020024597401d899e31fc021841b175a049c1514019800e010c80c8041003a01647458d4b19121bb403786991f3a0062037cc89190e15fc2618c5680b3010400e8c83074a31fc19684b9000e2d0c5b58bad007a105c1af875f0ec61d9437290830dee32041eb8b2e803b4064021846b0936007428e8c86803b4064021846b093601042848bbd08123c0c52f8505005e00b400e84d3059a2dac5d68509074a11ac0038c8b07d201746c58c570afe32243ac81d3188e30740be815e8083406402184cf0c12321c02083a51916016468a904f08d6017406485791912208c365857f18ad01762fd87ed1902010c067822104f632342e084671c4d01660208c8b07ba2cbc1d290190086182464084d11906001c841876f0dca1c340374041a032010c30484cf00a20244117849b0c1611c40e08c8b0d66177c2e0805b00f5008e1db800a801f1764623400b9b521bda003c00b18ae001c6428059165e003c643814d02a62fd473586a100460bc412d84a7093a406470a40238016315c02c8b2f001e0534643815317ea39ac6ec800b18ae0164597800f190e054c5fa8043029a07140f4818f188e06740bc8e6b0d4201045d6803501a6001c64283110d7e182c72f8c831a3a3224266838118fe10fc2dc8876801f01045d68059165e034c02b807f000e32140058c570086003c0f48d21035a071c63e8003074a0f541ed8c81072a31fc195838b1bba377c1478281191a197c63d400f8016315c0038c8500b22cbc645800f077232046b7846c801f003c0bc800b18ae001c6428041175a0164597803501a6008c02e846d0822159c04b86eb0dbe0384037c66118f501766468c8b0fda01640038c850016315c2ef85c1139e)) (q (ReplayFast.packedGroup 6 0x224001408d803e2452044c8310112159428e82d109b6027484f8083050a21fc02f862d0049012628e8116806f16b40418915068214ac48e800d126620ac49d862d1fba250462f8167006a127c1ab86930c5601ec5a085eb0b26084c1bd87af0f72136404b804908ce33ec3cb873b057e0b0432580d10d5e029c11a8037060e0fcc1538db4810b0034499855b060218b44058167015e01ea041c91501060c0401388f6810700d400689330aa625144a585950c421a1441587d30fd61ed43c087c70f2e1a6c49d8083122a0d54199892b06920d6c28e8bbd126e25040238c5f11ee01042a6808d187a109c252823b047a05740524083928a252c499869b003e24ea040c5710c9229b203fc55503b615cc2c440198c820062021c1fb0402036a01ac081008600d403f805b010603846fe888480ff020413c8035008602040708069030a1cf442d40438fb61f643ee8cfb006a01fc021808381020384047404381021a2c6b988a30f861a0c02188d90c5a2ed47ee80df107a11544384043810235cc4518683010a020c2fd86230c0619048348871008616f441e407f8fba01fc77e8f67215a0bb4849882901861bec13682af16b101fe0408085011e3fc4462407d80f200fe10781e0806b020410381ff0406000c351807d00fe020c31a86bf017e163404f8fc5007e03a402d8035176d03a62cd8051084a15a201fc02d00fa05d401e8583007e14dc186860b0575039e77e867d00463c22070c2250101037e12586330c0e3c2c29a83031f2a186a040cbc1105e037c5e088d10a920204042807f000630f43d0872501c2230c00483f110f6211c18081df0311038606f8bc111a202040428c3d0f3e200c3cd87930ade2194001854900fe1a1c24f850f09820a5c0898143029e424c4468b550d260c0c36182f705f219048588bbf01c20b2410987cb0bca0612070cb9700ea2c0206fcbc101be211c2b08bb501c10396072884281c3037c2de884681bf35cc45980df10f60384432808500fe0b6410188c311b60d5c214877f0f662bd454088eb01520612070cd731166189c10188da81bf037c3158d731165037e1808555010201fc06f88c30d0e1aec392818b022a20ba06fc0030aaa020403f855d105e077c0c487250d761a147e188da81b7092c18f860681b315743aa40d7825a034e11c838880c303dc22386cb007d008e1868324803f000c004c2270a3a167c1f886d1000a07ec1168d1500121e943f68023003e0182011c023216614a2030c6bd01220ae47c840098a3a07ec11683f10b3e0dc41b181230011005631c82b903c900263f680d30061001600482030006001435084a703e614742038e51027a17447c1805306c634ec294813f0af5001628e86a1094e146c5de804f03e601840b68397002a00146a490b31cf60f92030c51d094e394429482b7027a04fc69d857a804b186419f861c801318cc35084a704023eac2d4859b0b4e035c0128061027a04e400485db01b2434c30d40d982ea37a206bc4a71f56169c2d487ed106500962538fab0b4e166c4fd82010c66035c01288df02fe147486983b081af129c100853080c30184122904c81ab035455440af8b2617ac05740d58a1e2502069c1f11db23562068c5eb0e6d03262f5853c80530dbc01484d7095a1fb40fe81770bd207c456b40c3a1ca19f205fc06f004d02e631c8fdc816f206c83240b5844a006a006cbc11212003413c8902801b2f0440a800d08a2000a006c909001a238447e80b5040623e205ac9091e4e1f6c341881504ae115447681a1013a02dc04f400d816a000c1b68493001a0fb205ac90911c23c9c3f087bf0d16148c6b3836d120a0d2c21284931c5e00341f38591120e0e1c32185c681631fb440c40ab89560842053c54b1d790296241834e805f00bc0ee40058962001204fc207053d026628c8322812f155c10f406d85ca0b9c0f7806d111d025608a82288123099c332844d0cd900763c88799003902363118604811318d40b84087825a14cc0974077875e14ea038c2b3014d01be316809d1fba0992036ccd906e9010e180804280cf056c303405d824604a414f405986de0d2a028c36f1c5d01262798ca1205d011e1de894a8087156c31586cc808324cc85c88f6807b00ac21e40399fae4264242403584aa41446574023873a1a74430851d2129001e1098006803b127c04f40198d1a1bf42e440159d8e13f2008cb35000d003e1858862801b00342c68046801b043c06180451a5239340798e2f1cb5002e4a58ab3022a26aa004c0bf039e04d40184007858a001c021801d074a005400c8c7f001600440bc8009082210cc5d6803d001a2cbc1eb87cd1902307400780970dd61b9c6e782330bb207e4644400f803a005400383a5002205e40048411001610cc5d6801918fe00f40068b2f07ae320434c8c8700861f3460e80ab01aa0ea462b876b031e34fc007400d8dee034c7594009802a002c0118bad0022006463f801d0012001c01a8c57031e067401c8d8b188e0e940038b2f07d21bdc28286db178e13dc381800c8073198434c81a317fa00e201acc8b002a002c0118bad002205e400c8c7f003a0e94003803519020cac0208c870d322cbc37b87ef0db6095c3b28f1d191a197c63d8259013a31e2020c019003a005400580110086008c01a8179000e14241f487cd183a) (ReplayFast.packedGroup 6 0x269c0308aaf012a019e6b9800680cb35bc030c77315362abc2a882df146601844d38093060210d2030c0650ee60264557855105be28cc0338061134d019e180903080cb15ac5e187f680c3009c3168aaf068229647ee8007013a020a024c283051a08d200dc251016100662af8006801f01942c140078006148400382790035001e0018019000e003c229800f000e00641018e91129e166c317809d0049003e0038203004e0062003c9eb003600640078341004e2944295862d15460274206824905ee143455a88bd000d003e00c8d6f151e006c4638037156e188c345852b154614346ba87d919f61f6c3e18003009a003c7898249156a29dc32b817a806f0ae446b824b0fbe066417e401b8032006c2958aa88037019c55f80491572006c54a835713e2189c14a806100922ae400d8067157e0a5454a83570aae12e43d787b70ea61e5406a84bf0cee295434980370032103404e808b1cb20bda033c037003217ec013403780922ae400d8a95003e2aa41ab80190402189c46981fb00ce0b6c2c885b5006e1ebc03d8cfb0f82293425e8abe806f169408f803680d30bb4184830b0d3e01b2030ca8100c201ea033c01900ce0c0c1ae406794aa1a4c00c804d0006012455c88d300a208e41258247157e0c5c84b86aa80c3006c0248ab91806103c55f40498406012400c405588a6232200dcd6f00332f0400180550032006c55c89f10d0a40840308a950c4e1f4c3da806700122aa41ab8a8100f602a457a8abe80cf00640308a9500aa2ae434289a101ae28b2030c0192042015455c86850006006c0308a2d0c521f4c3a280d304c20a9461d4061803240844f889a100aa2ae4001801b0c7e0184310800f157e295403482b9092601ec408866915521904279801d0f7a077c08a871f00ce061a030c25708220064810805515722684001801b00122aa400e86850d761c94366870f03be143c08a81871e7608640ac8157031a06fc25087d10dce1c4c0b140558406000c01980390ad2106201cc635092610946b3836d06ce166c2a2889e803302d401c8019156e016c6f887db0d06266c00d90e9151e22dc0848a2680730064001801b040607fc1398d5700aa00e451580a71ace124c51483130c860bdc181826e80ab080c001801b00722164312862b1526359c1b684930a8a112c74480a08073018c5cc813a8033000c020862d13d6266c345801b05261afc0348a51127a151c55a85ef0e7a084c27d87db0fb21c7c3c88cfb0ea600640358811149e2a8c02a81150982056c33b8e5905f1006612580a300320e8200dc03900360c0404889eb144e0a4c0308f0b0496150c1a1860706320c6c6ca8e5d1ac201d40a4893c80c3024401c89eb0d6e2adc00d829314a22f0455c805b01122ad40018301144e1fb41248639073641a4113843b0cae0182048c0b51782006c1808a2d012202ce1258050812302d45e0801b060228b400187ed0c7201441239069044e10ec048865500c30184283401b978200e44cd89a10526006a01cc0bd007202cc4cf40bd840600e41808a2b016701040014039840602f406180b300722f044d04039860228b44da82ef0072084c50240c381860c0434b8a2c81871a5c4d040bd8bf61fb435b868b0406016c10381ff0d4e1f6c3ec87c319f63c4c01d80b394520c044ce40a78bf6016c27d86231426080c54740a58a2604544358421000101ae13a82990c52284a027ce850f3a013c28d8002805716a401582530be201ac76c409b84fe2a1a028c2f715ae1fb40288002811f00cc001408d86ae07b2042c0cb017a0592009c50f0025020e17b82fd0606056c65340138ade004a03bc33118a900d601a917a80bb00d40594047806a371a01dc03b0b320822020c0e9083100e61798697002100de0b5813880671fb4228401d803a35cc0198945006e35bc0018d6d0b1a03a405040378066080c4a24033803a00cc0848914806700cc2d6801d1ae6095c0018d6f0e9e0e2433e8c3a8067003403d85eb003a35cc4a0856f011e000c6b78309092623dc48e82130072252c014891519a2092c328809b016100a618080ae803b00344998029127601044a2801d122a00dc01988f700f60c042f581f4806701044a2801d122a00a449d89331062000c01b88f710a20c04176869b08fe252a00ec01d11ee000c00682b911220b0c17682270492008c24c85dd0922018473d8032803b000c4998041128a189c0068831008e00740268051861a05ea023cf0b0152031c18180468083080c499802912761a1c41889150082250402888f706020b8c495805d05fa05d404f405d847204b2028c02700f203940d040418a4a010447b8049804e027413240418052149431a81790ad21afa014c933001a012447b855b014a2504014830305ee0be40ad805118be080c48a8fa7008218ac180897b00f63df402e8acb04260c2448e405d8d221fac17f8e370f2e252c320807680a3007c4a28049010a23da014c0a5128200a402887fd0eae01ec00f89fb010501460528029128a24cc02488f70ab6205c0464029809220c4001805d0a3a014401440a5812e157416c8bb50105025e2ae8418810b24540428082811f08fc02480628113081447140478c82032403d401d9296012449d82f707c608e44a080471a7a37fa009c01d00261e9c78b4049824e022402480028113))) (q (q (ReplayFast.packedGroup 6 0xae40288891004609ac161801f000200840ef82f5063606045ed400b801a0094005402f8406003a016c00f001a080c6b9837c804b02e400740218aa6143c046400f80d200344fe8003004e26ac1a38a39003a003c559803300c20a14014886100f5003e00680271356077c056834714721a1c08a8095000e35cc550904b1eb10036351800d001e0084101806e80430084001802d001e18b40068d6f0fda2ed42b0828510fe027456b802505ee0bf433f867b061a064c0cc86cf062e03ec1108668805b0084006800f176a027417b82fd0632065c1624021801a00dc007401b805a027c43f400d844a003200bc0cd00350036006800f0023166c7488003008216340428f9300ee033a006c00d00060024006800f114a010c31986bf021215a2006c003002e003413c80111d3200842f789a3005e2aaa010c2791be21f8c3d5800300223a645278035007a00844c9403d878e019a01ac0031d3209e449a80218ffe019a008c2791fea005c00680110bde28bc54b81d50c563e2c28c89428023008413c8017001a1a0c6f887db0022084c4d18a2f08aa2a5a008c00d006a187c13c80171be21f6467d87db0f223e9c0088dfb05860a9408e8519096a001c40581ab007a18ac12f809b000100f67d38279142a02944b5403584f2005c6f887e10e721f6c0068fa7166a0a147fa802109f607540408213002237ec11b82c300ae037401a896b1226173c28c8573008e01241828422806b09e43418fdb04ba23d40008145029e2e5c69a8ba28043005c345800d04f2281c52b8a4512ea17842f7862b0041005e0078015857a000a007c00f0406003c00a8e13001e005400189ad001e0054001836f03fe09cc28d4015801e080c013800f0c6a0ba4001400f801e005400b805b000637c474c80690fb2355c67d884b177e1c5c7f9882905ee0c0c6c1856b0dda3c1428e84fe801f005400b800d006a016c13c8063001e1f2427d400f80b609e4007883f134a37c43ed87d90ffe1f0c67d80071e2600f44d1884b01ce00fa007c22500c609e402d87ed09f60c045188a07001e02240038a2f095e00f434e891102e600fe34e8003073a33fc2578d73079a00ee12486cf14ee0f9c32b8316806b005400b873504361df4017cd73001e001a00ac05b1be21f6467d8003002a35cc24980070a22334200ac8a5000618e400b80150c82334424884990bba0cc403880b6802b005c001805b1be21f6467d8d01205a0c0c0038015048e007e4528c5502f5005e01386391ade1afc2b0800700b637c43ee82790ade3fc4274801f155a0fd4543400d802e080c006400f8a1a3c9c3f187ab0fb61e643c88072801b003c033800f001a005c35187ff00063a6402a8954801f00d42868f270fb61f643f187910f3233ec3d5800f000e15bc08d87490cb236ac422902d101a128c38c81b908c6104c14780e3109e0172007c0350a1a3c9c3ec8cfb0fb61f0c00b800d007620d44a689530c56000c10382a107f6256c789895d0c5e166c01f800f06ca0e5c017403f9e4e1f6467d868b06060c3c18686c50c82043201dc02700f23a4401f4035802e1fb401a8007007601f4013403b806a001c0018017001a26b44aa40358006003400b856f006a254c4aa80591be229b43ee86411fe20fbc1fa853b12b900d600b86a3017d00360018017007600d435b800d00ea10da006c06b1be21f6c3c88065002e00d401d81250a1a027c01e8e2f06920032035c0350076005c1a58059069210dc2868f270fb61e44006c86b0019019601a803b002e001c035805900c901ae003856f0b9e0032032c7ff086d00d601a803b82f201b400b40358d1601ac18089b101063c9c3ed87e10fc61e443df87110f5601fc0438179103a0c040418003074a005c0ff820710921554006806903be0dcc08a886b107200ec24184c102b20d241ac834d00ca19d40eb834b006a085c2e540879e4e1f8c3d58017001a0f1c04b800680d7005c2aa868309f621647c5834b0c5e166c286800306920dbc4d9808713a9005e13c806b13b2154c0458959002e26dc2178301104a3e2a00bc09100b609e442e81fb04023c2c00b80c4812309e4035808b12b237c43ed868313b211544db87e30f5618e415c866d0902003428c83728117022c04885c5000d02460458f270fc61eac3ec8cfb0fb61e643c8827900d6276442b856f108a40b440684a3090612240d9828f00ba1c643a4852b13c5022e13c882480d701ac0458f2680d709e4286806b0005022e3f187ab0fb61e643c882791ade35cc80c8959000e01cc4f140838a32003203ac0031d32384c0d28059040613ec092845080db00e4001406b9d32278a034d0ad00d1019610189b880c301ac032806080d701ac030c01d11ba000c036804d07e20184028824702f501b600e806d134d0196239806480db01940038095003e2aba032c01d00ca4064030406580ca0e2411c89a7000e153c5198301003a2a6c3b98fa7012601b4000882904c601143a387450f561f4c1e38153158d01b600e806100ca0e24094882880cb269c5198301003a23740328d7306762a6c0ef80610126202c7f982850c5a2b0c0368113031a1c8438e87c719f63c4c3c7807a80db007406c806080d7224417682c3049200744fb84730006269c16c8aaf022a18e415c843b1cf61ab2032cd7306fa010c3b9406180ca) (ReplayFast.packedGroup 5 0x824029804b000e18a40018bb50926006422583ef0fe200a43cf8d33001d001e01280030926112c028800680372ed40288018801701240068593007a010400d85b10f5e1edc3a987950046012401e802100120c24348800b06ae007401384c5097e21ac33b802d003e084c59e814505a9009e00e850f0011008e020800d0b260b7c76b401b808201240068593007a17ac007802100460d5c199400b806e0c04017400980160c04012400180021fb400280030012003416f80430036012434886430b2a00f4013830305ee08e417d860100421f142f587b30b61009e01e8f5b0fca1ff401087b10bd616c200dc0030012039c002869d00360f34001839d19fe1a74425852f050a00ea00dc0030c6e30ec02b843b0cfa02c2004c005083200e40318d5700ba027a002c0030066006c0028009050a218200dc51f0012003428e80491af6011401085eb00360874000401b8a3a00243f682851d3218b45da8059004e209c1b1837100360192013c62d0fda147474c80050252030402f8031072e00fc27f904300c100860138020808b147c00e851d1af600f400680490b263a64004804105ae147c28e8d7b007a003402485930d0a3a640048041104e044c35d80eb0e4a17ac3c280470951009e1808034800b023c3508005094e013a00bc055017e005a00dc5a90061005e6b7805500d2000c013862d00b6005c3f6804d062e2ed431682850036027416182f71f7e0bf403381990cd2194411089f301f601141c9406980aa009c5da82c521ca065c17e40318062094c377861d08ee27ca02dc05b0d7d019e18c82c480cb0dc410440638a4a15a2030c5250af5001e200800680bb05d4003405b8ac2001a02cc55d000d015e2488056802f02ec00b403f8b4e02aa01ec03f1ae600f202bc6550cc5015600180550166000202ac2b9187641a402a85fb057218e433682b90c721244750906500ae393c1b440578d7e1d2c0cf84dd1f21015645282ca80a3025400e400d801a018200ec00d00390126006807a808f00341d64043801a1d6a020c00d0ee500fe0069020807b00347fc4037801a286a01ac00d12bd00be006898e805b00344b84025801a2892011c00d13bd008600689bc803f00344bb400f801a27a2005c00d13310006006800100d22972000c00d0002001c0078ab3093e152467e80130015003e0018009001d002e00682c70492003c10180610006007c550800b0039007e00687af0c4e0d5c2da83270b2210aa009c79719f624fc6be400b801a0004003800f1d32018c5598013012a26aa000c00f05b200340008d7315410006006802d005e0184012800b001e000c55989ab003a)) (q (ReplayFast.packedGroup 1 0xc245da8019093e001c00d802c800f00f41808b41003e1ebc2b7801280070034024803d000600d4057802c80070004002800b00560b7c0068049007a) (ReplayFast.packedGroup 0 0x5e08055002e000400a8001002201240008005001a002c00180210012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29616 : (runProg 6 (evenMask 217) (s29616,get4 s29616 0) p29616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5211,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1905,(R Z7133 u28 28),Z1905,Z1905⟩,(R Z2741 u61 61)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4330,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5700,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z7590 u28 28),Z2030,Z2030⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4760 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),Z6751,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u107 Z2238 107),Z3413⟩,⟨⟨Z660,Z4997,Z660,Z660⟩,⟨Z1762,Z6890,Z1762,Z1762⟩,(R u48 Z2463 48),Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4018 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5272,Z943,Z943⟩,⟨Z1943,Z7220,Z1943,Z1943⟩,(R u62 Z2777 62)⟩,⟨⟨Z294,Z4514,Z294,Z294⟩,⟨(R u71 Z1174 71),Z5748,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z7663,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z473,(R Z4839 u76 76),Z473,Z473⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6783 u28 28),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R u107 Z2276 107),Z3455⟩,⟨⟨Z696,Z5034,Z696,Z696⟩,⟨(R u107 Z1808 107),Z6928,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2544 121),Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5454,Z1046,Z1046⟩,⟨Z1963,Z7300,Z1963,Z1963⟩,Z2825⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1251 57),Z5855,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2159,(R Z7753 u28 28),Z2159,Z2159⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z540 u76 76),(R Z4881 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),Z6831,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2345 u125 125),Z3521⟩,⟨⟨(R u7 Z725 7),(R Z5092 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z7012,Z1833,Z1833⟩,Z2620,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4171 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u18 18),Z5657,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1992 7),Z7437,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u7 Z342 7),Z4701,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,Z6727,Z1386,Z1386⟩,⟨(R u107 Z2219 107),Z7823,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3355⟩,⟨⟨Z621,Z4922,Z621,Z621⟩,⟨Z1735,Z6866,Z1735,Z1735⟩,(R u126 Z2384 126),Z3633⟩,⟨⟨(R u48 Z776 48),(R Z5149 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1862,Z7064,Z1862,Z1862⟩,(R Z2663 u116 116),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3903 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z5247,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1919,(R Z7156 u116 116),Z1919,Z1919⟩,Z2746⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4351,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5712,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2045 48),(R Z7594 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3018⟩,⟨⟨(R u65 Z422 65),(R (R Z4766 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u29 29) u32 32),Z6756,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,Z2242,Z3427⟩,⟨⟨Z676,Z5006,Z676,Z676⟩,⟨Z1771,Z6894,Z1771,Z1771⟩,(R (R u48 Z2477 48) u64 64),Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4034 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z5287,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1949,(R Z7225 u116 116),Z1949,Z1949⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z304 7),Z4535,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u32 32),Z5766,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2115 121),(R Z7683 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u90 Z486 90),(R Z4845 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1659,Z6789,Z1659,Z1659⟩,(R Z2316 u61 61),Z3472⟩,⟨⟨(R Z703 u94 94),Z5049,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,Z6942,Z1820,Z1820⟩,(R u121 Z2551 121),Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),Z5462,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1971,Z7370,Z1971,Z1971⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z330 71),Z4630,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R Z6021 u116 116),Z1352,Z1352⟩,⟨Z2166,Z7776,Z2166,Z2166⟩,Z3318⟩,⟨⟨Z551,(R Z4896 u76 76),Z551,Z551⟩,⟨Z1712,(R Z6844 u28 28),Z1712,Z1712⟩,(R u62 (R u48 Z2351 48) 62),Z3534⟩,⟨⟨(R u71 Z740 71),(R Z5127 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1837,Z7024,Z1837,Z1837⟩,Z2635,Z3818⟩⟩,⟨⟨⟨Z161,Z4209,Z161,Z161⟩,⟨Z1106,Z5666,Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4714,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1391 u89 89),Z6733,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u107 Z2223 107),(R Z7830 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3373⟩,⟨⟨Z629,Z4929,Z629,Z629⟩,⟨Z1746,(R Z6872 u116 116),Z1746,Z1746⟩,(R Z2396 u112 112),Z3645⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5155 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1868 u116 116),Z7074,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2669,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3978 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z5258,Z924,Z924⟩,⟨Z1924,Z7191,Z1924,Z1924⟩,Z2758⟩,⟨⟨Z263,Z4474,Z263,Z263⟩,⟨(R u71 Z1158 71),Z5727,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2062 120),(R Z7610 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z436 u89 89),(R Z4776 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u96 Z1584 96),Z6761,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2256,Z3437⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨(R Z1790 u43 43),Z6898,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2507,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z5299,Z980,Z980⟩,⟨Z1953,Z7265,Z1953,Z1953⟩,(R u126 Z2806 126)⟩,⟨⟨(R u7 Z316 7),Z4546,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5781,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7713,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z514,(R Z4854 u76 76),Z514,Z514⟩,⟨(R u1 Z1674 1),Z6810,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2323,Z3503⟩,⟨⟨(R u7 Z710 7),(R Z5062 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1824,Z6967,Z1824,Z1824⟩,(R Z2582 u18 18),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4146 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),Z5482,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1975,(R Z7381 u116 116),Z1975,Z1975⟩,(R u120 Z2854 120)⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨(R Z1363 u28 28),Z6715,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z7799,Z2180,Z2180⟩,Z3326⟩,⟨⟨Z559,(R Z4909 u84 84),Z559,Z559⟩,⟨Z1723,Z6857,Z1723,Z1723⟩,(R u62 (R u48 Z2360 48) 62),Z3550⟩,⟨⟨(R u71 Z748 71),(R Z5134 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1846,(R Z7043 u28 28),Z1846,Z1846⟩,Z2655,Z3830⟩⟩,⟨⟨⟨Z165,Z4231,Z165,Z165⟩,⟨(R u82 Z1114 82),Z5681,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2013 71),Z7470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R Z4741 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1427 96),Z6740,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u107 Z2228 107),Z3380⟩,⟨⟨(R u93 Z637 93),Z4935,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1753,(R Z6879 u116 116),Z1753,Z1753⟩,(R u63 (R u48 Z2409 48) 63),Z3656⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5170 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1874,(R Z7080 u116 116),Z1874,Z1874⟩,Z2676,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z5264,Z938,Z938⟩,⟨Z1936,Z7199,Z1936,Z1936⟩,(R Z2767 u125 125)⟩,⟨⟨Z270,Z4495,Z270,Z270⟩,⟨(R u71 Z1167 71),Z5739,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2075 120),(R Z7616 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z462,(R Z4803 u76 76),Z462,Z462⟩,⟨(R u96 Z1637 96),Z6775,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u48 Z2261 48),Z3446⟩,⟨⟨Z687,Z5019,Z687,Z687⟩,⟨(R u107 Z1796 107),Z6913,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u121 Z2535 121),Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5308,Z1023,Z1023⟩,⟨Z1957,Z7275,Z1957,Z1957⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 Z320 71),Z4571,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5826,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2136,(R (R Z7746 u28 28) u116 116),Z2136,Z2136⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z519 u43 43),(R Z4864 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),Z6815,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2336,Z3512⟩,⟨⟨(R u7 Z719 7),(R Z5068 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6990 u116 116),Z1828,Z1828⟩,(R u82 Z2605 82),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5497,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z7416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2863⟩,⟨⟨(R u7 Z338 7),Z4679,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z6723,Z1373,Z1373⟩,⟨(R Z2187 u122 122),(R Z7810 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3341⟩,⟨⟨(R Z572 u28 28),(R Z4915 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1730,Z6862,Z1730,Z1730⟩,(R u62 Z2367 62),Z3611⟩,⟨⟨Z758,(R Z5142 u84 84),Z758,Z758⟩,⟨Z1853,(R Z7051 u116 116),Z1853,Z1853⟩,Z2659,Z3858⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4246,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1126 u94 94),Z5693,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z7568 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z370 71),(R (R Z4751 u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6744,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u107 Z2234 107),Z3386⟩,⟨⟨Z652,Z4991,Z652,Z652⟩,⟨Z1758,Z6885,Z1758,Z1758⟩,(R u107 Z2440 107),Z3665⟩,⟨⟨(R u65 Z856 65),(R Z5183 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z7104,Z1894,Z1894⟩,Z2686,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5212,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1909,Z7145,Z1909,Z1909⟩,(R Z2743 u61 61)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4338,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5703,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2032 48),(R Z7591 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6753,Z1553,Z1553⟩,(R u107 Z2239 107),Z3422⟩,⟨⟨Z663,Z5000,Z663,Z663⟩,⟨Z1763,(R Z6891 u28 28),Z1763,Z1763⟩,(R u48 Z2469 48),Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4026 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5273,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,Z7222,Z1945,Z1945⟩,(R u62 Z2780 62)⟩,⟨⟨Z295,Z4531,Z295,Z295⟩,⟨(R u71 Z1175 71),Z5762,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z7667,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3071⟩,⟨⟨(R u90 Z476 90),(R Z4841 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6784,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R (R Z2294 u76 76) u112 112),Z3456⟩,⟨⟨(R Z699 u94 94),Z5042,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1814,Z6933,Z1814,Z1814⟩,(R u121 Z2547 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u29 29),Z5456,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1965,Z7303,Z1965,Z1965⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z327 71),Z4583,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5858,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2161,(R (R Z7761 u28 28) u116 116),Z2161,Z2161⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z547,(R Z4889 u76 76),Z547,Z547⟩,⟨(R u65 Z1703 65),Z6832,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2346 u125 125),Z3524⟩,⟨⟨(R u71 Z733 71),(R Z5094 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1834,Z7017,Z1834,Z1834⟩,Z2623,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u18 18),Z5658,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1993 7),(R Z7442 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1388 u89 89),(R Z6729 u116 116),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2220 107),(R Z7825 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3357⟩,⟨⟨(R Z625 u29 29),Z4925,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1740,(R Z6867 u116 116),Z1740,Z1740⟩,(R u126 Z2391 126),Z3641⟩,⟨⟨(R Z779 u32 32),(R Z5151 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1865 u116 116),Z7069,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R Z2664 u116 116),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3915,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5250,Z917,Z917⟩,⟨Z1920,(R Z7165 u116 116),Z1920,Z1920⟩,Z2752⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5713,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2048 48),(R (R Z7595 u28 28) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),(R Z4772 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6757,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,(R u48 Z2253 48),Z3428⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨(R Z1787 u43 43),Z6895,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u48 Z2478 48) u64 64),Z3694⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4041 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5288,Z969,Z969⟩,⟨Z1950,(R Z7250 u28 28),Z1950,Z1950⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z306 7),Z4537,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),Z5774,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z488 u76 76),(R Z4847 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),Z6790,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2318 u61 61),Z3498⟩,⟨⟨(R Z704 u94 94),Z5052,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1821,Z6960,Z1821,Z1821⟩,Z2556,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4130 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1058 93),Z5467,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1972,Z7373,Z1972,Z1972⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z6049,Z1355,Z1355⟩,⟨Z2173,Z7777,Z2173,Z2173⟩,Z3319⟩,⟨⟨Z553,(R Z4899 u76 76),Z553,Z553⟩,⟨Z1714,(R (R Z6846 u28 28) u116 116),Z1714,Z1714⟩,(R u62 Z2354 62),Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5128 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1838,(R Z7032 u116 116),Z1838,Z1838⟩,Z2637,Z3823⟩⟩,⟨⟨⟨Z162,Z4210,Z162,Z162⟩,⟨(R u82 Z1108 82),Z5667,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2007 71),Z7454,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4715,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1393 u89 89),Z6735,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u107 Z2224 107),(R Z7838 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3375⟩,⟨⟨(R u93 Z631 93),Z4931,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1749,Z6874,Z1749,Z1749⟩,Z2401,Z3647⟩,⟨⟨Z811,(R Z5166 u84 84),Z811,Z811⟩,⟨(R Z1869 u116 116),Z7075,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2670,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3979 u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z5260,Z926,Z926⟩,⟨Z1925,(R Z7192 u28 28),Z1925,Z1925⟩,Z2761⟩,⟨⟨Z267,Z4482,Z267,Z267⟩,⟨(R u71 Z1161 71),Z5728,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2068 120),Z7613,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨(R u96 Z1585 96),(R Z6762 u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2258,Z3441⟩,⟨⟨Z682,Z5015,Z682,Z682⟩,⟨(R Z1791 u43 43),(R Z6899 u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2509 57),Z3710⟩⟩,⟨⟨⟨Z35,(R Z4050 u84 84),Z35,Z35⟩,⟨Z989,Z5301,Z989,Z989⟩,⟨Z1954,(R Z7270 u116 116),Z1954,Z1954⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 Z317 7),Z4547,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),Z5784,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7716 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z515 u43 43),(R Z4857 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u1 Z1675 1),Z6811,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2325,Z3505⟩,⟨⟨(R u7 Z713 7),(R Z5063 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z6969 u116 116),Z1825,Z1825⟩,(R Z2584 u18 18),Z3778⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4150 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u93 Z1067 93),Z5484,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1976,(R Z7393 u116 116),Z1976,Z1976⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z6716,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u122 122),Z7800,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3328⟩,⟨⟨Z561,(R Z4910 u84 84),Z561,Z561⟩,⟨Z1724,Z6858,Z1724,Z1724⟩,(R u62 (R u48 Z2362 48) 62),Z3572⟩,⟨⟨(R u71 Z749 71),(R Z5136 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1848,Z7048,Z1848,Z1848⟩,Z2656,Z3833⟩⟩,⟨⟨⟨Z166,Z4232,Z166,Z166⟩,⟨(R u82 Z1115 82),Z5682,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2016 71),(R Z7472 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z367 71),(R Z4743 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6741,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u107 Z2230 107),Z3382⟩,⟨⟨(R u93 Z641 93),Z4954,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1754,(R Z6881 u116 116),Z1754,Z1754⟩,(R u63 (R u48 Z2411 48) 63),Z3658⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5178 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1876,Z7096,Z1876,Z1876⟩,Z2680,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5266,Z940,Z940⟩,⟨Z1937,(R Z7200 u116 116),Z1937,Z1937⟩,(R Z2769 u125 125)⟩,⟨⟨Z289,Z4498,Z289,Z289⟩,⟨(R u71 Z1169 71),Z5741,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),(R Z7625 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z464 u26 26),(R Z4805 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1638 96),(R Z6777 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2262,Z3449⟩,⟨⟨Z689,Z5030,Z689,Z689⟩,⟨Z1797,Z6924,Z1797,Z1797⟩,(R u121 Z2538 121),Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4082,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z5443,Z1027,Z1027⟩,⟨Z1960,(R Z7276 u116 116),Z1960,Z1960⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z321 71),Z4573,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),Z5828,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,(R Z7749 u28 28),Z2145,Z2145⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u107 Z532 107),(R Z4866 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1695 65),(R Z6816 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2339,Z3515⟩,⟨⟨(R u7 Z720 7),(R Z5069 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1829,(R Z6996 u28 28),Z1829,Z1829⟩,(R (R Z2607 u116 116) u122 122),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,Z5501,Z1084,Z1084⟩,⟨(R u7 Z1986 7),Z7420,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,Z6724,Z1375,Z1375⟩,⟨(R Z2188 u122 122),(R Z7813 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3351⟩,⟨⟨Z599,(R Z4916 u84 84),Z599,Z599⟩,⟨Z1731,Z6863,Z1731,Z1731⟩,(R u62 Z2368 62),Z3613⟩,⟨⟨(R u48 Z762 48),(R Z5143 u84 84),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1855,Z7053,Z1855,Z1855⟩,(R Z2660 u116 116),Z3859⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4247,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,Z5694,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z7578 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z386,(R (R Z4756 u76 76) u84 84),Z386,Z386⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6745,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u107 Z2235 107),Z3388⟩,⟨⟨Z653,Z4992,Z653,Z653⟩,⟨Z1759,Z6886,Z1759,Z1759⟩,(R (R Z2451 u112 112) u127 127),Z3670⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5185 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1897,(R Z7105 u116 116),Z1897,Z1897⟩,Z2719,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3895 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z909 82),Z5214,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1911,(R Z7150 u116 116),Z1911,Z1911⟩,(R Z2744 u61 61)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4347,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5709,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2035 48),(R Z7592 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z4763 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1571 63),(R Z6754 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u107 Z2240 107),Z3424⟩,⟨⟨Z674,Z5002,Z674,Z674⟩,⟨Z1764,Z6892,Z1764,Z1764⟩,(R u48 Z2472 48),Z3689⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4030 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z5275,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1946,Z7223,Z1946,Z1946⟩,(R u62 Z2781 62)⟩,⟨⟨Z296,Z4532,Z296,Z296⟩,⟨Z1182,Z5763,Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z7668,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u90 Z483 90),(R Z4843 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6785,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2295,Z3458⟩,⟨⟨(R Z701 u94 94),Z5043,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1818,Z6938,Z1818,Z1818⟩,(R u121 Z2548 121),Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4114,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1049 u29 29),Z5458,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1966,(R Z7305 u116 116),Z1966,Z1966⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z328 71),Z4627,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5864,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2162,(R (R Z7766 u28 28) u116 116),Z2162,Z2162⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z548,(R Z4892 u76 76),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z6840 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2347 u125 125),Z3531⟩,⟨⟨(R u71 Z736 71),(R Z5096 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1835,(R Z7020 u116 116),Z1835,Z1835⟩,Z2632,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u18 18),Z5659,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1995 7),(R Z7446 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4703,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u89 89),Z6731,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2221 107),Z7827,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3359⟩,⟨⟨Z626,Z4926,Z626,Z626⟩,⟨Z1741,Z6869,Z1741,Z1741⟩,(R u126 Z2393 126),Z3642⟩,⟨⟨(R u96 Z787 96),(R Z5152 u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1866,Z7071,Z1866,Z1866⟩,Z2665,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3955,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,Z5252,Z919,Z919⟩,⟨Z1921,(R Z7168 u116 116),Z1921,Z1921⟩,Z2755⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4363,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5715,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z7596 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z428 65),(R Z4773 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6759,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,(R u48 Z2254 48),Z3430⟩,⟨⟨Z678,Z5008,Z678,Z678⟩,⟨Z1788,Z6896,Z1788,Z1788⟩,(R (R u48 Z2479 48) u64 64),Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4042 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z5290,Z976,Z976⟩,⟨Z1951,(R Z7253 u28 28),Z1951,Z1951⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u7 Z314 7),Z4539,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5775,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z7698,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z493,(R Z4849 u76 76),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z6791 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2319 u61 61),Z3500⟩,⟨⟨Z705,(R Z5058 u84 84),Z705,Z705⟩,⟨Z1822,(R Z6961 u28 28),Z1822,Z1822⟩,Z2560,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),Z5469,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1973,(R Z7375 u116 116),Z1973,Z1973⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z332 71),Z4634,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z6409 u28 28),Z1358,Z1358⟩,⟨Z2175,(R Z7780 u116 116),Z2175,Z2175⟩,Z3321⟩,⟨⟨Z555,(R Z4904 u84 84),Z555,Z555⟩,⟨Z1717,Z6849,Z1717,Z1717⟩,(R u62 Z2356 62),Z3546⟩,⟨⟨(R u71 Z745 71),(R Z5132 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1844,Z7038,Z1844,Z1844⟩,Z2651,Z3824⟩⟩,⟨⟨⟨Z163,Z4211,Z163,Z163⟩,⟨(R u82 Z1109 82),Z5668,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2010 71),Z7461,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z4733 u76 76) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6737,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u107 Z2225 107),(R Z7844 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3376⟩,⟨⟨Z632,Z4932,Z632,Z632⟩,⟨Z1750,(R Z6876 u116 116),Z1750,Z1750⟩,(R u48 Z2403 48),Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5167 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u116 116),Z7078,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2674,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3980 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z5262,Z928,Z928⟩,⟨Z1928,Z7195,Z1928,Z1928⟩,Z2764⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R u71 Z1163 71),Z5730,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z7614,Z2069,Z2069⟩,(R u57 Z3033 57)⟩,⟨⟨Z453,(R Z4782 u76 76),Z453,Z453⟩,⟨(R u93 Z1590 93),Z6764,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u48 Z2259 48),Z3443⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1792,Z6900,Z1792,Z1792⟩,(R u57 Z2512 57),Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4052 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u18 18) u28 28),Z5303,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1955,Z7273,Z1955,Z1955⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨(R u71 Z318 71),Z4558,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5823,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 Z2126 121),(R Z7728 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z517 u43 43),(R Z4862 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1689 65),Z6813,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2330,Z3506⟩,⟨⟨(R u7 Z714 7),(R Z5065 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1826,Z6978,Z1826,Z1826⟩,(R Z2585 u18 18),Z3780⟩⟩,⟨⟨⟨Z88,(R Z4158 u84 84),Z88,Z88⟩,⟨Z1072,Z5486,Z1072,Z1072⟩,⟨Z1977,Z7412,Z1977,Z1977⟩,(R u120 Z2857 120)⟩,⟨⟨(R u7 Z336 7),Z4674,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z6718,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2185 u122 122),(R Z7801 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3337⟩,⟨⟨Z564,(R Z4911 u84 84),Z564,Z564⟩,⟨Z1726,Z6859,Z1726,Z1726⟩,(R u62 (R u48 Z2364 48) 62),Z3579⟩,⟨⟨(R u71 Z751 71),(R Z5138 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1849,Z7049,Z1849,Z1849⟩,Z2657,Z3837⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4235,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,Z5683,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z7484 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z368 71),(R Z4745 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1487 93),Z6742,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u107 Z2232 107),Z3384⟩,⟨⟨(R u93 Z644 93),Z4960,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1755,(R Z6883 u116 116),Z1755,Z1755⟩,(R u63 Z2415 63),Z3661⟩,⟨⟨(R u65 Z849 65),(R Z5179 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z7097 u28 28),Z1879,Z1879⟩,Z2681,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4006 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5269,Z941,Z941⟩,⟨Z1939,(R Z7217 u28 28),Z1939,Z1939⟩,(R Z2770 u125 125)⟩,⟨⟨Z291,Z4505,Z291,Z291⟩,⟨(R u71 Z1171 71),Z5743,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z7628 u116 116),Z2083,Z2083⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z465 u26 26),(R Z4811 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u96 Z1640 96),Z6780,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u107 Z2270 107),Z3451⟩,⟨⟨Z691,Z5031,Z691,Z691⟩,⟨(R u107 Z1799 107),Z6925,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2541 121),Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,Z5448,Z1030,Z1030⟩,⟨Z1961,(R Z7285 u116 116),Z1961,Z1961⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z322 71),Z4574,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5830,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2151,(R Z7750 u28 28),Z2151,Z2151⟩,(R u126 Z3207 126)⟩,⟨⟨(R u107 Z535 107),(R Z4877 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1698 65),Z6822,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2342 u125 125),Z3517⟩,⟨⟨(R u7 Z722 7),(R Z5071 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z7005,Z1830,Z1830⟩,Z2613,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1090,Z5504,Z1090,Z1090⟩,⟨(R u7 Z1987 7),(R Z7421 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z6725,Z1376,Z1376⟩,⟨(R u107 Z2216 107),(R Z7815 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3352⟩,⟨⟨Z603,(R Z4917 u84 84),Z603,Z603⟩,⟨Z1732,Z6864,Z1732,Z1732⟩,(R u126 Z2380 126),Z3620⟩,⟨⟨(R u48 Z765 48),(R Z5144 u84 84),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1857,Z7060,Z1857,Z1857⟩,(R Z2661 u116 116),Z3860⟩⟩,⟨⟨⟨Z194,Z4322,Z194,Z194⟩,⟨(R u7 Z1132 7),Z5696,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z7588 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R Z4757 u76 76) u84 84),Z387,Z387⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z6746 u116 116),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u107 Z2236 107),Z3390⟩,⟨⟨Z654,Z4994,Z654,Z654⟩,⟨Z1760,Z6888,Z1760,Z1760⟩,(R u48 Z2459 48),Z3672⟩,⟨⟨(R u82 Z897 82),(R Z5188 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1899,(R Z7126 u116 116),Z1899,Z1899⟩,Z2735,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5216,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1914,Z7153,Z1914,Z1914⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4350,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5711,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2041 48),(R Z7593 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z4764 u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1572 63),Z6755,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u107 Z2241 107),Z3425⟩,⟨⟨Z675,Z5004,Z675,Z675⟩,⟨Z1765,Z6893,Z1765,Z1765⟩,(R (R u48 Z2475 48) u64 64),Z3690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4031 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z5286,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1948,Z7224,Z1948,Z1948⟩,(R u62 Z2789 62)⟩,⟨⟨Z298,Z4534,Z298,Z298⟩,⟨Z1194,Z5764,Z1194,Z1194⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7675,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u90 Z485 90),(R Z4844 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6786,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2310,Z3471⟩,⟨⟨(R Z702 u94 94),Z5045,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1819,Z6939,Z1819,Z1819⟩,(R u121 Z2550 121),Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),Z5460,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1969,(R Z7322 u28 28),Z1969,Z1969⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z329 71),Z4628,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5953,Z1341,Z1341⟩,⟨Z2164,Z7769,Z2164,Z2164⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R Z4894 u76 76),Z550,Z550⟩,⟨Z1706,(R Z6841 u28 28),Z1706,Z1706⟩,Z2348,Z3533⟩,⟨⟨(R u71 Z739 71),(R Z5097 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1836,Z7023,Z1836,Z1836⟩,Z2634,Z3806⟩⟩,⟨⟨⟨Z141,Z4206,Z141,Z141⟩,⟨(R u82 Z1103 82),Z5664,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1996 7),(R Z7449 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 (R Z2927 u116 116) 120)⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u89 89),Z6732,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u107 Z2222 107),(R Z7828 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3372⟩,⟨⟨(R u93 Z628 93),Z4927,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1744,Z6870,Z1744,Z1744⟩,(R u126 Z2394 126),Z3644⟩,⟨⟨(R u96 Z798 96),(R Z5153 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1867 u116 116),Z7073,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2668,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,Z5253,Z922,Z922⟩,⟨Z1923,Z7189,Z1923,Z1923⟩,Z2757⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨(R u7 Z1149 7),Z5726,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),Z7605,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z431 65),(R Z4774 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6760,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R u48 Z2255 48),Z3434⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨(R Z1789 u43 43),Z6897,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R u48 Z2480 48) u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4043 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z5298,Z977,Z977⟩,⟨Z1952,(R (R Z7255 u28 28) u116 116),Z1952,Z1952⟩,(R u126 Z2803 126)⟩,⟨⟨(R u7 Z315 7),Z4540,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5777,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7712,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z499,(R Z4853 u76 76),Z499,Z499⟩,⟨(R u1 Z1672 1),(R Z6808 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2320 u61 61),Z3501⟩,⟨⟨(R u7 Z707 7),(R Z5061 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z6964,Z1823,Z1823⟩,Z2581,Z3775⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4145 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1062,Z5471,Z1062,Z1062⟩,⟨Z1974,Z7378,Z1974,Z1974⟩,(R u120 Z2852 120)⟩,⟨⟨(R u71 Z333 71),Z4642,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,Z6713,Z1361,Z1361⟩,⟨Z2177,Z7798,Z2177,Z2177⟩,Z3322⟩,⟨⟨Z557,(R Z4906 u84 84),Z557,Z557⟩,⟨Z1718,Z6856,Z1718,Z1718⟩,(R u62 Z2358 62),Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5133 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1845,Z7042,Z1845,Z1845⟩,Z2652,Z3825⟩⟩,⟨⟨⟨Z164,Z4212,Z164,Z164⟩,⟨Z1112,Z5670,Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z7466 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),(R Z4739 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1424 90),(R Z6738 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2226 107),(R Z7849 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3378⟩,⟨⟨(R u93 Z635 93),Z4933,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1752,Z6878,Z1752,Z1752⟩,(R u63 (R u48 Z2404 48) 63),Z3651⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5168 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1871,Z7079,Z1871,Z1871⟩,Z2675,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5263,Z935,Z935⟩,⟨Z1931,Z7198,Z1931,Z1931⟩,(R Z2766 u125 125)⟩,⟨⟨Z269,Z4494,Z269,Z269⟩,⟨(R u71 Z1165 71),Z5738,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),Z7615,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z461 u26 26),(R Z4802 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u93 Z1591 93),Z6772,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u48 Z2260 48),Z3445⟩,⟨⟨Z685,Z5017,Z685,Z685⟩,⟨(R u107 Z1793 107),Z6904,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u57 Z2518 57),Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z5305,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1956,Z7274,Z1956,Z1956⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1222 96),Z5824,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2128 121),(R Z7741 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z518 u43 43),(R Z4863 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),Z6814,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2332,Z3509⟩,⟨⟨(R u7 Z716 7),(R Z5067 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R Z6980 u116 116),Z1827,Z1827⟩,(R Z2586 u18 18),Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4165 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5494,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z7413 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u7 Z337 7),Z4675,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z6720,Z1372,Z1372⟩,⟨(R Z2186 u122 122),Z7804,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3339⟩,⟨⟨(R Z569 u28 28),(R Z4913 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1729,(R Z6861 u116 116),Z1729,Z1729⟩,(R u62 Z2365 62),Z3609⟩,⟨⟨Z754,(R Z5140 u84 84),Z754,Z754⟩,⟨Z1851,Z7050,Z1851,Z1851⟩,Z2658,Z3854⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4240,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u82 Z1121 82),Z5685,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2019 71),(R Z7488 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),(R Z4749 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6743,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u107 Z2233 107),Z3385⟩,⟨⟨Z647,Z4964,Z647,Z647⟩,⟨Z1757,Z6884,Z1757,Z1757⟩,(R u107 Z2438 107),Z3663⟩,⟨⟨(R u65 Z853 65),(R Z5181 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z7102,Z1893,Z1893⟩,Z2682,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z5271,Z942,Z942⟩,⟨Z1940,Z7219,Z1940,Z1940⟩,Z2772⟩,⟨⟨Z293,Z4506,Z293,Z293⟩,⟨(R u71 Z1172 71),Z5745,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z7636,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z472 90),(R Z4838 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u96 Z1649 96),Z6782,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u107 Z2271 107),Z3452⟩,⟨⟨Z693,Z5032,Z693,Z693⟩,⟨(R u107 Z1802 107),Z6926,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z2542 121),Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),Z5449,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1962,Z7299,Z1962,Z1962⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z324 71),Z4575,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),Z5833,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2157,(R (R Z7752 u28 28) u116 116),Z2157,Z2157⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u107 Z538 107),(R Z4879 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1700 65),(R Z6829 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2344 u125 125),Z3519⟩,⟨⟨(R u7 Z723 7),(R Z5090 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z7009,Z1831,Z1831⟩,Z2619,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,Z5653,Z1092,Z1092⟩,⟨(R u7 Z1990 7),Z7430,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z341 7),Z4695,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z6726,Z1384,Z1384⟩,⟨(R u107 Z2217 107),(R Z7821 u116 116),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3353⟩,⟨⟨(R Z620 u29 29),(R Z4919 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1734,Z6865,Z1734,Z1734⟩,(R u126 Z2382 126),Z3632⟩,⟨⟨(R u48 Z771 48),(R Z5146 u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1859,Z7061,Z1859,Z1859⟩,(R Z2662 u116 116),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4326,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5698,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z7589 u28 28),Z2024,Z2024⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4758 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6749,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,(R u107 Z2237 107),Z3412⟩,⟨⟨Z657,Z4996,Z657,Z657⟩,⟨Z1761,Z6889,Z1761,Z1761⟩,(R u48 Z2461 48),Z3674⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5210,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1902,(R Z7130 u28 28),Z1902,Z1902⟩,(R Z2740 u61 61),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29616 ok29616)
