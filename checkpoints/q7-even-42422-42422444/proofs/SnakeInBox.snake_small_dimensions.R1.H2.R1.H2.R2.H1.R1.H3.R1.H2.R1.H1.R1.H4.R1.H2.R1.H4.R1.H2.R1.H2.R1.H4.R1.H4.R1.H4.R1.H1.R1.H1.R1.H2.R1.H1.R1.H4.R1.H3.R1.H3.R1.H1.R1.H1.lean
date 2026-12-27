import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35085 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 111061815083046) (lf 90117)) (node (lf 10671579287) (lf 1053968765702455398) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 9150639005135377612858) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430972003) (lf 828753600028393480) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 900799099506311300) (lf 3424613) (lf 108863999836230) (lf 900799099506311300)) (node (lf 26940786663433) (lf 119857237147676) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044953874296258756) (lf 9150611997831264501844) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915977) (lf 7453232280287582666764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 94567328481320) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082866342) (lf 15704342568) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 828753600967917590) (lf 2023603) (lf 2023603))) (node (node (lf 12416458889) (lf 1053944576715079738) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1130534361642156102) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 8560081971703559094304) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3391803) (lf 7305703380186586021930) (lf 1138823)) (node (lf 864779649745649808) (lf 6862963500321660567580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 8412679173491640680512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 127558718357668) (lf 882806691161735176) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 9731940485) (lf 3359091) (lf 111063828348996) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 963864884028997672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772377291) (lf 8486529214475047567450) (lf 15772377291) (lf 15772377291)) (node (lf 13355929156955920744490) (lf 7453376395475658784780) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 46731190509573) (lf 128649974317063) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 7822257251347178405932) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 137999044706330) (lf 119311307415701) (lf 119311307415701)) (node (lf 974951) (lf 127553416003606) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 981894678989979720) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 8634040096878999814198) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 8190984947447971807240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 999887084515360800) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1071957878195994672) (lf 1409392645)) (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 8412670170690432434248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288199) (lf 882780299124572168) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302673) (lf 3391869) (lf 122060286967896) (lf 1302673)) (node (lf 26941055131685) (lf 981886979388424232) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1130484879457419272) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 7305658332095684329492) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525670533) (lf 1026915279751708683) (lf 117108525670533) (lf 117108525670533)) (node (lf 12013838485) (lf 7822320301741961707564) (lf 12013838485) (lf 12013838485)) (node (lf 119311441748167) (lf 1130496976098770982) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988264583256) (lf 828753601236353050) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618172539877081226) (lf 1117009265149542484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027619828400288) (lf 7896071256936496496698) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832803997) (lf 5903633718300100444168) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 792723699739787300) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3490133) (lf 1071953475720052784) (lf 73735)) (node (lf 56628540153895) (lf 9150449837458353291292) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 9150611991234194735176) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 7305586270103599759372) (lf 1908841) (lf 1908841))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 1044943972181082182) (lf 3288473613)) (node (lf 96768634470540) (lf 1117002666804314152) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 17248886961) (lf 8560181044298291658772) (lf 17248886961) (lf 17248886961))) (node (node (lf 10805764245) (lf 1035927978913873974) (lf 10805764245) (lf 10805764245)) (node (lf 101717107859607) (lf 8634058105779951190060) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 2056376) (lf 48934106603593) (lf 48934106603593)) (node (lf 892989) (lf 7305793443383040573466) (lf 892989) (lf 892989))) (node (node (lf 121506572181645) (lf 15301927012) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 8634031091878768312378) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (node (lf 3211553) (lf 8781415882289246978086) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3440941) (lf 7305793449980110340134) (lf 286727)) (node (lf 1318945) (lf 774704900767809564) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 109964048269376) (lf 15369543813) (lf 15369543813)) (node (lf 107598678076773038304280644) (lf 7969741112153366380552) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 352267) (lf 3359079) (lf 1071965575314260038) (lf 352267)) (node (lf 57727649128485) (lf 9150566931048665137180) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874296258696) (lf 8412697199984778100822) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016073) (lf 7453250294686092181516) (lf 16712016073) (lf 16712016073))) (node (node (lf 10134659219) (lf 109960223064104) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972369477) (lf 1130514567211335702) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 8560036930209727168534) (lf 1859795) (lf 1859795))) (node (node (lf 972865490509791368) (lf 954868683447631936) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 138004682096720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 101165807829024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1071957877793341482) (lf 1204363)) (node (lf 2886000675) (lf 7895981168451274506268) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 8486484164185122619456) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 972878683709308936) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988677) (lf 3539315) (lf 13288210502) (lf 11610988677)) (node (lf 102815948431523) (lf 1053936877918584872) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 9150621008329054142554) (lf 13624713357) (lf 13624713357)) (node (lf 1126030764498763978) (lf 999876089399083020) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 10537312403) (lf 819749693805658123) (lf 10537312403) (lf 10537312403)) (node (lf 3959840803) (lf 8412553061706957799468) (lf 3959840803) (lf 3959840803)) (node (lf 990909030104334484) (lf 1130496975696117792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798647) (lf 891795194960723990) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 1026930675532202056) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 8486484158687564480566) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 5903624711100845686792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 127555160834096) (lf 4630814725)) (node (lf 125905692565667) (lf 102265050841116) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433739) (lf 3506557) (lf 891820483728162884) (lf 1433739)) (node (lf 59926403964941) (lf 954868679756480552) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 1130493675550572552) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 792714903646765076) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856606773254) (lf 1053936880133685292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167016476820) (lf 9150485875051465343020) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441649815) (lf 1044926380867649574) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185305) (lf 7305676349792728727578) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129505521691) (lf 14362435670) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033746499) (lf 8486367067296275890234) (lf 5033746499) (lf 5033746499)) (node (lf 6376087631) (lf 82472499068936) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 101166076264484) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3227993) (lf 13289062470) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 109961632350236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 117661971955796) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 84671790792716) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957257) (lf 864776899690758172) (lf 8781623065464292442182) (lf 5435957257)) (node (lf 3288719403) (lf 1035944469373550632) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1130494775330652172) (lf 5704933395) (lf 5704933395)) (node (lf 17181819056) (lf 999880487445594132) (lf 17181819056) (lf 17181819056))) (node (node (lf 10805764233) (lf 864793392365174842) (lf 10805764233) (lf 10805764233)) (node (lf 1107986675685277862) (lf 128654404042796) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1549304248486510664) (lf 13556949066) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056413) (lf 8781541976481743814682) (lf 2056413) (lf 2056413))) (node (node (lf 990878240020267148) (lf 15436144742) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 9150548933142830039098) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 8191075019440519381000) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 792724799251415078) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 8560181054193896308774) (lf 286739)) (node (lf 1297054836638056464) (lf 900805692213231644) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 47833655337027) (lf 9150485886046581620800) (lf 47833655337027) (lf 47833655337027)) (node (lf 107598678076773038304034852) (lf 828755799051681800) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1400971) (lf 3391851) (lf 127555697705040) (lf 1400971)) (node (lf 10920940888539839889416) (lf 136349911810076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12175328513094792527882) (lf 136353804124246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030211084331) (lf 8560081960708442816524) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10403111059) (lf 117657073008680) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 1130494776270176282) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 101165136740374) (lf 991349) (lf 991349))) (node (node (lf 972878685320413320) (lf 1026926277485690944) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11584825526706189451290) (lf 7896107283534492270646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 50033349713947) (lf 5534653800828964536328) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 118757993938976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3440961) (lf 130853293113386) (lf 1597587)) (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 127008023060679) (lf 126456722931776) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 108860778528776) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385035) (lf 3424633) (lf 13556645962) (lf 385035)) (node (lf 129205167055019) (lf 981884780365135912) (lf 129205167055019) (lf 129205167055019)) (node (lf 13557596300) (lf 136354743648356) (lf 13557596300) (lf 13557596300)) (node (lf 9224444022773874507946) (lf 84672327663636) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 117108525670547) (lf 900814488306286603) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 7379562415175108132908) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1130514567882424352) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 972859988790345750) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008776339) (lf 1117002667811340360) (lf 102815008776339) (lf 102815008776339)) (node (lf 175926223011872) (lf 126456051843126) (lf 175926223011872) (lf 175926223011872)) (node (lf 6241869909) (lf 81372987424776) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7969741127546529169444) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 7969885249331675054128) (lf 13221568645)) (node (lf 125905692565637) (lf 7379562406379015110684) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 9150548940839411433544) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 8191327221019652587528) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 3408255) (lf 972885277557784644) (lf 1695879)) (node (lf 90673421238057828838834188) (lf 1053947873035026472) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 999900282278887444) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 963870384875814966) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 8486457131592242069548) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1130514568553513002) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315055288) (lf 7305703371390492999706) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280084) (lf 1053959969877868630) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713411) (lf 8043681238323460374586) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7969669054559328321544) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 118758262374436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3490139) (lf 14899675230) (lf 1122313)) (node (lf 819750800901554310) (lf 9150485866255372320796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 8412697198885266473044) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738601) (lf 87970325725196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9731940489) (lf 10470088732) (lf 8560262138778398425162) (lf 9731940489)) (node (lf 7449468971) (lf 1053959967663112232) (lf 7449468971) (lf 7449468971)) (node (lf 102157552558725185994768402) (lf 1130514566540247052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974899) (lf 84672461881366) (lf 974899) (lf 974899))) (node (node (lf 14563860617) (lf 12482723847) (lf 14563860617) (lf 14563860617)) (node (lf 1107986125593821334) (lf 9150620983040286703660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043081) (lf 16846143582) (lf 136903762043081) (lf 136903762043081)) (node (lf 25636552814) (lf 6494001599448057430048) (lf 25636552814) (lf 25636552814))) (node (node (lf 2214846487) (lf 15704342539) (lf 2214846487) (lf 2214846487)) (node (lf 13490495683) (lf 8634058113476532584506) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 6493992579054663139336) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1044926379995037734) (lf 1138821)) (node (lf 12953329823) (lf 10469310492) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 8486457142587358347328) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 7305703361494888349704) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 1071975470918910040) (lf 9887580933094851559428)) (node (lf 58827831877675) (lf 837764092583575592) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698537163) (lf 125358956118106) (lf 14698537163) (lf 14698537163)) (node (lf 58830516477995) (lf 108861046964236) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 327691) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 8412535047308448284716) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 16845586458) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991351) (lf 111060741341206) (lf 991351) (lf 991351))) (node (node (lf 50029725442067) (lf 1116998270033264704) (lf 50029725442067) (lf 50029725442067)) (node (lf 137451504287898) (lf 8412670160794827784246) (lf 137451504287898) (lf 137451504287898)) (node (lf 12765561280206010400794) (lf 6493884492663606050824) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 7969885240535582031904) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1044928579018293290) (lf 872488965)) (node (lf 15235080355) (lf 8043600157037493141532) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 9150611986836148224064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608643239) (lf 122054918258696) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647215) (lf 3539321) (lf 130855440597066) (lf 647215)) (node (lf 8633913991695816810634) (lf 1116992771199516712) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 9150639028225121796196) (lf 1695823) (lf 1695823)) (node (lf 1639370194860933164) (lf 720657309608706068) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220741) (lf 11543085063) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 8412580083304722071596) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1130500274499485732) (lf 52232641372183) (lf 52232641372183)) (node (lf 1117028512710705334) (lf 87971265249306) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6862900449933387776138) (lf 14228217940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115221553312) (lf 9150620988537844842550) (lf 106115221553312) (lf 106115221553312)) (node (lf 14832853205) (lf 666607517010395144) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 8560054952304818077732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 909823887121399856) (lf 11074183301)) (node (lf 30239321546787) (lf 105563585773596) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 126457259802696) (lf 48933703852101) (lf 48933703852101)) (node (lf 8781695141208057757862) (lf 7305577262904345001996) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 8560199086184591867974) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 13422362664) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 137997836746760) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 882786896194338836) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429905047) (lf 12214951990) (lf 14429905047) (lf 14429905047)) (node (lf 1396180759362289686) (lf 117659287601196) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076770979996205891734) (lf 16845766704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 1044936278955327514) (lf 2056411) (lf 2056411))) (node (node (lf 86322065875085) (lf 1026940568519524363) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 9150485882748046737466) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982622) (lf 84671522357256) (lf 122610177982622) (lf 122610177982622)) (node (lf 3440925) (lf 972867685371740196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 107764488208452) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 8043744272225569259548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 126458065109076) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835916005) (lf 90169349013516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456905) (lf 1035913685531148316) (lf 1071975465952673872) (lf 11879456905)) (node (lf 16040468655) (lf 1053962166686400552) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 16845537300) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 87970996813846) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14563942549) (lf 1026922976333217803) (lf 14563942549) (lf 14563942549)) (node (lf 12953526455) (lf 7822257256844736544822) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 1130514570432561222) (lf 14564368585) (lf 14564368585)) (node (lf 17249018049) (lf 7305703374689027883040) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 16644137080) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 128655343566906) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 7969732104954111623176) (lf 15504007331) (lf 15504007331)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 11140726822) (lf 155653)) (node (lf 14966579355) (lf 1053968765970890854) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 7822320312737077985344) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139264581) (lf 91268592222216) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1138699) (lf 3457381) (lf 972886383511928902) (lf 1138699)) (node (lf 57727649128487) (lf 8412697168098940895260) (lf 57727649128487) (lf 57727649128487)) (node (lf 972888033719779464) (lf 9150621005030519259220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016101) (lf 747674509326467084) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 102258474024971) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 16643981352) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 91269531746326) (lf 2056419) (lf 2056419))) (node (node (lf 14564139169) (lf 1116994971498381370) (lf 14564139169) (lf 14564139169)) (node (lf 2039993) (lf 7822284278442500816950) (lf 2039993) (lf 2039993)) (node (lf 52233044189259) (lf 1130525565817438282) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3440955) (lf 8560081977201117233194) (lf 1204359)) (node (lf 1335331) (lf 7084324429206577840156) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8486466149786613104704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3391859) (lf 118760409858116) (lf 10537279629)) (node (lf 90068884532267569981440010) (lf 981879282806915112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 8634103167064992415834) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164155175485482) (lf 891789697402585100) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1243008891726479364) (lf 128649974317067) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959873587) (lf 7896044227642150830124) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1130534358689366042) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 7305793441184017317910) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 981894679258415176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 9150548930943806783542) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 8559919828922833928200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 1044923081460154400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 108863462883376) (lf 2483134469)) (node (lf 55528357437477) (lf 7822257242551085383708) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8486457146985404858440) (lf 1646665) (lf 1646665)) (node (lf 135805324288167) (lf 7969876220142187741192) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433745) (lf 3416479) (lf 127557845188696) (lf 1433745)) (node (lf 26941055131661) (lf 12482723880) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 747678907372978196) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295474325) (lf 1026915282369413164) (lf 14295474325) (lf 14295474325)) (node (lf 12416491669) (lf 7896107278036934131756) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419988130267224) (lf 7305658335394219212826) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1286173) (lf 981902375571374166) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8043645209526441345082) (lf 1597507) (lf 1597507)) (node (lf 1810589) (lf 6124994647185017716744) (lf 1810589) (lf 1810589)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3539285) (lf 8191327243009885143088) (lf 188423)) (node (lf 30239724199971) (lf 7822320292945868685340) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 8634112164368642523208) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 675616915288408076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 819740903416971292) (lf 1071965570347958342) (lf 5435957261)) (node (lf 95119165653132) (lf 981901273039798312) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 1130488178260787212) (lf 5839167571) (lf 5839167571)) (node (lf 17181819112) (lf 8781541973183208931348) (lf 17181819112) (lf 17181819112))) (node (node (lf 10134659209) (lf 1035927979182309430) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 9150566939844758159404) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 138002266783818) (lf 66526426882133) (lf 66526426882133)) (node (lf 761917) (lf 882790194729222170) (lf 761917) (lf 761917))) (node (node (lf 720662262378037388) (lf 15301640203) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3244321) (lf 828759099599880230) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 882796791798988838) (lf 155659)) (node (lf 35736342749213) (lf 819740897712603164) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 8412616123096857378880) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 8560036922513145774088) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 614411) (lf 3408231) (lf 111063023091786) (lf 614411)) (node (lf 57727112224777) (lf 125354795368476) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296242312) (lf 8634058128869695373398) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1117020816129425608) (lf 8560054939110678544396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403094675) (lf 109960491499560) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 1117021358502264872) (lf 35737416605713) (lf 35737416605713)) (node (lf 51132995625029) (lf 137998776270870) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 7305703369191469744150) (lf 1859763) (lf 1859763))) (node (node (lf 972878685320429716) (lf 981890281211904064) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1414163272303001642) (lf 8412580088802280210486) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 52232909905995) (lf 1130525566756962392) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326211) (lf 1044936279357980704) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3350935) (lf 111062083518506) (lf 1335435)) (node (lf 3422904355) (lf 8043555121041219354652) (lf 3422904355) (lf 3422904355)) (node (lf 127007083520195) (lf 8634058116775067467840) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611119757) (lf 3252619) (lf 118760544075846) (lf 11611119757)) (node (lf 129204227498147) (lf 1116987273641295912) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832672909) (lf 9150639022727563657306) (lf 14832672909) (lf 14832672909)) (node (lf 1126030764498763946) (lf 1044912086343876620) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1220755) (lf 837764092583575563) (lf 1220755) (lf 1220755)) (node (lf 3959840787) (lf 8486340038001930223660) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573102740) (lf 1130500274231050272) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986667575) (lf 7969885235038023893014) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 1035937874786959432) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 8634058111277509328950) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 6124985639985762959368) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 15369281699) (lf 8412553052910864777244) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8412679177889687191624) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 8560181037701221892104) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695883) (lf 3539325) (lf 7969885260326791331908) (lf 1695883)) (node (lf 26941055082509) (lf 963875879145439272) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130494775062216712) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 12349243412) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256777031044682629126) (lf 1116987274916986924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11946721428) (lf 8043735273822407524396) (lf 11946721428) (lf 11946721428)) (node (lf 118211661586583) (lf 1130500274902138922) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 8191120065332397817882) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 1026938369496236043) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 9150449853951027707962) (lf 5570617411) (lf 5570617411)) (node (lf 6376087583) (lf 7231799291609604079624) (lf 6376087583) (lf 6376087583)) (node (lf 3162395) (lf 1044936279626416164) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3359067) (lf 13557497930) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8412616103305648078876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 8412679184486756958292) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 7305604284502109274124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604689) (lf 900805696709787676) (lf 8781650087062056714310) (lf 3288604689)) (node (lf 3288719399) (lf 1117009263874179112) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130500272888872972) (lf 6107619411) (lf 6107619411)) (node (lf 17181769904) (lf 1044916484390387732) (lf 17181769904) (lf 17181769904))) (node (node (lf 12416458903) (lf 900822189384204346) (lf 12416458903) (lf 12416458903)) (node (lf 1107986675685277846) (lf 136350985551916) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 119311441764553) (lf 16845979722) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105565) (lf 999883785980477466) (lf 2105565) (lf 2105565))) (node (node (lf 990879889489035404) (lf 15435874315) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734143692805) (lf 119859250413626) (lf 46734143692805) (lf 46734143692805)) (node (lf 6913024035) (lf 8560009900915381501960) (lf 6913024035) (lf 6913024035)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 909818389563260966) (lf 548883)) (node (lf 1297071879269629968) (lf 954848888546983964) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56629748359235) (lf 7896161332227578953792) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108474425541) (lf 93467615510536) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 3441003) (lf 130854232637520) (lf 1663115)) (node (lf 10920940892388331913224) (lf 8486529180390187106332) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175328519692063694858) (lf 8486529212276024311894) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 59930565173291) (lf 12349177868) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 12013723795) (lf 119852807553035) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 7822239236948668891180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726248130400632852) (lf 765696606900404250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 999900282413105174) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 1035933476472012864) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 109963377180726) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287955625001034) (lf 5682227753418909384712) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 127554087092256) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3522881) (lf 8560181056392919564330) (lf 1597603)) (node (lf 15235063971) (lf 8633850931400998748188) (lf 15235063971) (lf 15235063971)) (node (lf 127007486173379) (lf 128655746220096) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118569510) (lf 111059801817096) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647179) (lf 3449251) (lf 118760812511306) (lf 647179)) (node (lf 129205167022243) (lf 12214255656) (lf 129205167022243) (lf 129205167022243)) (node (lf 14765605004) (lf 136354877866086) (lf 14765605004) (lf 14765605004)) (node (lf 7315742821) (lf 693635711844433940) (lf 7315742821) (lf 7315742821))) (node (node (lf 14295408787) (lf 900814492802809900) (lf 14295408787) (lf 14295408787)) (node (lf 1466515) (lf 7822284272944942678060) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 137999447359520) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 999881586957221910) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194820755) (lf 963886877550231636) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187618913386528) (lf 128655075131446) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869853) (lf 7231790284410349322248) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 8191246178216592326704) (lf 10000375941)) (node (lf 15369281669) (lf 7822284264148849655836) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 119860189937736) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805189808295) (lf 8560262102494514708488) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433759) (lf 3441023) (lf 1044942872669454404) (lf 1433759)) (node (lf 90673421238059478307602444) (lf 1116998268757737512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 16845438984) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 111060607123476) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 12214255623) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 8634031084182186917932) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 138000118448170) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531562716496056) (lf 12349292570) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85837127663780156267462668) (lf 14630838362) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 109963645616186) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 8559964864919107715080) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326235) (lf 891802891542118436) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134926016521) (lf 3539291) (lf 15570763880) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 8043735265026314502172) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 8486484175180238897236) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731139051561) (lf 7305631306099873546252) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10805715085) (lf 10469212171) (lf 8781623067663315697738) (lf 10805715085)) (node (lf 7449468967) (lf 1117010363385823272) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 137998105182220) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 7305604289999667413014) (lf 811091) (lf 811091))) (node (node (lf 14564139159) (lf 12483354682) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 9150638997438796218412) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 16846225512) (lf 14564384969) (lf 14564384969)) (node (lf 25636552798) (lf 747685504442744864) (lf 25636552798) (lf 25636552798))) (node (node (lf 6375612447) (lf 15704612970) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 9150566947541339553850) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 828752500516749320) (lf 15369789603) (lf 15369789603)) (node (lf 3424553) (lf 891813892429758502) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 8560262118987189125158) (lf 1204357)) (node (lf 10805813393) (lf 1026906483658653724) (lf 10805813393) (lf 10805813393)) (node (lf 47834057990211) (lf 8634031095177303195712) (lf 47834057990211) (lf 47834057990211)) (node (lf 127558718603460) (lf 7969786148149640167432) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 1071978769453793374) (lf 9887652990688889487364)) (node (lf 58827831894059) (lf 864785690750451752) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772278987) (lf 126458467762266) (lf 15772278987) (lf 15772278987)) (node (lf 13355938164705535475786) (lf 111060070252556) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7748434236364146507923) (lf 125351036780555) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8633895976193365557292) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1130511268944838682) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 10066984982) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 954873081225707592) (lf 50031738724379) (lf 50031738724379)) (node (lf 137451504222362) (lf 9150539923744552026166) (lf 137451504222362) (lf 137451504222362)) (node (lf 12765570287405265141786) (lf 828739306377019400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 909815091028377632) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 12349472816) (lf 1409359877)) (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 8634112159970596012096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 127552476479496) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81605370723245044590002182) (lf 3187075) (lf 14496235600) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 864793387331960872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465227) (lf 9150639029324633423974) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 11543830572) (lf 14295408773) (lf 14295408773)) (node (lf 12550824099) (lf 8486367059599694495788) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907479) (lf 16845668388) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 7305631313796454940698) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 1026937269984591883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750441873584) (lf 9150639002936354357302) (lf 140750441873584) (lf 140750441873584)) (node (lf 1810651) (lf 7969660047360073564168) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 972874282441506864) (lf 13221666949)) (node (lf 56627600613411) (lf 8412580074508629049372) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729796874309) (lf 128656283091016) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 666609716033650700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 9060024331) (lf 8781560015069509140550) (lf 1187857)) (node (lf 97318390243469) (lf 1026930672914726952) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 1130522262853320712) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248936169) (lf 7453376399873705295892) (lf 17248936169) (lf 17248936169))) (node (node (lf 118209782145171) (lf 1026920777309929479) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 119858310889516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 1130512369932877872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 111061009776666) (lf 2056379) (lf 2056379))) (node (node (lf 121506572230805) (lf 1026940571136852058) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 7896161328929044070458) (lf 15235342531) (lf 15235342531)) (node (lf 122610177917086) (lf 6051252706886319079432) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490077) (lf 1044925280483409956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 972885284000301124) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 117658213859356) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 128657088397396) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608659657) (lf 738667310071709708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879587985) (lf 1053928084040663068) (lf 1071984262045827152) (lf 11879587985)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1130512368053829652) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 720658409120333846) (lf 2056439) (lf 2056439))) (node (node (lf 12416360585) (lf 1026922978950807610) (lf 12416360585) (lf 12416360585)) (node (lf 136902151184567) (lf 8043618185729653817398) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 138001997496390) (lf 16711885013) (lf 16711885013)) (node (lf 2105537) (lf 792721500716531744) (lf 2105537) (lf 2105537))) (node (node (lf 10805829787) (lf 1035953267949748324) (lf 10805829787) (lf 10805829787)) (node (lf 14295834821) (lf 136351925076026) (lf 14295834821) (lf 14295834821)) (node (lf 15772442819) (lf 8560027915313891016712) (lf 15772442819) (lf 15772442819)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 118758396592166) (lf 286725)) (node (lf 14966579351) (lf 1117019160754192486) (lf 14966579351) (lf 14966579351)) (node (lf 15369674949) (lf 7896107289032050409536) (lf 15369674949) (lf 15369674949)) (node (lf 59930162520133) (lf 7305658325498614562824) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 106507) (lf 3506533) (lf 999907981276201030) (lf 106507)) (node (lf 57727112241161) (lf 8486484144393913319452) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 9150639019429028773972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 828755799320117260) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812127763) (lf 102263909990440) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 1035953265466703912) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 16845553686) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 7305658333195195957270) (lf 2056403) (lf 2056403))) (node (node (lf 14564139145) (lf 900825487650652224) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 7896071254737473241142) (lf 16711688377) (lf 16711688377)) (node (lf 52233044189211) (lf 1130534361910591562) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 12349341728) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3473723) (lf 12349423658) (lf 1335431)) (node (lf 2617548835) (lf 7379472334386467536924) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 119859653066816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 909828288926007304) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11611021453) (lf 3424627) (lf 127556503011396) (lf 11611021453)) (node (lf 102816082665643) (lf 11543085096) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 9150612001129799385178) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 7969885229540465754124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182981046450943836164) (lf 128652189450280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 8043618180232095678508) (lf 3691405347) (lf 3691405347)) (node (lf 990910679573217476) (lf 1130493677161185312) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974903) (lf 882787995705966614) (lf 974903) (lf 974903))) (node (node (lf 85232590957989897477251082) (lf 13422878792) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575917) (lf 119858981978166) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029675210) (lf 8781280757807751200776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 1071944679627030560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 111062486171696) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 7896044218846057807900) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453701) (lf 8634031099575349706824) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608413863) (lf 8560172030501967134728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695889) (lf 3441021) (lf 130856380121176) (lf 1695889)) (node (lf 59926672416811) (lf 1053944574500093992) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989323) (lf 1130488177992351752) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 8560036929110215540756) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408773) (lf 1035922481355735084) (lf 14295408773) (lf 14295408773)) (node (lf 12349489316) (lf 109962706092076) (lf 12349489316) (lf 12349489316)) (node (lf 135804653084887) (lf 1130512369261789222) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956300009) (lf 828755800259641370) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143888236565) (lf 14362402902) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 105565599039546) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 6493929528659879837704) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8560081973902582349860) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3359063) (lf 8781623053369664536624) (lf 319495)) (node (lf 56628540203047) (lf 7896107269240841109532) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 9150620998433449492552) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 6272586616372495335436) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731785) (lf 837755296490422283) (lf 8191327255104513048646) (lf 2214731785)) (node (lf 96768634421388) (lf 14227767336) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 1130491476795719692) (lf 6107603027) (lf 6107603027)) (node (lf 140753462165680) (lf 909808493958610964) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 12416376981) (lf 1053942375476805643) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 125355869110316) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 16845930564) (lf 66526426882121) (lf 66526426882121)) (node (lf 1711431637323710524) (lf 7453376403172240179226) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990879889489084564) (lf 15301959780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734143692867) (lf 117660227125306) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (node (lf 3277089) (lf 96768163708966) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3522861) (lf 891803991053746214) (lf 286731)) (node (lf 35736342732817) (lf 837755296490520604) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 8486403099391829803072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678058756990325784612) (lf 8781397851398063046664) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1155211) (lf 3457383) (lf 1044946176573243466) (lf 1155211)) (node (lf 57727649128457) (lf 126454307012636) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 125358687682646) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 116553870016523) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 6863008545114027376684) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 1130491477735243802) (lf 51133264076869) (lf 51133264076869)) (node (lf 1728691) (lf 792716003158392854) (lf 1728691) (lf 1728691))) (node (node (lf 972878684649324680) (lf 12886007872) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414163272303001626) (lf 8486367065097252634678) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 52232909905947) (lf 1130534363252768862) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 108862389141536) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3375425) (lf 118758665027626) (lf 1597579)) (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 118211393167559) (lf 9150566950839874437184) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1044936277747367944) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6346382602072256233604) (lf 3375481) (lf 122059079008326) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 837769590141796392) (lf 129205167038635) (lf 129205167038635)) (node (lf 14765605060) (lf 126459138850916) (lf 14765605060) (lf 14765605060)) (node (lf 1126030764498567338) (lf 7305586274501646270484) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14295408787) (lf 864785695783780396) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 8633913990591875072044) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 16845635616) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 8560181045397803286550) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1053952273028038728) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738221944865) (lf 9150566945342316298294) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224371956382669815962) (lf 6493920521460625080328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 882802289357127728) (lf 10000343173)) (node (lf 11611185285) (lf 8633913981795782049820) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 8486466154184659615816) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 972852292208951304) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302663) (lf 3359103) (lf 8191246189211708604484) (lf 1302663)) (node (lf 90671650296583557193433100) (lf 981890277923356712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449862223) (lf 1130496974085505032) (lf 7449862223) (lf 7449862223)) (node (lf 16040943823) (lf 891813891221798932) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256777044239291965446) (lf 864791193341919286) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12349374612) (lf 116559775957036) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068487) (lf 16845717546) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153058410315186392) (lf 8560054946807259938842) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143888187405) (lf 1026938372113596502) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 7822320309438543102010) (lf 6644359235) (lf 6644359235)) (node (lf 6376054815) (lf 7305586267904576503816) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 108862657576996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1507408) (lf 1368199)) (node (lf 127005875298467) (lf 8486403079600620503068) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877768) (lf 9150548947436481200212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 57731273269289) (lf 7453178237092054122508) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 1044946171204337738) (lf 5436088337)) (node (lf 7449485359) (lf 981902372551442472) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 16845471756) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 1071938082557263892) (lf 974947) (lf 974947))) (node (node (lf 14563942551) (lf 981886979388424203) (lf 14563942551) (lf 14563942551)) (node (lf 9076626847213796245654) (lf 8486529189186280128556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 2056272) (lf 136903762043093) (lf 136903762043093)) (node (lf 17181917404) (lf 8560262112390119358490) (lf 17181917404) (lf 17181917404))) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (node (lf 55531042021381) (lf 8412697184591615311930) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 8781370829800298774536) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 8560081975002093977638) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 972868784883367974) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 963856087935942684) (lf 10805829789) (lf 10805829789)) (node (lf 47834058006599) (lf 116561118134336) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425509) (lf 828759097586614280) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3457387) (lf 999917876880851032) (lf 1155085)) (node (lf 1400875) (lf 8634103132980131954716) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8634103164865969160278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930564976683) (lf 1044936278015803404) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14161207443) (lf 119856096297000) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 8043600165833586163756) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 1130496975293464602) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 1044936278686892054) (lf 958549) (lf 958549))) (node (node (lf 32437673631771) (lf 1035933476740448320) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 8043735279319965663286) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765570287955625000986) (lf 5903588682303826657288) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8781541985277836836906) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 136352327729216) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777123) (lf 9127460872) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385055) (lf 3473785) (lf 122059347443786) (lf 385055)) (node (lf 6862972516324592599178) (lf 1026920777309929512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120959836651660) (lf 136355146301546) (lf 120959836651660) (lf 120959836651660)) (node (lf 7315742765) (lf 7969687075554907602964) (lf 7315742765) (lf 7315742765))) (node (node (lf 1286293) (lf 954857684640038923) (lf 1286293) (lf 1286293)) (node (lf 12550856883) (lf 8043645201829859950636) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 1130534359092019232) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781943) (lf 1044917583902015510) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288670369) (lf 136351656640566) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820701) (lf 7305577260705321746440) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3260753) (lf 8560181059691454447664) (lf 11074117765)) (node (lf 1026915284114751620) (lf 7896071240443822080028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 9150566955237920948296) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394310) (lf 8781695088973470040072) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695903) (lf 3473791) (lf 1071964470836330564) (lf 1695903)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1130512367248523272) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994831) (lf 127553281785876) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12282224791) (lf 12214919222) (lf 12282224791) (lf 12282224791)) (node (lf 1396146124410372118) (lf 9150539918246993887276) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8191327264458147414166) (lf 1130525563669954602) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058409375531192) (lf 891813891624452122) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88521223397525) (lf 14630469643) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8486403096093294919738) (lf 15235326147) (lf 15235326147)) (node (lf 122610177982670) (lf 5903651732698609958920) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061023700435124228) (lf 3178845) (lf 15973417070) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 116558702215196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 9150566961834990714964) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500509225) (lf 720652911562194956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11879456909) (lf 10470121500) (lf 999917870841004112) (lf 11879456909)) (node (lf 11879702699) (lf 14630469672) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1130485979774369812) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 693636811356061718) (lf 811059) (lf 811059))) (node (node (lf 10805747849) (lf 12482723851) (lf 10805747849) (lf 10805747849)) (node (lf 1515703) (lf 7084387493895012302902) (lf 1515703) (lf 1515703)) (node (lf 16711885015) (lf 16846274670) (lf 16711885015) (lf 16711885015)) (node (lf 25636487262) (lf 8560036935707285307424) (lf 25636487262) (lf 25636487262))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 125356808634426) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 7305649318299359805448) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 909828290939273254) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 8781695105466144456742) (lf 1335429)) (node (lf 12953329821) (lf 1116978477548240924) (lf 12953329821) (lf 12953329821)) (node (lf 56630151012419) (lf 8043744292016778559552) (lf 56630151012419) (lf 56630151012419)) (node (lf 127558718603428) (lf 8560081958509419560968) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 9887652997286160605194) (lf 3342703) (lf 1071984267011932264) (lf 9887652997286160605194)) (node (lf 58827831861283) (lf 900814488306286632) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698504387) (lf 128657491050586) (lf 14698504387) (lf 14698504387)) (node (lf 13355938164705535475754) (lf 122055186694156) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1220629) (lf 125353654517800) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 9150404810258172526636) (lf 12953460881) (lf 12953460881)) (node (lf 121510330785941) (lf 1130512368456482842) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 118757322850326) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 963880280480464968) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 8043744286519220420662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350171) (lf 76974940848136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 8781559994178788212768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 101166881570864) (lf 2483101701)) (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 8043735289215570313288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 130851011411976) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187979) (lf 3219847) (lf 14898937936) (lf 1187979)) (node (lf 8633913991695749628042) (lf 900822184887795752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 2056309) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 7305649324896429572116) (lf 7449960551) (lf 7449960551))) (node (node (lf 1745045) (lf 11543085067) (lf 1745045) (lf 1745045)) (node (lf 12550824083) (lf 8633941012189639344172) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1130512369127571492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 7969714100451206758426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618172539944263818) (lf 1026937272601968724) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140750441873568) (lf 7379562422871689527354) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832853149) (lf 8559955857719852957704) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 96768029491236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 999895880608383024) (lf 13221798021)) (node (lf 30239724216359) (lf 8486367050803601473564) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 7969660049559096819724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957193) (lf 1105931) (lf 972886377069412422) (lf 1140957193)) (node (lf 792728653582860428) (lf 1035937872303685672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 184723389923344) (lf 1130525561388253192) (lf 184723389923344) (lf 184723389923344)) (node (lf 16040927409) (lf 891794095449096212) (lf 16040927409) (lf 16040927409))) (node (node (lf 118209782210711) (lf 1026920777309929483) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396180759362191382) (lf 8412697176895033917484) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9076798001593970114710) (lf 138000521101360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958573) (lf 10335420442) (lf 958573) (lf 958573))) (node (node (lf 121506572230797) (lf 1117012563684425818) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 116560715481146) (lf 14161633475) (lf 14161633475)) (node (lf 122609909481630) (lf 6125039683181291503624) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522845) (lf 8781695104366632828964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907717) (lf 3375461) (lf 1044942878038360132) (lf 9731907717)) (node (lf 22542605918217) (lf 8412679153700431380508) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 136353669906516) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016103) (lf 8560027917512914272268) (lf 16712016103) (lf 16712016103))) (node (node (lf 792721505079361672) (lf 1116978478555529244) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16040452267) (lf 15301640232) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1130514567077117972) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 8781370837496880168982) (lf 2023651) (lf 2023651))) (node (node (lf 14563844233) (lf 1035930177937129530) (lf 14563844233) (lf 14563844233)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1130525565549002822) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 7969786161343779700768) (lf 3162371) (lf 3162371))) (node (node (lf 10805829783) (lf 1053967666459263076) (lf 10805829783) (lf 10805829783)) (node (lf 15369576645) (lf 8634112156672061128762) (lf 15369576645) (lf 15369576645)) (node (lf 15772442787) (lf 8781388844198808289288) (lf 15772442787) (lf 15772442787)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 127554489745446) (lf 548869)) (node (lf 999887088878043286) (lf 1117021359777448042) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14295801989) (lf 8043681241621995257920) (lf 14295801989) (lf 14295801989)) (node (lf 59930430971973) (lf 747672310303211528) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 221195) (lf 3539301) (lf 1044943977549987910) (lf 221195)) (node (lf 26940786647049) (lf 8634058096983858167836) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 119861129461846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 93467883945996) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570256915) (lf 105562444922920) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 747680006884605974) (lf 2056371) (lf 2056371))) (node (node (lf 828750302433935496) (lf 900825487919087680) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1531963) (lf 8043645207327418089526) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 138003608223824) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 891813892027105312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1044936280029069354) (lf 1597575)) (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8412697187890150195264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 101164197216264) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10537246853) (lf 3506547) (lf 111063962566726) (lf 10537246853)) (node (lf 129204361732267) (lf 1035922479140667432) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 8634112174264247173210) (lf 14832722117) (lf 14832722117)) (node (lf 129207851638955) (lf 8781559983183671934988) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1243039678052057092) (lf 136348770959400) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 3691405331) (lf 102266124582956) (lf 3691405331) (lf 3691405331)) (node (lf 990910679573217428) (lf 1130494776672829472) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798679) (lf 7453376400973216923670) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 13422911560) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362575901) (lf 8412697182392592056374) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675162) (lf 5534689829625983565832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8781650066171335786528) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 118759067680816) (lf 4630683653)) (node (lf 11611185315) (lf 8043618171436002656284) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 9150539933640156676168) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 891787498379329544) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302667) (lf 3473789) (lf 130856782774366) (lf 1302667)) (node (lf 24741897609229) (lf 1116994970222805032) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130491476527284232) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 7305703368091958116372) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 1237015) (lf 1237015)) (node (lf 12349489300) (lf 8486403088396713525292) (lf 12349489300) (lf 12349489300)) (node (lf 135804250415303) (lf 1130514568285077542) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 93468823470106) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 14362001419) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 8412580091001303466042) (lf 5570601027) (lf 5570601027)) (node (lf 6376087639) (lf 828744803935240200) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 891813892295540772) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3424599) (lf 13154844740) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8043681221830785957916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 9150639012831959007304) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498665) (lf 828747003226963980) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473609) (lf 837755301926486044) (lf 8560262136579375169606) (lf 3288473609)) (node (lf 1433647) (lf 1026937269984591912) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 1130493675819008012) (lf 5704933443) (lf 5704933443)) (node (lf 15973810352) (lf 972858889278717972) (lf 15973810352) (lf 15973810352))) (node (node (lf 14563860629) (lf 1116992772475125814) (lf 14563860629) (lf 14563860629)) (node (lf 828762948696850582) (lf 126455380754476) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426865737) (lf 16845946950) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 8560181047596826542106) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 15435874311) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021443) (lf 8486466146488078221370) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181492323) (lf 720650712538939400) (lf 7181492323) (lf 7181492323)) (node (lf 3195173) (lf 7305703377987562766374) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3178801) (lf 7969885243834116915238) (lf 548875)) (node (lf 10625612834976808796176) (lf 864776894657396764) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 8633977051981774651456) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 6494019600652427411464) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1269899) (lf 3359083) (lf 118759604551760) (lf 1269899)) (node (lf 10920940892388331929636) (lf 128653330300956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175256455500754599946) (lf 128657222615126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030211084363) (lf 792710505600253964) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14161191059) (lf 117656804573224) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 7084369473998944649260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126035161941164210) (lf 12349259798) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 972878685320429704) (lf 12885426187) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1414163272302936090) (lf 9150449851752004452406) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 52232909840411) (lf 5460866824533992112136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 111061412429856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3408193) (lf 122057199960106) (lf 1335443)) (node (lf 11476967587) (lf 8412490002516081475612) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 125357211287616) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 107761266884616) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 139275) (lf 3408249) (lf 127556637229126) (lf 139275)) (node (lf 102816082649251) (lf 954863182198259752) (lf 102816082649251) (lf 102816082649251)) (node (lf 120959836651660) (lf 128658162139236) (lf 120959836651660) (lf 120959836651660)) (node (lf 1126029114627145898) (lf 675621313334919188) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 10537312403) (lf 900814492534374444) (lf 10537312403) (lf 10537312403)) (node (lf 1532083) (lf 9150422824656682041388) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 1130512368859136032) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 909809593470238742) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073885339) (lf 1053952273296474184) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223011888) (lf 125356540198966) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810525) (lf 828743704423596040) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 747687703466000420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 891809488611885104) (lf 11074084997)) (node (lf 15369347237) (lf 9150422815860589019164) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874311) (lf 8634040106774604464200) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 1044909887320621064) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433735) (lf 3383707) (lf 8560181070686570725444) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 12885426216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 101164197519368) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 101165002522644) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 8412670155297269645356) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1130512369530224682) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315186360) (lf 8781415875692177211418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521677) (lf 1035945571099918422) (lf 51129505521677) (lf 51129505521677)) (node (lf 13356277955) (lf 7896107285733515526202) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 675614716265152520) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244315) (lf 111061680865316) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3473755) (lf 14497022040) (lf 1630343)) (node (lf 127005875364007) (lf 8633977032190565351452) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 119860995244116) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 7969687071156861091852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 981870490002604060) (lf 1071967769371213898) (lf 5436219409)) (node (lf 3154468903) (lf 14362001448) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 1130512367516958732) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 8560262109091584475156) (lf 974931) (lf 974931))) (node (node (lf 12416376969) (lf 981886982677020730) (lf 12416376969) (lf 12416376969)) (node (lf 1107986675685179542) (lf 9150611975841031946284) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384981) (lf 16846094424) (lf 14564384981) (lf 14564384981)) (node (lf 210014640652382) (lf 738678305187987488) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (node (lf 11953940559313576148996) (lf 8486484160886587736122) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 6125057697579801018376) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 12349390886) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 999890383050244134) (lf 1106053)) (node (lf 106113677910173) (lf 981870486713860124) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151028807) (lf 8412670166292385923136) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 96766150443016) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3195245) (lf 1044953873154637912) (lf 80999653353768227677749252)) (node (lf 58827026571307) (lf 8634112140179386712092) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198019) (lf 8634112172065223917654) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 1071957875780075532) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 1105960) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 100067101294636) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726246480931749908) (lf 138001058578458) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 108861718052886) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 1053947875249963072) (lf 32437539397651) (lf 32437539397651)) (node (lf 137451504287914) (lf 116560447045686) (lf 137451504287914) (lf 137451504287914)) (node (lf 12765570287955624935450) (lf 6124949611188743929864) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211529) (lf 882793493264105504) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8560199070791429079082) (lf 1089541)) (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8634103152771341254720) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 118756383326216) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647199) (lf 3506553) (lf 127556905664586) (lf 647199)) (node (lf 8633859947400709554314) (lf 1053942375476805672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14765555852) (lf 9150621013826612281444) (lf 14765555852) (lf 14765555852)) (node (lf 7315693613) (lf 87970862596116) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295474325) (lf 981879282806915083) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 105564659515436) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 1130496975964553252) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577650871) (lf 8560262110191096102934) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073868947) (lf 14228185172) (lf 120409073868947) (lf 120409073868947)) (node (lf 141300197695665) (lf 8486529194683838267446) (lf 141300197695665) (lf 141300197695665)) (node (lf 1567303803656110108) (lf 7453151213295266594824) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3178773) (lf 93469494558756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 1368103) (lf 8043645193033766928412) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 125357748158536) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 81373255860236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695919) (lf 3506559) (lf 8560262135479863541828) (lf 1695919)) (node (lf 97318390292621) (lf 963880277192015912) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1130514566271811592) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 7305793440084505690132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14429708439) (lf 12214255627) (lf 14429708439) (lf 14429708439)) (node (lf 1396180759362289702) (lf 8043744281021662281772) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9076798002144061571222) (lf 1130534359763107882) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 101165405175834) (lf 2056427) (lf 2056427))) (node (node (lf 88521223397517) (lf 14630871130) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8633977048683239768122) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 828747002958528520) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3391773) (lf 8560181053094384680996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 891820490707484740) (lf 9740205138888510980100)) (node (lf 1035927981531652230) (lf 8412670146501176623132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 125358553464916) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257893) (lf 7969714092754625363980) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715081) (lf 1026906486276390940) (lf 1044953867785797712) (lf 10805715081)) (node (lf 11879702695) (lf 1026940568519524392) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130491477332590612) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8781343815899115896854) (lf 679987) (lf 679987))) (node (node (lf 12416458901) (lf 12483387450) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 7379535399074901999670) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026697) (lf 138001863278660) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105593) (lf 7231916398394055458848) (lf 2105593) (lf 2105593))) (node (node (lf 6375596059) (lf 16643981323) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 126456320278586) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 738665111048454152) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 101166210482214) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 96768432144426) (lf 1597573)) (node (lf 12953329809) (lf 6715389547731715719196) (lf 12953329809) (lf 12953329809)) (node (lf 56630687883331) (lf 117660629778496) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909249589412) (lf 12349145096) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 9887652997286160605188) (lf 3482023) (lf 108864805060676) (lf 9887652997286160605188)) (node (lf 90067113590792198824411146) (lf 954857684640038952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772246211) (lf 136354072559706) (lf 15772246211) (lf 15772246211)) (node (lf 13355938164705535279146) (lf 882782498147827724) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 46731190509587) (lf 126453166161960) (lf 46731190509587) (lf 46731190509587)) (node (lf 864788446912544912) (lf 7084387488397454164012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237829) (lf 1130514567479771162) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147447) (lf 122055857782806) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 963880280748900424) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575931) (lf 117659958689846) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066907) (lf 630578719991365640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 972865486348484640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 1044936280431722544) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 7084387479601361141788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 116561655005256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777063) (lf 7305793433487435923464) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187975) (lf 3375485) (lf 15570108496) (lf 1187975)) (node (lf 1417261) (lf 954865381221548072) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1130480481410842632) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 738671708118220820) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10537312389) (lf 11543863340) (lf 10537312389) (lf 10537312389)) (node (lf 12416606373) (lf 9150449846254446313516) (lf 12416606373) (lf 12416606373)) (node (lf 103367511405016791359471638) (lf 1130514568150859812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264583272) (lf 8781370839695903424538) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618171440365453450) (lf 1053958870366240852) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750441808032) (lf 7822284280641524072506) (lf 140750441808032) (lf 140750441808032)) (node (lf 1810645) (lf 8781316786604770230280) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 7305703376888051138596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1044931877553176624) (lf 1105927)) (node (lf 56628003282983) (lf 8633941003393546321948) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745221) (lf 8486529204579442917448) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870067985174806694) (lf 82472767504396) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 85771235426332) (lf 999907975236288582) (lf 2214731789)) (node (lf 96768634470564) (lf 1053952271081603112) (lf 96768634470564) (lf 96768634470564)) (node (lf 1513254010252492816) (lf 1130534357481406472) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248936113) (lf 7969885233938512265236) (lf 17248936113) (lf 17248936113))) (node (node (lf 7896026205551422750854) (lf 1026920779927552054) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 8486484153190006341676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1130531061630828592) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 122056126218266) (lf 893021) (lf 893021))) (node (node (lf 88521223348365) (lf 15301640199) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 8486457139288823463994) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 6493974564656153624584) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178785) (lf 7305676356389798494246) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13490069641) (lf 3391845) (lf 909835988728627270) (lf 13490069641)) (node (lf 57727112241189) (lf 9150548916650155622428) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 8634103163766457532500) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 828753600296828940) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 15435874344) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 738672807629848598) (lf 2023635) (lf 2023635))) (node (node (lf 14564139157) (lf 1035930178205564986) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 8412553067204515938358) (lf 1581241) (lf 1581241)) (node (lf 1117012018962530504) (lf 1130531063107223622) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3187075) (lf 8191147090228696973344) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 1117018061242564708) (lf 14966595743) (lf 14966595743)) (node (lf 13490495621) (lf 9150620990736868098106) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 108862791794726) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p35085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35341618ced24ea33e40808775105220d446c853b0d76487a490cd591ac20eb40758d19239a34140f887590eae2be44918aa9241a353417082e924ea33e408087751052248441a88d90a751dd63ab875b158a49cc1ba8ab68a771dc43ba87250a7617240a7520d9a3247343ab875b158a249438386fb052a0e3c414883511b224846ba877105fa1c949068371156d2486414883511b221cc3ac875715f2248426684c70ee61bbc2cd492185da1d5c491892123914a162528d6aa5070af46a65281875e466e8cd881ea4ff35ac2638d74a4fb023c3ab875b05760ae401780d3237149ee331911ea4f3485c1e051cd8402473293ac08f0eb21d6c93a5277811e1d643ad8039007633b467c9275821607640df527386460e3290bc0f3242d1ee63dc88bd0f2d49c668a86971a3d49be26c85daa4db03c491f51c58182031c8e2526b86860792934c2a1017647c43fd47f991761fe2933c7590eae35448ad8d4ea4cb22ac3f54d3785960b0c69b52638fc649864558798a4bf1d643ab8cd722b6335292ac065050249520a7c0630176204c0a7525d81de02ea92dc8cf103d49661e884b6a4af1d643ab915b1af5331e07580e7198d20463fd88110621495601d80749a8f351c3158d78a4a722f43d151c9a3920c42928c7590eae344468f862b22b63472891c6f90eca448c450524f8f561fe405d819d054549369248772a4971c448d692498eca448c466524790fa1e4e3c988cd0ee5475e30586f923ae21f2922c0550159490e45e87faa4670194919522f89aa48ba920c7ab11761e8291fc08d009602b291ec76902d2058c0f24d07898e132c6bc47858f5e02ea3bfc0bb0f561ebc3bf87850f2a20f46838078a47702ec21187af247322ac41e52378fd248ca91ac06500ce3512919c22904d148c61e48539084d48be3ac9228a45b00bc15e522ba40a34aa914c54f0bbd489e34b83c90b1e12528e6c08f2399002604482c301c20022912d15b1af9488e0828786a44301d40018148a43f1d9c3744811917a204290ec81301751e1e3c380baa43722ac3e148138f8622ac3d747878f0e1ec23c4c7891025341e003842280130bb43ac8757061e472c407800900c6019c3bf8d031a0e1fe48ad82a10d2e342290cc0870112345290bc08d03be471290ac8bb0f7d484e03191e6a423018c01e80e500ea483e05d91c7a38e1e523e8c8990fa148363ad8757046a0af2905c623084d48261d5820e8f0f1e1c3e28148a3c347843f4520783ea0522902c1d723d9480e45d87e8a4030b948ffc22f057947f645d8838a3f712f403391f983ee47de05d87ab23eb1dfc8f9c84f09b547c645e87aca3df471c3ef51ed8eb61d648f5c08f037947a6060831ea3cf02ec8f2c7ab0efe1f7c10851e3829201d43df91e191761e528efc20f23bb048c8edc7e123b322f43dc51d7919e228289fc093227d47564688891918622428e9c7ef01761e243d951cd8eb61d648e651d1811e47328e7c22904cd473608881c0a3970c3c8e4c0bb101e471e45d87aaa38b014c05651c38eb21d5c26484c5238336048ad8d84a37f08b413851bd80a202028ddc7190ee2444c39e51b98eb61d648dbc08f0381445e38c9116a36b0fec40ec5bf0a491e463c8881c846f08dc11c870e8f1f1e3c45b51b3905a0ec28d8c15906d946be38d86690e7907460cd81d0a35b1c643b951ab843607aa8b9d173103d1e36458878d235320c41d751a786060eba393c727083214f28d2c32d068d468e39883770ea14686398877906f61d428b8c77722e1467e0ac8558a33b451401a519b8f2620b28ccc22f00aa09528cbc7250ee5465609a918ca3270ec41ac9191905a20564678814a31f04748c6c32f23170e0c1a351898d121b8a8c3c13703c94616279856f2307170409b8526a3031e34418517d86fe45f28bfc32f22fb04f41a3517b8e221d028bcc5bb0ed945de397857522eb1de41c08750914b229437c485f9166217a413c87110f6209a435c8cf10d545ce46788aca2e319f43a6516f81f60c7a8b6c6890e9945ae3c6881906b121964678864a2d30c7418b80d8a2cf1c0c893516585f60ada8b1c5bf080a12b28b0c5bb094212b28afc72506ad457638a856109c61442118c231045e0e728adc093099e0f5c2525159a2b239342278e48a2b3454c72784531c8d455e3f488bb101d0e763ad839ca2ab030406285daa2a711942268e4aa2a320fc8a7c8990f89190621d86378c6e1904387514d865e0d128a5c1ff0bb5452606580d10069451e3b28881116623128a2c23104661c3a2aac7330aaa01bc267843aa28701bc2678438a283024c3ab8cdd227f1344252513d8e5e175289dc6fd0e12155a89cc7790ea944de3968752a26b12ec26e513381a60882898c06901f20202897c06908fe0202896c4db107222ec42745d98256091c01a455b8ab61bfc2aa45d58bb203542ea512b8eca0ebc46088c3105d44a6129824b0069449e2e1876ca24b164c3b2886b2247233c45f5121846a0ad288fc7110e7e182c88ec8af10ff230c43f511b8e1a1bfc100836aa233043c08c81e4a22f1cfc88ac771222722b4888c8cf1199443e08c81baa21b1c2437f865b0caa0bfc138510b8e221c7c3a0510989ee13e401a5107864644161cf838aa20713ac2c95101983e159460450ff973e15945c950fd84c20a3a39ec7110e79) (ReplayFast.packedGroup 6 0x20e61e7843884d71da410481bd03ce0394030807700f600f413547c58f9a22f43f08210852f00e414b401181ca0a0417580108d7f188c36c4297838e025a135c2811ab2034c94a8d3a84cf22643f28210837b099c6a189230406473406a80d30eae4a348f8826b237e06f2135c7590df61d5c382808901163544933915b0a7215744e341bda51a353493b829723e220e449181ed01aa034c06680c700c21d643ab875b037a06fc017803101fe12940a487c511321ec441f80bb05e209cc6b591ff1ae906f60fd8071037a09ac0de8cf7038607ec0f6806101761eac35f88bb24121f7c16182111a5533de1748d58837b070c8f889230326345c10191cd03da035406980610df61d5c3ad8705037a0a5c35f80bb05e20a6c6ba86d90ca215746b3853917c91afe41c892303f607b403087ab0f5e22ec45587df0f86052408082110d7d33961ba836a8d7f339493a8cf6852f07ec69941bd83864a340c98d1703f607b403087690ece025406e81eb24120afc14b82c701761eac45d87df037a1afc1a183bca41303748f88839124607b406a80cd00c2025c95487a50f46110c45588bd0f861eb40a680bb0a5a14e41788d671aea194421f51f1840635c241cc203107235c26c6c0d501a61d5c26184c71afa36348e1c6510db120e61338d4301aa034c3ab8839237f133425f84c923861b643288d7a90734a3449181fb00c2482441c883d107e22ec45588990f2a1ebc3e291bf007a34b46a691f101ca0bc403a8d7505161f1c6b951bf869e46fc69d5209a4124ae2905c0d501a6033406387590eae35ac8ad84a51ace00cc1e18539241609e295cc34f01aa034c06680c70eb21d5c13880332509482694681931a2e4824910c6971a9946fe06980cd237d482649180d501a61d5c6ba86d900c247fe31192310ca2359a8f7c6510f8e34f41458d7ea3c7112c2114cc78c4609ca3e3c0d501a61d5c31f86d884cf47341338d0484d703946638d2a84cf09ac90482811ab1004603087c710f21fbc1338011000a478a135c26b24111f1e030879d0f8e4882698c4cd238509ae0c98d1704fa0a141358d3b24b235ca694cd3122b634ba135c27d075609aa692cd2925563492699c0e501d234ca135d1ef0326345c0fd820303da035406980c700c21d643ad8d2d1a7603949558d4d04d622643e287e50292083c07f91fea3df064c68b81fb040607b40308923241234b46b8828104fa0a1412e80e51ab234ec6b992ab1a9a022492c83ab0dba35d426680bb23de084a92cd2ab1a9a035406980c70ed21d643ab92950dba35d434b8d6b24b21292904c1fb01a6031c03087590eae1d6c93b8d2d01ca01d43ca8797117622f43d587bf0f4647c405882eb05de35646a6927d256a0af415f8ced005e025c8ffc1c3037d47c60fd8d2d01ca080c6b881ed00c21d643ab91f119f204040a585391ace456c6b5808b098a02ea8f8c1fb1a5a03941018d7103da018493a8ced010a02ec3f6c4c5097e132492b8d6a8d7f07b406080d305c63494904831e84d70bbc11480890eae1ec43f680bb04d6188c35f86d9238636323e7d21b0f9d352e00a80bb23e21e0269cc7570eb634e46a5809123fd4ade17c86d8a55708bc95548439056210a95ac08d0eae1d6c16b82b8a483490405d52b38f5a02ea958c2f90dc51ee63dc8122a51b024494652af81ea0c7a956c3f322514aae3ab875b01220b5415d5263a4c6083a954c06101ba025c03b92a7a4c21e92436c06d10d94a96044829ea5470c1414787f511690c163888304837b023c3b487590eb60bdc18f80c101ea06f48dc810b03d50ece1d28309076546061ba83468fe746043f952a185ee0c7a94fc39f075d4a363ab875b2519345e1158d1706ea473438386fb06d54a76468929b9186208294cc7590ba94a5e40088790f514a5607a82db063d345e11583751a2d4a4e04680f505b64912948d28710614a3e120834aa51b08d417d82bca5170bdc13852898e7e471e3b288af118623023fac89f0fe92eae37d870502db15740b68552974302ec8e38076956f006c02581eb037d25960b288b182c20ef23c7c78f10c121b617b91be84571d5c3ad822b17f10c1638c873e845708ac18287571865207e1bf83448eeb23443a0c8c310d90c161bf8d6084570c141cf8cbd1ac208ac191838d103e208c46788b3105a22b440c874107061d5c65a47418e3e1cfc1ab8283075d08ae3ab8759175625941828aa9028e32f41cf86fb0e0a1dd45dd8719156e0e341c7822b06564a244188833116620d445888d90e8246b42af85c50b8e155c5d0528980c60ebc1d88309060e07c4150814915a3486c3fe4ab78e3232f43b3881f1052233c41a882d115a23641d7873f0ee20c0c33086bb0dc91dd61c18d60860b1d5c3ad8ac5060a08249448ad1073e1dd455b91b3a4e6207c46791b28eeb1d6c3ab8305158a4a24568839f1552051c10487070df60dac1d8882f118620843ba52899a320c143ac8757124a1d6c0fd821d03794a1e45988b0a41b1ecc05d4aa99a32248e8e68d0490bb230c42e453b826a0d1a182c7570ece0c14181853b15a224861bf83bc8a7734648e687570eb62b1438386fb073e14ec9398ab70eea0daa29dc7570eb62b141cf9280860b34b468c91cd1a0a07c43ab875915f2248c3b383bf1ab22b4407583ad1ac2248415f830524fa)) (q (ReplayFast.packedGroup 6 0x34142ae85391ad61a5c2c78c8a9a7334e48e58853037a0024946921903da018491280bb244f35341788d74a44b07b43d588bb0fbe48841089258a443482c0de8206a417472c42981bd00124a3490c81ed00c2051c10b8d4d1aea0bc405d87ad117a212466392271ad5331e0de8009251a48648e581ed00c2214c6ba8d4d05e202ec06a80d3019a031c3ac8757094a331c1e88d649a73214c20781bd00124a3490c80610eb21bec3ab87050336065c699820903fa07fc8e18d050aba35346ba853905e2322c34b8d389a67070c8e5885310aa06f4004928d243207b40308d4d1aea34b417881c5038e02ec67c8ced0f5a4a4c8e288bd1a760afc3c087fb1a65346e8e58853001206f406a80d3019a031c3ac875723fe129466383d11a3533fe6818ce119fe47143f2c2270fc94826030814aa3ff002494681bd23c7345c9388d22892b1a5c24a4cc78f5e22ac41e83c3006601842258cc70845474e1a78270a397214c2658d7490a7214c25e8d6c90a700243e388531ae5470e92c8d70a2af44b4211485388ae03543ab80d30db2188c03080d5018e1d643ab8d6d09be214c455883d08460f0c1e49284a2a3018429c814b22a210926afc75723851dfe030877e841f131c3ac8757041e13346af4d8387ee187a6afc4cb03fe1fba6add15b1b0534e60f687ed01761ebc455883d0eb21d5c6b5920b22b60d3c6b38539029d34ce004928d1a9a06f490c80d5018e01843ac8757007a089c00a82a107861a5c94248558ece21543744d079a0e36042618d84842f085c6b84d27801234969468d4c90ab00243b388549a1f1eac05d48558f8e1baa3d9ccf71a9900260048d42862711a426f42979abe18f46ad400990aa03540698757052e1b6431187b303fa0c4c00481ed00c22aa46968d511ae2021c07287ed0fd60a041428d5919c71b746b9485581a60a5c3d981fd001206f43b48d4305d60bbc5548d2d1a9a356436e92b51ae6079c6768285038e286214bc297101f35d41798d42852f35d418982971ae11fbe9128d82852f1fbc14b885519c6350c069880f050209f469c480f899a07b4030808701761eac45d880f01a6031c3ab875b1a9a356415c8311857e0c42671c1bd1a3121560de88551a310a5e26687ef037a07b406a80c700c21d643ab82971a2e344467192191a2a49c405d869722b612943d792511a3a0f0c1e888ab1a3620f48f14ce3837a07b406a80d3019a031c03087570eb60af495a92ab0066088c6718d0f010a00e413e80bb0fd61eac311862b117634743ca9208852f13343f787b303fa07b4030808701761eac45d879510aa0a5c693826b1a490a5e26687ef03da018404380bb10aa1eac45d87a1010e034c06387570eb6353415c92b5057e0a5c67648558fde1d5c3ac84cd03da018404380bb0f5a22f4424885522b61eac45d884f1ada34a66b384db88a2136a42ac087099a35ac2c788418d2e124a3f7c7b303fa34ca3f5d1d304d11ece0048d048627002410bc2051a09083e3ac8757098e132c69440099a86083c0de92591ae234b468c808700120a0413e82851ac235641da8854801306f468c820f1a5a350c6a8814724b235c43f580611ac2002410b8d75062635640739156862703543ab80d30db21d6438186fb0dba0c4c32d4217837a34640438d5103da034c03087590eae0bcc26682171ab2472c13487ef10f21ecc42080bb23fe03746b58ced0b1e4ad49108c2aa3971d643ab862b1ace0c4e8ad8d6b0b1e2b3210bc2f300c2039c05d87ab1176203c1894009837a34640438d5103da030406980c700c21d5c3ad8217076a356407382eb22ae35d426691cb057e0ae46a68009058233b49228d3aa2af0bac06a80d30eae1b64311826922ae0c4a3f5c20f037a49643f58d18a4b307fc69647eb810e0eac6a18d710fd60a0413e828510ab07b406080d300c235446ac8d3b1ae60c7c95592950dba496415f8d4d19da35d417780dd099a49a23f5c0d31ae2350c06a80c70ed21d643ab875b10aa354404381ed01aa034c06680610eb21d5c6b680e9097e02ec3d587ad0f5e22ec45e88ab0f2a21243f582690c461b646ba862b1ace456c6b5858f091e0f0c00392098876110c03c51ff81aa031c3ac875722b612946b383c30a72132421351bf828614a289ac8c311461be242ac2eb05de35646a682bd256a00cc25284b28fcb0afc14f426b80c209f401e8074841f47fc1078d428343041404387c50341083e10481bd01ca07b406a80d3019a01843b487671a3235440438105237e070c0f3826b041e0efc3f187e5256a22ac44c8d4d0f061e643e187b110aa0bbc0a580bb0a5a44d403b8015088610541e184391acd44d601f8d65095235b489a8d6aa37f06f468c808701ca07b406080c700c2248c6b691bf006e00e401e803f19da34ec6b280ad25260afc2548d591ad60a0417584bb239547fe07281bd03da01841d58d431a32021c13589231ada46fc01c803d007e33b469d8d65252612a46ac8d6b05020bac25d91f1a41e01ea8dfc1bd1a3204141048147040e03940f680610eb201dc3ca88bb0f7e052c29685d49aa3034c06387570eb6088c1149282924708240a381bd040e35b422884671246359c2a18d6e84d706f468c810501ca07b403081c304221f8c45587990f8609ac0a5852d1ada248e22180d5019a114422e8d671aca) (q (ReplayFast.packedGroup 6 0x67a69acceb1acd0a5e14b8d750982203c0cfcd27033e1d6400482230bbe14b404380611a67359c9178d05020a07d4409c0bb1026052a14bcd270446067c3b3875710a634cc17386d90dd6198431e829705d63512699c19f0446214c69387590eae359c699915b097635aa699cd27033e1d6400482230bbe021c0308d431ace3564140922f0a8634146b781f508ce47c2429c00910a6331a697c08d096534a603b80070841339e3b3875719cd349e6938d6c99e70bfc6794d278eb2067c00482231a13177c2968451097a0184896842107860f2467f8d6a9a0707bc6964cf3897a1d5c36c862319e533fe3ac875719fb024c2524cf3a25a1092111c19f09aa359c6b6819f09a235ac67f8cfd033e13646ba8cf305e2114426a84b901ae034404380610d2e340c139822323ea493a681c75b0eae11445eb87030df619fc32a4cff8972021c0cf84d91aea33cc1788061033a02ec3d588bb109e136a67ec19f19e6134467e8d6b033e136437d84d50e06197c6ba87570eb61a5c5fe862b1a8533f60cf84d91aea33cc17884d10972021c030819d01761ebc455883d1a8618ac67dc8551ad533ce0cf84d90ece1ba40cf84d119e633d667683131a9933ce3b480950965214601c80990f4622f442884da99df01b417b80d8998f1c0c37d8757198d339e17f8ce699d70bfc6af4ce980c2188c3f58281050a0a5a673c6d90c7e1baa663c2f90db21b7432d48538eb21dfe26a85da892b1d9c3ab82fd0db218f4375431385ea4ad20cfcd710332067c698808703ee0c4c6ba82f100c202ec3d588bb109e331c6b687570eb2456c69443139a4a067c6ba8cc7012634c40fb80870eb21d5c24a877f01ae0b9c17a84a51a36350c6ac83d10c56039c14083131ac91dfe24a819f1aea331c673880f0eb21d5c049875b057a08bc15c82bf22b634c40fb808700c21d9c05d87ab11761e84670877f256a1ba224ac19f1aae35041798853092a354a673c0e701ba03a46a98d5d256a33ca670c03901351dfe6798ce919de339c228862b04fa1dfa491d2610ff9215625d806107921144211419f833e35c23fdc4bb23ed1f9607380dd19d5067e0cf82e71246346a0dec1bd01750c4e225877e833f067c00487690eb21d9c3ab83130db2331c04984a5004e0f4406c84b701ea1bac33f8d1b0fca11442258d768fcb1d6c5e943138b1e134c6b5419f9ae2021c0cf82e71ada0c4c68d419f8eae331c049875909a61da425283d1096e009c3e3858f0fca067c0ce80090ece1b6406c862301ea028c375867f10aa1fec68d4855a4ce354c68184c908a245423f2cd711a36163c3f2885505ce248e24a8d6c90ab1d5c2c78d6b01261d642698769094a0f4425b806b00121d9c06c86d901ea028c375867f0ff735b40cd8451092a0a6c53747e59ad635343e3c75b01221d5c17e82bd00661d6426984a4892b021c189c0e908a247ea0dec7af24c201e20d0cd5f1af50026004819981d235b2004c009037a035406987590eae06840cc8d1d22b6357c8ff4199834206f4004928d243207b406a80d300c2066418981ff041e355405d87ad117a21246b38d5f0f8d0c4e8e081a10eb21d5c189849522b649fa24acd811a0e130492b43139a4e470406980d500120684189820f040a06640de928d243207b403087590eae02ec3d587ad117622f43ca88491aea359c8ad8d051a5a35ac4918495000e01da189c0090626034c06a81a1041d0c4e1898009034235540cc81bd251a48640f6806101761eb445e884924321f1e3ac87570f6b35346ba8d6722b621046b54313801206846aa81bd251a48640f680d501a6018418988571056083c14fc7b5017506660d0819903fe346a0ccc1a10012035406987590eae083c0cc829f22b6357c93f429f8342359a107cd2505e2359c6af8d74833306f4004928d243207b403080bb03321eac45d87df03da084469641999ab608140cd87fb01721f1c0cc820f1a690666004928d03421f9405c81990336070c42a81bd243207b406a80cd00c207140e38ce10982131c92b8d0919fa33c46bc9293238a34fc15f803d044e0a7c3fe88ab0f061e643e1801500ee48241e184430a5a10e2670cd39097636223f2d267098e355a3e3c1c3034221540de8009251a486406a80d300c21d5c36c87c71abe35fc6978d4f1af611a40e387e519de1ff494988ab23de35f23fdc009251a47049138d5b2382066c0d08855037a0024946921903da01843ac875701761eac3d688bb117a1e543fd8d270fca456c92c819b0386081442a81bd00124a3490c81c5038e33846ba8d33037a0024946921900c20a8c002892300ed338667a8ce1252633fa3f2c1c31a5e07140e38cfb19de4a4c8e287e51a7947060d0800901aa034c6af8d669afb1e6403d4d5b8342346a6aac0d501a61d643ab8d551a6235f46c68d5a9aab357c6be84bf1af534e63ac875723810c4e0d0800901aa034c3e38d5f1afe0c4c6bd4d1b8eb21d5c6b38d7122b6331e2c78d6a90a7499c2c78d54834306f4004928d243207b40308853239606846918d151a360bc405d41a190a6002494687590eae1d6c9128d3903422fc46a68d75198e34ce34b8d6a8343489469c920b03da34cc910925903423412910d225244134ce91281991a6548969058853081e002494687590df61d5c382820903fe470c6a68d75198e) (ReplayFast.packedGroup 6 0x12561b0849502de358a24ac6fb02d21c0c6a68361034a48bc32f87570eb6350c6b38d750c561a5c0d08bfd033648f454b41a59ad635c43ac87570b1e35d434b8c9c82d306940b483618012334a0d2c2f900d607040048361198a348468680f901da069424980d886c30d84663922f081e346c17c806b00121d6466980f913ae03621b0c1c1034a083e6b680ed1a5907066a682ef1a85069690c84b909ae48d405d87ab1176213c36e8d6d1ace35cc22784de833f22643de419989b2331a004c19f001201843ac87570eb6066468c8aa9011e47340e0820f005e00c407f84951ad6456c2528d6701ae12e426984d1034a0af49138d71011207e41b080ba892b067c5548d190eb21d6c0478009038203fc011802f0332083c68b808b092a350c9468d4d0f661a5c6ba82ff0d7e136c0fc8d7109b2339a26dc06109b602ea35fc4b9098634d226dc0610f5e22ac3e191d302911256045819f155234643ac875b011e00240e0810b19f247b40e18199041e49dc6ac92550f2e22f43d1849503e234b4902809919d912560cc8d59033e2aa468c87590eb6023c00481c1021633e410792550f2a22ec3df87ab05d6022c07f80610176052c25c84c50a5a177c6b8436180c21eac3d788bb1156213c3e184db1a1620f46c3420f80120394073922b0fc906660cf8d17001201843ac87570eb6083c68c8aa91aea023c0e0927700620d8404482f10d2e35ac8ad84a51ace12e426881991ada35c422881f917410d860d282f51a99083e0cf80090ed21d643ad82f9033234646b6808f23da0704011810b06c2067c5548d1924ee018425c84d309b2135c6b58d711ace0f2410744938ed2322a1b0c0d901ea03ec0f5420f88a214e403b8421037b47f43ca41a5833e00243ac87570eb634646a6808f245a07020d0cd431aea1d6438186fb0eae197c6b3862b194d067e0cc8d6d0eb21d5c0cf84bb0342456c6b541a1897a359a0cfc1a10ece1ba40de81a1033e0d84673419f837a00243ac8361033e07d469c8d67245234120cfc1bd041e0d840d0819f010e01843ac87571ace350c8ad849505020bac6b58d4d017608a43d68ce9117a1b643e688490192030c8e482bf05860b046768d3b00aa02b40e18493053206921b0c4d71acd06f60d087670dd206840de8ce700121d641b08d091a710d8622881a1010e01841b08cf701761eac45d8795041e350c140807a86c3083c1b082eb1a850d860de808700c21d5c05d8d4d0f8e0bf435f8ce2841f06846ac41bd83421d9c37484d91a7211440d0808700c2083c69281a10ece1ba426c8d3901ae032c22881a1010e01843ab875b06c2353415e822f1a86356469d82eb050200f40de436188a206840438061041f33dc8fb41a18012210417b820f09720d843f781a11a621ed23f7c361097213243dac7590bb6361a1b0c4b90eb212f42ed87ee841f35b442082f700da067c04380090eb21d6c1b0820f03ea340c07d8d391a0a03642ef854f011a25bc6b38ced032a2142107c08700c20d8442082f71a66083c05d87ad117a2124946819f0eb21d5c3da83611a6a2102699c45110824a340cf808700c2212a645c08d012612ca425ccfb23ed20f629c814a86c30d8441e8d3909aa359a41ec36110824a346999227033e021c03087590eae02ec3d688bd10921ed21b0c841033e021c004806108a2322c0fa8d391a0a13446b583c9091e212c455883d06c1322e420928d1a66489c0cf808700c202ec64587ad117a21246b884d11ad60f242474c8b88a234cc420819f010e002403080bb0f5e22ac41e8d7519160d861b08d609917171420787590df61d5c382855d1a0a14e464586bd08490d8617b806d06c24a2c13b802f0c46057c29684249a67135c6998d669a7307dc6b84d339ac2135c26c884105ee01b40cf86fb0e0a1b4436e827704e60d84116855d1ae21d646828d731a7614e41458aec99f71d643ab875b17d6327414d8d4c99c71ebc455883d19f52156388911690a70bbc8e748419ada210442a84b9097a130425d88531a7121566a18841010e0024030875910aa177c429852d101e34cc228912d19c521560cf808709aa13642688d671aea35ac31583c91a4e21526a0c83b117a2122694c09105ea0362671c06108a234a2420c19f010e01843ac875719c621043f78d711a86359c0fb806f22b635ac6a2880f01761eac3d687af117622f445587950f9a21243e1848f0786004c6a0844308ce10e46b7852d0a92052c6824d4580120be436e8d451ae6353423482ef1a9d1fbe3ac8757097e12ec3f74d4f80c247da6a3c06101761eac45d879500f200143f54d458eae1d6c04882b91a7b0c6c06c484199c6067c04380610eb21d5c06580d7097235c46b381f722b6135c6b5880f1aea02ec3d587ad117622f43d08849091e001c69e88411a9934f63ab875b06260ae469e8cec9a831d5c3ac915b033e021c0308769000e004c03c81a304fa070c69d9293096534fe13e911e9a7b0afc04d4ce3810e018420784bd08a2338c663880f23f235c2694c40f084210941e183c919fe351c6c24ce388a212f404380611ae2350c0fb8ce3101e47da671c4bd033e021c2698d6b0792349c42a862919c5349e41d88bd1092123a14bc0611a51088e18984b2833f06646b68d2704460a5c69a921f052e0bdc1118d27052e34d46ba84c1041e)))) (q (q (ReplayFast.packedGroup 6 0x38cc3d68ed302ca41aa3d6c0eb03de071434c92548f5705bc83547a982d641aa3d1d26300e91e662fd80348d7f227c40544df81ce49521d6c72f0e9903ce0799001208a3d6c8158f1905d6021c114820f1f1e03ac1d68e9b0586071c150880110f21ea404b8041092b3b4c220c17b20d50eb6835804b01e23d6c1078f8f045204140fa808705d60194034844105421ff445587c3075a0a0c04090b7030a11e40a590b30a66429a1d6c0eb0759110607882bf247e170c26f43ad84520bac220420f830241aa079c20f200241147ad902b1c663c6483580f301ce08a4043828105d612541d646998f3222ac3f18210892b04140fa80e70452021c14082eb00ca00ec92a879511761df43df87e9249e00540a5826909720f0c20e852d214e01bc03d40f381ce08a4043828105d603cc7c78495038a0eb676983ad0883204415043ad85820eb203dc06500f611043ca8623117648da03dc07500f600fc22188392141129642784dc892b04140fa80870f8a068a079c10503ea039c114808705d603cc15087fd11561e6492a826b1da60eb61a18fce81e703cc0738087011a0afc16092171f9e3b4c02a9255015a1e540e188bb0f96068a115c06f0881083e80090451eb640ac7198e9b05d6021c11480e700720b0c150880110f21ea404d41a58bb6177427d85aa833b1dac1dd416982c60d1a05dc82b109900de6b0800902d2067401b8193001202ec94687b31552334c6b58d2d1ab2018c0f8817b011603ac67c8101030a35bc0d282031ae2083c11541a5806e064c5548d2d033a35646b581f100c64a343d981a523d9083e2628d8c8177067401b91cd0326002405d8aa919a635ac6a18d2d1ab207c40bd808b01d60bac67c8101030a35bc10791ed040635c43f6822b8a62204a107cd2d1a860bac0f880bb034b070c6b680eb011647940d241c1820205220cec7af033a00dc6b58d6103262aa40048cd3075a01b407c817b19f2040404084431a5a07c4031928d1a9a35b410784bb038208ac9458697005e35d48dc84a501aa080c6b38d710a7233ca0e0c063069e05248fa87be833b00dc0e081fb240a0672189c00919a1070601b8d6b0012334c04787690eb21d5c3ad81c106260bd415e802f037e07ac0bd8d608383002466983ad00d203e40408443011634b40c98aa903e2473405d81c11ada083c3fd43ad809a023c3b487590eb62ada05dc06300ca340201bcd191ac20eb46b58037251a486424a921f0d7e34b40f78d5901d64a343d984a51ace019c05d87ad117a21241e48ce709b235c42c7848e8d2b08b412a44db82ae156224ac03709b6002466980f900da1da43b3819d0dc6012c24a80808b6f10c42ac44db89b600dc17b875709b2129436c86dd0c4635ac35f8d6d041e359c6b9844f00ce0f248ab44db806e4a3490c8d391ad635346b8858f09b635c4262800919a64a34252820f1ace33ec03380bb0f62226443b85cf0a7214bc68281711add129626b8cea806f34643d78036875b00240b4c18119a500de0b48d6b243e35846a180370759068617e86d8813f01a40278080806f13646ac8d2d01d607bc3b38d4305d601940048cd300d2021c3ab8d6d03421eac45d87a1094a034c06086d90dd61e8c1118ced006e013c0e3809f0f6a34da252c7590bb50eb669681ef010e3564075806505d635c426280bb0f62226443b87ab117621d42c786bb0ece0efc65e87590eb612946128beb0b9e0eb43918771119a234446788c3117e208445185b7220e0dd45d245b78d2a1a641c487650df2072427185b68b2316442c491228f6b02443ab875b24020ae23d1c04b044719fc04042178f6202ea103c16f06e1069625d925c834312ec05d80ef01da34aa0b4cd1902d2068410386fb0012334c06a80c1019a1da4381819d009606942568657079e11cc21d42078ed2088c6b58d6d097605a406980d50eae1b6431186dd1ae6350c6a880650012334c0d0808703da1d640e0820703fe083c3f5827f1a76013c10b9130840f1e8c0b482070f5f002466981811ac11e8e6b58d6d097605a436e8d730342103c043876903fa08141078d1b0446350c032800919a607b406080cd1096110c22d91bd1ac9085e21885d48343021c0b481ed01aa48d46638d07101e35ac6a18d751ace35441e4862b042e341408281a10d2e353467a92ab1a76010c00a8781117a1eb441d80bb2462037c8e141a18df6350c06a8cc71aea359c315800919a61c0c32f87690eae1d6c0d08bfd0b1e066c6b88a971ac207fc26fc17b03c9085e6a180d5198e35d46b3862b0df61c0c32f87690eb2051c0fe82171a5a163c0d086971a9a33d418981c703ce2a1224ac47f0959069623c808082d305a4189819d8ed212ca0ccd241013505a638186fb0eae1d6c0b4819923c607d469c8d6b1a8635346ba8d05245e1a5c32f8d67034218ac0ce8bfc833334640fa8d391a0a48bc0cc41698eb212548f18d4d02d235ac6ba8697034a176c2078d1b0949069626a81a482d3353424a91e30df605a4004870519a635ac6ba86970342163c6b88d61030a156494c44959a3205a426f806f09ae0be43b4836101f2125226fc7070df60dc490c87590e0a48d46638199097215746b58d431ace35c468283c90a72163c5ce8aed04c2349c21344959a5e03620b4c169092a478a26dcd750d2e12963ac87571939) (ReplayFast.packedGroup 6 0x42c40e3822905de22cc7e7806520d60a8c14290b7012e1e8a1c4c03908ba32fa04bc1c7007202240818097108e1df426084bd0786231c85c90a700ee18f4221843a854741ac17781c7116622ec7e7407b80f633043d48cc280f7099c800807b050a09f4177822900ca03cc1518fcf216e41ac74d841b1f1e1e8c0e3803902060e241d591de88370ed43d183898072022408181cb11560afc18f86dd01ae42e485884c1241a1e1443c92610f061b2403b83c30826188c221843b214d0a8e0048fcf216e4a4c0efc5c3032b1b843b6407b84ce4004177822901e6077c0a3807b07123a6c01c80750f2a1e5c3fc92530546065404c43899ad233041778229011201943ff92171da6040c01d80750f2a1e5c90187f90efa47644249233054617a43948389032a049427386f90f220d6203dc0f32002099c0ef807b1d3600e403a879724a6106c76981611f1e071c04c407b81e6400413381df00f641aa1b7c6df0ed901ee17787ff00f63e3c1b781651da510768c883ae86df040c01d81c506dd01ee046806b05de08a4044806503fa485c7698103007601d43ca9203108e1df491984b90786107406c90a705f201ec85c854f099a42d220dc1cb0131077e78c81df1f1e106c74d8039038e231c03a441b83be330c835810508363f3c94985c324d5077e1778cc320d6041420d8fcf092a022403281df1d3622ee46787a386863b4a0efd29525260be40ef90b91da600ec03a8795197a42c220dc2ef04520224032803d04d61e5490a9203108e1df40a5923309720f0c296841b0c4608ac853449587560bbc83583b5076e3e3c45e8ed30f463a6c24a87ff857e0b6c45d8fce892b002402980ad03c21db2220c5ef0c35099e7ad8267041e125471984411f1e330476980410fc112560e38f8e84cf12541078e331d36400422082ef04523e3c66088c104ce1ffa460c8c1054112561078e331f1e071424a4cc383ea3c62660c1ef1f1d32fe4668076997b130442346998d3201d25fec5bf0ed92e8619a839c8ad715ac27991b4973b0f142104aed8d9a03623f8c8970fe12ade084815e8fc3084404c92530fc12aa6453840c8f4700e40e387a2952f0bac31386c8924717bc35748c781be2332459c2c71165048e4638122915700e406e88aa919f072c081803901ba0dba466c79724a60262465d25b10a523268a28254918f48543db450f8a1e0492462d1dd04211f3e0a587cf0345230e26b83cf0875230615f926d0b860792252c847094920468a3860e85d308a41748811054122fe30c840c812f1edc0914005812e001415048bd83de071401d87a29177089c01e82a1124601d2459c043044e22ae04b9297054122a63b288330761229e1ea83d30e1d22963bb875486df1ee403a420f841e38ca1b3c3670e020dba451c1f72425066604281988fd701943f5464180de1902450c1f1242115562aa85568bb304e42ec489f898a48c244ec66122b107060f881c0844701a4111489b83e24822008c1f1002122660428ce0912b119c8a940798eb24502030c06100f101d6030807480ef018403b460d8e261832307c7130c1d026e042809a8543022415041a3810e068a211c0670845025e04280968923022c248442180ce1082213c067084d1096033842484d30194134414b80c6052a0a6c063029905260318148891f022c2474099810a026204ec0850139145638a85148a331c5428c45178e2a145a289c7150a250a8e04482a28e7f1c4439f47438e221d0a288c7150a21184638986108c131c4c304460b8e26182a440c8b31149219e4598866903322cc40c487b9166220242cc8c310b1201e46188068faf230c3eb478391561e0a434c8ab10d11eee45587ba908f22ec687477d91761df241ac8bb108d20ce41a8832905320d4414480d906a20323fbc8350fed1f7641a87dc90e321ec438486190f621823edc87b0fb5223e44f8894911b227c4464845913e2112441c89f11051e2e467878a9113233c447482b919e2222278c82b09e1225e415889c90af20ac42b487990f2226a43bc89910ed1ae645e86b88f0322f43c04837917a20da3f3c8bd0fcd1d96465876490eb23243b2485991821d92429c8bf0ec921464638764909b23143b246f991521be2425c8a70df11e2e45086f88d73225c35c44f190b213c200ac78b00291e0e3c180148f031e0400a477d8efa00523d1c0e500c21e8a424c06510a521060828063240d20f6036928a907702448b248398eee45b2138c06d04e11aae3ab86aa84f301b413c427580da09d2139c06d04e509de0368276857b024415e42b581220ad215bc091056d0ae604882b89043024489042bb81220aea1ccc75b0731169e3ac85a68d5f1d5c35745a98eb216a22d5c7590b5516963ac85a4887701bc21d415f80d6057a056c08d01591ab63ab86ac8d631d5c35846a98eae1aa2040c06901010e6e3ad839a872f1d6c1cb480b811e443a0ddc08f037506e604781b8837f023c0df45ad8eb216b221ec06f087910fe037843e887301bc21c4801891a00da3fdc00924bd1fbe39691708fdb0f5c8a147e9809e44c23f2c00919bd1f360048cdc8f97002466d47c5801233623e1c00919ad1efe0048cd48f7b002466647b58012332a3d9c00919911ec60048cc28f5f002466047ad801232fa3d5c009198903ce0799001208a1ea47c78f5b0f56)) (q (ReplayFast.packedGroup 6 0x23c2d9819b06460e847a28e67059246d2249c4931196338a4f2d1110ee1232e49f91650b5e0c8c38f83a10e22024c04888f5137216ec4eb84e50336232c4f989230d5e27942f086b72245232e19183a10d6a232a425c84b23bb218428851d78b8612ca8b2c08d011e45928e9c3232241473e42c88af0e8547362b98556a387470c3b248e9811a024447451cb811a023c2e0814303d1472604980910d6a1adc4c0892312f527ee43c920c923f27ec48e8663123d27ee335867113f5471e463884c9d1b0b1c1608e8c9f7b032c0638093011e45c42ee85a89cf339e41618fbc91970a6446551bd8bca182a8abc4e50a254506049808f0b7213d42d548e7828e0d62470c8e122ae239c01480c702be25648de9141070623fa31ac6350e1d46f68a988ff07460c8c049808f237a20a41c6819b13ba13ec45551bd811e23648de89dd03363d4a8dec093011e13ec2d685c5232d454e2ba8d138eee454a465c091011e0e4468988ca9ce3223c4124cdd90a2220c3044965911e1a72474c24f05c5238e66e869c91c339c48ab88e711d22594471871f06461c442d78093012244b447083a1224223ec49186ad11ee1aec35b916ba4921dc2896c08d01220c641705121874242824b2c8e912ca39c2765c19b05323d124b2cecb0ed62592765d13102d602340478eca91d323a44ac4eb1a25a3d4a474ce710b5e1c448ab88e7028e023404883230e3e3ac4474839f06b2205c40c929b10b220c488383af06060b1417088e09d63031c8ab80bd011a088489881652241395e72b8eb09ce345ac7384eb78e3e46f2738c0c70052057c8b889d69caf395c75b81cb1ce1471694d88169d633ac479c51c3905249ca8b5d15711ce25640a3916aa3830f246bc516b8e3e0c8c8b588f4a37b0d648bd91b98f2222e21e0c7e9078145ae1d1819b071a45ac41151b591960e328c8c0370ed945c6049808f22db13ec2d55165843a45628abc08d011e45940b09156a2cb02340479159826a078a897c78f0a25239e89788e7026a44bc473808d011e455e2e181e8a2a71cbc3a8515186b20c841a34ced99da213269ccd390a21331e3888cc6a25f450489751438e5e15d43bc8750a28305940b59131811a023c8988e571d633ac40e68e689caf07140e38e56a263023404791309cef072c73b51319ce23ce40e58eb6a25f44bc046808f02c23b2e7a98e9303963b2a897c08d22434484896ce93038e3e12890c08f1ea5445e17d823504e5443e85c822d107a1cd4196834702c20daa85cc2f71f9d42de37686f30a7942ce35a90b18d7a21644688f18a1431ad414c885324b60e2a822c767200308ec11e870e9f9f08b4139477d80ca08943be4097879e025a07dc0fb076a0c7a7c7c4c7079218ac2134f5f820a204a262c08b098a211a7adc13906993c6639087709da703ec753c1ff01b13a8626b843e9b1b0bd416a8d87845e0ad26c2d11d0e7d36061d283b08a9b13f42a683db0e1d0d76035835c9aff17943074d7d80ba2aa23bac71122160e948e341bd837a1082287c7750b290d76037855a86ab0d54378835c808f011c2874d7b822e46da6bcc7810f2d204e03188129aef017401a4d758bee35ce39a870e9ae3035c0628273003a02026b7c2010222057a6a2c4cf1a8935b60f8921d029935ae19a83968b931724360876e8f271e4c8854d698b8602ac0f54d6784c23fba6b2ca43074e2efa6b1c5e30c1535862f191d69abf0e0c1de4d5d870614ea6adc7310d0635663bb874e9aaf042c0dc4d5586320f026a9c7012315354629287090c35353e27a91b49a9b0e7c1c74d4587ae10ea6a1c6830e9934f63bb876c9a771c2c30f4d3990c221d269bc5b909ea149a65ec6b3197934d63ab876c8b37171c2cd4d338d761dc2698c4f50a5134be127834a9a5b1a1430d4d2b865e0d2a693c0ab096d34961bf834c9a4316ec05581af03d1343e2dd87190bde12842d28d0f0d51346e20285289a331cdc2ae4d178e6e0daa687c6bb0b8a1dba686c851111e1a82685c4f30a4d342619683489a0f17148d64d05880a187a681c73702b20daa680c2ad073933ee468877299f317bc3544cf78b7612842d24cf58802186a679c5f3006922de43088b722f533b642f851299d71c648bd8ce98e321e4e3c988ac99cf1c648bd4ce38ef61db2670c1410a51337e2f985f100693376444885299b713d42d24cd98dfe169266bc3151a7922ee2d888ba99ab4a441d84cd382860d2a668c2ad0d5533360bf81e499971f743b24cc98bde1872663d1c70e793316156839699870ab4660c32f072d32fe11782b6997b022c04488c0919f4a1c44948c7a50e45ea460c5e50d4122f61918392917713942cc48b38f0a003413448ab8b7616aa424c3cf08de10e23ffc84903ea1ffa424cef103f23d7a3ffc1f71e3d1fe62fa86a88f5300fc2258423037b06f403b47a39d4e18ac75045d18ba213ec2d24799840204440dc46f9822e0cbc0dc464da2720882323c0f900a244ba2f4c10b03f607540dc454f84aa0cc41a34005a4a6490c00244e78bfa1e6224ac6470c9a1c3a20dc08d03d10f0e1ed83d90e1d083e8f0826880f701ec10780e921610ede1db876c841f01ec1078f8f01da42c2151c4e50b25099e196834480f701ec81540f38ef60ef204bc471087501ee7ad8267200203cc03d80c501ea03ec6608e9b1f1e) (q (ReplayFast.packedGroup 6 0x157c38d873d115a4444728806d00d23804315876e8c2714542af8e5112a227d41e6844300de01b401380171b56198432e85210afe103439986130cbe1aec8dd465d879a394428a865d00d239cc7e9ce21088a389a739c3cd02fe14526d5c65d12a201a46d5817f1c5a11247104dab93ea110c034817f0a4238b46d5857e8cbb2544221806f004e005c32e817f255614842bf9285081919762218027002e1974290867708191976228806f02fe4aa228ace731ca225444fa8069136e159c32e85151c861114726451592a227d44db856700d2197403783e3113a1d0c45788ad10ba444493885148cbb25444fa89b70ace3944221845108ae3f4c87b88bf00da19727e9c44b1d7b11448684e5192a227d41e6806f00d2394473989b70ace3af47d7ce491dd3432c22e90dc9d7b01bc034817f1c4643949454dab8cd236aa728c3cd1d7a39cc4a889f500de01a44db85671dd239446df4ee9888601bc036806902fe388c7f98469210e22fc91b89169d7b25444fa83cd1ce626dc2b38ebd02fe4a2a75ec06f00d23924841806d0686197632e89169ce704f41e64e519c92420c6d8c3431b6213ba6dfc06f00da403c7d7900c89df3f542338fd289db13b4233846921cd13b686e846b21c10f361e6806f00d236d476e84691dc23b342338edf0e9627d446e845d01d236cc0368ec100be13bc7288405138a13b44f044ef80de01a46da84691dc236cc0368ec1088622fc6d88ebc89db1c7439e88af115a21fc43290b70a7a183427684ef007a08946bc826a879b0f3422884571dd60f342288ee90886112c22a84511db23b9c06880cd1b7e3afc93588be9b7f01b47618db184fa245a6d6c1c71ce536ae33789e9250a27821e6c0691b610f2e034806d1b560bcc1758dbf0dba36b21a9c62b05e61e1491c842700260f341e5814f06a60d4439e878b115936ee6dd844d1b714b163c7873ca58720fc91c914f0f0a002c0a552c18892390295fc5e50d66182a95ec5ed0c394aee38486fd0ab1387670e8e0aa573178c304465d9fb209f480a46598cba1bf432c52b58b7e342a955d2ab08c6112c84352aba0ee115c83e52a9a1024a662259078917f009c00b88bea51701bc8404fc7a46e3f1c01e826b044a4a2a79dc52d0afd39ce042803901321e943d092612436211c03a825d029139ae7358f3b039639ca735c1cd038a39aa8a5c6f70de214f2728c0d100d601a42b78e51031234dc8a5529789561db2945c7970fce091268dc5bf1a354a1633b8733247d4a0e38c876ea4ff128435452778a5a177293ac5a10bb549c63778772a4d715bc2ee4d419a82123a933c5c1237d3d7e0fa8f5ea4c7033401191270375497e2dc876c9b27364c6ca81cb1ba9364e0e681c51b25366e03480850116366c2548e24a4bb43947114de380de01a4711844f1c59374e037806b00d2374c2278dcc906f01bc0348deb089e378a1f7c03f00ee0fbc41b8796a2871adc8a1472789c61c9a6d9c06f1b66114422e8ed69b6701bc0348db5088a36ca92cc3e71a954396228845d20ed0dee398837b23bd394603780691ca21144872426584d61e541328846a483138c28850858e620ddc92047a9878a1ea27f3c06f00da01a47028fad9f5a0a1c7f34faf80de01b4034844d08ce3812789c06d00d2381c7d782871fd138ae4d285611389386e13d827d1c35273e06880cd00de01ac2ee925d0bb526764aa89e904c2245a4a8c38324b201a492f8e2b24b2497c035806f0ab601b484a90851e263fe422a8533133a20e43968731139e2544130890ea4bf0344066806f00d617742ed872f24bb13ec2ac51798eb245e292cc383019a03442ba85dd20e1495e8cb9255875e494641988d89c3b09ec70e524f9bba0a0c6ef4f71850a0a347b8524985aa0c7a6fbc06d00d249249278faf050a37da927c06d00d209fc1458e06a49301b40348e4f203209f47ed4fbb850209f47dd52459a760d12920c06d00d60cb41b6523f80de01b491ec5ed0cb548de03780691c4609f47e342978f3620fc2288296a4671a943538654a4630bac3f5519383ea464a917c7090e1a08fa916c3c5088e1082915d14908753e0626b843a8d6317d43584f759f020a047ba5229818a030c36c459f8b3e46da913c23704e1489689380aca41b018c0fc920ca4430f7c387521d817e02f41e8805b006948662dd84990ba11f3e0fa8105038a1f3a078c0f10101200e1508803112e1b224fdc9fb0d91485e428888f0d35484e457887f0c1148463ad876ca41713cc904c7370e1d481e1f492018bca18228e6c1590e6e4734900520586ea4692900c4fb0b4a35142ae51ff894212d2257c5ed095d47ee39b8552a3f31dac24d84b2a3eb0ccc099834aa3e302ac17051ef87e6100c01a51ed8d6e0e94121830905a5479635e862ea3c709847fd51e18e5a477e3bc874e841f44b41644061841e0182164c2c912ed46d604980910dfa1aba257c67b0c350b2616484af13f1459630e870b0689450e12186109ccf047428944af895e0dfc8a189c8927f1c5485944af8a5a0dfc06580c7095e175c83885c713ad232e0158270895f14b43bc837f228216b43a787510b76024c04688cb08f612ba465c093011a00b400c8683081a12d22d6c0cb018e024c04786ff0bba16b2249c70d068d0b264ac837f127e4594249914111ea275c388808d0122) (ReplayFast.packedGroup 6 0x2c4b0806f00da01ac072830f11421a6405b81f11e0a3ca478584df10ae1e7a34cc9610016039401d806f00da2314806904f05021a62462c9610016039401d844300de01b4035845d08d208443f192610f7601d46c78da709be3c1480488c52021369e037806b2096415478588c5917e04042838124914322844b084691b4e0c3c00580e5007636a408081f1118936a603780690f7e01ac0ef8f2c9b4f23c4187c30f114301bc854430f801607340e1896101ca01bc03487bf017e01b4035805f002e117423488a11e0a39847918f2d015a12ac25482bf032a3c9c7858da9011612ec26f82810f2a1e74423878904160c3a450c06f00da3ffc00581c312c211742348da7039a01bc4508e98940316ec25948a1819a008c0dd8961001602fc00b80ad14024a4c16b85bb08d2117403780690f7e36b46d784a9032a36ac7eb9033011609f44504daf88d2117403780690f7e06548674dad8b7601bc25f84bb1b5612a42d090cc9b5701bc03487bf032a4362500c023019a06e41c3846900de36a46d78dab1b5a280425d90d89b5f117403784a9213d36b66d480cd004606ec2dd81b9070e01bc03487bf0eda36ac50084c109761b6c86d4dab8116429a6d4c06f05d6410a500c0bf002e02b415f81f10202039401d806f00be211c95987870f2a490c03a84df1b1e096450092a52041369e0e280e500de01a43df806d00d6017c7358f431de63d847b381f1095612a47b28195011612ec7a884df05d6483a450c2ef1141366e95384de9b1f39cc0378fe7199f09f47df43b7819e02fc1db831e938707344e14a01817e005c16c80ac93a701044e1c0df0131264e39b837092fb075c0c4496180d201bc71847e1839a1f823d7c61b0c271c24294403d880a0f32005c03d001601bc03486131fa6388a309c00b007a184c3d749458db61db2487c06f00da1ccc32d484f80d601a46e584451b9d200622792c08f5f01a46d98db889bb170c294403d89ba117401e880100de42040bf8edc8e930b2c04d44dd807a002c400806f20ee05fc76b43cd8bda186a01ec451001601bc95488010016112c228817f1db1002e005880102fe00f21e5c06b00d207cc0fc8dc0807b0f2c3a483cd00d600f429c8eae807b0f2c03487af079a1d24264800b100201b403584dd08ae3bac7578ec303f200f472d84ab09523b940ca8ec90116017c7ea403d80d21ebc01c80dd109e3b2401e83b700da3b0c06780bf00be0c7c36e82bf1dda0bcc0cc403d80da3b0c0358eaf019a017c01185c30b76060c0dd8eb9007a3aca427c0dd007201b4761805f002e009414082eb1b56066475f82bf0c32095226ec0691b7113160c181ea87971d24228800b089e20041e684c900d236f41e5806b1b4e07e402f81831b5203b426e884f098a211c6db80850952363a3a4c3cd00de1d2476e806f00d236d42348ee1128a01ac75681f9097e03a402f890f0949215e42b84dc928b01b40378ec105d60bcc76386dd1dc5243e0378085011639642548eda8e93002c309c17f10010d4e4a2899312fa28044b082658532441a01ec0e5121d002e400806f00d2002c2908daf1d9a1144767400b80d220041e6844300da01ac02f861309920d4c7678e271e223fdc22b81f90a72424445f81791f923e2401e827d01ca01d43ca91fd242a053444d800b002609942134353879a184c4e18069100211442278de31b5e05e46f080ed00d20c4c0358dc70a7207e46cd84c90eda01a40358dc7199e01b4700855f00be1d241a989f48c2720040378ecd210205e4034806f1c46184c7c349c380d20c4c1e6806f0ed616ec25392631b5a270c83f89d31ea936b603483130ed616ec93184a71c4a375c4e9c58f13a5270e03483130886200428f876b0b76498c25383cd0b8a01bc035845108ae3c448458f57212214e42c788bf068a270c38689b38e0215723c7c78f0a21243e0828dac900320041e6806f1c5236ec4878dcd1b6236fa487c5c506ba110c034890f1c561154226852f088e26cc2918e40921f17141ae806d00d6392422890151e620d0c29c8fd904fa243a400c3cd00d220046dd8edf1c6e37342e2835d0a5e271276fce290b8a0d74037806b1dce36fc7cc84671e52413c2988ede9f3301bc6df806b21ba414479584bf05020bac1a184ef02ee3e6446e88a09dcf17141ae806d00d6115422890151e623b9c82d4fd581ce0a04175884710261e5400180749dcf14e476fc281121d0d4e1a991ba9b7701bc6dd8ee71dbe119c76e4ee788aa11447734dbb80de01a46dd8db49c5301bc7148fd508aa11448474fd5a106119c840480180de01a440086e11faa13b444e8e4a9fab01bc0348fc7113a3f542268e4e900320043b64fc788aa3f1a724c5c506ba01ac0348dd10a7227126e6c5c506ba01bc03580691c92373429889c49fab01bc034889d1ca53f1e228845721ed3e5611487ea9ce70c0c1408fe69ca333a41824e2980de01a47118e29089a389a6d5c2eb044a0b2c0cc809b082e1e94932826890030344034802719fe1f0e40087c28cbb16c48ab4613804e005c221840d0bfe0394037806d08a211a48438ff3117e3f1a28acf9508a23e5a1e6c3cd12a227d472885150abe184c4f484190cd21c6c4e2873d115e217432e844b0abe15bc4db85190b6a04d4478465d8a2a0f340bf895113ea184c4f486690a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x176c79941258016005c0358069024a36440e68209023a23c4093c5c303d50496034801700d601b46e18245016e373c6e9874b024612ac3d881951b8a0bac4fa844f097a2374076820900be12941e58e50824701ac427844b08a23c9203ac5bf0a5101162d884e50a2101063d083c90ef9005e00b804100d201b47014041816e002c1228311002e01d40208125089e12f40c1855f0202048c296856f0aea01140f880ed029623744fa921b10261f8c175821304220e9c3c68742808b110c25e810101a2033c034805f1bca20dc04583c9117e376c0228225002a210c05d8f8f084e12446f686230d1a1b62091c0b7138a14e405b8017024a113c13140b58d961962020c31100ea009c0688cff002e09140c1800b020202dc036806900be129c2548123024e09640208e071bce07c40e680df13a61e94929921b016a052c05c8411029101060058041002e0c44122818301c6065441b81f10fc1096600b8311048a060c05b806d00d2017c6cf8d951b2e12f422780ed03e2368c36e84a505e63692093c069010a367c22781951b45048e46e80750952129c1888017048a060c05b800b023a033403480230246379c6ef8d95097a20dc077812703f207d46f48dd50b4207ac0dd4127808201a40368ddd05d60404221805f016a06648ec82cb024e376a091c07509520c4400b82450306002c08080b7019a01b4034805f004607c412c8d9f1b2e366425e80ed05d607040918539042236840e18d930b4206ea12cc1f10016010406f87e0838307c4075881280eb005c03a8124833f1dec1df412580d238d205ac7c1016a4aca03ac0b7002e111403a41238fc61f7c90d8847016b10540a5407580d238ba00bc0b708ae1144225800b0076002418882450306040422180d1019a01b428f841301ca005c05a90192016048c03a81951fd23c4c3cf81270ade1edc90a80e70bba405a091c451089601b4805810101a203343ca9215106a039c44d90170a5a104420a84a90bae404c2c0848e816b039422584510012017c09180b5024a07040cf819520990706004826b0f1d067e092805f0246114401d800902021e5490a889b082212a40ca90591f82022c3be412581ca115c228844b0076040402f90d31bee3f6c03a82250f2a1e5c90a84a9113643b4208808b0f0102d602f812308a2115c00480b520be0b6c1db412383e2039408084df05020bac3ca9261242a480c44d8419082a22ca05ac1f101ca112c22880090202017c05a8195209a137c14082eb0f2a498446d8785242a105444d40b581ca110c228803b0012040402f81270f6e067c0ca92150f3612a403a84df20b2022c09240178886112c228845700760024080806d016a005c74f8e831d56049c0cf879b032a137c747401788ae11442258101088601b40919019002e402a091c1cd010a039401d810100be145403a8123024b07c4072803b0202070444d825d04b2104420a8d4a816b039422b845100760404036805f0f72049480c80b51fb51ee6072845101a203340368e831cf609ac3ca921501ce226c93b8ea8824b1d2c072844308a200ec0048101039a1ee43dd80750f2a1e5c90a91d91136049429685070afd1eee0ca8f128f730394228803b0012040402f80b50a2a137c3c7c1951f8114560e6803b02021ee205ac0850169104e221844b08a2115c01d810100de01b402f85151ee63e8c2098e75010a037400b8f6f016b089405a826b082235e200bc0dd0076005c0128619024e09543dd82bf0f4a2262209c06d1ee600ec00484131ede049c0cf81950f36137c7bd441380da3dcc01d800900be089425481951f363dec04583c91af2137a05ac22504fa021406e826b0f2a4854901877d0296104c05a82688a3f002c05b82450622115c228844b0076060c080844300de01b402f878f0a2a3dcc7d1851f095622fc73a8f6f094e021406e826b044a47047cd478f816e115c228831100160404221878f0a3e12ac3df80e71136254479d47bf81ca00ec03687c1229e494c3cd89c300ea3a0c755827d117e39ea3c7c5af016e115c228844b0622157c122800b0886033401190d30e96170c2dd85bf037615fc7b1852d0f9e071447e88ed0e8613943c7479f860601b414090191e2622fc8054311816e0c4422a845121750ed60e681c51cdd0c4605b800b023a0c4429983b513891e762e28e508f130ec43a4c83109df4a1c18243b580de01ac2ad92b50b8a25444db856713e90c460348e36848b09140348e1e84c7254472889f482930104042810103e2270c06f87a50f42486c3c1884704c60522187d21b0295091605b845120d9039e0fc8539029502de05b806f20d102de05b896100de0c443df80e720a2119c82740e78f7e110c1da800b12c200ec0378027002e039c42b81010e921e7c6df828105d6137c3cb879d23b21f9c3c4812709de0894187840d0bfe0912187c0bf002e141c09281c3061d1e7e03784ec8e9301bc27688570202039c01d844300de36fc26f879724a6476409387491d46119c75247498e921e7a093c8bf0a0e049a42bc06f00d63cac2338f288f7f060c05b479f80de3f321dac0b712c201bc0c183b48d331a6422e846321c11a668648469219d0ed6774846708c24322188c3b500de01a43df8311032a01bc0c184ec8623033405f85c3044102de03780b71f190c3e18880ac816f) (ReplayFast.packedGroup 6 0x21522c1c669060a236c45691110b063b1a79dc65b0cae135e26b843887bf1c241ef4f3583261662792c57d226d0f7e2df84050a5236b438585f307be0e6467e810b01aa3c940dd4a95952a1adc5194f238eb63c8a799c30925453cc62f38cb69e5f1cd42fc870e9e5b014c07a80ac9e57171c6484f29993e16cc5484f278b7e029c20384b69e4b16fc0498ce1006a0f4425b81d90a513c8e19a920a88a7119422f845321913c4e2e38c8c9e231c2c1cb4f0d87c614a2785c3e31b093c1688e873c8f3f19a43cf8e289dff17b433b861a9df71ccc3874ef58d661ad45174ef389a61b9a776c5b909ea3ba602e80590a513b9e184912a9dcb31dc5a6879515c93b8e35e8e2923aa3c62770c6b510b13b7e63785b314e93b763c6873e9db71aec18186e89b7336e42a94d858d66361490048858d6e21623f1c3e90fc647744424a818b6a2a0276cc3a513853b5e138865e8c07180c8914ecf8b623272540c5b115013b363ad91269d9321ec4184eaf8bce139438a8741112244d445d8eaf1a3d3b1e35e87210edd3b0e2728d389d83090c88f4ebf874a21d275cc67115e93abe14a8eae9d67134c3714eaf83260c841ce4ead8d123aae2be8754907b007441e4ea9863e1b9a752c82b11593a8e2f1871b24f533ce310861d081233ca74fd2b10dd53a3e92a8db29d1b4adc3754e838e160e621d6c5750759350e39787771a8534e638a8d389cf703d43734e798e6e05642ab4e778cfa1d3a73ac67f0dd539ce33787e29cdf19fc3714de18e363782735c3030dcd398e35d8db29cc30f749104e5b9c522dc272cc7770d061b8a724c6771bce1964373841510d938be1208de69c57158c6464e298bce1af434d4e25866a0e62703c30305bd37de2b391c69bdb44743a14de98cfe19626f3c5ed0cee18726f2c4d30dd1378e28181b70b4d3786331873e9bbf1ccc32a4ddd890201442444ddb8ac629ea6ebc563191d37562f286b31ba7451c3054dd18bca1acc90b4dcf87ba04648a48cfc9b8703046e14dcd8e5a197a6e5c6750cd22c126e3c7230b8e49326e1c1bb018a00c467e4ce18b7e101c6704dc18aca323a4d8c00b136136fe0058984935b002c4d64dbd805e00c415e80d719f9368606980d51b4136ee1fe87ce9b5b009c6d64db98e1219526dbc4fd0069230635988c09b6b0f8c3e74db38e4a1dc26d8c71f0e7d36be10a80d89b5b034467e4dab87be33f26d4c5e70e3644d46c84da7904e22ea6d2c4d305fa36826d1c23d045e18726d0c2bd006633f2277c4ef11a5367e27f80349b37159c62d4d9987fa12ba6cbc36b1b2b080408881ba9b270f8c30f4d91915e1cfa3cfc7190f3e224a6c7c3e30a2d35fe33c85ed1afd0f3633c83cc9aff1cb432a419981c606626bcc035067a104e27f870e882310442094d6d90660eba6b2c5c720e1355607791f69a4f1acc617453f8a7e063a691c025019e0af268fc5e70d7a1a8a68ec3e922b9345634486ea9a23033c01a4ccfa58a144255bc05d096d274e1ff84b693873354885499b8812094430f49618d0a0ff424248fd83f60362112c319044923b620484b691b72164462c8af060922fe0318d6c91671c6488f48a185fa1b9a44fc00b1335213e389884e913b0bf43724899846a0bec15e48958d7a2fda42bd29d0ee1213e35985e51a1920ee38c91c68f271d6c91247818e4a1e4a14bc46b0f0100ee331803a81d303a414b48379ee23dd241ace8d1cf1208627d91cc900319ac8f144df8e3a137a0e8c3a303a11f9e22b88008fc71acc90347e18b7647fa2cdc4eb0b350e2607183888fbf019c44f47bb8b7a1eea092c20302491f3e2e18d268f8f1dec6aa45ad8e5e16b203cc6b31afd002600480788f63021c3ab87590116347c8ad8d1d011234549468d110f8e348c38186fb0f611f063ac875b037e00c43ab91eb01aa33f401b43cb84060f2a078c1352409012e02580f08f7f0bec41047bb835e16a23dcc5a70e1a0e723dbc4d905fa03623d8c62b0cbe27aa3d0c0870116138427a859913a91e7e943873e8f3708b413847978ae6156a3cac66704861adc6b1478f85ee09da3c0c46720311df611682748baf1c2c32d459f865e0e6229fcab70321147e6b2839f0746294a28ac39f07462952276d08d213a1a5c81344df8ac6138c29f43b5876a39dc79e44918e6e1cd421e442788a21a6220ac7350bda1952208c4111139104e2088e4f112a394a208cfc709d90f2e08c859e876f08bc12a431189ea169a135c2031aad098e07184c1033107462d981d084b31c3c45382458bf200d2112c77b0dd1084e11a883a839b04642d191b682933eb41408cce824b134493a41238eee0e0c3a741038bf6127c35440cd855a0b7a05bc2f704e5010602b80ac80771c6c2f192130e7d005e4db85631389002e03580b7002e002c01d845508a23cc201dc06b00d237442268dce801701ac0348017048a02dc005803b0306370201dc45100d6060c77d400b80d601a400b87b1016e002c03681250076114422b80cd00823c1c79a8e63032a270c6cd8f0c808301ac03487b10ed616ec93185bf088601b403581231e0e3cd47318ef5094e22fc04289c302063cbc0208efe819b03342558122819b039422b845100d601a43d880d1019a01b402f81231e0e3cd425481951e5e3c3404584c307920bac26f8795106a211c24781f30b02)) (q (ReplayFast.packedGroup 6 0x46546588711199e30bc57e8df7874a3b9a185c32f0615371e5cb85b11749231e399870f048b17dc122487787f612b2185c30b0e3221dc6e38b691bee050c2e088c70abe342c2958dc107f6316a733cf2f0069371e185887702861acc2f287190696090488f86710cde17046e388af22f6157c29583fb15b1371e185887702861acc2f287190696090488f8671073206bc0c985c110fe1d0403c83e30a5213cc57a8aef0f3e166a43bcccf10ee2da435b8c7b06161c4c61983a520422c04767867111b521de667853b1b8e21dc2af85e50d660c2c38c81350696090488f86610cde19c489c8ad9159e2b9455283a50b62158c577924b086212242e2816f0f2d371e2f286b306161c6409a834b04820e6488f81af1d7121de2c185c31d7e0c2c35987190e2645ec457887f10ba1d0443b8135069609041cc807903260f8c6e38ae50b6220ec1d28aa49b8f371c60a48778d6619c489b8877169a09042d884e51cce0d2a75fc30b22461c6475f51bb8b8e2d628d4c5c719d13afe75f8b5aa2471c640d785bd073a0a54891514b8e3e3e6a786c3f50a513afe89b8af490cf00cc12a430ba32a0c2c0a1834b073206bc64f82410b8232d42f2916323763244795872310ce157c29583e3248e183a433d1950b0630d4185814306960e640d791950482064c64f8cb522c646ec75f876319221c8c2758f2b0b8217945b5871307be2c0c78683090dfe1c248d4887b10ce22048de80790f2a452c33083e31966103c25b865b014e1a528ddc143069609042e085e513ea13cc29483e300ba183c43e91111eae32cc39982589d7f0c2c2e08143232a32d45b591631e563afc2c18c34a2af1bdc2ca51378d66090c89b4f9b8bca1acc7cd4ded9bda182a891d17b115e22b44489111118246b424685c50b513f9e1d28fe6a22b1acc43b4f0d84821d6c29483e300ba01e412a887d228a444438b87729d7f1c4c1d28ebf109a21c443d859500f21384786504f8cfe44527cdc6711d81371e3cf88ba86170c2c8ca83df1961172621884808617160c8ca8cb50bca2dac8b191570e2630d41d2904f1f5a327c7cd885911a23d5c18580f117690c2e1d2885911a2205c4fb8725232e36cc89185c92256371c2e586c3064a0c9c184830b2462204c1aa504fa32a2dac61a83a5065e458c0d7839d052a2c0c1218309209e0eba8d7c807105d3bee27e85f71df5458e35b86b316e5455e8ca8c7ca25f44bc3a14aaf8ce22aba41cc24310721d0a8a3c32f1e7944e6331867115fd44de3388876a23b1acc5b04b538d6e1acc5a948778e7a20e688e91bc8b9f21fc42e91bd1072144a10bc21710ee173a88ac4310cb143a639184eb0b8e143c3b950d9827e029c09343858d120e12866c33d073142de2e18d3c9cef1ddc39883771ced20e608e928e8ae31cbc2b88838a14f09041a2509f8ae21d4a12cc1ab011e1d6c197814304b214a2845c6bd167541fe2f2869ca0ef451c900496590a217944b2505b84c218ba82cc16520ab05ac0f2505187f63d52827c82f100e0b3a826c4d31cc233f2825c0330a09410e1e1822a9bab1c4c6ea477f8aae1dfc2ac503385fe489a810c1af0731405e06285dc9d7f1ad475f43df87be404e0d7859e9e7b04d41a54eafa22a45ea6c7c5b109ca0d2c30f811d1b1d3a0e27e91289bef30cc667c37f0a750f7e1ef85c307fa1a142568dad065e3dec8058ccf1d0634b430e81ab2559310e27e870e8f3f123425643df87be160e3bd8ecc87bf46541ef8c4318fa2d3463d8c6f182a30fc38890210d6a0e9433b8c790b061e7a621d195188632d46198b690e32366c463c3a5118e2c044188fa2988746546218c53193e405c33b8f3d1935310e2d887150b86410c38c8df7202a198433b8c43181230c42b388c711a63d5a621c71909ca16c438a90330d6a2d145b38567235e22bc6d48eaf2026310a819c5b10e2a412c2b390331689412e38c85b1198e231c1d288d31eae2d9a6fbc5b10e2a263449d89a5074a1ad46fb504396d630d44fa86b5074a4054429867722223d5c6595033874a236a810c89f2029405e0059015865e0e640d5900b1ef6333c30d861d07ee44a2809c48d07c612b2806c86b0b29402e09f825306950e162be8385227140261be87529fef084c1cb4fe98e423132666c18319993f9e18492569fb708b432d4fd98bda3f22741c68507323a0c19d833d23dd3f1e3998fc69fab0bfc1384fd388621222113c2270f061ff49524fcd845e3d8a7e4c4311bbd3f1e218865a9f8305644c94fbf83260e626b9c5ed1ae52ba657486690cd62b52667c5f30be23dba621c6f70de2333a574cc430cea2ba2476c5c3014e23b27d6c5b1193d3e8e18483ae9f37327c2728c7c9f332e5c2b38b929f1f16c46124f8d98ba32d46488cb308321af48744f89893212b27c3cf67072d0096012823f055e03627bacf891f0e3dd27c4cc6918fa159461f4f878ac6159c6244f7b811e0e627bacc5d0ac232421efc40507bd373e38891c687bf17041ef84f5237d0f7e2e0916307be3414197824b04a6050c1cc8dcf0a513dce1cc839b01223d9a7b8c08f01220e6a7b7cf67006a06ac1cc4f6786760cf401a441b811e106a7b2c71f0e3a2e127b1c2f5056d3d8603192229eaf1af478c4f558b8204dc2bc852a9ea349543b84e839d06186a7a1c5930b8e307a79ec6bd0cd2) (q (ReplayFast.packedGroup 6 0x3448ec41a98efa1ce418080d90ba606a42d341e18c561ea2068c4a901a202ac12c85ef19f21b3436786af065e078430e86170ed614ec120825905660a542548cf900ae0d0c1fb80a30d76023404a928d125e002c4d88909130a1c641d28309059a279440241e18c322cb40f0834a81a3101406882db80162692068c2db0096023402b80d105ee0afc25483f70b86234c7ba87cb0bda379c12580a30cee44a4963812f154e1bfc79d8b7125421b9a5b8c5c30da61b449464aa7825e0d1c6b991bf03ae05ac08d48d38bda19dc6f3890f0e6644a496384ff006e1c3a0efd129258e077a17bc4a901a217b46f3867707ee234c2e18037252a0dbc06b82f7154d234e469892f01a2379c046867704960fdc894812f00ae028c37386eb0da61b443b5928c954f39248e0843885b7101416d48d391a603424bec73523221c3a469c24f1bcd0b6e06885ed0cee379c2bf873311a60b6c07a831f0da60bdc32b48d381a215fc39985ed0cee243c2548de700ae023412580f10dce00dc36982710cb60f3c2a092c70e1d185e3758e9f255d077e097834681a32a9c15f808d00ae077c0688617049610142548fab12462dc4120804b012a234c18180f5063e033c06b83f7258e00d421d812f082235b47ba84ff02a625f408d4d6d9ada339c62e4d6da46222bc45c880710660b4c35a83af181d234e55382bf011a015c0ef80d10c2e092c20284a91f56248c5b882410096025437386bb07ee3e04208902d18ba48c438c87710e2223444698807250e0c145748d9b1ada3b82918c3a1074a2ef25b8c55f011a015c55382bf03be0344125861704820254254857f1f5603c4491803716e20c0c07a831f019e170c1fb92c7006a14ec27f8ccd0e1e064c38b8bbb186a4a149554bbb874a49c41d7882f105a201c94d911105a648c435a8bff24e62eea938c3a50f1a45ea5b8c08d00ae2a9c15f81df01a212a430b824b1f56248c37386eb0ed60fdc35d84a9006e015c1f1808d16e24aac61a4b718d760e9495589b1246200d446888d9254e217441992b71f462dc2068c61d25a217bc05f80cf01a21b64754502da55631726b6c75f05a630241848ad883bf012c0ef8405205a35b461a84a9124619848cdd28510a935b6553902d1ada26c430c8057011a4b2a6b6c6190cc2015c6b6855f1eea04d41a58e510e1a1c0419883330b8a154c1e7922a9adb198430c8057011a0c1445c8833074a04d4923834b1ca21c3438085c51ada3e8c2bf817312121574845c3cf258d40b625492709f773e8c8cd838e9f570aec70ad2d319f137ce70a8df31f763eaa757c309059935b68238fd1058240b25b8cafb008a2baa553c0ab1d5e0c0c07a831f09520bd44918d6d168a2dc433a8aa69adb2dac42a908b1ada21541cf8b2aa5ab113c2348e22a59b3f042bf41df89521f0c0ef50498e6e104a6b6c30510aa22e46b6908a9d5f12a47574aa78cd22a9a757d2cd01561bac3b587670dce1aec02b804b011a24bc968824b0c2e4ab4969840507ee44a47c092c7254e3abc2bf841116893abe27f81530e1e156c38b855f20923abc5a48b7196e219b4555504990aa412455552d38d5e1b3c15a52d18c3a1c2c2f885f306964b3e0978034a54f4a9c26c8203035a176a966c6190156015c046892f25970fdc964cf3d258f0cc41998034a5631c4441d5191866e4ac2596c6db23212cae59586bd165926ce094815309fe26cc08d508ba1162cf2938d27101560aec11d92c18c323cf26d4c7111b514ade27d9212a4e31d5c67c86db224d38569388e14a5630ce401a5049a09238ec14090069b8b386429c8dc49213002c48452ad85fe09ca955c7191d5d4aa67958c54a54f13640d280d30db106560ca861ca51b00d406c8215034e0792945c1ad0b554a1661986bd186149ee1cf8773253a0e3a93bc3f9026e49d68fa834b066200d2600c89517f12ffe60086bd17fd49c6143827b1c0149ae1cf89c2a07f050c1a64ffb9c5a40fc1408ffaa4cb170488480350262149a931c1eb03d208548db49938b8a13ba102c5db0baa08144c95261849e0b928d8c7372361495605591d6a48f04d41a652398e1a0da242bc39f10ae0e3a91bcc35182a159c60452319b661dc45dcc72117713f8e63485c718dd38567f18fbb1c29489639c870ea4472064469410d821a043c387450f8e32143a910c5c1098a149a90bc21b010136be10d8daea3bb47747f182851c2948562e184b4a42716f42d2520f86fa0da2905c9170cd627a2903c323240709848af51ff84c2401a8fecb0304c232ca8f1c5030b4d4776141828d1c014766127861e89df13bc94151d58e3214363898d850a1a236a8e6c3e920ed471e27285b11d7d47063998656a37f04d40f280811ade06228deccbf198124be005892e8d430a5424686a0a2470f3c21e50218bca1a6a806c6610cc619bc3388f3b15b93cbe39a8656983b13942718c1c9d7f4034429450f8e461c945d143dfa4a21dc2185c7230b8e13ac287876e84b30f7c8ca830b196209647978eb99d7246146464eb98aca3afa12cc32f06160f7c75c8f2f204232642d78caf13c2465465883990e3245ec45691111eae32b48918c8d09e61ccc6708258a247444438c85c70ee53cbe197830b07be3ae463b85b12042326275cc32f1d713b9e2e085269d7f414462b4eb986160f7c6578b650d6a) (ReplayFast.packedGroup 6 0x441a98619096d0d4e24684970cc21d0c4578891253619dc01182591e7a1c2c1988333065a187c47681a7135a24bc26983528f5346dc0f341a781261ea2011c5ef017e170c0088ce7115e21746d6861d1cb6223c049889f0936008c09786e703d21b3c0d38e489cb7339c457885d1b36227c2594e4981b2385609a91aa913f17bc30d83e30c3a024c1e884a1113e44a26d6cce7115e21742e187570eda17bc00886db0d5633e404884b711da040c25083e30c32227c9644dab826a498a262c135098a14ea6cdc1ab025e07a24d0c75913412c6e14a8d4c83531d0c4569111115e217458d8b5f03523c6258dc045169926868c88b2c913f227c0058045134102fe2e1849700222c6c48480bf177612ca6b6c13503d1346605e80c9063d2eee5dd80cf819e33fe2f883f70c35033e0498cfd180244a467940bf817e033c18f4c01825e06b40f44bbb8dc21db467f8bb987ee12da5d5c65923821fb25b8c1ad23c52cb627d92089213035c4844b1b8b86125c00885ef165645bc18f80bd017e12cc24f8ae90dc2079c0f58b1b0c392cae17a82f90d552c6e085912895d31d5c8934ac785ea0ad2556c26118512a9e0289216939f0cbc29d49b380ba186a4c2cae90ace31643358ad89243034c8f44909818a0c7a469c22f057520ee19783468f971dec49047a987a200d23bfcbd30ace2f723b3c1110efd174e572826118f1004600884978ef607762e1876d0e0e333a068ccff006d004604680d1002217040a185290e1213dc27c861f05b644a20ebc6db0dba2cb43b68de519fd004600881d7065e1ea40ee41d783ae167a0eec0d100221d6c12c85ef0c3e092c41d85d31eea157c197900b0096023424b89b1026a06240a98399006a07743b686db0205125e068801104b217bc30f883b0cc20c144578807092d16362c687ca892f092c12082590bde0cbc805808d012a3b3436d86ab02060a543b391290356125a41dc61b015617bc12c45d380220cbc3d4866100221d6c068808d04b217bc30f85d3035607743b686db0d560a5446989b11075234e12c8241011a02543a188af100e1d9c41dc10322511d9e49789091b7e1afe1d28eae8ba7167c008458da0923a0a24bc5c302064b3c0f24391925e24246df835d874a3e8a180c2df073a1b840ee921085ef1dcc8cb8bb885a34a6c89a858d071906a65b086bd16bd009e282810f068d004601382f701a200441c882d10abe3dd455384fb01a23bfc046824b0576486421d81a90c361bf495d8553139e054c89441a98b7a1d643b684fb01a23bfc30a86db0dc21f2c3be83010cc202340518497243235140d485c50ba639444d880d8835313ec2de855306ba06a2168c3910022009c17b80d1154e16f40468095048201541689129258e04bc0d6850316560d1a168c2d11b7d134e35a8e28892f16f4256439180220bdc06885ef0c3e1284447401185ee03441c885c30146004430d870b16350b46497800b12120c246b6401185ee0e44556824b004e034477f86150cc2028c2e180550482023404a84ad091a351467e8dad227e035c2699149258e0c7c13986e90ece004461a82d1166e2f1414c8c328023125c06b831f0482004435f44979eea054c5624011825e0d1c33080110412075c0c180f11366234c7c640118482012c04a89852232064c088870f0e2e20ec0088b6b17760c241628ac7092e2ae241dc04b012a004441d4b2ba0aa046a58dc6fd0e0612b46d5904d01ae3aa2562c55f0ab63dd2556c0d1154f187c3858f3c93cb1c448e74391804e0bdc0688eff011a02543ab85ef0c3e186c12080550cc2223c2468d450b86126c12591270db61aac14a82b5019e034c96391290bb61afc61a82d1825e0d1c1828bc5115e201c94d8741166e0e84168875f0722064c82c89b3023613847a18c2487230e841c886f70b32309235fc12f068e198402586bf0412075c0c190590ab603c47ba88d3218242ac8518e3708964aa2469c305117220cc4378b271db20ecc556486f873e0ec235fc12f012a07940c988d313ca2fcc5978be3158e0e9445d830910de1afc16649e5873e2dac7dd8b0291a70c14457929b1a9a2c9c1d28305117220cc7d18ac280230d3c9668010911f17bc67c86af045e4b4a013c0d1004e16f437d4825873e49ca3e5c32d24111bee24e84ac892f0e7c93988250d7e223c65a84971cb5004680290471c6e3e440088f1c892f0a641684157894633e2013c03305ee03442f8861f0c36009c77f87cb0abe3dd427e85c30146201415d84ad1a8a125c4f285530ab647ec37d877d224e1b6c3708f75011a0c040ab80d8900b17c4019849f1c291f2e02582f7006203442f8861b0066187c77f88d30b86028c5b882bb0cc2009c256849707ba1f2c8cd8c348f97170c2568d4501461984025808d13ca2014553857f0f96449c36d821501b20c04078877c900b09040258985032607648db8201100a025468c855d0e2e20ec5b58bbb06122c0a41dc30510aa22bc45c929b106620ec3b18c0124e6371a41dc71116360e945dd883b1f461ad4162838f15892c6e3888b2b073e49cc1c7883b0d222c6a5b8c6e1063e1db406983130f9646dc6664aa7842a03640788bab0efa449c36d830093cb176c09281ff130b04d40f248d381a2170c24f84ac900b15fc0c442f785ee1c2c3d4c24f1e79185e7c086e685ef)))) (q (q (ReplayFast.packedGroup 6 0xe0c3bb8eaa938b0ddc6ac49b789c6158c8974847865a211a4d2c14323491dbe38d86bd0edd26763ac85bd1a7926361d383b092e7050c69b49658b7e12da4aac5f50cad235644688d492a314dc1ac493b86e6469248bc3a310b123c61b9826691bb01740d3484786ea340a3cec71312c918ce2b18e5b19cd15c60fd81b8813b0f242618067011607d414f92b30176490c929848f254a066c04e44a58122023416e89008623132491642b985720ad411e86a8860317bc355425f8b720c42035c2610c65017e2fa8cd0807720fc8a7814a802f112c869400b86421e2a001c917000627d4842800313ea002c4d286890246000c4fa800b134a15c44e2895100de01b4035872d133a3ffc29c8f02800739244f4871b2416005c49d89b7131a1cfc45a88ad11721fd440a883300060c0c01d8955133a43f4120879c80771c6c39f88b91066002c4d2868513c2178c42a86bd075e27bc3b083a7073e447c4788973065a0904156830105c5000e72489e90006097c905871b136e1cfc45c8833115a44444c6800b134a005c34289e10bc62374037806b00d2215436287730c56171401d89c50b9a017c1d78dc50ec234fa02fc06f00d2017c1868281108e47cc72340038016269400b868513c224ec724920b13d21c6c4db873f115a444445a888d0fea26342f188dd00da01ac02f862f0c62132c00186c70d7a1dcc4f785c5019a00ec12089c5051e173429c830d094a3c1a001ce4913d226dc4c6800b134a005c34289e124161c6c39f88b5111a178c3178631099622e441988ad222201b4035806912e60e7c1d783b1061a1dcc7018f03200614e40014d9186460d5a4dbce49241636fc112893b9c9227a400589a5002e1a144f085e30e36482c49d86b71d81005e72489e90e36482c00b8d908f3b0ebc1ab83a706423cf447840179c92482c00b879d0077002c4d2806f00d61e5a00bc00b134a005c73c89e0802f271400589a51c9227a439d89b700760fec00b49b7801626940378069090900ee42e800b134a0f8c01d875f24820fec4db4e7980de01a44b04e4980de01a40058e49134a19c44b089e09cb722bc42e92409c9301bc036800b134a19fc32c8dbf8d7621526d6c401095d005e296801713e936ae36f82e49b4b19449564c018b7a30026d1c0ab2429360635990209a471acc83f48778b7e21da540ca811dbd1a963528da49a2b1ddc68a4b718d664802451c5bd16e11e1e0318786913707bc8c941bd810e228a074c0632585000e0748451229e226c0098003037934460438f5e99ab013c8ce48858e262212621c4310ae612225ddc71310b12ee60c991869637057c1998346954f335439f42f985f23b4a4d8ce8d0dc526b604680930969253e04780930b5524be8c89048921f056473c870d1a2d227e21b888f8da2377a3d4c5f107f2186a10dc0c104361ea2407c5b11d851f360648d108ecf1c2c37e836a8723193c387419989ca145a0cac7350cb5008e7cc8bb480230044011824f1bce0b8c17291170636170c1c884090102223c12782e50b86065418a82e31bce0afc0ef8d230ece475c0178bbb0dc21b746a280d5097212642689127236e1f343d9880f246a1eb43e287ab03ee010c0cc488f8046093c8a348058be6092430e47679b460af2269c1fb236d0ce619c91b687230bdc31086e1242106563ab85ef03290bde17182e50c3e0c542f985ef0579085639b8c4283bf0b8c1728315057902fe12981de8047170c011855f017e3bfc6f3867700ba085412581430a4e106c37f923f2211085605f8eff1bce01742f686770046157c2e1801104963dd4399890f07ee04d4067841b202a08546009128842b04d46d5821503d204643b340cf83d6079c09780ce85b70cb46ba40bf817e0b6c1c840bf8046170c24b801105ee008c2e18497002248dc4c28305117220cc26982db060a22e441988af253617bc25b83f7017e1dfc437885504121aec0f386ab03262c6a05fc32f1b363dec05f42f7a46e2dac1d2813501e207a40f58bb5032608243928d81105e20c4416929b1032444493982f71b66171435d8805158a351467c825917fd20160a3816b22a1134e12c84d3041221bc3bf46f1853235322aac299059d13167e58e95058e409a209c41915e5075e14a8193071d008e01184970b8600440a181eb03ae0e462e1814308360e441a98011082607aa1c8c5290e120e42209c40b24ee092c0ef818324c90e461a985290c3e13e4894435387f213dc29441d7841236fc49789b100160e944e180f1129d06a636586aa824f1bc43b941258e66104a011c5c30022008c25b40cf811e00d2011c125004626c424b85c30022049c25983531212033a093c40907ee170c00886190966024c9644125804626c42e180110352049c09284b6824f17bc6f386770d96223c35587bf175504960d485c30022201425984090bde004404984a11a8a4b1c26292c10c3a44a409781e9024e049408c8111154e155420892a9218106a61978f7b0022170c6cd8bb9017f0cbc80585ef225200d496882b303ae1aaa011c0110b8602fc01181a9092e339c45c883307220d4c2594835a4521b9a1a9cef3019d06a600885c306a606a430c84b489a704d40f541a986a619dc330802304b202fc0088f3d0e1a1c2c198861f057639441f185c5242606a441a901f1d0e0b2c7db43538b86) (ReplayFast.packedGroup 6 0x20224a1c91d000a19c40488699035224943598f71120a0e7c388912a923b23e40028711011a0244047891d0d3219d40d489a913fa01ec4c8896b12be1c7c4a185af1ada20224a1cf7112f60c8c1cf90a1128600ec181912b075e3aec92b869305a220ba4b5cf7112f60dd419680f111ee20240cd896a80f70064015807a92d7340c87489cc92cf25ac6cc897e91d7366447549339b3224ca48fc5af0fd6245609a841a91ff0dd4684407ba30e44b403d48f9800a23fc47c49119372158c4e448ff8b763ef247cc8f913b608ac4d18675122923e60028671122923d600288df0cd623e2465c4e30ac6144a42fc8e91201209e8859173220d183e002912d0c1d0ed61da8e5c9013024c43b87eb91ea16d44dc47df924a248c48e47bd8b7e10144d646df811a024417146b1800a26a4338890a8d33247c002460f932219c448345ad8ade04f495a422b812602341fe84b0800b27e400280cb005a00a400c802b0cc216b4915822b0baf0e0c4f745ad800a032c01686610e5a175c21c85750b59175e2be872d0cc216b61c187528b231c4c6e8451d904e16621efc09301221ac21cdc7010e16195201dc08d01220b82010c66108ae1a62002c00513f21fac1c18021018e032c05e80c91196024c014808f0cc203843bb874f0e5e46d42d6815f0bbe1b641cd82851ff23c047fa8f411fe63ff4312803a8737031c06585df122a359448840e18e5a356204ec285051a0a2c7d4400581960324048802b000a248c04e80e104e60a6c3f58a07140a260c474894b05321b641cd86270c4a3f7a1cdd0350c523f8214dc091011e2e82070c005013a198420a80e106060e6c49180c9017a02440478eff1bce1b7c1f1824105360c7c1bd8e2506e60cb4503894b13060d1c35a82990aaa04743de88090eda35cc42f85af0a3a138428b89c081c30e6c474892301223eec7b88a07124e260c4a582991c1e0c244cc83731c21027604e80e1053723a400240e1819202f48c3831e813b00144918093011a024404783df0b22281c7b888e1130638c46ec8e131b3a38cc70b8dc905360a6414e80e10139164600289230196032433085910db21ddc3724591819217b4396865b0f364af21efcd4113f1001600289c51a8227fc8a88a050e26259c06580c9018e008405e80930122023c33088cb124e196435d81a9140e1c9435985e50bae461c1ce899913060f7c6d9839f064605ec468906b20d23fbc7a9887f04fe16443ef860e8baf1c042eb43df92ce1c94046808f1306461c4cc83df0412078c89888fe9a8302f400c86610eee0204501c57d07061d524e2c0050cc2271439880bd003202042be9008938b00144ff89270cce28141cdc735240a0dd4196816306d501ee12a88f0800b00141cd807b140a1fae398919a80f70e6c718862900f5071e39889c480f7032401582731c0500161cd8e31225e18a4002807b1a82280a03dc09301221ab2002c9630e4a0324015827900ce032c049808d0106024404786bb0db21a3471e807b0e16130c8c3839d132a25fc6d9839f07be36746ec8e1311b2071c0f780df05de08a441992b3000a3e8c3f5512f819200ac13c8e029c7b024c04886ae9a83032406580910d1a1b646a08e130d2e38f26a0c0931c651f7e1e484c308923504211439b9c62464c8ce839b0c46024c0478e331bb21f7c6e4803b1c710e6e048808f073623823efc093019600b406880c7011e44ba01dc1f5020a14e401d87dea33b1cb48cdc6611389464e70f8375019603240638021017a023c3308967124e232c32c86bb230e26646d9859f1c0623644c1828310664a7a8c3cf71041d129649284a5053224128a8c667124d44be0d285bb0bb5446638083448c2716fc20286131a09428e52485b517b9427e01885011cf322ac73c85a49e0b3c145b84f078cde3c1a842cbeb0b66292283fca590b66309283bd05b05523e1a82dc035036e3dca82cc75b0eb22fc2491c0910126248a82aca8f0b6632721efc3df10dd41368a6883b00b23ffa824c5c519ed13c61568d6a802b13c400a4cdd8bc63372823c6b320ed40b638f8aa6a043159c63b42f985f21b8a80acc5b1b8232d2805c5f50d553ffe15682b304a93fb6394905a9f9709dc3c786e49f770ddc6ad4fb7a34e0b7a703c39f220e0ebc14a8e069f67090c95f426b915609ac2d24555874215527d5c2a907393e661d283ae9f23090488f4f8d86620d127afc24f257914962df84050a4924be497803485f3136417c47bb89421eea70ec71f0cd638748dc83049e9b080c1cc4e1d84c236425e4cb3b18760a645e44dfb9e9a38746fd4f4d9e9a0a0413e8fc49e9b3ecc1438fec9e871cdc8cf4f198eb2497a1e8c0d107a200da783ce730ace3c12781c05b0a493b86191838a835317d40d44edf8216043c2d34ed98d961fe2769c6ff24713b0e04480871e993b0617e82bc9d774a048834eb58b7e14aa757c7150b6a216272ece5d1d6a071c75d48cb91960362755c10502953aa680082b49d1b16040dd47ab8f821eaa03bc3c90986108a01cc03900ed045608a815e9d0712342d24e79840606e2732c089010e3992108c0ed04210bee11a82fb04e1133e26783d70455396e34a8e49865a0dcc02c834686b7018c032835a9b8b198c3184d3f894222aa13bc2ff04ed27d609e834c93df1cbc84f49e9a58e00d4095834693c3)) (q (ReplayFast.packedGroup 6 0x1e6a340c68123c1466e3bb83aca32709b411f406b8e5610640355173864244d2676c71519d9455e2d9819b1d7d36e639984311b71236e38888da9fdb178c7f6486fa52221ba820c4051dfd40a6336826120213c963408f249d2f1d6427a8eed119126a63bd89a8858740a474b82c3208145463998558a2631acc35b8b3ca25f0dd44f48139234944b62f391e4a1bb17d42fc82bca14317bc008908b87fa34b217cc2f90dd540d60449268a0570acc11f50238d06187280ec5af1a79400617d8cc09ffb0ddc1334ffb87020d1438087508b1b0cb42c64ff9826a06427fac32322693fce120881e9fd313ec67b4fe18dea0d5a699c5e10dda34cc3554fdf8fa21c2469f4fdd89ce1aba7e2c77b1a693f0635991cc8b1f17bc3e889870fc208bc02a82d90b1d357e3bc8d5e84ef18fc13b4fb987fa18827dad1ad11a24a6c3a09157071928fe51f8a23073e288251fc3a5074228fa7d6c3a9074e2cda7d4c3a907462cba037c06f21153e561e184389e8f00bc0198cf308193c0625b85bb19fa12c2765c68519910846342861c808f08448ed80469b6f02f40638220821f043c6db4e718d3a39c41c541a183420e5a733c32d05b6399a665ccdf23b107461d18ccb03a13af608581ba83f7042c0fd81ba9d770f0c21e4523849e148c69d834a9d4f140c28091289d4b4b1c068870e8b6f15cc2db4e918d5e12a41714e7d80660ad415d82fd020539ae2fe87d09cbb00bc00d82549cab0e8c6e74e0d855a0b8a47cc2531a551e76359879c85170a2c80e8fdd04fa3952145c8f91c1a0a2c7da4dc5827e3712724c155066a0daa719c6cb00bd38be3bd83190dd52bb63678aec9c274b1c1a54e11880e01d2707c6cb1cde37fe3b584b69bfb39244784349865a0dd409c83489bf704fc1a54df186ea099a6f7c5f7086a19526f5c32d1f813766218923c9ba30cb42f6858d1bcd372619688f106e60eec1de910f06d137161268d2a9b3b0e9c1cf8a4694cf16d453342c78126134475342c1858e3a4473e82c11d1535de39a836a86730cd419c4d718dfe1c341b549a986320eea036c06d13511fc617787f09acb13cc2924d0b8ade342a291c3f90816148c93a4d59866604bc6974d4787f63ad26a0c6bb060134261ac8531232d2e8614c832307420e2a502c67115dd27f635d8e6b075d27be1ae8ae493930e944424995855a1aba3e9c5fd05661f4625086ae8f4f09340a2834a8b1f02b40619161056d123e54885b518f90b2e01a910907ea13720d1cfad18f9038e3b584ac81771c548e3409981d62652003c4bf01c6163c0d187d30fa202ec3d3848f000e0262163c2cb20460b1c7e242cb85960b0c7dc49c58962456c2dd84b69383126c3fc49ab818609c24d4c22d129916762ce81ba934f0cfc4a649a385ea49224cbc23704e5247e0408d71123d26561768784932312f40f8844d0a6626440078012932311340f8853301d1261e2f7861e92ff33f42dd85a68c97192c329870e872319241c8442183e6258a074c0e9084125ee1cf8eba80030a14179800092d7400415e49698c8a09ca211d2050f350f261e4842292cf01fc07e4963897e47da4afc4790c8a35c421d495580d203e406c494d914e35da48ec0c5010120f641e808090070bc440147f181123e52000c6270002247231dc30300c3198437340018002003403042698fe209a231ac63b0c69251e4a38ebd1c85251e222844b1c99250e6f08ea50bc63712499c5c30959223e217888e924b07c4299814c923f007c21d491d85e60a146a3490fa22e42e4171490b836a167a483c72d0d962552009c81301d2004c21049058f1e0bec0d44901a3ba3fea41bc837249e37aa47cc27f050a37f247ac5db1f7a036204ecdfb11f2027447a8dfb11f202746f848f99bf60a24145827f1bfd23d61418dee91d71b3c37248df874e0e7c520485f839e47b2404c7231fd11f7e1d283a714491ac622884451c891a6607c860f80a202022c4c45b21b912962ba85d480f70074019840c800b217c358807b094a0e9400288f90e223dc48e489050cea0c244a1912a894b3dc44b4407b8d62217c002807b0d32248c47c8581070e0e842c48997132a241c35a8eff0cea0f8c4a1898711be129420084e51a720dd4307458990be001403d8699124623e438885890cea0c244a1880907421ad43b2880d0aaa38bc4754589874217fc0498091011e1f7c35a829920563d1c2c4858f2495217e03d885f000a19d434c807b11d623a449948eb845626aa46fc995130e36b44c446b18d3201ec002912d0d6224044a3867512651ac6896807b1ee20b2407883790bfe23e4048808f0d621f7c46f8ecb12091ac603d8f710d32001433a88eb0d62259a475c07b1246202611589ae8d63001433a8299225a01ec7b882c901e20de447c8091011e3d140cd88eb11e91a66002866b00f619a4115890a8c1f157c06580c70bb6243c48844a592d21c448e9894c80f71294002891d0ce201ec48344a591f2001448e866f1286198c307891f0ce21c4406480bd0032024401583ab0d321ac44808255063e06a41d2892510a6496c4448f71120a1294404838f01e2066c46f4943812616c44d388771371247e04886b30d6e25240d489469013024c04682991a46441c35d89631cde1dac259460f800a2474338866f1216183c046809105c20c0c4a1891f2396) (q (ReplayFast.packedGroup 6 0x3fc03b81f1255a424a0f8c443045a18fc6c490f921c63e9483090d51b3e14cc0f880eb078a43bc26180e881ff130403f817b08ee051c027822d00d209dc138877d0192034c06b86430c7221041a088dd0bbe426a03bc1b91aee130423c807f02f632040ba8477028e02e4027822d00d201dc88b8273255a032406980d71ae2131c111909901de0d3c0bd80ff0976042c19c85a11f4e2644875433986720e5c8db44bb81de051c77884bb0f0a12f4844478580c61e1c3c2810524363da44928f3e897702240438f4e81ff05ec0a38767069e01a41f084bb006a03fc0858ef10f0e17747a54077869e051c221822d0c46190c31c863f026a0d0490f870f1b3e355425d8ef7044603bc03b90f321b626447ce42238446419203bc08b00c60a7c3c38843020a01dc7b44d77898219fc85c41b9898219fc0dc4d55811e446c46e8ebc9a2303b47bc41b9898211e403f817b190205d423b8147088608b405b877d222e09cc06980d7098e04ac09a8cc103723bc42ee8f4b1aaa437c82e90f51f423dac265853301d634426aac0631aaa35da7a5c089010e3d2a5cec063099614cc5ce80991f2d35de829906313223dfa260c4c1009e01fc11680b9025632040348d77006a10ac2404d7780fe013c6cc869502f60d04064803b1aee1e6a79cc84306213bae0cd90e8990305f403fc07f20ad24be3898715190123867c582fa879344242944067878a019a03fc22d0cfe01fc1ba83c8884b08544974223884a3e0a03fc04f11c201fc11145319dd614e429890aa9dd742b429990c091c308b40278069068e0cb413880c905fe40e223bc22d009e01a4775847702c605bc79c83471076044c196827111c227a406982ff1bde057a82bd2050ef940e61cd842b258d019e03384cb247536960468093096111de775822d1b4a11dc0be818509820d1c9028fd50735130611684c09f171cd47b64da59dd602e411684811b4a1b9c85c886d0ca63db61968ce49e731df477ec16324093bae775877d240a058c0bd8f0e9dd701fc02782229b3f024c16d912e91bb1d64387883f8a0620fa420c5b709fa367a41fc50100690b6e1ee82da898302dc95686e68847158c57740b9817211fc0958422817308b4027847f017200140349220897712f426084bb21b510964c89056884708b490283c990da09c417f86e6817302e421180b9240a02e41e4877d084a11cc1cd8346884b05bc790442385fe108a1e4c3c91f26060483943c988e611f421283c9045a09c417390c3132242ba212c1f1017211f4239822d1dd643dc87081010a660f2417d886d04e240e482f82e705fe02240758813099643ea1e4d205017304ac116806911ba00dc034822d11ba485c7c5834f1e7211f4239844324563bf404780c91f9e188c05c90e121da130c1e440b98172020c047817b242e3e2c1a78f3908fa11cc076922d210d02e60648fcf0c46023c90b8f8b069e3ce423e8473088602e485783c9879220fc8a7892510823db21e4c425079214cc878522d83e212f44c88787020a3db2915cf8b009e01a4116873504e60324910c3f10069485e0b183431e293e2e79c847d08e608b4138816305ce05ec7909087217e26448614f3982ea05ec7c54efd868225326bbd0b902c635da150c22905de0a8277cc0c5018215142ee45fd8bfa0aac3554ef19de207d40f88f389de33bc40f78ef89def485c77e81ef1ded485e0fa81f11e7d4856388928892bf06dc48fc503023511e623c895f0c8a00cc48f80c304e544ee89d91c08f6f02443db5113a216444c6d952138ace2d124d5c9ab0101482e027854e9aab13046aa41fd83fa03cc490520987e21bea128c68504a220148f75201855a0c0278bc52f0a623c5a8fdc7010e16195a020c4b3008212b28b1d16316de1ad465c51f7855608fa8f9c4a10ff147a629287091a0947962bc8d46a3c715e46a751e1852a0e3a20ec41d240d471693991c5240d411e3899046a3a7474c45751dd8d9639ba8edca690b66314a536c0f7013d28462b9818891af1c6c335873e90e329b43358a10824f21cc438882911ae049a128c2510c35476615386aca3af1acc46d44c78e6e131a8eac2950351094666f82510c413ed60cd85b31f69131e6b88558829f131c0a751d390ba1972093c1270719250e38d8942a3a330542da8a58a39f1a4415051cd98ee1acc63d486f90de339a693cd27186547260a992ba8d4f1a9c38751998e02156229ec4eb0b8e14f209dc12d027600d2896c721225916de39985b6911f19fc447499181da2642358c44f0d61427e24e909e8aab1ad42aa4def8e6637ba786c2d9233120f607c883c920f19f44834cdb8b7e3c3201cc0dd00710c46297831083f716e466d41d583aa07ea82cc75720b139960428e64a38f08048e851bf8d66475266ac06919a9009619d802490971c54425420589b208128c4c13724410e361cf838c8df716ec37d4b2d8eb22cb27c4c5bb1f1144fe3bb91889b9719bc6e550c98142274a755c7ed096516760fa8eaa83b7080c08581db0b393ebe2d0913e928f3ebc4a38455089a111c7204faf9f5e432423084591c8d432686484671c7d46e692e9080a36b0ff42564ffb8ef23fea308d28f0c2146ae09e8d0a80d719b4035472b8ce61cac20c85e304c218c21bdc68306f5469e3bd831d233f1a14375519d8e5a35fc91e92bd05fe) (ReplayFast.packedGroup 6 0x1c7c38885c5187a4a6c770829503521ebc62c85bd0bc60b4462947afa5360e340c98ea70d6e1ebc5a24c3d86461c7c40b88af11a236441ac83051bc21dc412b81470cc230f462c4ea7a53621641c685b10326314c250916c9d4b46fc736c67115b1399e1cf8c089b3f0c8c88587811b3e444a709c0ab22b13826888925b232e1714939819304bd37460cd85b3238536be17d8baa8fef02ac3fb47f186461c64889910b138622bc45688b90f0207cc94d8815106613347708357253e03ac3f84d9f938622bc45c84cd1d6e4a6c41992731dc20ebc17880eb0379362635d85c507bd20f610e821a901b1aec406481d8b8620f236bc81d0dae298a61ec6bb22751b5e2da85b318790e2636a86d701b1072e0e583888c830f0c3204d7186ea35c262fc66b18bd348e43e88891a4535e64a485269aef173c62948ff827a23fa6b8c13d2349237e08d8e11006914a629484c309f213dc126824700691c7646f871d177927d64fa8347049a091c3868cdb13d1221e06191328fef170469b852709f2498a165c5c1015607a40d5841b1b8a34ac12382ca867f0cfc19c43c983763af472e8d2a829b090c3ca8309110e1fdc0a6400380060f223dbc0030f6d237600188dc907f000c41f442580061092420c003108108de00182368277000c09d4251800609426aac003225d0be600182f89aa3000c7ee45238006148a6a0c0031ba134e60018e129a63000c7534ccb8006332a163c003058d043e001810e848b000c12248c78006231a694c0031d4934460018e6695db000c576494d800625324d3c003134d0b2e00182ca9a17000c83b497d800625f267ac00320b5337e0018cde91eb000c47a4cf3800635e266bc0031f0d27a600189e899a7000c7b74cb7800636ba0d3c003034d268600189a0819f000c06740bf800602fa2c6c0030b19320600192c698cb000c93a4c61800646425ecc0031ecd2e760018f7295bb000c6794a67800647ba4d5c0031a5126560018cd69323000c8b445d9800617624b1c0032251036600180d8806b000c01a494980064422492c003221924762738cd090971f7c52883a916611c761cf83a314a1181e2da8a6888f31c742718323123a11e430086071095247638e84e3198e1cf4457885d1fea181492048fd9a721bbc6e7421b826a35a2051c5c30146086a470c77f17b122062468ed8907b02ac6d181e9091a3cd240ec5b114cd203614a86aa80ff01fc95f47c981560b8a3d7c0ab03d101fe03f88868f1b0c8c38f88808cc719c43318adc81df03bc6a54787805e412a3c2c003094217bc35782b322c210241fb905a8e9b0ab478889948d63014c02a8d2a8ccb13640d24653835e34fa301c13d1a55139e00184e68bbf0a546a045cf827a34da2c4c3f51039134e001813f259d02e600180ab05c612ec18a831b0b8635a40f480b924aa126c24c84d31a56077a269c02f0552134a2c3c26d1e5d15de38691988987130c1a545558286334c38684dc8aa3050c669870d0a4d14ce1d18eae8a63199c95c44ed8b7234c2263c76b0dd1130e3868528802b161c00a44c18a623c7a25ec71f242912ee05582e489271e3488544798c0634e223bc14309261372224c5b50c65109e35985ce87bf49fc3848cf6850f0a1c70443c58a623c7213cc3a1074628d211bc279078a45f4199870d046e04f4692837f0b7e14a402e803506a6153a160c2c107be32dc3398c6487bf19b43338c6085832b8458386651611005e1608e4f002e438213cc3c522fa0ccc3868237027a3494126827887371c2c38087070e1a196c819839a878b04f41bf91a522fe083a19cc05d0a9d0b9e1d083a314490b7635486af05fa3aa2160c4270d62392a13cccdb006908de198917c844710142df87ae83e31a1c20085770e9a1dac6a8414d8cce43f2096c5c10a55045637e8cf4822717cc116861c81ff2d642b18b4c81d3013404040b9811e23f205bc349010102be7ba909680ff20342aa4069a446465a023c101008d004e23c800f00a211cc1e78013010203140bd8185087602bc21c4013879e11cc0288069002602e403f826d010202f40a8803480ff003c23c805108e60f3c00980b900fe02dc21c816302e203540af8113022a149c3b4864a816f11cc41e80130172014423c800f00d210dc05b40b988e601441e78479001e01a4891843b0aa2152c06580d702c6056413c8f47046e1da4685401388e60f3c23c8013107a185c2398013107a014423c800f00d2247405bc3cf00fe194c328843909e615bc057812d243e08dc01a81a70122023400283df05ba0b042768948815f4ad403fd2bd0819004e028847301020f3c239849100a201a405e919106d5003e116804f001e26ac04080c31f9e004c7c5407788921622031d0d721ce111487b4013809e003c1168efd1355003e260800f05ce19fc7e7400f88ee051c00788e1222d003e260867f098211e423b807703f201fc0bd8c8102ea02e4221822d016e1df413992ad069e034c00980af097e018c29c800f029a03bc07687c91efa3ce47bb406380c603bc6884063897e07e403180ff1e9202244b140afa12640f484084cd03f214e4007814d015e03ac3e4921b1f3e210c5ce4013826a07c2007c013001e03a20f8ccc11aad06e6042808b1cd903fe0438f6080ef130423c807f02f632040ba8477017208b403481b91aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c7a48dcf0d6a2a927a4c3a307422822407ca99141a2b0435a83a9101d39b67368c571cda19d457e4f47873e0e945944f3f8532209a79cc2291b9d39b63378e6c9e6b1b0410b4f2f848a195a78ec77b1e3a0eea78fc0050cc20e6c21a8c809e3b0ef410c89909e2305e40bf83bc9e07093c3104ef7969a16c45ad4ef3814a12ca136c26d06d107ae65b81ea9d4b422c1fe85f11d493bae202861a9d0720fc2d24e29890a133c8218933096203140564d658d6a373a672ce290b8a3a0a450d15b09011d9e2f88d648847108c57240d181a21d9c67242f5856e0bd44504edb800a198476d4767800a19841ba8eeb04a6092c3b3861b07e627a2775c3750cc218741a487669db7299c75bccdf0c353ace2008f549d5319ac5fb483581ea20d20aac37902aa0d9a3b3c0050ece054466f4ea78e6a1b4c13786569bb7307c2b18c149147376c53a4543a2b6150c4514ea589623c044848ef29ccf02b4949883494c708dc2bf410982120d2a50ac6331429284e5318675142539567808def9d6612c2672c375000a034467283f708123184423873b1b2e15fc72a8def02a2258a6f7c00518c239546f7812b12c5395600286610c3a2b7437e815106d537be0c68a6d031537861258d549b9719847174ce581a2198430d86fd0e1600146e58cdf02a233926e5c0d10cc2094c3104d9f9f1217726cbc0050cc2088e3d484050446186c6b2c5f3027515be2b78d649b1719d46bbc66915fd088606280d5044134de1ba818c9a130e941d38a2e9a0f2ce41d08bc6987b1adc4264b1f800a19844ca86ea81a3034451fd1391879081651f820507460ea458f4c5f8066007c12a4c3d987a2bf2629cf13193131261de8e5b188305841b34c3d8cd632b2331cdcb0cc6372c62f8ada85730ae43564ae789ea16e413546558da210dc32a4ad18182405a068cd7101a129161d38a448c9328643388a8a81a303444238a0515a2211c502886f0e6a001433086490cad2b46573886f04da1cd43308ad10ca92b9e136842b15cd302e24e8034977305ec2444ad58da21b8a103c20706d128165028ae50ce231da535cfe32505281671585631409014e122824d0696014c0ef45f7874a2c9a1b1c05d00b634aa068c32d01a204f48c040d181a217dc35d8363255519262fc8a6a8bef03442fb87590baa19222fbc32d0e6a198456a826d15ce17dc1e1865495cf00146aa4ad5865a1cd400286610cb2195c1e185f91aa9192639d857f06c61d643248d8a95a30014535c5f71aa919462ee82030b55192609685538cea19bc57e44f38b7628042d280a1107d0d8e53583630ce2312c2b18c4086c72b5c2b18ad4840b0e9c51f40d181a221bc3308def000a37ac1368d5482bb16c45f540d1800a157c56883630da213cc19680d102ba08142dc8d37165a2b9c099824481a313cc39a8553086a034424a436395a2157c3308def000a0d8c95a8133048a161c01a4363828a4ad20aec6510c9245440ae8363165a49ba573cf030a4d2b465358a6f9cda315a535c6750cde159c5734a418da210bc32c41bf821606fa512c13d23c9270e19a8d971c4926961b989a4923f0474902491d86124a7a470c5b31dd506561368194835b06b448f486f8d764aaa401c83f1a211ebe2da8a8a8f1b0cb490283750f0317641a246d79b663b6c1d74607874e3aba27ec4fd118d16264a485888c030cbc40f459da57e15461f182410aa906ae1978dc51a0206ac48e45378482451a23cc77b22f10b9e0a58c5c8323128492a4187849a00d20a5c187046e2e4c0c3877b00da052c53488e118ae30fc0c8917918a506461d1871109ca066c6e8927310464a1c3c686010609052e5c9871f030e01b467388af115a4a6c40a819117a60c8c3c083a325563adc1ab92731dc2065c62b814b0453181c61f414b845213340fc871f0e2239541c686b30542200c3fe85e324363fd429b814a858b0ea4442419199ce22bc5358a4125561aec112929b05ce28949398ee1053222140c9829514de3f7c36b418780da1c740c38b9303222f4c2af8c5714d20b142e28fb51aed0b16191855f0e3e0b14939882310524a6c40c88d9187a342462442c58326066c12f8c5283231c746738bd3115e22b494d8e0924e629a40cd8c52830f01b438e81870abe2e4c3bf8f7518ae29a461f85b503221acc62d82c510524a6c46c8d06858b3b8493982950326066c7ef8c5283231c4448b924b0b8a30f20c3c06d0e3a2e4c38f917b115e22b445c929b10ba20544198ceb255613345e9832324e63b8475b835b06ae021c0fa810504520bbc0c381911386367c1d781c5039207044658c3e83231c7c8bd88af0e2229448e88c031caa221423c91cf15a216720c3cce7117220cc67592ab099a22bc6208a6b18163abc4e183af0d220b14106903480db01b40c3855f043a04d41bf8d250f8e482c0c8418780da2e4c5e983231d6e051c10e813506fe34943e3920b030d0e361d0888480db2e4c3d78bd318121c7c62b806d071904b662985c7189101b62af8137025a0f8c8c184f709f21c3438487050dfe34dc8c285c123961544931806d00ba403478684a91b0a354480a438d86461704885886f115e082494d8bb907191ebe5c98bd318ae399c6048c3f0386367c3d78f749a0f341c61e47af8386367c09a8ea518b61ebc7368e508f5f070c6cf855f0646) (ReplayFast.packedGroup 6 0x17362e680988f031c0c3b644eb89d6171c8ab427184e22e5a324cc790b6a2a3218dc3a31ba108a653b88cb14f9014e330822900a615e443841ad827a0d2a067c70d0e02489c8fd40538452014c0d687cf07fe0fc492a86610156170c0028c811e7a091c0d38a6f019e30040c1818122b61222003d06d20d641c47a980071d2509c62b18b9e80a706b411480050cc2014c06080c506362c7c373876b2192029417282e1096e12cc1178ec107e2342c67e4053835a08a40298781147d014e11481ad0cc2014c717878101a2035c52082fb04e233042fc888f0c911e0600282508da706d40d885a90e1a3d320d8c1b50b55014e0d68229000a094402940618062006c66b8b9d054a06c406c4053947e014c0d68dcb0452192403086bb140a4aaa030c0610b6e0cbc6e580050cc20e5c15489a3229a0d2c0bf812b02f600d421584888c932814330864906064aac35d86e68c93192436983a3074e2aea369ca050e3245ec45c8833045223b41d78d2718c5014e0d68229000a014c128c251049e18ec095834a80a708a40d680d100a628fa2dbc24d027234aa26dc32f0f0220ea029c573000a1984218839b124a136c2db80d902a61b4c6ef86590bf20bec1cb8052924b0e6c492824706962ee41a24967843e0c744b34b3b9f720ff484586eb252617c47804b399e8e341a56fce2b18ed23b61d791d08c771c2c1988333090b299c69641ad95be18ec2428229000a19842e183fd211623b48da87030e161bf466f8129825214ec586848b090205bc0d6915a961b15cc0c28e2895bf121451f480f9a12203c52d4a0f9ec2283c1d28a0894632b7c51883a514b92b7e1d383a916752a6e0db90cc92bf0cf44af4a9996ca1ad4657463b8c7612141148661147e21de7528fb90ff70154733463b890a08a40028661147e0dfc8b2825304962bc476d448584521fec33084850abe21c22a9c3a1178912163fd848504521c642a9917b117220cc4569111115e4a6c12c8dad0ee22a6435d88770c760eba3fdc7fb1b3208a23fdc48504521fec2af8661140a10c46ee8fd301a20e6c09a853b069605bc34a8ade8ff71fec24282590aa61d8c33092ab19ce22bc45c929b106627f454cc0d1157630ec5c48ba1186504fe1a2834d027e3202537c4d319020d1a450c8a1074a0e7c58648a196ea0e8458747fb8aa608a46cc848504b21fec43b8abb0742228243bc3a5073e2a623fdc2291b32318c61d86b50d6e32ba2a9c4970909136e399843109b512567a58b96890b2ce42d782290aa6001433083fb10ee12dc246926d090a103c215915b0ff613d42768145190202b424a8e7a8aa708a46cc8b391aca29bc2af87630cc24744249855294df08a453786711535154e0688f4b0aa5359611b8b391a9f1dec8bc8a80967308a46cc8b3899df0e9c65fc3a51459310e6218b328927442c456911109260c0c73186e698872efc5d08c1a969f0cbc5a7914c96732ce43244b4f997e0e5a59ccb4f188608a45128b390452198438c8c630dce1aec3b888d9106630ec693835d0d6e2bf2631c66118c64ac492586bb0abe28142e28db898872d3c59c8229124233bc19783990792478c6214b3987520e9c7b08671167133be5a7820504522894621c92112120c0c1148c43140a4ac467388b910660ebc63fd131185d318e388871922d52aee55d8671178d310e00286610862310c07c895519de1b4c32c4a959dea2a5261dcaa50ce22d925a7c237169d2a6654c867116512d3e1bf866104521dec73786d10dd60c7474f800501b21aec0688b4f03fa21b456f92aa96a73f6c4924b4f81a200143308345069a0e6c2158b418272320256fc6610abe281439984312576196a557cb53169e1ad463f4a9d8e66376254dc66110e21ebe3d78c7694df19844388a1595422b92450cb390ce22a6a438c3fb10ee353c450455381a22abc5cc42298aa61cec537822880db1cec12c801100d908a62a98c3b168228546cb8c590e3619ac1148a9d10e22b7c4c283a91ac930ee00286610cc630de12788050c3a188438585f11a5e016c09580349683154c6c54af1806227a256fc55315be19ac6314a6f8022198a50ac5530cc5284e61d86b516750b2e0a182ca8fcf092c4a4465589f2258a2a9c6550cc200f42a98a6e804300843f38e3f08b6391a4a6d2d51c4e115c84048fd82160e622a9c5530caa198401e48b7967230dc5d08bc68fe330bc3f88bf4901f0ea459c46559cda19847af8e6d0e76034440786551ee9203e7368f55101e1cec0088a130e3245ec45c8833116e212c33a8f60916f2b9433a8c031f462d02407ce6d01a21cec32a8f7501a239b47aa86551dfe0f8c39d8011101e1d8c42586751ec22852407c0d11cda195438c8eff07c61cec008880f22f619d445782291e7221749208b430d6a313a32acde704963bfc02e80050bda19843998f1f0caa0f4438784ff1299203e0028e6d0e76379c1258eff07c60044550880f065e22dc3ad8de71dfe01742f687331e91203e39d8e6d00222a8477f83e3101e22de38c88b711f92a862da8a1891fb23f49208aa10d6a2bc2407c0d1101e2aca7b0c3a9074e2a6a7aac0050cc21dec37186d106fe3c727a7c0d323793d2e2da8a3a836720fc0d988aa9e93229c679480f800a39b43998de71dfe01741f1873b002217b4068824b1e3e23745408b010e3e)) (q (ReplayFast.packedGroup 6 0xf1e38583330662187c1fb84090069005600a805306a6195439d81350b86106c0088d9907fa368c845863b0d0a341c39c82530e062c3486140158d261d8c02983530caa09643f8805306a6000c32a82590e3e1cfc456881522221c442f28f05222a090479e83210f16142c1e3801512a2465a349c05306a6000c32a82590e3e1a4c90a86b30fe11a4e12c871f00a61cfc45688af0e221d845878a4100161dd232ac1350e3e1cfc45788911ad233d4104926b0aa22fd412780b88aa302ac2e18dc5228e366c28dc24714b513e663b85b11931130e32a9240844f209c3498ff4835b32f46c088c105e2089a001c13d035a184c3de85bf080a092c1298002876b1ad45b241ad80a60d4c09e855114a6130c0d680530e3e1cfc45c883316ca3e8c57e41ad827a16fc52984f70986146c75a8527080e1c3427c81ad048e00d4047808d11ee36dc1da451b827a294c261871f0e7e04f427b85bf117220cc457929b14aa0ebc181803b0a521c8c4fa84070a3605cc20588df14fb064c4128bf494ab04f427b85bf1ee245fc19785b70a5205cc205851b11be00d40db8c8d23523262261c71f0d663c1488a84bd07c609042d784c294a71c7c5298a048aa31c7c1a980530aa20b2c52082590fe31c7c029873f117220cc44787f114a30d745b242cba39604f427b87230a760b2c6b481830fed288e025864705c9284e646856518ad21de2f2887f226a4afc19090a68aab133c241440b848e34e21a9c8772202155438f80530e7a22d4456888d10ca29541a991d10816307c61d92150d6a288c5998b3108920d441f18eff1425102e38f887700a6440439e8a55116a2234205824f1bce308c6c58aca925b0f8c663440b94aa093c2aa871f10ee014c880873d115e0d4c8e888ad10ca22d4446885d1bce294420584490cab232c1f1811d0c3e1c2c697440b980630646858ac886a704f432a835300a6102c5ce4655a0fe1014276435386a61ad44968523880a184c27b865500e9102e61d83538a4623a41278a7d1a5e0d4c2058c8094ab014c38f88772202349c39e88af10fe29546028c211ce6304a52ac5551a4e014c43b871f220230bc8e88a549a4f1c7c43b8555183b014c09e8dad220230746934dada0fe13b41f18d85185d349e0298d271739307609e8a53185d297627b803494a71d842f28d851bda0f8c12085bf098521de529855504a21a146cc887684a323a41284a538aaa1c7c02987110e7e22bc51291d114a6349c42c4a538e3e28948e88ddb0e7e22bc43f8a5d1842304c28a8b71257e0cbc1f18241084e0d146958a53183929765128c2f23a2376c38f8a558e7e22bc456871100163052529c17f02f616ec24584ad090619fc267494384c2250a528ca5114aa294c1a88a5c9ab30cec15483968b3b33fc4b18adc8aab15542ce873b002115562ce80530e3e15546ed873d115e1c4460a8c1f09c6366461885e71fea2f1409a8d5904b1154e2a98b369ab323a41278d591a5e1c2c1988a670c3d16762aa80530e3e376c39e88af112221fc3888c15183e30bc69384e30bca2dc495f8ff507c609045e286a104b115562aa9051220115562aa80530e3e1cf4457887f185e16745b84555880a15522a8d1150aa23612292c25917b904ce3de91e90a4a10140998eb49b5329ec2d98c869b471a147dc433987ee1bea05fc0bf067120e635a88389b2f36ec0084477849e184a05fc47723960fe405f4d8b84c244b26b2c35d1459342e2f38261083218c2683c68519fe08ac05f41418d0a0042098c1410262337a682cecd097600443708fb894b71f3c0d39254867340fc0a1833908ed22de12c88b6802b442c4578891197a014c38f8f05222a01242f286b3161e296c00a8bdc99fb3d5c6144c43911e2a325e4cf5714610a76499848d1b02230435e8bc8820f4a6c6214015a21622b440a88af25361c7c3888323104a209c14e8ff506b6041c00a4cf58d6633d21a8c4e30e3e0d4267ad1150bca3c14591c24107c61a823bac77513ca0e7c5914a1f874e0e9451343518bce36a420c863106a2137a3b3c3a7074a287a309cd050f7a1d9c3094a7da3ea331c30f870b0f4d1c8e3868a7c80c300a403041ab9ee206aa0a5c73b0295198e1cf91c48583198c160453d8e4614f256eccff15b915568e58554953b19ec54e45878bf2161a08ac6870229336e2dd909e8373021c0dc492f8e2224ba27bc4f719b52136389884c99e71d6c67940258056009266bc6792339332e7b88cf484d716ec1354a45948a2daa291c8e90a45331e4748cca98c73dc46854b3d9ee2335a05fc0bf027d1a863e486a11b4529169098b4c8a2b14545228b3c961f2c3c59983a1177d2c3e1d2839f164128de51b83a9161d30ee7d68a58801717940054bc194b20e8c5e24b3d8a2a2f02005c4e30016109a519ca33167a0ea452f4a33874a0e9c5194bb9874e0e7c52642298ec608a25ceccc7097a43fa5bac3e316e1142e38885e51b0a142c3c54b398eb245c427d88c6963f1c3466d8a7c95773b3c63d4a7d866204ec7088c8094b7014c25e422984520e9c52d481d87c6207253bca8b07522d92492c92514960e9c5e34a5b9842232c60b4a4184b22ce2502ca8b074e30ba492c39f0746296a476c295245d1f9e54e8fd51fb104ce09984f712c504a637e81288aab050c2aa84dd04a61f9a447c6bd2225) (q (ReplayFast.packedGroup 6 0x22bc94d8133076a1c7c39f88ad102a22bc448887f0e2217946c292bf07c60fb41f3824106960c84256835b0a1644d42469215139213a41cf81ac876b2fd41328b648267000c8c2806d04521c7c029873f115e4a6c099400b80a60964005829d8d660ed2005c5ad053a002c68487af0979002e38f873f115e181c43f8d85257e3c1c1f18241229a34ac0bd817f0a1212f40058aa1226e28b2284c3a50fbe2824241840f0862250c518429d865e1c7c39f88af10fe287c25e85af0f5e2a0495f82411a5604e40958b391dca1922114c29d00a6000c03682290e3e1cfc45c8833115a4444457929b10fe16b4286851f0a121acc5fa81b18362441a284c71f0e7e22bc43f929b117220cc2d6850d0a11147e029851f239a4852286c7af21461dd495f45098e3e1cfc4578607097a0d461cf8a48853b014c001806d04521c7c39f88b9106622b488888af0e8214b4197829d06a21d8435989e313be2bf41d787891b66465c183830d03e6130e34786c1042e3efc45d4351853a16dc1978f710b5a1d6c38f80530e7e22bc43f860706a212f43d78a81257e002c27d82411886231c0958d2a86a3281438f873f115e181c456911110fe4afc7838241229a34ac0b2817f232e3d5c2e2855b14d210c4546429d8b5a014c8e685ad0e3e1cfc45c8833115a444445788910a5a0a741d384bd0f5e16cc65e89b515ca0ebc3c48db3232e0c1c18681f31e690a762d68a7484531c7c39f88af2536170c05581290aa204d453e81e883631a446d941298d660d4a036c06d025206c400180530e3e16b48e88229242a1ad459b42298e3e1cfc4569111039104a60d8873b00da041e2e181350836195412985c3026a106c0088d9907fa1a1431d908b0b3a46d4381812880db01b40d880030b5a1c7c8e88c7f00a630ec90a406d820e000c0d882590e3e014c39f88af2536224445b8f071b0a01b41f18573053a19fc2e44107800606c412c85ad00a6041c46241b1800616b4029835103621e2c20f81390256331c1fe824f0e3e1cec8e892370e7a22bc42e84271bce08a220fc24f0696107c3858d82884f047409c812b125a146220fc24f11d20d2c69c870b133508a65df8ac91c3a30620d8c05300060d442d691d10e3e014c388873f115e22b48888229185e1c7c39f88ad102a4444457887f0b5a474439d87110d66361478392bf10b20f8c1f683e7048206c42af92370a122f0443b8d2b02f63d5c2418431186106c62d691d10d6621640d8842709ca262c20f84c2884f17948b984268987295c48b8bc2883f21fc95f82410eb60cbc2db8d2b1ab2109c095810f09ca231c67e41b190fe4afc1208891243213ec2dd917922e206c466d871d0ae612dc25680a9091a34e464088c1068a0a540bd82df0dc2122a0d8c5bb10fe4afc1208891057e0e1c19784270dee13a41ad81ad091a12d42d281b1014a23d44ca82a505bd08a643f85ad1312305c35992bf10b2090428f875b065e16dc695812b1eae306427e822886a304d41a843538e7e22bc448887f06a50d4638f80b9049e0d421a9c5e51b0a2c8c95f43518e7e22bc617887f1b6a2dc2113c67b0fcd07261028bc90eb63dc419787331dfe379c2f688a700ba092c6794133969a099429240158aa60e7c2fb400b8d661432001c3530006157c38f80530e7e22e44198015001604cc07f835d084500560e48adf002a1c7c0e48adf0bca1acc88f82411b0a0f8c488873b1eea1cfc45c8833115e224494d86a11c0e228c1d38607097a2f7454085b71a563edc09582a9241200d20e4c55f0e3e04f46a38eb51e16284a00ac0ff2296108a005c4770e7609447ba400380061c7c1a980530e7e22bc94d80150016130c1a88205044e428c79f882524d6072451642278e3e1cfc45792150d6a2d3435a8b59164e138c113435180a60d4c00180150016130c1a8841f0fe316d438f873f117220cc6b28aa0883f002c02984c30e3e0fbe39f88b9106627bc5a6435180a60d4c00180150016130c38f873f115e21743f892150d6a2d34413824116b21c7c90a86b50bfe1cfc4568865116a22343fa88af10ba49041f18eff154a2d9c2f3826106a243f43188291061a107c1f748279ee234ac08e81390256146466f8d928fe333bc1a944c38e3e1cfc45c8833116a2234457885d2536093c703878b21461fc4261824f1bce223c5f344c3849e130a3f8c24f17b609446f38bcd157e342c5ef478b849e23a42db8d2b0256331c1fb82299ab200d2005c229001514560e48a268017002c3d78515154216d48a58a2c8a2b2b948a58b4c80171c7c029800b1a120ed490a400b8e3e1cfc45688af0e221acc4e484bd074e287c0058a288453014c11485150e3e1cfc45c8833115e4a6c3d790a3222a1dd61208e068a2b1c7c029873f115e14544929215239a32342718bf5044f1c7c38882268a2b1c7c39f88ad115e1c4435984bd0a3e002c28a42298e3e014c39f88b910663dc42db82290ec61ebc5408f05222a0f8c1208d2b1f6e04ac15486fb006908a62db8f710e3e014c1148241048e4454646871f0e7e22b488891972352171464c85bb107e378c60585a48d270b6425842298e3e014c39f88af10ba34ac8a6811d02f605fc11492150d6647344658c8c84531c7c39f88ad115e217438883a704523c141f18a751e0e002c532848b111e19fc54646559e7a) (ReplayFast.packedGroup 6 0xb9e1ad82e7031b0dfc3bd83470e02048c0c642e786b60dfc3bd805902561f2c10c821f02f205843268f751c5e0eec18b910f169e0d9c8c384270b3a0ed4160835305cd109e3bd837f07760d9c8c38ad513211046002859d05810fbe75086e286b70dfc3bd81cb03fb008402641cb83960dfc3bd81fd031b46941de857f043206320fec37f0ef622c40e5837f03fa05e47ba906e83fb072c1bf857f031d078630c83b483970dfc3bd81cb069a3c447fd41cb86fe1dec0e583bb0abe45d4380918b00b20dfc3bd91a306b21a0c33e83190dba07f49498255076a0edc0b091871e3a330401985e9087a39944a38fef084e12c426887ff08ed072e1bf906f06fe1dec1dd867d0d060f9c1bf83ef0a9e007c21e805523160cfc383918d0e8e0d6c107877b06b2397436e8ce31e3a357c25c8571082241b40e590751d2641a470f906701ba078223bd0751d2641a470f906701ba18ac03341cb9fe239fc70081cb1e81109e17782f32061104612885bb094a04b476843ef8ef63c421f3c37f135103a6074834c831b2c6c0c643c1988a26dc63343b590ce10321b6c3a309d50d6e1bf893b065a396c0b3836c86b321b41dd4353a1ae394c22e90f685ab0f3c20840af82f202ba0cfc1fd077103e616a8fcc809b0d340268175010203e40cf4325878645247ca41fd831e07f429f402194da0f0200bc021002d0c4602d805d06990c3e38486ff16a5085e10b830f08d2116c710430f9c5a117483e42a1929a0a82128d1b904a24a6471342a19c5a42442289086853b20ac42d426586423fca128d0e5088a3882114c7131f81085e8488e2708c641e20f4d02520d641cc34b863f20e907262f386bd1d8e14bc31641ada28223dc2d989da82d72a342d98c9a826728642d98af4823f0cd466d8c6080ff35d4122897c8007000c03f8bb2820f014c8eb407f80fe047c001873b0242125409a841f020d04a651d85b3174901fe08f87630006014c0948133175e46fc08f800302d6125412c8b8900a62c4c5bc8ab304860c2403f413380a6000c08f8129175e2c5c41c8ab2825304cc0b58495175e1c64094416b8b5a04f48f290fe826716bc3a18133115e04f443f8baf12b22dc41f1852882671d0c457889110fe1d7c24a8baf0bca37b45918b70823f000c029873b026604840b5811f0392008c6cc8bb10e3606b490a41c98006014c099816b023e27940d6c6b5162d05ae090873b083e04740958139198e0f8c1fe80230e8622bc42e8519172d04ce099800300a6475c5d741338006014c39d8761023e04cc0d68baf04e2008c5c48959074e0e7c51d8b7d026a35a41a985b7228e20ec0b5871b048e21045d841ad8e8622bc43f8b89175e0e9c1cf92bf147614dc5be411f823e065a099c5ad059604ca0cbc767146d04ce0018133074e28ea099cf65144a307208fc259114101b663d85b5151d000e08f800300da1c7c029873f117220cc5b4835d160104863de813d0a45047e001871f00a604cc08f824f08ee107c3c5811d025604e466383e307fa048439f88af11724a6c42e88331c0e29345f08bd70b6a159c28c412188ee014c52f8c1b181e16d42b392c5084d047e09982bf000601b408f8bb9035a2a3c090871f00a61cfc45c8833115a2054457885d253631ec5fc8323104a441c6c883590762226c0cb82a1038a1ff4465830e835b1c7c029873f117220cc4568815115e4a6c09e84f70b7e27cc5fc85290e460c8c4128e07080e0d640c98247028e252446f411f80da000c09981ad151e047c090c5b518f5047e1d3871f00a61cfc45c8833115a205488889f113da32bc63d8b0103620724090811f03d236cc8cb898d075e0bb4266820d0416070414f8355112e098436441e993da27c41d3871f00a61cfc45c8833115a4444457871109c611241f38605226a0c943c18db3232e26341d784cd0b99072663d8caf13da27c41d3871f00a61cfc45c8833115a4444457885d119636cc8cb898d075e0bb4266820d04160a7c10b8843112e139432e86c90a2e0c444a141b180a6236a0d6c5b71ee21c7c00180530e7e16fc09e85ad22fe180c27b8247129200d4293817312be323c8d48c9c8267000c38f805300da1cfc457929b026a170c0558d6903d208240c9882502661d848164133859631ec0998d2117f104ce20f88af0e8221fc943805315763274272881d195e2134308839f065e2fe2036c0031865002e09a841e80071c7c03680530e7e22b488888af2536000c005856f026606b40e4820504522d345168b270362181a114c71f0e7e22bc94d86b504ca428c25e41c9835a002c39d8106835b04cc001800b0ade1c7c03680530e7e22e441988af10ba4a6c39d8d97035a094420f824f1c0e1dfc8518426835b15bc38f873f117220cc45a888d115e4a6c1278e071bce2f7c6c58abe8267002c38f806d00a61cfc45c8833115a44444578741000614b439d8133035a08a419787f10392485435a893d12722a9451683af0f1236cc8cb8307061a082c26142298ade1c7c02983ee835b1e2c005413384b2093c682400b80da000c38f80530452002c09982050b5a06b414e9214835b1c7c39f88af253622b43d790a306462094132850b0a2a40b2099c00300da08a4005871f00a61cfc4569111115e4a6c09986b30d6a06c45944133826a000c2e1806d0452002c38f80530e7e)))) (q (q (ReplayFast.packedGroup 6 0x1c2409884dc886b35ac71291171b2a0d9a19bc337232510ce21980350e1a10d42ae46138f02187229bcbeb008a2f7223dc19b071d0bce1568e9084c70bcc13143c788f615fa173c48d0a6d076e0ed88e9078e0b9a29bc6bb19f10b9e30983450a6e076c1a282e7130d14de1ba800285cf0fdc1ba8cc90bde0d2c47482e723ee18321e9c60d0695076e0ed80f1026a491c1bf871d1a560d2c001870705b9076e6f8871d0a6e0cbc40f8d2b229a0cbc3ad873b000617bc4c38cc905ce04ac0b2813902fe40ac0d3860d19f2229c1e983cf0c6a1ce42ad81db128914de29b861380420ff41bf92448a6f000c4c383fd07c617bc10286130d820c1445788ad11724a6c42e911110661c8c29b87750f06159c5c08b77123a2c423c1c305117220cc3ba88af10ba000c2f7804510aa1aec93f8b87162a24745bd477597062c4c48e8b788a6f1c743098205000617bc4c383e307fa1b0418288af2536217445691110e46116429b87750f06159c42a86bb0d5649fc14a8ee11b1e2f423c1c205000617bc3ba8305117220cc457885d2536011442a86bb0d5649fc14a8ee1164a0d745e14775860a22e441988af2536000c42a86bb0d560a547708bbf1f462c82391c71900061dc435d86ab24fe0a543ba8ee1071e1c8c5054775957e2af456087678ace0112391c19b15611c76491828700051b063308cc900a51a8633084268d371a1431046918612407a347c2ab1d2119565b486b316c919364918963130d0e461c892ac8c2335147c086ac84f70524702827b1c3106264aa8188859f0e9416791af06b9183609581390069181e69192be8c0b0e64261880a8bef19fc37345258a4a32e22f4c39f236517361308bee862f090c18b419d86fe06722e4c3190042093c3429261095618822dec5e50bce2c122c4c2750efa3e322b8cdd718f515be12584848ac709d417381128ab3108c581448599be12122aac4192051154e0cd866286a739741a945259976199c58543338a4a29841d18bca85bb0d2c2e1870d0e021c2c19982c705ba029c25092628a7f198418b447781c626b423b41d18b66074229bc70b1902102430f452f8e262042293cb73208e2dba292c3a7073e293a138c2711bb625ec2754523865e34ac68081d91c1905160a285890275147e57686aa8a1b143471e4519806a128c6a845178dda0c5a28ac5e30c5d1436384894e8a13155425645058b26440c2728c6a89fb20941dd910689d72f742b18be489d31b2c2fa8fc887770a540c98fde80ef0eec03b8b3e89cf1c4c66e44c7898e12b203bc3bb00ed136e1fd89648987034c15b8396897b16f46bd44b9873e21643b2882f1052381a0edc1db073112966a288c30d51125e2df8d3488cb11ac23243b98a0a0ee223bce610069001e3ff8f0f1ea60414003446b87420e945e54465965e0e7c59f4463990a1af464143e18dfe1bf41f044598bf639f40ee445398ae408465844478bc6183203bc3a71469018e0318453088e434c22690ce80c7018c03b90d1089e432a223c459088e4382230ce3b217e114485744378d6e31da1e8c94b0532260a1dec57b0a4e1dac3a843bb87520e9453043b989ce1b2c912431da17638dc22890aa858f0cbc6408e7d058d0c5e3898dd285f34b4c35442d5894e1db2163c70b03ba3202140ccdb0b763ef401a42799b023cc434d421998820ee20eec49f0d5d072e21484868043072c010413f827e091c1268a6e82f30b540ee4021892e0dfc189802080df1da41e884b6804300848bb806f00421cdc3bd8dc880df0dfc3bd806f077505b613c8fa9149d01be0b6837f06320a1c0bc8d4504320d341a3929300dd08660bc83190ef605b411b8f2d043201646a284b103c20a0210cc3191e5a05e40b68d45050e0dfc1a2806f80de12c20bcc319050e05b41bf8021086e3c720b6c37f0ef60eec8c382190ef60dfc0108317063a05e494983bd02da0b1c17c84b106231864345417980420d341a2870d0e0205e41de421980421ccc1bf877b19c645e410c8347068a01641ac8461005e08cc188865b0dba067210cc77b00421ccc386870b01e605e410c816d069a0d64937865e88c30d04087812b118d117e7b884da82f305e40b0855882db117c1a3870d0e0205b222fc16102f2156a188c733048a197a037c31100dd0b5616a840c8503230c37141dd83ba0a04235845f08ca390222dc3991e9e0f22222c7570bea10ce09284fd0069077614081dd08c2116472741dd9c8a119c8694021804204d41bf81dd00420d343f4821d0771077601084330ef20772219ca6300420dfc10e8ff885030a04219845b08ba394a219ce4d08c643da010c2370041109e3658ed91b5e06a21dac5f30c3d0d6e3f68ea119f10b9e17d827706010a1e7b882c8843f4a4c93c41fd8baa0b9a010c02103971dec1bf81fc831b423c841844520f502be0d483010d1500861bf81cb015e072c0c6812b027200843e5821f043238bc1438aed0056248c12a4287850e02442ce83b686a70edc14342e7825a4252143c6ab0d5a024c2734281a1ae43442348e42833f0e0488c91de809b013470d8df905023f0a026cfeb050e3ec2010c37f033e01341bf877b0041067e1ad837f05ce02be47883450e02048c0cf837f068a0cc40c6813911e2453410789e90e1618743808123015e0b041cd84331e39067e3e3857f033d) (ReplayFast.packedGroup 6 0x12a40f281ed238e0ba42b990c3214a3b547c990bf008e3c82174c7570771029e2e180a7156d09c62e180a713a508e615391f0843b127c01a41298ca61c240944205800206be2ff819d826a0dfc10e924721b235a42a741978ef6459a094c7570b86128493f87bb035e1b4c33240ed8712334a067c6b7062d0006076819d000617fc33080050cde44e42fa86a1000217d436586e71656040c0d48757198617f40674001800617d436586610d421b9c595830324fe07c42ea91dd0ed606a417d8659052a3b6424d8103000a1f7c563892122de4abc18f802f0682255470784db01b6057c778846f04e243148028e372182133400040ed833a000c3a6812901da188c2fa8e3303520a540ce8205032e2f02067c67f0dce033c6c683d2840b0c1445c8833115a4444457929b0e320674001868d040a1dc411c9197075e441c1d881f3099a03ac17686c9112e25d44b8829e84730c14457929b174a28ec23d8b7c840b06740018b890fce2f12076c0ed0ec21c6439f88ad102a44440ce8003025208140cb87f10da23e420cbc3a706a103b638c873f117220cc4568815222222bc94d819d000604a415f874d032e110c10284231b660ebc1d886bb0472330c8cb81f301d636cc17684cd0e32000c34680ed13d61b2444b89e7053d03b60758db305da465c1748ac312e225d413080ed2005108e221871908162ec439f88b9106622b488887710d8a1b1c1d78e51076203ac5d28a3b12a6255c5be85c701da066c45f8f5d1b2a3c6a102c19d1712102c1028c308817330c00141978e761c6439f88b9106622b4888819d000604a43a6868d0bfe1a2c66181970ee21aec08182390816465c1d783b1200e133418182ed01d607cc03286170c5627ac4fd440b8e321cfc45691110ee22ec438c873f117220cc1d7862b0606185a0cbc8ad10ca22bc42e819d032e30c44568815040b06744084197833a2e1c5c0876708b616b45c14129833a000c2ff8129032e1b2c2fa81a923ba07c433f810305f61dac38c86e723f61f7c39f8b2b1b1a4abc1a288b90696136c419817f0846430a0cbc19d00061c6439f88af116a21fc44686d70ec2065c5078a31040a358c2058f7119820acc12086bb1a56040c30646d78e321cfc45c8833115a205488888af25361d340ce80030d1a17fc40587fd0dae36cc1d7876b07621aec40e80eb02061f7c5b382e9164d1f7e7b88cc10566183469583b71e1a2ada174d1071b22481c17441298e9a06743ff880d0fbe188c0ce80030d1a0c1445788ad117244444198129075e465c6d982ed076213340f986c901d6225c40e8939127a0a7a40ec9c9061204ca094c129110a2c5a406c19d0fbe202e0ce907f11b61adc59b47ff833a1f7c3fe873b0e321cfc457887f0ffe22e441988ad222217fc34589fd1b6518ae857862b200d08e613a911704721aaa3ffc19d10162cda3a6c19d000616ec250850d1db21ffc8b083ff0e9a067400187190e7e22b4888853d0ff91ffe0ce800309423b643ff856b0d821c6439f88ad22220674001853d101920465e29207159d203666d843d0bfe052c39d868b173e2ec420c90ae8fff1ffc0ce80030e321cfc45691110a79202e567879518611ffe0ce800309423b643fecb170e321cfc457887f15661e545d8478189fa1e0493f47f1855a38340ee80a916791d363a68e510e124122360c4a10b763ef427d921922da33dc10184b3014a23d457691d88a7b36cc6c4919688b72e345c284190aca14f21c4c2b3167906760ce8053004217fc3bd91dd147d09962fa85bb0ad609942508cdb0ff21f441558035018e3bcc1c4438d903e2d0469242c581520b920cec225033a0c14457929b0e2617fc23c845b071a1fc43608917058a19523f8c305115e42141628b2688b711e4197845b103d0e3623c819d060a22bc94d87190fe21b041c68a2c8d8341543608ba102511fc65268a211f3628323f0c6bb1cdd1d363e887f1055620fa132c0a907fe1f820cec19d044b36fc112419d833a1d5c3bd8bfd0042477467183050e9a0ea458b87fd04ca2d323fec30508f206743bd802123ba1d341d483a30bfe1ff23a6c8af10fe28b450c8795151915ae250874c83f7128427a856b07f607ec69f82031b3d1b065ad85b3145906763ab8305115e1dec67180210b5e22148ee86c106320672360c305115e11e43ab8ce30b7e2c5c43f85ff0ffe2a7c5a887cb0d811ffe3ff8265833a0c0c2728305116a1fd445787190e262d9c55285e304c244d4132828e8fff17fc5af8aa31c3a1ff659287cb8f9633023f8d27f19ee1aec4c947e7860a22bc94d8855101a3b823efcc3b1f5a32fa368c2ad1a6510be368842f1bd11f2e1bf904c8ecf0fa43b3445b865e116a3e3d04d19811e1633f8e2e8f07034446d47818d7620a446c8db28eeb37c400144f3a3a61d0a274c5f512f910865ba84ec8837248c3c2440b8cce3fb21e4c01d0815031e00d80c6866f17e419b41f18cfe13a20eec5fb03b9045608a81f083d7106c0f54341879247aa19fc341067d06ce05e84f281db03b421040c7818e06ca391c13d13e90de61bc89a8825f00c40978d388a2f145c90a46c18f2a2c4c70e8b208b532c6470e8b288abb023c04985a889bb1d648a084f512f9069e0d38e828847376c07f8423123a13aa0adc15b06d509ee6e08c5a8293052413d8df48263)) (q (ReplayFast.packedGroup 6 0xcdc324912d0d7a1a9412b88ed0d390cde2d78337052a1e7c460456195021fac08f87590b5e34f424780d1060a22b488888af11221c6441f86a50c92158412287030e4f17143b94703950216bc76f834a8d4b16bc3af8ce50edd158654087eb023e1cd446e426395021d642d78d3d091e03443f58305115a44442b0806d04c6192433b8eff0bda33fc4028409107e25f22b0c58f0bde1f441558d0f081220fa131ca810eb216bc69e848f0d7a1a420fbc7491239010e2b08726800f3ac400340098e060024127861c80131da442680090c320b6425b40098eb61d5c426889900161d6438182bf0c3e0ff41fb8a230f561ecc3da806510861eb43e180430d4a00243e287e503ee098a426c703049e0b8c30f8843895200da31fc6870041184e38a912a8c2313d4308421b8412086a28cc1b70a3117263bd8021049e1724342861282631a1409844c1836e1672233c5ef2116008210cc89912760dcc10c88f0869b20e46b5893b06e623c488b821981f2086202ac68507fa2cec02a8dee814f029c0d4418194da05d40c0834c889b119c2264177868a05dc1a542ff8c7e0bfc7e743c589820f12233c46708aa42a22c0c5810ba920e66b583351ef60dcc41c904c88ef00d4453847690830dcc21a48399c4a008449d88f104a6042c2b7481194024552040c04b010201be062806e8daf008400143bd8aea1b5a178c13d05e20ef2404c6bb0d211e6e34886bb06af040c3c642f38bde0bcc4c340698e4a01a41ab46798bda19e43968f3b0f36035c17f84391afd1a8612781da82af202456b86a1189a055c6258667102241cc213868a9013204456b86a110123132415c261101716247f7415790222b5c3508c4d02ae1994404c5891055055e0108c0515ae1a846268b43074a0c244048b91083a055c5e748098042301456b86a1189a0d744188fbb250e202a0abc6a1065e20448a6862b10762b5c0108c0506120e944048c4d133e167c085896302ae20ae6b38b9082af33042cf883b229a0d9c7a8903b040203c435d80f902ae3af2408c37500423014350880915ae31345c8838318a2000c70e866b0e7e2f3c42a88b90d7620cc1ae8b43240206ac0008c4a9017235c62846a18d421aec365880d18a2200e02988548fff014c45946a180422b5c60287ff10162d0c1d28309101a00846028c51000617d41d78831250e1a8418247ff900639dc62887ff01a219dc4084803989e20ac73b8ad718a2200c5a187191f3619dc625482b989e39dc6288053060a22bc43f88111896209e95f881d848237c2408c7350042301456b85ed1ebe076c32b8b430482095c799480b8042202c0018c51101b1cb433e8122901717d480587f905f61fb45d58dcd18a2200e0108c050cc20c14457929b10062e44001900b00be0a548838bce90071cec3308305115e21fc6f88241049e312c3ff92bf189d1ffe56b8c51189619c418288ad222246b42e283df02590bc6386918a850b387c7f7828520e50a36178828d050a3f92178ce170506380a033c08905e2019a215c42b07350c7e38c8f0a85371d6c14d831e8ffb081400144e381a2145a053c22f09c6029c1db908b0d0a17bc17a47e799522eb41308afa89c7138c05383b689c7138c00842b5845e0ad46c688eb11a5138e3bb919515d2234a1a8c4e306a11f7e1fe80108f7717bc84547678eb21a4a3a9c7ed224612b23a6c24315711b5e39787528c7b18f475044c19e2e1302226ce31089a38d2167c309059d1b46234844f1c6106ee26181bb07311b3e697824f1a751a46068885487a3346404889271332252c1e88690835b00144e689bd13fe06b44db43d187a2281a0d6c8f70b6a06b44de46cd8cfe196a0add1a500b2092c0ad858c8d27170c671466f95d62c24555893f161519961278266884f109c8d2465385520cda268c4d10bb504c620081310c3518ae88b839682b717c439b8c6102b600d230bc5f30492187a02ac0ad0036015456e46118b76128473c457d8bce238a2a7c5ef24fd14261fb840918c113a624d8b0b15d62b8435985e507d214ba24fc3f10961126e56983a7143911ee9368508886b10d439a89c288b72b942d88af4884f1cc43bb875102ce3db2211d1a107a715f401043b9969a16d451643898eee1a243a7436f89c615843f1435399ee49fc3e88d3f15a2080c3db43518e26358215cc49b05710d067c78c14863f0cd403f42e98eae13a216ec1dd093e1a4a163c75910050a9e16c8d5084e31d5c16d87f883db1d5c16d8ed883cb26dc4e840d381a6035436c40b98b7e07741fa849f05b212d200bc001002e02ac2e1820500061d5c92a80930936127c0f6831506de17f40f284d3017107b692a849f0936024c05585c3097647c415381e5848e134c0f540ed8cc20b04051c5f5084d005e1028003002e19840028001014644e42fa86cb084e040c13880ec8147081400085ff0006198451f85f503521b2c76c86e724fe126c49089ab158e00bc0514017840a000c00085ff002e052e1978f3d014e3ffc6604047893e0fc44994017840a000c22c80010b861d5c2ff80470296449c48a813505ba397405383b704aa0d4c0d486111aa239ac36d9263009612a400b4047840a000400184590e76170c3ab81c30bfe41441389127122a04d416382dd1cba0edc12a83531aa239ac36786cd0db6028c9318cb701b2) (q (ReplayFast.packedGroup 6 0xfc5a689b906ad046e01f8379169904162f386bd01b900fe0818c1500922b940828c770d6e090c01f8c7d040a1c642718f9b074231ec41c8bdc807f041463b8ae5020630540948381004231e41c486670e6200fc08d8b96820b040c60a877b038e1a0c1bd8b970252174c7e58104838f040c60a89b9038e008447883731bfa054e0a9856e838f071c08183371829071e5728c7d172e040c60a8c790cd6235c45a888d1b16119c63d410382062e5c1d283ab038e31f4001871f15ca0c240fa86b718ee17bc8458c3f0cea3b720facae50612071c63e8711074a012489541c7838e2b940818b970e4a053c35d8e58838f2b9418483a5009231dc38986b72255040e0e38c7d01a20c140fa8c7b03ee2f7411386b718ee040c45691110bde31f43ab89b903b6106c2c68a6a8207089c0fa8c7b0d6e31dc0fb8bdd13721aec180810305663552113cc7d01a20e9402488da83ef07dc0e3cae5074a01247dd8e77038e31dc63c86610bc6033a0fbcc7d01a207dc57241f5874a1a3435a81f515ca1ddc398804906fa39dc6ad874f18f231dc33085e7062d07d602481b118f903365728623019a31f46f88b970006000470e852317b9033660a8777019a0e9c1cf8a751d9a2f72066cffd0eee31e460a8b970e521c4c02481f5225645ac25c83030d7a03345ee41f5972e30542ff91cd1a6a16ec2e187f118de29d42a98bdc819b033463d414f874a0c247a8411b95ca1bf439685d3211610dc3448d49009204146fb8c14820b0e047f7403f8e5a1ddc3448fca80731adc45788b5117221fc40387f51066450c1698293076600fc0e7803881bb1ad414c83231ce102367dc804f0626056c08d8fef069e013c296808f0122020c0468093000a3a547169027211a3d6406e82ef02b2089c78a909d03ea04140a742279246032c064811b153a1b6208dc11b04230014839411b823617b47dc822d044e013c189858c82373ee4027877d1f9e0324189815a82131af4145404f809e1a6c1088473080611f438592bb0236042466f411b809e1a6c23e821108e64aec0ed85d70122023400282e3129605bc262404f801e175c02789230681013e02783f30236258a027c5d7009e11040078341849e3dc46f5820f0e3a0f42027c11b009e3ada08dc3fd023506be1bf81528237046c0278153806200a401789e8823715cc0a984ff0682155c0d7842d088200c40078a9d1a5a26c4385876b0686046c7d791b486831bf430d41af82a64aec30d41a38ca21752070c67d01c1063e37587e90c3900e601c80dd11990576307818e822711d42a385410c8101b60898fd48093012424a834f035e068c001806d0682267461a404982ba012425d8299092a25ec184845b092a0d3c0d781a300062c0a22dc04902ba125425d829912f60c24036899d08b512ee24a834f035e068c001806d1576267465a415d80da012415f81a304b212541a781af000605744ce8bfa83471d5c24a834f00920afc03685af0976123c27e84f9002e34f40d144fd80da1d5c85b90a08977125425d84fd092a06bc02487630682057427c872508b60c244bd85df1ea113f627e8495069e005c0d18757203913f624a84bb89760ee6250876307721aec1ef86ad0b8a0a548cb929d1dc112ee24a81af00922f14561835d24a214f224ac4fd097612540368dc70eb216bc69e869d176a005c5d744fd892a01246e384fd0eb216bc55983091a7a2ed446b92911f3113f624a81af171112ee24a8bb0871724747648794866f366401041af80da1d9c0d784f90ef601b4010826387fa459c69641af835e01b2024c04900da20f402485af066e3bda094c3810d020082024c263009204a424a801700da02ac3b181a3186a2ed425d8bfb064630041c5824d0a3512ee0d1901300d90e2e3e484bb052a0c0c940838a86570c143c488af1172082494d88331c260ebc181819323c247c2094c06d001632c461784f9092a04a40014329907e4a2c01a412980da04a45d7853d17ea234494d84fc8093098c5b5806d1dee123c5938b370ec61c642b085c50c922c5c34880d10d761334182878907be22bc45688b903e62da443f8833154a24f449c8b4d0d861af41d78b67061a1a745b2850b1b0a4afc19583290092496234ecd99002119261a7800319ee1c243c0456184c62dac38c806d1dee123c5938b370ee6234494d8561162e13f4001456181a2394224ac0f100d9123e094825887771cc4907415d82ba2f72131c06d0b5e34f412bc7071ab901b603682630f5e000412b848e87731c943b1877111a24a6c77083bb24e5098e6a78262866f1d64671426380da125454091d104ae123c00185ef0f02106c851425795021d6480e406d95021d642d78d3d091e03441828719115a44443938a810eb216bc69e848f0e32098c03683370d7a19242b08de304ae0ee454087590b5e34f424787eb142a3e6c3d786770b39158654087590b5e34f424780d1060a22e441982570772428c6a791d1123a285219bca810eb216bc69e8691091d098e54087590b5e34f4247880907bd095e54087590b5e34f424780d1060a095c4569111235a3624348425784c61ebc03685e515021d642d78d3d091e03443af87190ffe361412083e304ae158405484b684af098c3d78a810eb216bc69e848f01a21c646c283e3060a22b488888b5111a22bc44885e50ebe) (ReplayFast.packedGroup 6 0x123c3bd800300ee458c4298889029212340b78cb301fa05de292862504f105be80080030cb21aec66082950d3e32d20a4c33b014a123c2dd8a01008203d406286e71982068411a8fc70cb62b4466c40a9804a029417a8cc080af00942dd8fbd08120fdc5ec84c1073100968bc80251402015c052848f0b76010493686db0dc2198404b840f00920f8c3bd877701520df40d985a50066138437f870909f62cf41e38235045e197c0a4908b0eea01dc07e8cb2829301247ba804d02121c6439f88af10ba1444572410999662bcc20c8ae0815302948bc848f0b76009402080c51402015c93686d30dc2198404b840f0ef61ddc2e281870bba2cf466584fb056608d411790450a8a1cdc05440fd925e458c4298cdd22223d5c65c40a980060f8c08483fd015229140119237089a3f9c57040a9809a0c740544025a2f21b6c3708097014a16ec7de877b0eee12741b1816f03ee378c0d38025045e2cf2012c5bb1f7a378c0d3849d17b212a424c84a10cc20f8c2478177229a34ac07e837502fe000c8008149036a00942f981088293103c24785bb1f7a378c0d3914d1a5605942ad849d06ea4004250800309320f8c3dc897f047a1bfc32f8cb302120ff45628c5d009a104a084c049125e08c204bc36322f20424370866100920f8c052848f0b763ef43bd877702de05ec6f1837d034e00cc19d81a50932078459c8097029208cc30c89a1125e0a920f0c1a5095205ec1be810902de45e437080a5091e1dec3bb85bb03c211c475541e18cc20f8c1098149a29a0dd4001900102922c0a0d2c5bb22f23ef40bd8de3034e0cec1be810902de1b84052848f0eee1d642d280410dfe13ec06283c703c20692109c2410c320b5a0d2c033167a084c11781a483c311c47ca41a582921564855417b821205bc8bc86e1014a123c2dd8fbd0ef61ddc3ac81f70da6010406281a5036e061c01a87d302f5061e8bc85bb014a07dc3698759091e010406281a5036e2b4427d80c30db61ddc0198339079e0fc41ea868b030e0a6c76b417b8b7607dc3698759091e010406281a5036e2b4427d80491f7a2f6401a88c7012e2cf4109822f208a052439b8a0f000619ba0b7c0a508fe07840bd4109a2f20124052848f0b763ef43bd8777021249b402884b3094212740fb8de30b3a24bc206847d08e605bc1a0805300ee458c428888306f605ee8a6817b1a5505be2dd8fbd1bc602942ce8cc10ab60edc0b7914c83ef16ec7de81f682130d8c19780a522f21ddc3bd810906ae13ec2dd8fbd03ee22ac0db804907c6123c3ac8b3907a200cc67f854d07e20f54453862b084a24bc12a82c10a8a3f5c80890e71c9609f42298a45141e000435b8cdd19650f46052810906ae13ec2dd8fbd03ee22ac0db80350fa616ec7de80a502120d5c27d81f7115606dc59c9219091e0684020839d9cf620421abc48f0b763ef45688363015a28040fbc4a1093a3ebc5ec8398821302942dd8fbd1bc60df4084821306c6069c0198b3c82130df40fb835719820df42dd84fb0b4a12742469219065e45e43bb892f1bc60124052848f1f7a1dec14a82f5003a08bc11e89a116720adc00181a100ee458c6598525021216f4686437d8b763ef425080a107be1b4c15981b315d90d5e8bc877703ee24bc02483e3014a123c3bd834100a601dc8b1885110b2220c4178cb106ae014c5818289075e30d21bdd163125e01241f1824106ae2c1c5b78df718710d5e03c8cb4868345e41f180a5091e1dec3bb82b704820b5e497804904620d5c16b83410ab2283c4f2435781fe1d0c457887f16ca4afc5b4434185ae01246fb88db1bb61c645198f05101d0b5e54a8aaf0d6a1adc2248c94858b37dc58142b7a2f21ddc497804907c60294247877b1be20a96001823180ee458c2938851196232d458188831f6507de2dd8de31f7a1672050c5bb094214347ef8e6b0d5e1ab428c81b50e122bb42d280a11021061e399872f0d15036615b8f631139029605291788153394457040a59982061c2dd8fbd140202a411881b7058a1b4c3bd80a50ad61d6469e82a9054a0e5416b82d90f6e00d406c86e706721bec90485d10cc20fd44538f750afe01243458a2303ee190c026800315c22c1c5858af306de2baa118c8ab0e1a3eac41f41878932024c0c3890b1329061e1a0849d058a168404983570462061a1abc2e505be02a4154803486831274017801b19950b162dd855d058a16ec2d28501140202a463142c5893212741a081b5132a318c12682c4868316ec197849d1bc60e7415485b70069072e7dc824b009e299c0e58962866f118436890a908ae38d218bc0531b090bbe49183d085171cc4804424389c233da113c9a3198107de7de82c683eb19fc244411b8ae232d201fc11b007e071e1bb8426807f2e5c0e385d3007e046c1c0880a833f18fc0cf41c7823604a401f40cd88de335a01fc11b101a31e40fa8c77007e2d340e380cc83eb00fc5a6824f0236408c37e86830245071e08d8b970efa174c1c18fee8237046c63b8c7d025f043c00b411b98fa00fc3508b4c821f07d45ee8335007e2d343ad81c718f6046c60a8c7d01a226e402486a118ee47342f2830511b61ffc1d3824114ea03346958dfb202604bc63c807f18de194c08791a918d107d60e3811b182a31f4068803f169a01241cf86a1239a236a0e3cc7d1012))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef411141a791d21c72015c02b0791031e01780c6834b1b544e041878e6610ca0bdc721039105de386860482a7094c2b74105874204120a4c257216d05060788016823703441824115874e2a9a077d1fd176902960cd851d1a9901ce33b80a2808719f46f38cff0cf100e614c8015802a2f1401c8bfb00862fd410288f104822b0c3388305115e21fc95f8bf9115a444442e893b023a1c643bd8fc5108e16bc5f288cb007e1dcc78c811a808700e45fd81db04a600545e2804312ee01c61bf815280d70dfc7f74039802a2f140948bf707022b0c211882b16f9005601c801502922fd200ac03907562b0c052801517f6061c754401581de2c9c0388ac306120eac00a806b00e6010a052c0a501df010c350824f17f61a1c7dc40a580d62b0c1d58043164e0054184807111b62fec039c1150c2600fa035c0390756010c02481151d662fec84281fb000500e656183ab008601ac5fd80d1060a22bc45c8807106600e45fa81db0d420904593801506120ecc03888db05a601240e78eb3149101c602186b50f762fe201cc0f114920e9c561806b17f6034418288af10fe37c412092bf17f21d5c1ba832d0086110c4bb8039164e46942ec811d027a17ec10a803f009226dc5f24039915e0c2401c888480d7010c1bb87310711010e56180a517f605ec3bf8bd302ee2fdc334871b0e7a22b443288b5111a21143fa88af10ba0694024803f12e225d40a08be50afe232c20c804322ba137c1f283eb020207e40358071052211b414982eb04b612fc077407196fa051c08e80711a6d01ae20c826100d60a44147863105da133403985eb1a9505060528bfb02f61dfc5e9817717ee19a438d873d115a2054423814082ef05ec0528bfb0efe012401f816f12ee3bfc1f18ce70c6622bc5f2885d0a6e00843ac8ac31a82061a052c16f0d0602945fb8fbb02ed02965e981a70c4605bc341877717a6466c5f283ef083202920d9c383248d069612081a517f60e0c0d28bfb02de1a0c8b2816e834f19b456141a583b605ba0bdc12102df05bc5fa81a517f6069c5fb873501e229241ba8ac300422f145e98673060a22bc4bb817b11fe1c8c5938e97210a27220bdc021178a2b0c5e98673060a22bc42e8719007e01243bf83e91e0e11244e4853717f205ec5f241a781e20dd45618bd30ce60c14457887f12ee1e5459392050f1a1c8c08e8cdb007e1dfc2798bea82df2b0c01081a517f62f4c5fa8673060a22bc0c3816e834b2fd40e3814882f71b045934149802e2fec3bb814917a61a245014149958619cc0bd8bf916fa005c5fd877722f22fac0d29085029200fc1b784e517ca1f8c2af83831a2505263bb8149101a2fda0d2cac30ce605ec5fc86b3034905ee3ab8b7d12ea05ec524800117f606545fb872904c2178c0d38817105e222c318851509961aec89f8bd3004210645e283a72406263436383af06aa0c9c0e041a796fa1d5c0bd800117f606545fb8729149217fc43f816f0f2a44fc68a8b270d760c0c18c8bc5074e3d420bdd0b702f506962f281a510fe22447d986090c162c8c59341a591162df40d28bf70e52098444a8514834b1a343fe880d17f506563bb867d0d96241c48286e4830f2f145be8bfb0e3e000c2fa817b17ea1a840ed8b270496053c1ae86bb10620c0494387bf1b0e2b1c39f80c3051a422c04f417b802e2fea0bcc38305e105de3f78eff19ae11bc1e781770cf24af20bbc6831a861cbc4bb85ed079a335c050889f07ee1504694416f97ea2f4c5be8bf7002e2fec42e85e30e2619b4394877722f22fac0b7803f00920fa42728199226a0474190918a82df1ddc0a4c49701522fe20a0cbfb17ee19b418288b5111a110c5fb8b7d04c22fec6c5830517f222e441981410c5e1aec0108bc506ba2c9c35085fd0d1609d480341419fc22df208dc5c717d503f62f2852e81eb100433d844081c71a0c0a040a98d7a362c46a8db2814b0e0c84340a19366187204ec299059d025e35a88da80831c847a840258be2187a00ec097004a02948bc848f0b763ef400e804101c6128424e8a9b006a02744b183b4813b1ddc3bd800300ee038c246804919820a54658884f1969010601285bb0d6212da00ec5bb1f7a010400e801f1aa90106197802522f2038c02085a30731010605291790ef616ec7de848f004a038c2508a9b093a00d402084b7255e49b404a81f709320cbc04b80490eee1d6468885a70342064c37386611be220841ba824112c64514267883b0d161c5c08e80a10906157c04e80771baa32c204ec743222a22bc407809d13c902860248a33023632d43a18dcf115e027654a87d703a5025e012813d09d900960128407014a10143018057876e3302020c2af1ad500961b18057004a02948bc848f0b763ef43bb8759012e128476c80a106fa0acc1db9117107e34fc0208a01199606dc1ca8ad124da03d41f883d508ee2cb404e8ef902f22b840008ada812f015c012809722f201241f180a5091e1dec3bb80a902921c242fc823302de123407e8053056d05be052848f0b7601042d292290739052602b80a9006610340128097081e0f8c052848f0b7605240ca816f140220d4020416f87c6025c02b80a9006602948bc877b091a0124247877701fa014c15b83b7167903f6497807722c632cc42980fd111205da0a4d1790eee24bc2078049014a) (ReplayFast.packedGroup 6 0x6fe4f880a501b20eac00181bf11264a1c08d41bf814a03641d5800303aa27ac39d8083010e022c04481d90bc21bb437986f503ee22bc94d8741040a1a748208de70cee06fc1478049014233fc35d859912fa1a7c35a8d31014a1a8449b420581b2021c0458089220a25e400e89d91176166c4dd8f23139507660ea89eb0116022435186bb13c606fe05280d90756000c39a80830bda379c33b8eff1d4e028432b8587082a142446e81bf01f21b9a0eac08b0112347a0dfc0a500a6022c044915b12d240da06cc0a501b208140df805303aa07646d8895c837f263c06c80a5037e081406c898f014a07641828661051a27ac46b891a851b1dec8ee80a2840b246406c80a511ae27ac77f83fd014a1c6408d820484330d7c7fb4205814a1cfc46b866100a6028c4f541d981b2046c05241d581b2263c05281bf8236081206cc98f01b211e44578741253621fc05281bf11e208144f141bf8ef606fc0ec8d6b1c4a0dcc49d822303aa0efa0ecc0a5010e022c10289d911760a320dfc0a5054606fc102895d053625e20dfc087010a02241b9893b04323a147a281d9037d0a8e00a80a50546081414d895c85473f142d78241014a021c045808901a20e3c1c987610dea1bdc305859913b1036615180a503b6094c12586a100420214044877b234e1a143c987bb00a6036474542a3814a22bc15180d1004237f435088f11276092c041877b090a1a1408582b51d850a8e05286a12536201c00a80a50042076c12082a3053624a2151c08501120e8416683030ef6467a14dc087011222f2086c735021a0b6c01a428d846e26ea141c11b119e32f2134c1db014906e647285b312d9029613489f7010e022c0dc89d50b660a6c01f80a50fb21f5440c886b0b36165c2cc87a1138e171437786f70e5e15b46b882a2814b09a40dc829b007e27542d9828d131e27dc043808b011215ec14180151a9a0294874882309c21bbc37b89c7103249ec3978d710b8a0a8e2ab88e712ad0a0e4fb81b9051a263c0438085074e09a44ea85b305050a6e4ea85b3051a263c1d389f7010e022c042850711760a8c43987dd0507463c0e941b9837223ca134c9f703720a3c2dd8d3c839b021c0448d4c837327dc0dc8383011240920dcc1cd03721ddc93e912683ff2a5c313828304d107363d890b68373022c0dc808501563a6a0dcc1b901560aba0dcc1b9232a267405581cd0e5e1cb426782b9238e07fa0e6d195133a0adc15c8d7b039a0a6c3ab86a6857302ac04380851cd10ade8ca899d1b421d5c85b41ff810a3a7474c8e5f0a72271a0dcc1b9040607fc70941b9933a465405584d1227a022c0428cf1037246dc6bd83cb005e1c3c2ed82a5810a022c0448e8901ae136426a90dd054a27aa157c08501123a1a152c7a304e63a02151c087011602244c789d5002a00fc6d38d4c853736846de91b68527234c15d833106950a3e3e087b0851b27dc1c081290846162448c89eb1ace255a096c3d3025906c67b68167234905ae0b581c7196505ae078811b02d60a340d88aff06122d9a0d8c8b910660d340b58a31075e0a320b5c6a101a2046c0b588af10fe0cb46f88cc50482211c64992bf192d05ae078811b003a05ac8d48ca082d7007408d828d065a331414786b302d646a4542416b874e05ac0d8428fa352329a146c34d186109ee00b8d7104e909de06b82b884eb09dc10282bf0bfe23c449d8dfd04820edc6b5811d01a209ec02482750d6e1c6408d88db223e22bc1d086f310ba13ac28980f1148509ee15f85ff002e09dc13cc32d11e20dcc72d91b084ef005c13a8277074a03c452c427781a2012435b88da84eb070c00086b704ea0ea4068824104ee236a13ac1c3000203441d486b7057e17fc28b8279009208dc13a4279800203441d486b70a2e09de47f804884eb0ea435b800101a2145c7518c5f060a012435b88af117221fc419860b0bc209dc0fc907f04ea30c20fcc1f9076509de024813315fe09d677684dc84b718a4841421d8126087212bc901042e2b6211ec5e30cce033a028c52b00a235e211ac2fb0f1e0b7a096c381025905ee30c8d7c825b1de43aa8689004102be34586cb015d025e1f8878c80e305ec04b873b00a615c44888f75025a000c3fe8adf03b6094c038412d81e237c408d88a3048222bc1d4887f01fe4afc3508ade812f04b402980970d4205ec2b891d715bd025e0bd812d00a615c404b80fe82f704f411b9205000504de0788002825b04dc09680490abe173a09bc0490abe25cc09b9051009104de09680490b5e157c13d81370a561c641f183170092101475c412d825a157c6d4856523b6014c277905500921af411e412d8092157c029823520aa36a438c85650e7e04b445a88ad111a44440bd823d90e219fc0b54235846a01242d78053001602ac11e8eb9096e0c7c647423580a62314118823504b20054024929b047a01246438c8f0b0a2e843788b9f134a307a11ec56520a204b211ac0490b5e157c6d48565025a0fec43884db0cfe11ea118d1bb16b5088e6c6904d01f10856127834484271fcc87e41fb9e6e425c0b28eee83f30e9435b880710be2eea0cace77032907de068873e83c3091c172409d8d6a0272066c4a1034633da021ceff019a010a0adc15b0689053e392814e80db09dc03641cf9c7a147a0e4c5b1054506662d88198836b)) (q (ReplayFast.packedGroup 6 0x77c17b86dd0dc20b5467c407f8b7e101425b404d8d0a01fc007804c80ff00244c384ab0952251467c404d8d0a012c004804d0dc24a5c03f404d8cee013488b82de809b1a0c2e480030cee32cc3428661009a02446f98b02812305fc20f404d800647a40268023160602a465a404d809a2c0a03fc61f0be2185c474860d0d9d019e2f3862c80bb1fa434c8620801b00348f34037801a0262016c00d038100a6006920c804f00344094019801a0a7a009c00d2565003e1ba832d068a003c02c91a4801f0294116807505fe004c2138661001e1a2c85c8273222e0044127861501861aac62e80ad060a22e44198b45006e0174161400f802601d433080a505fe08b400c800f0626211c19687350c721c3c46e8949004e1cd419680a5001e0c4c00980750cc20bfc11680190c721c3c4a488dd0e6a0cb41b58075014a003c189817b04de191431182ff108e004c1a3827102c200a4724839901e23af2014c313238e045c70f8f85204a3d4c83a906920ce07bc07280668033024400c8029005a024c03f900b03d226ba052cdeb234a004c052842701e202bc62e81db18ae09ec5a240af80260084052884b00b204740ab842700ea04ac09e857f1eea01240fe80af0496007414040af8482198462b83b71baa02bc1e040a5884e01d419686650d161cd41b44075865a0dd41a280a506ea41cc1ba832d068e04ac03a828b0821029603a828b06ea0cb439a834700b204ac0898005048a02942ce869518be37ac79d40a5802603c40688a711ae2311c2da802118220e9c1ba832d068e04ac02c8005023a091c127878d058e315c0f68c5518ce139435980a519d9044e6b8837500ea0a2c84b80a5908e3dd203ac07506ea06c203ac375065a0d1c3988737027a15fa02ec6bd18b500de0098ad9004205ac5ea8c0d123a2d1a009c375006e004c1288267001e017419683ba80bb01d4133800f1bd62b44196803700260d1c0b1817d027a2b140c640379be202941ba8037028e004c196805d1dfa0c4c902811d027a059c55487310e6a1a2c1608150814b00dc1ba832d02d200dc0ac8375028e004c1968313022602941fc88a70e620d947f783471be204740b3831102a203446598f7504b505468438e2d08aa07ea089c32d0e6a229c052c3751be2378430c821080ff1f34139403786ea0d9c7b687350e62004c19683450622003c1504013806e0f3c2488f6d00fe00dc00983cf09220cb41ba815902a20c4c192805d069101fe01b807f079e1244196837502b209b48914013879e12441968013040d01fe1e784911ed900de05283db003e0cb4016803307ae00dc212803107b201fc21f80c500ea3a841e1873100420dd410b868b042a242426340a586ea0292065c1130871029624880cb009601d4062843b087201bc1968d17014a0da2065c32d0626085c06586370c8a3b4a065c1f7065a1a2c21e843b0196056a0fbc491065a1ddc73b91a3087a15241b541dd8efa08d20ecc0c10a76273c25e8e1483ab09347ad41cd8ae63f1c21891c9048906fe395829d1a3906e68a68223198105e60bc813d1aa5064633f828c82e7006c0d7412f8eee3ab208bc96b0f0e0af207fc275223903665a5827b18e102e63d38948816f1a244f040b384c20e0c40540b186fe202a053c3810252202a052c54b0c95022e7848173203502266568afd04c22eba043c3a5047902161d4823c8107029c6594075813e02da006c0a500ea22bc08d8919014a036403a88af12ae1c7c39f86750ce2442c0df88d713d617d400688d1105e36cc1ae86bb19a21aac498894105f62a7407a80fe801b00544ab808701120364052871910ae01d44578817037e1a3400680b3016236444bd81ff060901d604580750c06020c40380d9010a0224120893d074a0b341848918810706fc661807581164a6c3eb80a5010604bc3508191022e240c33881b9048e09344a4813d04824a6c0c8887f037e029404180b9002e01d417483e3088e27aa0dcc0a523ea06e41a5832d002d06e60df80d9010e021408e814311ca18441d381b903a504be097929b0322201c06c8085022e24ac8f6890283230364043808903a904be40380d9014a021404481db0482045c49586bf1205045e94d812e811702940ec808b022e1a844dd412f839a036208bc0a50e7604bc045c1d90e824a6c043808b117607dc08b819113b206fc06c80a50106021c04482471a9a005c4b682ad03ba35520c8c1bf010612842b58247049a20fc69f8cf704061b0456883530bba2bb41528f0d0d59045e04580870e8222ec94d81bf01b20294044811713b2353400b84f112d9045e0df80830ad612840c882050fa20aac08b870d107e04e41a54117894216ec69f8e7904d6045c1a542058e121c2c135834a832306440df41f783b21a8405241d98e8206fc043808b03b217bc134824103ee22ec10289370a9e1f4417e801d1b0d081604580870e8222ec120929b100e03640428089074a0b34184820483ef201c06c8085011224d41d282cd061224320ecc80701b202140ec81f7126a47b448641f783b21d0494d880701b2021c0458085117607dc8f6820581b2021c0448913003a353448141f78116021c3a088bb2536036404489371a9a007449541d98e824a6c06c8087011602244dd88bb13b200740eacd4d12f106fe0df80a501b20eac001828313e1) (q (ReplayFast.packedGroup 6 0x1cc3308af5174a076c12086a1006e0194612830916b501ae2258fe10c61019618288b910664a8c1d78aac80bf1eec3e387cb00320dd45d3403780be019401b83a7010e309c3e5808700be2bdc0328ca3006e0e9c6138841174e01ac65280530152328401083a90f0a2d72043c037074e0ea40358065010e2d8c61680211082029c8008fef0f0a1f9a053c08700d600dc1d3837f1859021e0328001086a0dd4000403780d6019402f8a831512000401b884114ad00de1d28a2b00d62a2402f8a83000201941c38cc3150e00dc6f8406b901a01ac0968a85074e30a2035c12d00d6019402f8763014e295c54180870cce28ac0e38a390152330c54340a7825a01ac032805f074e039c6138667038e2e1c0548cc3185501ae56683a7142d01966ce80b907462b045e1806517e6108c05381290b9a2dea032c0b907462b0402f8bed1b3a2f0c4b7806b00ca1d8438c80010ce224ec4788dfd048200dc123911f1d462fc482c85e117de043440486a8817301ac6ce805f0ec61d844778a1714ae2a0c07a8a890e320004338811b065a24ec4788dfd115e0474120824710fe447c75192bf0bc22a1454384450e6a1d5c53c870f136e02e453940f5942e108c0538129147203261308a8480bf017c6ce806b0d42093c06483a314ae067c54440c99786067c5f9406b80ca28ac1d18b2480cb0e841d48a4680bf017c0648a2b00ca2a1c1d2846714ad017e064806507520e9c5b08b351072008458a80e716c64004035805f01ea12bc54e8b4b07c611245ab406b9546098403540e787520e9c59a873b0252039c02f40c980ca0cbc350824f042a0bcc5438cab074e0e0461540658192019408983a700861724616411380ca044a064c0650192017c073811380862a22073c3a9074e2d8c5518b350846029c1308b14819303241d483a716c604a459a40c994562a241d2812914ad0196346832f0eb61c640ed86a100a6094c12581bb02ee1cfc45691111eae017c6b981af0005017e5af83a9150900de08d88af10fe1a340298241257e00dc5f68a83074e21046134037865a046c45691110d1a1a841258b250eb63d5c0bb8d7302d500161ba86df0482071c00280c9001e469408e80371f9e19fc8394037800a1d7c3b08deb1ae206b46ea89bf03ca281a014c2b306760e5a00cc34f000230bc1a78003006e006401483030cc21b9c1a78003000200dc3658cac80530d3c01483a70e3e0ebc92b8f510d760d3c3308001195a0d3c05185c510624a1c885855f1b7220b4888834f000214f4629402980022a2a00cc037069e0004001871f0e7e215472888af115a22e435d8815106600641d78d09124a0e9c02f8a9280334a6c00c8a1b061228bc54981a9052a38cc8838a4a80330bb4266868d131a07cc07586c9112e21e400c802900ca0d5201bc34f0002044c000871f0e7e22e441988ad102a22d444688550d8a39444ef8a8b074e26341d7820b006e486c57e826124060d5437a832701ce18c2089c66b15f9040617d900a81f72b7c65840e58ae63d0a056c13d0a51022e056880d011502b60568c58816f0c0c89540ad815a2b641a786230166022a057c5e306461c841308667240e01a440b881b1fea223429a8630815b003c5c940918042003c001408b801e317436b809118ba003c04540a5862a08e2048c0211812317456c86a1005a198418288b910660242016c6a1001e0084051802c81230d745a24009801230da045c01718ad01fe490890901f634640c440758ace00fa01ec0750e2a19dc01e803e80eb19dc03f8075007a012203fcf5f196a1ad45b54075858a19dc7af8b6a80bb0c24109835c805b01743b5804300ea000c38c81db0bde11042b184a5005a022c048917b117220cc1ae80750e3245ec45a87f5048202b45a28099202201fc1484099962e09845b3409183b6094c1258075034e157c0488a45130a1d241ae40918f5204ec6bc408b80ba1dac56c808b0aca159c57791ab007d022e0218011141e00b403a8493156500b6567804300ea000c22085ef07c600b45c08c0d11ae38744578bbd10ba00747758c07007e48dc022402d83b6090403a8003088217bc25285630cea0c1445a87f518622e248148261082e0a4414b867503b601d40018563088217bc2528241100209842aa834325463b1480d808b0606060c0c28101106e0264363802c80bb024402e86e30d762b3c04cc099181a19d442a409180ba1b8c35d8091014a053c42a80ad8cd619d45a340a580ea2ec404cc66b10a9024656c8d7710a9017602e85ef0dc61aec22084a500ea3f2c0218cb30122010c0088b03008601dc5b5809386120102048c5ef031e010c03a8c1115a62e3c336902904c2382c03fc451203101760218075000630d402e850700921c54021801100ea000c03b8cb300fe2c2c8598aaa80ff010c03f8b1d16e62d2433680a880ff0c2489580430d6a32d202ec1b5007d010e0e3807f0eee1a0c1d68043016e0fbc02e8fcb066e2b641c1828480ff1a0c3bb86ea8087010c3f7404d9bfe1ba2004c24f0f16013400482e3047601fc20f817f042901fe004804d076a19dc04882e50c8e0b8c14a890f060601fc00586850d061724350800f0666024c7e88e37200a09f4581409399661c8491b80231ea225ec5ff409181220b943708d348123129c17286dd19f10026026800905ca) (ReplayFast.packedGroup 6 0x22e4419801501ce01d40008379185e4a7c34883030d761af4373867f1959039e029822500050396078819d0005037648e8b6481b301d4350805e819b366403a40c99fd2002a038c05f004d005e0008afd002e01c400180b98bde422c03a4071802e01d40b9807103b6094c12581a7090901c60008afc802f000457e86a101e2017c03a4005887a1fb476c4001817201d45128001002e046c457887f01a217fc07883751be2090495f80710f1a117c47d89bf130200142994071802e02e403a83f1240a04746f8837501e22894196811b115a4444457885d2412002c06692930192131c35d8d0300e2197453540c980160474512811b115e217439d915b0191033603a920900160fc4902811d144a046c457885d0e7612c44e280c987ba0394038865d021d02e60008017017236946f882dd0f1902e600b88470171031e09f834309a636ac2fe40b980ea0fc41ff8001144a005c06680c9003a16ec25080b91f7a0ca413280c6819b24443c640c9802e0f8c08d88af10ba002c022873b00ea289408740c78b761d5c08f883f1a7e0d4c06687990dfa035c4cb837081730aac73540b38b4a002a04cc25f001500060a08001023622b488888af016617fc388827b002a28b404c8049122e1a448d686550d7617141ef8847046102ce0a085ff00020dd46f891a50272015a04cca2500e900ce1a7882b196500ae019802a8123251c241808a80eb003c013406b8b76002a016c4f30015009e059802d0242009a016c091016619840164027860a22b440a9111116a22343fa88af10ba02cc0ed81a701221c641208021011602640058027007e159c0228acf00e630c45c4826100d60a42013c0b30122069c18288ad2222026400588b9106622bc3a0885d0d421cec0458027002204cc03a8aa50206286455984e50cba26340e28db305ce166204cc1db1a62343a013c305117220cc05986a103b6024439d8241002201cc01683110b1e002c1ae8305115a2054888809925460c341838b17232e36cc8af84cd0b8e172c1aa8327004d02ce00b800c80273ba4464400d801a008400980b3081602e40a187f70abe031c6b4820924d605ba063c0210e76000c07680b3002602e42058b7f073e0caa05cc019175d02ce00980210e76000c07680b30609004e0108c2e801b008461780210116000c39d80ed001a004c38f873f016722e441980b2802702e4010873b0116000c0768013026a003481682091ad102e605c83a516c902e61cf80210006330c0b7400d8026000c5cc8ab5060a159c45c883325560d7400686bb16320e7c0d58b7e801b256c0e18ceb25560ec41d781f3099a03ac176800c8027000c3468019147a256c5c58b99156a16d41d383050ace4ac445c8833017208341058ceb25560ebc1ae84cd05da1ae400940b980321c6451e8115171502ce5288afc814f1714121800a8143193c080406d80161dac2f780a11992248c67f84a10a9e1f44117883f006a34fc67b80c7036e1edc77982f880cb01b4080405584a2022a01bc1e703ae0b82005c00b029200da005c055014e00dc00580650006428464c40a780ca005c005405580aa00dc043c01101071dec1314055833a00da005c9dd006e01545f98083194a4284008800b02621a74655908b16c631d40248cb30d6a0a6435e819708d61c542be408380aa2fcc01b85c300ca2eb40418c2d010e2d8c05580a70bd2064c6b640a7806e021c10d8b62810f01545f98083185a01945d680871742441c6558295035232cc0a68afa810f4a6c417835d15f5020e02a8bf300ca2eb401b85c30ef63f1465585e5107a2d8c1d0810501ba32cc35d8e6f00410196078803680ab00dc02a8ca500ca15445b18583185a0cbc57d80f1175a3cf40a6808280cb00dc2a8825880ab4284005825880830fa4045403780aa0e0c02a80651e4a01540328385010e015401b8b87159a02cc6144037810e015403280371a2a44fc18186bb00823a3c5d44041806e0102043c1c700ab015464f406580aa327c1c18179001e01940708ae3172a02cc639406595ea0e0c007806514720384064880a80cb003c5d28065006e16d40458673070608a48a9808b190e32740df81951935019664c80550086327a02fc6851b46422c6cc83fd19fe17bc3fd8dff1ca90156032800f00aa076c342822b19fe378202ac065023622e4419805f00aa021c053827b16b5029e57b8bed16ba2474613408780ca046c457885d001e017c01b8373127623c46fe8e5b0ef6047410f83b704aa136c119884702aa259c02480d9039e1e0c46580ff1911019602a800100ca029c5d38bed00323874010877b010e1f8465040a783b6094c0d380b902a606bc05340658002017c02a871115822a8c5588af7064604cc8908af90bde422c03240b980ca0242053c7bb0005021e5d38e1d19420644401405f8d42017c0008c9880bf1a8464c8d7101a200dc02488db0d66275c3cd8c9c80ab01542ff800100be0dd43e3405f80aa000408d88b9106622bc43f884101a2017c4138b61150e2be40fc8c2a80bf0154000811b115a444402f816b1eae327202fcc9d00aa000408d88af10fe003c0688f71006e4afc0838241009234ac32985790289015664c805f1ee20cbc1cc86a103b602443428d9907fa1fec2588dff1b86015202fc05f001e00840328019174d0196010800f005a)))) (q (q (ReplayFast.packedGroup 6 0x167c0c98551003a330c06e86b319820a542f28d0d00363afc08685ad10a644448008019007e03347ab8137209e01040b6904680371bbc2c5924c8033167c35d8cc301ba3dc43c5813f0aa200743ad819300ba3a34017801b00620cf408c810b167a0a543ce806106960e4418581370482006431a8607039a16b4098405d8182035402e4061869604b412086670c0d01760c98cc30aa20184746820101a6080c35d8cc301ba3dc43c5813f0aa200743ad8cc1052a0aa43ce85b7028e0c2c00ccc1f074e006202dcefb0f19007e05a801e809b01ac0b484ac803f0cbc7b8875b0126007c3998efb01521b2c0f885f503521c3c00780a30042049482682b30562111476b81a50c1a1ac4065854b069601fc4d3804c803f024c04284670162024c04285ef1ee21d6c00f82410b1a017c09b80cd00b603b402e8088803f17bc00f832f1d9634ac8a68987025605940bf84a50ab63d347468398810b024c3e38111027e04dc00e808501d608f40724085816204fc09b801d010a0332088c37f00ed024e06e832f1ee200743ad85ad02de01dc0498efb015204fc49781170bca0444695914d02a2054c30685f9047e0a5447186bb238219848238041007d054e088914d02a234ac3ad8f71065e024c77d873308621b342fc860c82a30864800411181ba1d6c7b8832f012602a409f85e5022e16b477d873302de01dc00e82411cba05646ea83e30cc204440a88cd5026210c42b98486826305b40984111865e0e640b384c31d1902a677d8de70bda04944b1409382de01dc1978f710b5a04dc0c780930d0a013c7dc839902a6044408591bd110e2842049c137019a016c0078077031e037435e80a90125063e06e801d125e045c858416f865e1d6c010805f19c601ac30083991e9e397474640fd81fa03720aec0c5044205720b3c33b045e0e5a0acc01d0a5d05563778cfa829703b41cf80148227170c06687690ed62ff4073806b002a00fc0cd81370b5e1394076866302260224423810c816b154412c90a1029502ce0ac8167001502860aa80b280db3b640d480b5014248ca02dc13702de0332014c1892121007e014801f003623e402d864c8053248c03681670b3e056c014803480db01b467c875700d62512049c04300ee01c404980d8831b010c066406d80d601b490841038886040a045c44f01150626228808a830f1174045418388d2022a0bbc457011505be336808a82db19cc045416b8832022a005c5ab001505a6250800a82cf128c005415b836e002a0acc5010015055e281800a82ab16e4005415189f6002a0a6c759001505261cf841c809f1a14027406580ca158a008c043002104ee474813a826300740984147848a061a09dcf710275049e44085988227049c2ca410782260a641c7401d828e041c02484050b1e037427a8d1b0ebe00748208ae7026e12347714147820e007409f8049144a022c083876302520334339800f01120ee470480dd10fa04f421041458042033408280ed01ce00241d380b106ba20bc7578121007d050633083e309cd018e2408063011500de07683a701cd00ce429912b1152496c1818209015600da000c001006504fe0008cb0807b000401e40ef800203ba09dc00105dd04260008108826f0004659413380021d32098c00109d104b6000849a825300045fd411f80020cca03bc00100ed046e0008462822f00048b1411580021192089c00108d5043e000816c821b0004795410780023ca2082c00113f1040e00085688203000463640ff80022e8a07dc00117d103d60008c9081db000461a40eb80022872073c001152103960008a3481bb000465a40d980022e3a068c001173503360008b02817300045aa40b180022daa044c0011769020e0008b2e80eb00045f1407180022c72033c00115e500960008aaa8033000453f401780022baa006c3f70049000e27a800a8003000c35080750032003400b8001195a005470e80f1175d000e044808300e201d400c80030eae005c00080b116fe019c45c8833123a1a4c5c540b1810600340008cad0112020c03a8019002e000446b8e1d117220cc1ae819d178d0226041807100ea003400b80010b522db2041c0b9000501d600180b90032052c001407181e20062033c00d002e000446b8bb6804f092c6aa803102a6317a00cc075144a006400180010e760dd401386a1240a07546f8811d0256211c12381ad043a354430682d9093d00b6478893b0ef63122013c00300320dd403a805f0f8e289408d88b91066034400b80010e76043c00a8067185e211c07d802c80330364000800d01122ebc0588018801b03340008071001a000c39d8a25004e03ec67388af0e82020c43787f88107012424684a10016314c2824071865a009c00185f50e6a1d5c38784e1023622bc3a080cd000201d451286cb1db247cc24680490016314c2c94027800607c403a400381ca037400186a1004e020c03840e581ba000c2e48075065a333c02f40dd80061a8403a813700bd014e2a1848a800701d451280dd00060394024800100a629dc46d40dd8006000454c406780020372016c93b08f204740164003800232bc0298305116a223400b800101ce019c0068003175e1dec18c8d8b1cea32b2033c05300ea0c1445a888d0e32000400e800b19d2171478981590f2e103c2188cad0d7a019a073c053060a) (q (ReplayFast.packedGroup 6 0x3ec1c580668047000400a8143057e02fc8e585c1081e008c0078b1f1e7a397401386ff0e0a1c2418789450cbe3c9c34a4027848204fc15f8001016a17040048ce124ce462477383b7048a0f8c2548ccd0d5e064c06e807910fa496c083812880472894000401b800228940b54015802a02c400a801b01ba04fc2f2800900ee0004512801d019a007e0b680ce8037002403b8001144a007409f85ad003602c400f813702d61e54033401f827e1adc38980010b5a3b642468169021a22140aa9124803721ec0048077003a04fc3898c3d0161005600a8001144a04fc0b680cc802b006c0008a250b7e16b4345801f0eda1b846458023004e00542e385811c72062485e4027800216fc64580090062047c00e813f002e0374823802587c602b2011ca250b7e012c391813d030a0784028401f8e0e0d843d3808080370024018811f003a103c00d801f026d002e00080030b7e1c4c04c800b0b8a05a492686b301b9007e0008a25027e003c1cd813d069609046ea806d01b9006e0008a250b5a188c0b5800f021207748ff80fe802f06940084015800216b407a40118b7e16b40018169034600360b480030141002611b80018022005c066800900420f9c4788287068a18ec09f8321002a143c000801b0719000600681370002199c06880ff00e204cc1a8401b8cfe10aa00bc0cd0022005c04480090ef6005c1ac83e7050e0084000842f1e39005e00483e7005a002401083e7020a009a00ac00907ce007c01081730ae6005434281cb011a083a00ac009004215cc1f3801f04f20b2400a8d25103e0e34214857702c203ca00ac00907ce007c13c82c9033a043c09f80210ae605cc024800d0482317c00b870d0e0e1c0400a833f19aa04dc2f1853f0915005e004802107ce06741a38279003e0b24087857301e605d400b842d1e39005e09f80490012008400681f5091202440a08136802b19fc00d401186fe00260088047002e03c40738011006200244978015002e047c006801d06da008c423810080470db40cd887510c21f6c0078009027e0afc272891f03a206640e98ced01be0fb404d87a510d2040a00bc0110012005400b892f001a022418d80e6802f0044004892f01da012400685c3073e00ca00ac011001204fc01f8715002201240068017002a008c429925b01da44ac181803b00d602240b484b9104a091c1268034804700940084015802200c40078015023e00f42e18915012d005600b871500920034428888302d2013476c83e3002a04da00bc7150022012400680dd002e0f8c0208023007b00c43e7811e804703b4895830300d612b424685911dc61aec2fb8136802f037438a801100920034011802510b203f48238817105e005a012c0310295008e0088031004603c408f40238092003440e80fc802f033413f8289253e03643928d90802b14c4066401181620334076801101ba01240068df70e2a24bc00a80d1001e368c02f8241016a027403a4015829e00f408d4011809203b4006801101720054011892e802b005c0068df6802301240768011001a1c5442c8853105e21ac0128ed9091a05a40e480b1019a043448e801f002900960588137009200340088023027e08f40664023a1421eec0a2401180ee02d408a400982760022006c00d027e1acc06e804f0eae00442e19127015602948fc813503d5004601f805300b60094006813f0d6603743af8761008201140118f7501ce1c9402e887311b2465c2e280c909ca066c0938010808b0374044875f0ec2017443188d9008a1444053919680bb0c8c3c8882922be3b848ea80ee80b700940074053801a04fc35b80b107ce011a012c025009f003409f86b7016100961f38025008f00c400a4025801a04fc35980dd004a039c3ab85c3224e02ac0528915008e47e406381ea804b013c012800d027e03d435980dd0eba23840b480891db204dc05780cc809f0f9c018800d027e1acc06e92051be204ac09c8247043a3b640898c8b054e12ca012c00d027e1acc06e8025108e0f9c01881f1026e1c8400a8011826e003409f85e30d660374066801101110096423800d027e1acc06e81f1026e1c842f186b7003e020c038802500230c8c3ae876104c2481c03488170b8a0b44064400d8022003402e8021001e04ec004801f009e01cc09b818d01da02c4044830902920052027c13b0012037435a80b08023021c00690a1027600443ef80e3009e16744b080531265003600680dd0d6a016c09d8009016101761fe805f0d0a3c0a02dc3e70042422c0cb805e801b1eec2bf8f75001a1eec007900100e604dc1ad805b01de403a02dc7bb02d603d2006c7bb0afe3dd40068459000a003c0398065031a04dc80290ab04c205ac07f400d9246016c127841f001a183202dc5ef0c2e09243474035832602cc0058157006900a601481770116389a014c0291c5900de03584b28063154400e878b027e1c4c66180dd0d660064660859f052a064c07380ed007e0e9c3b2879d0fba1af409b80311a5604740e98095016e0b92018c29501ba1e7435d86b3048203e407e85f70081006e218839a803304f47b88cc1055200642cf815b065e1e9c52e4019803635c400c401b807e006419a8397052a154400e878b027e330c06e86b30b3e064c3ad80370f3a1af409b8f710176016c08640198aa200dc3c5813f0e26) (ReplayFast.packedGroup 4 0x140b38324800b0004004874b107605f4197875b068a1d1c002805480130004007800907060032004c001008600041978383068a462c0bc8f710eb633041178f0d0c1a00243a8817b1cc21dac25a400980020cbc8c58f7107060d140109195198208bc306904d03721cb43a2800b02ba0022006cd131ade167a005c0010e8a1ba400087450e5a1cbc31e81a11bca0f82004c1a10dd10016290817a80070e0c000c001024200042d68003021a160451285bf002a002409e84f7000a00c401590ad0ea61fb421c84d71db242d406b90c701ba1a5c15e902e800b0004512800f000a002409f807701621adc00085ad0a1e000c0868005003a04fc389924c8007002400085bf0006002c00c86031dd2015a005c13f0e26001400e8009023e003406e86b310a2220c2f28001144a16fc2d6800f019a143c00f816d00162dc40478025016100360008a250b7e00542d6801705821d4c34590ae800b000451285bf0b5a008c002800d029a000c670926707ea472c0a1800f017e319472e80130e72009c058400d800216b4086858101ba02d40a18293205e00e40584005804602d4000800d000216b40868581016a289400a8459000a42b2006c00d0022136413b4015803602c400a80238596000200dc015016a04fc00480010b5a008c09b801b183e))) (q (ReplayFast.packedGroup 3 0x348389069099228647f78f531f0a3c3c12e81bc801b003c51d400b809603143f6884909610026000800900161c04091400ba3160002004c00102fa2292002c0011ee20cbc002800900160e0c1a2883b001a012c04f8179025605f4060859d00c60e64746807b243a00da006c00107060024002800d0052421a006c00107060014006802900020e0c0048e22801b00041c1800902ee060c840400ba32a0002004c0010706000400283bd00020cbc1a2883b00b20014010800f20023dc4004872d087e448c062809f044e095a004c75b07863aec26b88fd1e5d0016000832f0eb600243a58747068a20ec02c85750256) (q (ReplayFast.packedGroup 2 0x12c00281b3026a060404f81d903c50016002809f01d10016000915315a2002407b80c10096001400581631aae00343f68006801b0f147588a7a801703dc004807d018202f4007818b02be00bc5784009800203dc025806f01b6030406180090e8e05f4568800b068e05f4007817100961c3437c92271cae) (ReplayFast.packedGroup 1 0x41c18001025e000407080031c3e00140049123000e419a004c0031c3e41a40c4906c800f061c8364005a2a60002001c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35085 : (runProg 6 (evenMask 217) (s35085,get4 s35085 0) p35085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h76 h84 h90 h94 h95 h102 h104 h112 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35085 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R (R Z7599 u31 31) u95 95),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z4694,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5582,Z1752,Z1752⟩,⟨Z2561,(R Z6808 u28 28),Z2561,Z2561⟩⟩,⟨⟨(R Z190 u84 84),Z3778,(R (R Z7749 u28 28) u104 104),(R Z190 u84 84)⟩,⟨Z976,(R (R Z5029 u48 48) u112 112),Z976,Z976⟩,⟨(R Z1865 u104 104),Z5777,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2700,Z6965,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1177 u95 95),(R (R (R Z5174 u48 48) u84 84) u112 112),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z7217 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4408,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u90 Z1433 90),Z5431,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2295,Z6652,Z2295,Z2295⟩,⟨Z3319,Z7442,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,Z7636,(R u65 Z24 65)⟩,⟨(R Z808 u112 112),Z4923,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1787,Z5619,Z1787,Z1787⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6840 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u102 Z286 102),Z3833,(R (R Z7770 u31 31) u95 95),(R u102 Z286 102)⟩,⟨Z1046,(R Z5064 u84 84),Z1046,Z1046⟩,⟨(R u102 Z1905 102),Z5823,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2744 u61 61),Z7016,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z458,(R Z4173 u84 84),Z458,Z458⟩,⟨Z1235,Z5225,Z1235,Z1235⟩,⟨Z2177,(R Z6276 u104 104),Z2177,Z2177⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7263 u31 31) u95 95),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z620,Z4482,Z620,Z620⟩,⟨(R u62 Z1509 62),Z5477,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,Z6728,Z2336,Z2336⟩,⟨Z3372,(R Z7480 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R Z7696 u28 28),(R u1 Z40 1)⟩,⟨Z864,Z4967,Z864,Z864⟩,⟨Z1817,Z5666,Z1817,Z1817⟩,⟨Z2647,(R Z6858 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z320 71),Z3874,(R (R Z7791 u31 31) u95 95),(R u71 Z320 71)⟩,⟨Z1077,(R Z5107 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5960,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),Z7100,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z484,Z4231,Z484,Z484⟩,⟨(R u90 Z1322 90),Z5248,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2217,Z6404,Z2217,Z2217⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7322 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z651,Z4584,Z651,Z651⟩,⟨(R Z1658 u94 94),Z5512,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2393 126),Z6749,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,(R Z7517 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R Z7726 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4989,Z926,Z926⟩,⟨Z1833,Z5696,Z1833,Z1833⟩,⟨Z2666,Z6910,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R Z7825 u104 104),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5136 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u120 Z2922 120),Z7156,(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u76 Z573 76),Z4350,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1375,Z5288,Z1375,Z1375⟩,⟨Z2244,(R (R (R Z6536 u28 28) u31 31) u95 95),Z2244,Z2244⟩,⟨(R u62 Z3192 62),Z7370,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z696,(R (R Z4650 u48 48) u112 112),Z696,Z696⟩,⟨Z1706,Z5547,Z1706,Z1706⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,⟨Z3470,Z7577,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3530,Z7605,(R u1 Z10 1)⟩,⟨Z758,(R Z4904 u84 84),Z758,Z758⟩,⟨(R u102 Z1757 102),(R (R Z5591 u48 48) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2581,Z6814,Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R Z7753 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z5034,Z983,Z983⟩,⟨(R Z1869 u104 104),Z5790,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u120 Z2709 120),Z6976,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨Z2138,Z6212,Z2138,Z2138⟩,⟨(R u121 Z2961 121),Z7225,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4432,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1464,(R (R Z5436 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2304,(R Z6688 u104 104),Z2304,Z2304⟩,⟨Z3326,(R (R Z7448 u28 28) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7651 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4928,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,Z5627,Z1793,Z1793⟩,⟨Z2623,(R Z6844 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u102 Z292 102),Z3841,(R (R (R Z7777 u31 31) u95 95) u104 104),(R u102 Z292 102)⟩,⟨Z1054,(R Z5069 u84 84),Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z5830,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2766 u118 118),(R Z7028 u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u76 Z467 76),Z4195,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1253 57),Z5229,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2187 u122 122),Z6304,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3033 57),(R Z7273 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,Z4492,Z629,Z629⟩,⟨(R u62 Z1520 62),Z5483,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2345,Z6733,Z2345,Z2345⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R (R Z7703 u31 31) u95 95),(R u1 Z45 1)⟩,⟨Z897,(R (R Z4972 u48 48) u112 112),Z897,Z897⟩,⟨Z1821,(R (R Z5673 u48 48) u112 112),Z1821,Z1821⟩,⟨Z2652,Z6865,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z325 71),Z3878,(R Z7798 u104 104),(R u71 Z325 71)⟩,⟨Z1086,(R Z5117 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1995 7),Z5976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),(R Z7123 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4240,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5256,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2224,Z6441,Z2224,Z2224⟩,⟨Z3114,Z7336,Z3114,Z3114⟩⟩,⟨⟨Z656,(R (R Z4596 u48 48) u112 112),Z656,Z656⟩,⟨(R u1 Z1672 1),Z5516,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2415 63),(R (R Z6755 u31 31) u95 95),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3430,(R (R Z7526 u28 28) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3727,(R (R (R Z7734 u28 28) u31 31) u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R (R Z4995 u48 48) u112 112),Z940,Z940⟩,⟨Z1837,(R (R Z5754 u48 48) u112 112),Z1837,Z1837⟩,⟨Z2674,(R (R Z6923 u31 31) u95 95),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z341 7),Z4072,Z7829,(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5152 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6052,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7164 u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z577 76),Z4372,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1389 u95 95),(R (R Z5294 u48 48) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z6577 u31 31) u95 95),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u126 Z3198 126),Z7382,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4654 u48 48) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5557,Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z6790,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,(R Z7583 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7616,(R u1 Z15 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z4909 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1767,Z5596,Z1767,Z1767⟩,⟨Z2586,(R Z6819 u28 28),Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R (R Z7761 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5040 u48 48) u112 112),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1894 u38 38),(R (R Z5800 u48 48) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2723,Z6990,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z424 65),(R Z4156 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u56 56),Z5210,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2157,Z6244,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7252 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),Z4448,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1472 u61 61),Z5445,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2313,Z6714,Z2313,Z2313⟩,⟨Z3339,(R (R Z7457 u31 31) u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7659 u31 31) u95 95),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1799,(R (R Z5633 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2637,(R (R Z6849 u31 31) u95 95),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z309 7),Z3860,(R (R (R Z7782 u31 31) u95 95) u104 104),(R u7 Z309 7)⟩,⟨Z1064,(R Z5094 u84 84),Z1064,Z1064⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5841 u48 48) u112 112),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2771,(R (R Z7059 u31 31) u95 95),Z2771,Z2771⟩⟩,⟨⟨Z473,Z4207,Z473,Z473⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5235,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2196,Z6328,Z2196,Z2196⟩,⟨(R u121 Z3048 121),(R Z7283 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z637,Z4506,Z637,Z637⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z5489 u48 48) u112 112),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2354 62),(R (R Z6739 u31 31) u95 95),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7497,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z7714,(R u65 Z65 65)⟩,⟨Z909,Z4979,Z909,Z909⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2658,Z6878,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),Z3882,(R Z7808 u104 104),(R u71 Z329 71)⟩,⟨Z1101,(R Z5123 u84 84),Z1101,Z1101⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),(R Z7134 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z522 76),Z4334,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,Z5272,Z1355,Z1355⟩,⟨Z2235,Z6472,Z2235,Z2235⟩,⟨(R Z3120 u122 122),Z7346,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z675,Z4608,Z675,Z675⟩,⟨(R u65 Z1692 65),Z5524,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z6760,Z2438,Z2438⟩,⟨Z3446,(R (R Z7535 u31 31) u95 95),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R (R (R Z7738 u28 28) u31 31) u95 95),Z141⟩,⟨(R Z964 u84 84),Z5000,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨Z2681,(R (R Z6937 u31 31) u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4094 u48 48) u112 112),Z7838,(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z5161 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2105,Z6080,Z2105,Z2105⟩,⟨(R u57 Z2941 57),(R (R Z7179 u31 31) u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4393 u48 48) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1393 u95 95),Z5305,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2276,(R (R Z6592 u31 31) u95 95),Z2276,Z2276⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7412,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4659 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1739 102),Z5562,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2541 121),Z6795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7625 u104 104),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,Z5612,Z1773,Z1773⟩,⟨Z2602,Z6832,Z2602,Z2602⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z7765 u28 28),(R Z269 u38 38)⟩,⟨Z1032,(R Z5059 u84 84),Z1032,Z1032⟩,⟨(R u102 Z1899 102),(R (R Z5817 u48 48) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2738,(R (R Z7002 u31 31) u95 95),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1223 120),Z5216,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2162,(R (R Z6260 u31 31) u95 95),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7259 u31 31) u95 95),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z606,Z4464,Z606,Z606⟩,⟨(R (R Z1496 u94 94) u95 95),Z5467,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2320 u61 61),Z6720,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,Z7470,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7680 u104 104),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4958,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5641,Z1813,Z1813⟩,⟨Z2643,(R (R Z6853 u31 31) u95 95),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z316 7),Z3864,(R (R Z7786 u31 31) u95 95),(R u7 Z316 7)⟩,⟨Z1073,(R Z5100 u84 84),Z1073,Z1073⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7077 u104 104),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4225 u48 48) u112 112),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1277 121),Z5241,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6360,Z2207,Z2207⟩,⟨(R Z3069 u127 127),(R (R Z7298 u31 31) u95 95),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z646,(R (R Z4564 u48 48) u112 112),Z646,Z646⟩,⟨(R (R Z1653 u94 94) u95 95),Z5501,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u126 Z2380 126),(R Z6743 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z7510,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R Z7718 u104 104),(R u65 Z69 65)⟩,⟨Z919,(R (R Z4984 u48 48) u112 112),Z919,Z919⟩,⟨Z1829,(R (R Z5688 u48 48) u112 112),Z1829,Z1829⟩,⟨Z2662,Z6894,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z333 71),Z3886,Z7821,(R u71 Z333 71)⟩,⟨Z1108,(R (R (R Z5131 u48 48) u84 84) u112 112),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6012 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2877 u127 127),(R Z7147 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4344 u48 48) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5278 u48 48) u112 112),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2239,(R (R Z6500 u31 31) u95 95),Z2239,Z2239⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7360 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z683,Z4627,Z683,Z683⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z6770 u31 31) u95 95),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3454,(R Z7557 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3756,(R (R Z7743 u28 28) u104 104),Z164⟩,⟨Z969,Z5021,Z969,Z969⟩,⟨Z1854,(R (R Z5769 u48 48) u112 112),Z1854,Z1854⟩,⟨Z2694,(R (R Z6950 u31 31) u95 95),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z366 71),Z4104,(R Z7845 u104 104),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5168 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R (R Z6136 u31 31) u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7193 u31 31) u95 95),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z585 76),Z4399,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),Z5421,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2283 76),Z6632,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3303 126),Z7437,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4668 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R Z5568 u48 48) u112 112),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z6802,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R (R (R Z7600 u31 31) u95 95) u104 104),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4696,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,Z5588,Z1754,Z1754⟩,⟨Z2563,(R (R Z6809 u31 31) u95 95),Z2563,Z2563⟩⟩,⟨⟨Z194,Z3780,(R Z7750 u28 28),Z194⟩,⟨Z977,Z5030,Z977,Z977⟩,⟨(R Z1866 u104 104),Z5781,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2703 120),(R Z6966 u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4135 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5176 u48 48) u84 84) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R (R Z7218 u31 31) u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4416,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5433,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2297,Z6664,Z2297,Z2297⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7641,(R u65 Z25 65)⟩,⟨Z811,Z4924,Z811,Z811⟩,⟨Z1788,Z5620,Z1788,Z1788⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z288 102),Z3835,(R (R Z7772 u31 31) u95 95),(R u102 Z288 102)⟩,⟨Z1049,(R Z5065 u84 84),Z1049,Z1049⟩,⟨Z1914,Z5824,Z1914,Z1914⟩,⟨(R Z2745 u61 61),(R Z7017 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4175 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),Z5226,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6292,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7265,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z621,Z4484,Z621,Z621⟩,⟨(R u62 Z1510 62),Z5479,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2339,Z6729,Z2339,Z2339⟩,⟨Z3373,(R Z7481 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R Z7698 u31 31) u95 95),(R u1 Z41 1)⟩,⟨Z877,Z4969,Z877,Z877⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨Z2648,Z6859,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R (R Z7792 u31 31) u95 95),(R u71 Z321 71)⟩,⟨Z1079,(R (R (R Z5108 u48 48) u84 84) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),(R Z7102 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4232,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1328 90),Z5249,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,(R (R Z6416 u31 31) u95 95),Z2220,Z2220⟩,⟨(R (R Z3097 u28 28) u64 64),Z7325,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4590,Z652,Z652⟩,⟨Z1659,Z5513,Z1659,Z1659⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6751,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,Z7727,(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4992,Z928,Z928⟩,⟨Z1834,Z5698,Z1834,Z1834⟩,⟨Z2668,(R Z6912 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z4064,(R Z7826 u104 104),(R u7 Z338 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5149 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z6040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z7157,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z574 76),Z4352,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1381,Z5290,Z1381,Z1381⟩,⟨Z2245,(R Z6548 u28 28),Z2245,Z2245⟩,⟨(R u62 Z3193 62),(R Z7372 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4651 u48 48) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z5549,Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3471,(R Z7578 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R Z7607 u104 104),(R u1 Z12 1)⟩,⟨Z761,(R Z4906 u84 84),Z761,Z761⟩,⟨Z1758,Z5592,Z1758,Z1758⟩,⟨Z2582,Z6816,Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R (R Z5036 u48 48) u112 112),Z986,Z986⟩,⟨(R Z1870 u104 104),Z5792,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2716 u84 84),Z6980,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4144 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R Z5188 u84 84),Z1196,Z1196⟩,⟨Z2141,(R Z6216 u104 104),Z2141,Z2141⟩,⟨(R u121 Z2962 121),Z7241,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4440,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5437,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2306,Z6692,Z2306,Z2306⟩,⟨Z3327,(R Z7451 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7654 u31 31) u95 95),(R u65 Z29 65)⟩,⟨(R u1 Z828 1),Z4929,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1794,Z5628,Z1794,Z1794⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z293 102),Z3854,(R (R Z7778 u31 31) u95 95),(R u102 Z293 102)⟩,⟨Z1056,(R Z5071 u84 84),Z1056,Z1056⟩,⟨(R u102 Z1968 102),Z5833,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2767 u118 118),(R Z7029 u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4199,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u57 Z1254 57),Z5230,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2188 u122 122),Z6308,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3034 57),Z7274,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,Z4496,Z631,Z631⟩,⟨Z1606,Z5484,Z1606,Z1606⟩,⟨Z2346,Z6735,Z2346,Z2346⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z7705,(R u65 Z62 65)⟩,⟨(R u90 Z899 90),Z4973,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1822,Z5674,Z1822,Z1822⟩,⟨Z2655,Z6867,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z326 71),Z3879,Z7799,(R u71 Z326 71)⟩,⟨Z1088,(R Z5118 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5980,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),(R (R (R Z7128 u28 28) u31 31) u95 95),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4248,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5269,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2230,Z6452,Z2230,Z2230⟩,⟨Z3117,Z7340,Z3117,Z3117⟩⟩,⟨⟨Z657,Z4599,Z657,Z657⟩,⟨(R u1 Z1674 1),Z5519,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2417 63),Z6756,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3441,(R Z7529 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R (R (R Z7735 u28 28) u31 31) u95 95),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z4996,Z943,Z943⟩,⟨Z1838,Z5755,Z1838,Z1838⟩,⟨Z2675,Z6925,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z342 7),Z4076,Z7831,(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5155 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6060,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z7165 u104 104),(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z578 76),Z4376,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1390 u95 95),(R (R Z5296 u48 48) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2270,(R (R Z6580 u31 31) u95 95),Z2270,Z2270⟩,⟨(R u126 Z3202 126),(R Z7389 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4655 u48 48) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1727,(R (R Z5559 u48 48) u112 112),Z1727,Z1727⟩,⟨(R u57 Z2522 57),Z6791,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R Z7618 u104 104),(R u1 Z16 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z4911 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1768,Z5608,Z1768,Z1768⟩,⟨Z2589,(R (R Z6820 u31 31) u95 95),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z996 u28 28),Z5042,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1895 u38 38),Z5802,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2726,(R (R (R Z6992 u28 28) u31 31) u95 95),Z2726,Z2726⟩⟩,⟨⟨(R u65 Z427 65),(R Z4159 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u56 56),Z5212,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2159,Z6245,Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5447 u48 48) u112 112),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2316 u61 61),Z6715,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,(R (R Z7459 u31 31) u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7671,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4933,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1803,(R (R Z5634 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2638,(R (R Z6850 u31 31) u95 95),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z310 7),Z3861,(R (R Z7783 u31 31) u95 95),(R u7 Z310 7)⟩,⟨Z1067,(R (R (R Z5095 u48 48) u84 84) u112 112),Z1067,Z1067⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5845 u48 48) u112 112),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u62 Z2777 62),(R Z7063 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4208,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5237,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2198,(R Z6332 u104 104),Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R Z7284 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z638,Z4554,Z638,Z638⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5490 u48 48) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),Z6740,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,Z7499,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,Z7715,(R u65 Z66 65)⟩,⟨(R u90 Z910 90),Z4981,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1826,(R (R Z5680 u48 48) u112 112),Z1826,Z1826⟩,⟨Z2659,Z6879,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z330 71),Z3883,(R Z7810 u104 104),(R u71 Z330 71)⟩,⟨Z1102,(R Z5125 u84 84),Z1102,Z1102⟩,⟨(R u71 Z2019 71),(R (R Z5996 u31 31) u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),(R (R Z7139 u31 31) u95 95),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4341 u48 48) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1361,Z5273,Z1361,Z1361⟩,⟨Z2236,(R Z6476 u104 104),Z2236,Z2236⟩,⟨(R Z3121 u122 122),(R (R (R Z7353 u28 28) u31 31) u95 95),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z677,(R (R Z4622 u48 48) u112 112),Z677,Z677⟩,⟨(R u65 Z1694 65),(R (R Z5525 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6762,Z2440,Z2440⟩,⟨Z3449,(R Z7547 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z160,Z3741,(R (R (R Z7739 u28 28) u31 31) u95 95),Z160⟩,⟨(R Z966 u84 84),Z5013,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5763,Z1848,Z1848⟩,⟨Z2682,Z6939,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4095 u48 48) u112 112),Z7839,(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5163 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),(R Z6084 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z7181,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4394 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 Z1421 90),Z5308,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2277 76),(R (R Z6596 u31 31) u95 95),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7418 u104 104),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4660 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z5564,Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6796 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3510,(R Z7590 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,Z7628,(R u65 Z21 65)⟩,⟨(R u76 Z795 76),(R Z4915 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1776,Z5613,Z1776,Z1776⟩,⟨(R (R Z2607 u118 118) u122 122),Z6835,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z3824,(R Z7767 u28 28),(R Z270 u38 38)⟩,⟨Z1038,(R Z5060 u84 84),Z1038,Z1038⟩,⟨(R u102 Z1900 102),(R (R Z5818 u48 48) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2740 u61 61),(R (R Z7003 u31 31) u95 95),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z436,(R Z4167 u84 84),Z436,Z436⟩,⟨(R u120 Z1224 120),Z5218,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,Z6264,Z2164,Z2164⟩,⟨(R u57 Z3020 57),(R (R (R Z7260 u31 31) u95 95) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4474,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u95 95),Z5471,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2321 u61 61),(R Z6721 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,(R Z7474 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R (R Z7688 u28 28) u31 31) u95 95),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R (R Z4959 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5643,Z1814,Z1814⟩,⟨Z2644,(R (R Z6854 u31 31) u95 95),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z317 7),Z3866,(R (R (R Z7787 u31 31) u95 95) u104 104),(R u7 Z317 7)⟩,⟨Z1074,(R Z5102 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1981 7),Z5864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7078,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4226 u48 48) u112 112),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1279 121),Z5242,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2208,(R (R Z6368 u31 31) u95 95),Z2208,Z2208⟩,⟨Z3071,Z7300,Z3071,Z3071⟩⟩,⟨⟨Z647,Z4567,Z647,Z647⟩,⟨(R (R Z1654 u94 94) u95 95),Z5504,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6744,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7723 u104 104),(R u65 Z70 65)⟩,⟨Z921,Z4985,Z921,Z921⟩,⟨Z1830,(R (R Z5689 u48 48) u112 112),Z1830,Z1830⟩,⟨Z2663,(R Z6896 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z334,(R Z3903 u84 84),Z7822,Z334⟩,⟨Z1114,(R Z5132 u84 84),Z1114,Z1114⟩,⟨(R (R Z2052 u38 38) u48 48),Z6016,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u120 Z2909 120),Z7152,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z535,Z4345,Z535,Z535⟩,⟨(R Z1365 u28 28),(R (R Z5285 u48 48) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2240,Z6508,Z2240,Z2240⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7364 u31 31) u95 95),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z685,Z4628,Z685,Z685⟩,⟨(R u65 Z1701 65),Z5542,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6779,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3456,(R Z7559 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3763,(R Z7744 u28 28),(R Z166 u12 12)⟩,⟨Z971,(R (R Z5022 u48 48) u112 112),Z971,Z971⟩,⟨Z1858,(R (R Z5770 u48 48) u112 112),Z1858,Z1858⟩,⟨Z2695,(R Z6954 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z368 71),Z4108,(R Z7848 u104 104),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6144,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2954 121),(R Z7197 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z586 76),Z4400,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1427,Z5423,Z1427,Z1427⟩,⟨(R u76 Z2284 76),(R Z6636 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7439 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4676,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1749 102),(R (R Z5570 u48 48) u112 112),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2550 121),Z6804,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R (R Z7601 u31 31) u95 95),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z4704,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1755 102),Z5589,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2566,Z6811,Z2566,Z2566⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,Z5031,Z980,Z980⟩,⟨(R Z1867 u104 104),Z5784,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2704 120),(R Z6972 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4136 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R Z5178 u84 84),Z1184,Z1184⟩,⟨Z2131,(R (R Z6200 u31 31) u95 95),Z2131,Z2131⟩,⟨(R u121 Z2959 121),Z7220,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4422,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z5434,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2299,Z6672,Z2299,Z2299⟩,⟨Z3322,(R (R (R Z7444 u28 28) u31 31) u95 95),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R (R (R Z7643 u28 28) u31 31) u95 95),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4925,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5625 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2619,(R Z6842 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u102 Z289 102),Z3837,(R (R Z7774 u31 31) u95 95),(R u102 Z289 102)⟩,⟨Z1051,(R (R (R Z5066 u48 48) u84 84) u112 112),Z1051,Z1051⟩,⟨Z1923,Z5826,Z1923,Z1923⟩,⟨Z2761,Z7018,Z2761,Z2761⟩⟩,⟨⟨(R Z462 u12 12),(R Z4176 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),Z5227,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2183 u122 122),Z6296,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7267 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z623,(R (R Z4486 u48 48) u112 112),Z623,Z623⟩,⟨(R u62 Z1515 62),(R (R Z5481 u48 48) u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2342,Z6730,Z2342,Z2342⟩,⟨Z3375,(R Z7482 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R (R Z7699 u31 31) u95 95),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),Z4970,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1819,Z5668,Z1819,Z1819⟩,⟨Z2649,Z6861,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z322 71),Z3876,(R (R Z7793 u31 31) u95 95),(R u71 Z322 71)⟩,⟨Z1080,(R Z5111 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1992 7),Z5968,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),Z7105,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z486 90),Z4234,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5251 u48 48) u112 112),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2221,Z6424,Z2221,Z2221⟩,⟨Z3102,(R Z7333 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z653,(R (R Z4594 u48 48) u112 112),Z653,Z653⟩,⟨(R u1 Z1663 1),(R (R Z5514 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,⟨Z3427,Z7520,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,Z7729,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4993,Z935,Z935⟩,⟨Z1835,Z5700,Z1835,Z1835⟩,⟨Z2669,Z6920,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z339 7),Z4067,Z7827,(R u7 Z339 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5150 u48 48) u84 84) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6044,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R Z2926 u118 118) 120),(R Z7158 u104 104),(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u76 Z575 76),Z4355,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1387,(R (R Z5292 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2250,(R (R Z6572 u31 31) u95 95),Z2250,Z2250⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7377,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4652 u48 48) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1714,(R (R Z5552 u48 48) u112 112),Z1714,Z1714⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3472,(R (R Z7579 u31 31) u95 95),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R Z7613 u104 104),(R u1 Z13 1)⟩,⟨Z772,(R Z4907 u84 84),Z772,Z772⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨Z2584,Z6817,Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R Z7757 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z989,(R (R Z5037 u48 48) u112 112),Z989,Z989⟩,⟨Z1871,(R (R Z5796 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2719,(R (R Z6983 u31 31) u95 95),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),(R Z4151 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨Z2147,Z6236,Z2147,Z2147⟩,⟨(R u121 Z2963 121),(R Z7243 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4442 u48 48) u112 112),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5438,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2308,Z6708,Z2308,Z2308⟩,⟨Z3333,(R (R Z7454 u31 31) u95 95),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7656 u31 31) u95 95),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R (R Z4930 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1796,Z5630,Z1796,Z1796⟩,⟨Z2634,(R Z6846 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z294,Z3858,(R (R Z7779 u31 31) u95 95),Z294⟩,⟨Z1058,(R Z5088 u84 84),Z1058,Z1058⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R Z5838 u48 48) u112 112),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2769 u118 118),Z7046,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u76 Z470 76),Z4204,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5231,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R (R Z6316 u31 31) u95 95),Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z7276,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4498,Z632,Z632⟩,⟨Z1620,Z5486,Z1620,Z1620⟩,⟨Z2347,Z6737,Z2347,Z2347⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7707 u104 104),(R u65 Z63 65)⟩,⟨(R u90 Z907 90),Z4975,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1823,Z5675,Z1823,Z1823⟩,⟨Z2656,(R Z6874 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z327 71),Z3880,Z7800,(R u71 Z327 71)⟩,⟨Z1097,(R Z5119 u84 84),Z1097,Z1097⟩,⟨(R u7 Z1997 7),Z5984,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2854 120),(R Z7130 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z518 u12 12),Z4320,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5270 u48 48) u112 112),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2232,(R (R Z6460 u31 31) u95 95),Z2232,Z2232⟩,⟨(R Z3118 u122 122),Z7341,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z663,Z4600,Z663,Z663⟩,⟨(R u1 Z1675 1),Z5522,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2420 63),Z6757,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3443,(R (R Z7532 u31 31) u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R (R (R (R Z7736 u28 28) u31 31) u95 95) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,Z4997,Z958,Z958⟩,⟨Z1843,Z5759,Z1843,Z1843⟩,⟨Z2676,Z6926,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z343 7),Z4082,(R Z7835 u104 104),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5157 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R (R Z6068 u31 31) u95 95),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),(R Z7166 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4391,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨Z2271,(R (R (R Z6584 u31 31) u95 95) u104 104),Z2271,Z2271⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z7393,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z705,(R (R Z4657 u48 48) u112 112),Z705,Z705⟩,⟨Z1732,Z5560,Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6792,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7623 u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R Z4912 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1770,(R (R Z5610 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2590,(R Z6829 u28 28),Z2590,Z2590⟩⟩,⟨⟨Z247,Z3806,(R Z7763 u28 28),Z247⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨Z1897,Z5803,Z1897,Z1897⟩,⟨Z2729,(R Z6999 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u65 Z428 65),(R Z4160 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z5214,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2160,Z6248,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7255 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z602,Z4452,Z602,Z602⟩,⟨Z1490,Z5465,Z1490,Z1490⟩,⟨(R Z2318 u61 61),Z6716,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7672,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R (R Z5636 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2640,(R (R (R Z6851 u31 31) u95 95) u104 104),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z314 7),Z3862,(R (R Z7784 u31 31) u95 95),(R u7 Z314 7)⟩,⟨Z1070,(R Z5096 u84 84),Z1070,Z1070⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5848 u48 48) u112 112),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 Z2781 62),Z7064,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4215,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 Z1274 121),Z5239,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,Z6348,Z2200,Z2200⟩,⟨(R u121 Z3059 121),(R Z7285 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z641,(R (R Z4561 u48 48) u112 112),Z641,Z641⟩,⟨Z1649,(R (R Z5492 u48 48) u112 112),Z1649,Z1649⟩,⟨(R u62 Z2367 62),Z6741,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,Z7716,(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4982,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1827,Z5685,Z1827,Z1827⟩,⟨Z2660,Z6883,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z331 71),Z3884,(R Z7811 u104 104),(R u71 Z331 71)⟩,⟨Z1103,(R Z5128 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6004,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2863,(R (R Z7143 u31 31) u95 95),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4342 u48 48) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5275,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2237,Z6484,Z2237,Z2237⟩,⟨(R Z3123 u122 122),(R Z7355 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z679,(R (R Z4623 u48 48) u112 112),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5527,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6764,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3742,(R (R (R Z7740 u28 28) u31 31) u95 95),(R Z162 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5014 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1852,Z5766,Z1852,Z1852⟩,⟨Z2686,(R Z6941 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4096 u48 48) u112 112),(R Z7843 u104 104),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6104,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),(R Z7183 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4395 u48 48) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5418,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2278 76),(R (R Z6600 u31 31) u95 95),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7421,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4666 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1743 102),(R (R Z5566 u48 48) u112 112),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2544 121),Z6799,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,(R Z7591 u28 28),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7632,(R u65 Z22 65)⟩,⟨(R u76 Z796 76),(R Z4919 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1777,Z5617,Z1777,Z1777⟩,⟨(R (R Z2608 u118 118) u122 122),Z6837,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z271 u38 38),Z3825,(R Z7768 u28 28),(R Z271 u38 38)⟩,⟨Z1041,(R Z5061 u84 84),Z1041,Z1041⟩,⟨(R u102 Z1902 102),(R (R Z5819 u48 48) u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2741 u61 61),(R (R Z7006 u31 31) u95 95),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z440,(R Z4168 u84 84),Z440,Z440⟩,⟨(R u120 Z1228 120),Z5220,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2169,Z6268,Z2169,Z2169⟩,⟨(R u57 Z3021 57),(R (R Z7261 u31 31) u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4478,Z615,Z615⟩,⟨(R Z1498 u94 94),Z5473,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2325,(R (R Z6722 u31 31) u95 95),Z2325,Z2325⟩,⟨Z3357,Z7478,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7692 u28 28) u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5664,Z1815,Z1815⟩,⟨Z2645,(R (R Z6855 u31 31) u95 95),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z318 71),Z3868,(R (R (R Z7788 u31 31) u95 95) u104 104),(R u71 Z318 71)⟩,⟨Z1075,(R Z5103 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1984 7),(R (R Z5918 u31 31) u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),Z7088,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4227 u48 48) u112 112),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u121 Z1280 121),Z5243,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6376,Z2210,Z2210⟩,⟨(R Z3092 u64 64),Z7303,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z649,Z4568,Z649,Z649⟩,⟨(R (R Z1655 u94 94) u95 95),Z5509,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u126 Z2384 126),Z6746,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,(R (R Z7513 u31 31) u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R Z7724 u104 104),(R u65 Z71 65)⟩,⟨Z922,Z4986,Z922,Z922⟩,⟨Z1831,(R (R Z5691 u48 48) u112 112),Z1831,Z1831⟩,⟨Z2664,Z6897,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3947 u48 48) u112 112),(R Z7823 u104 104),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5133 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6020,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u120 Z2911 120),(R Z7153 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z538,Z4347,Z538,Z538⟩,⟨(R (R Z1366 u28 28) u31 31),Z5286,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2241,(R Z6516 u104 104),Z2241,Z2241⟩,⟨(R u62 Z3188 62),(R (R (R Z7365 u31 31) u95 95) u104 104),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z687,Z4644,Z687,Z687⟩,⟨(R u65 Z1703 65),(R (R Z5544 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6780,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3458,Z7566,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3775,(R Z7746 u28 28),(R u76 Z178 76)⟩,⟨Z973,Z5023,Z973,Z973⟩,⟨Z1859,(R (R Z5772 u48 48) u112 112),Z1859,Z1859⟩,⟨(R u120 Z2697 120),Z6957,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4114,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1171 71),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6148,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),Z7201,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4402,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R Z5424 u48 48) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2288 76),Z6644,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3317,Z7440,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z736 71),Z4680,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1750 102),Z5577,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2551 121),Z6805,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R (R Z7603 u31 31) u95 95),(R u1 Z7 1)⟩,⟨(R Z754 u95 95),Z4716,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1756 102),Z5590,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2572,(R Z6813 u104 104),Z2572,Z2572⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R Z7752 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,Z5032,Z982,Z982⟩,⟨Z1868,(R (R Z5789 u48 48) u112 112),Z1868,Z1868⟩,⟨Z2706,(R (R Z6973 u31 31) u95 95),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z405 1),(R Z4140 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨(R u121 Z2960 121),(R Z7222 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4424,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z5435,Z1447,Z1447⟩,⟨Z2302,(R Z6680 u104 104),Z2302,Z2302⟩,⟨Z3324,(R Z7446 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7650 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5626,Z1791,Z1791⟩,⟨Z2620,(R (R Z6843 u28 28) u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u102 Z291 102),Z3840,(R (R Z7776 u31 31) u95 95),(R u102 Z291 102)⟩,⟨Z1053,(R Z5068 u84 84),Z1053,Z1053⟩,⟨(R u102 Z1955 102),Z5828,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z7026,Z2764,Z2764⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4184 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u57 Z1251 57),(R (R Z5228 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2185 u122 122),Z6300,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3032 57),Z7272,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,(R (R Z4488 u48 48) u112 112),Z626,Z626⟩,⟨(R u62 Z1516 62),Z5482,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2344,Z6731,Z2344,Z2344⟩,⟨Z3376,Z7487,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R (R Z7701 u31 31) u95 95),(R u1 Z44 1)⟩,⟨(R u90 Z895 90),Z4971,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1820,Z5670,Z1820,Z1820⟩,⟨Z2651,(R Z6864 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z324 71),Z3877,(R (R Z7795 u31 31) u95 95),(R u71 Z324 71)⟩,⟨Z1082,(R Z5113 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5972,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2843 63),Z7121,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z493,Z4236,Z493,Z493⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5253,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2223,Z6428,Z2223,Z2223⟩,⟨Z3105,(R (R Z7334 u31 31) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z654,(R (R Z4595 u48 48) u112 112),Z654,Z654⟩,⟨(R u1 Z1668 1),Z5515,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2413 63),(R Z6754 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3428,(R Z7524 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R (R (R Z7733 u28 28) u31 31) u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z4994,Z938,Z938⟩,⟨Z1836,Z5703,Z1836,Z1836⟩,⟨Z2670,(R Z6922 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z340 7),Z4068,Z7828,(R u7 Z340 7)⟩,⟨Z1129,(R Z5151 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6048,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z7163 u104 104),(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z576 76),Z4364,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1388 u95 95),(R (R Z5293 u48 48) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2256,(R (R Z6576 u31 31) u95 95),Z2256,Z2256⟩,⟨(R u126 Z3195 126),Z7381,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4653 u48 48) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1720,Z5554,Z1720,Z1720⟩,⟨(R u57 Z2518 57),(R Z6788 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3489,Z7581,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,Z7614,(R u1 Z14 1)⟩,⟨(R Z779 u12 12),(R Z4908 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,Z5594,Z1765,Z1765⟩,⟨Z2585,Z6818,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5038 u48 48) u112 112),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1893 u38 38),(R (R Z5798 u48 48) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2722,(R Z6987 u104 104),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z422 65),(R Z4154 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,Z5209,Z1203,Z1203⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z7248 u28 28) u31 31) u95 95),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4443 u48 48) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5441,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2310,Z6713,Z2310,Z2310⟩,⟨Z3337,(R (R Z7455 u31 31) u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7657 u31 31) u95 95),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4931,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,(R (R Z5632 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2635,(R (R Z6848 u31 31) u95 95),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R (R Z7780 u31 31) u95 95),(R u7 Z302 7)⟩,⟨Z1060,(R Z5092 u84 84),Z1060,Z1060⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5839 u48 48) u112 112),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2770 u118 118),(R Z7048 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u90 Z472 90),Z4206,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5233,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,Z6324,Z2194,Z2194⟩,⟨(R u121 Z3047 121),(R Z7278 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z635,Z4500,Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5488 u48 48) u112 112),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2348,(R Z6738 u28 28),Z2348,Z2348⟩,⟨Z3385,(R Z7496 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R Z7713 u104 104),(R u65 Z64 65)⟩,⟨(R u90 Z908 90),Z4977,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1824,Z5676,Z1824,Z1824⟩,⟨Z2657,(R Z6876 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z328 71),Z3881,Z7801,(R u71 Z328 71)⟩,⟨Z1098,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1098,Z1098⟩,⟨(R u71 Z2016 71),(R Z5989 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2855 120),(R (R Z7132 u28 28) u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1341,Z5271,Z1341,Z1341⟩,⟨Z2233,Z6468,Z2233,Z2233⟩,⟨(R Z3119 u122 122),Z7342,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z667,Z4602,Z667,Z667⟩,⟨(R u65 Z1689 65),Z5523,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2423 u48 48),(R Z6759 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3445,(R (R Z7533 u31 31) u95 95),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3738,(R (R (R Z7737 u28 28) u31 31) u95 95),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,Z4998,Z961,Z961⟩,⟨Z1846,(R (R Z5761 u48 48) u112 112),Z1846,Z1846⟩,⟨Z2680,Z6928,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z344 7),Z4092,(R Z7836 u104 104),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5158 u48 48) u84 84) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z6076,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),Z7168,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4392,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1392 u95 95),Z5301,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u76 Z2272 76),(R (R Z6588 u31 31) u95 95),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7406 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4658 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u38 38),Z5561,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2538 121),Z6793,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,(R (R (R Z7588 u28 28) u31 31) u95 95),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7624 u104 104),(R u65 Z19 65)⟩,⟨Z787,(R Z4913 u84 84),Z787,Z787⟩,⟨Z1771,Z5611,Z1771,Z1771⟩,⟨Z2596,(R (R Z6830 u31 31) u95 95),Z2596,Z2596⟩⟩,⟨⟨Z268,Z3811,(R Z7764 u28 28),Z268⟩,⟨Z1027,Z5047,Z1027,Z1027⟩,⟨(R u102 Z1898 102),Z5807,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2735,(R Z7000 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1217 120),(R (R Z5215 u48 48) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2161,(R Z6256 u28 28),Z2161,Z2161⟩,⟨Z3018,(R (R Z7258 u31 31) u95 95),Z3018,Z3018⟩⟩,⟨⟨Z605,Z4456,Z605,Z605⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5466 u48 48) u112 112),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2319 u61 61),Z6718,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3352,(R Z7463 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7676,Z35⟩,⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5639,Z1808,Z1808⟩,⟨Z2642,(R (R Z6852 u31 31) u95 95),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z315 7),Z3863,(R (R Z7785 u31 31) u95 95),(R u7 Z315 7)⟩,⟨Z1072,(R Z5098 u84 84),Z1072,Z1072⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5855,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u62 Z2790 62),(R (R Z7073 u31 31) u95 95),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4223,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R Z5240 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z6356,Z2202,Z2202⟩,⟨(R u121 Z3060 121),Z7288,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z644,(R (R Z4562 u48 48) u112 112),Z644,Z644⟩,⟨Z1650,Z5494,Z1650,Z1650⟩,⟨(R (R Z2370 u38 38) u48 48),Z6742,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3412,(R (R Z7503 u31 31) u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7717,(R u65 Z68 65)⟩,⟨Z917,Z4983,Z917,Z917⟩,⟨Z1828,(R (R Z5687 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2661,(R (R Z6892 u31 31) u95 95),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z332 71),Z3885,Z7813,(R u71 Z332 71)⟩,⟨Z1105,(R Z5129 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z6008,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2864,Z7145,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4343 u48 48) u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5277,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2238,Z6492,Z2238,Z2238⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7357 u28 28) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z680,(R (R Z4624 u48 48) u112 112),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),(R Z6769 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3452,Z7550,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3754,(R Z7741 u28 28),(R Z163 u12 12)⟩,⟨(R Z968 u84 84),Z5015,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,(R (R Z5768 u48 48) u112 112),Z1853,Z1853⟩,⟨(R u120 Z2693 120),Z6942,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4100,(R Z7844 u104 104),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5166 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7187,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4396 u48 48) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u90 Z1424 90),Z5419,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2282,(R Z6612 u104 104),Z2282,Z2282⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7436,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4667 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1744 102),(R (R Z5567 u48 48) u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2547 121),(R Z6801 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,(R (R Z7592 u28 28) u104 104),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7634 u31 31) u95 95),(R u65 Z23 65)⟩,⟨(R u76 Z801 76),Z4922,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1779,(R (R Z5618 u48 48) u112 112),Z1779,Z1779⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R (R Z6839 u28 28) u31 31) u95 95),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z273 u38 38),Z3830,(R (R Z7769 u31 31) u95 95),(R Z273 u38 38)⟩,⟨Z1044,(R Z5063 u84 84),Z1044,Z1044⟩,⟨(R u102 Z1903 102),(R (R Z5821 u48 48) u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2743 u61 61),(R Z7011 u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z447,(R Z4172 u84 84),Z447,Z447⟩,⟨(R Z1229 u84 84),Z5222,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2173,Z6272,Z2173,Z2173⟩,⟨(R u57 Z3022 57),(R (R Z7262 u31 31) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4480,Z618,Z618⟩,⟨(R u62 Z1504 62),(R (R Z5474 u48 48) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2334,(R Z6726 u104 104),Z2334,Z2334⟩,⟨Z3359,(R Z7479 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7695 u28 28),(R u1 Z39 1)⟩,⟨Z859,Z4966,Z859,Z859⟩,⟨Z1816,(R (R Z5665 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2646,Z6856,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z319 71),Z3873,(R (R (R Z7789 u31 31) u95 95) u104 104),(R u71 Z319 71)⟩,⟨Z1076,(R Z5105 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z5956,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z7090 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4228 u48 48) u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1316 90),Z5245,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2213,Z6380,Z2213,Z2213⟩,⟨(R (R Z3093 u28 28) u64 64),Z7306,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z650,Z4576,Z650,Z650⟩,⟨(R (R Z1656 u94 94) u95 95),Z5511,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6747,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3422,Z7515,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7725 u104 104),Z88⟩,⟨Z924,Z4987,Z924,Z924⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨Z2665,(R (R Z6908 u31 31) u95 95),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),(R Z4052 u84 84),(R Z7824 u104 104),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5134 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6028,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2913 120),Z7154,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z545,Z4348,Z545,Z545⟩,⟨Z1369,Z5287,Z1369,Z1369⟩,⟨Z2242,Z6528,Z2242,Z2242⟩,⟨(R u62 Z3191 62),(R (R Z7367 u31 31) u95 95),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z689,(R (R Z4649 u48 48) u112 112),Z689,Z689⟩,⟨(R u65 Z1704 65),Z5546,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u127 127),Z6782,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3469,Z7571,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3776,(R Z7748 u28 28),(R u76 Z185 76)⟩,⟨Z974,Z5027,Z974,Z974⟩,⟨Z1860,Z5775,Z1860,Z1860⟩,⟨(R u120 Z2698 120),(R Z6961 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,⟨(R u71 Z1174 71),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6180,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),(R Z7210 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z588 76),Z4404,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5425,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2289 u112 112),Z6648,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3318,Z7441,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z740 71),Z4688,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1751 102),Z5579,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,⟨Z3522,(R (R Z7598 u31 31) u95 95),Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35085 ok35085)
