import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 7305631310497920057364) (lf 57349)) (node (lf 11476983971) (lf 15435874328) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 954857684774584364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 9150611997831264501844) (lf 15772442787) (lf 15772442787))) (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 828755799991205910) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 139646433034264) (lf 58827831877675) (lf 58827831877675)) (node (lf 56629748359235) (lf 837769591081353270) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856929839) (lf 8855491124144743727206) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715085) (lf 112159246352408) (lf 999887084515360800) (lf 10805715085)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (node (lf 5302214727) (lf 102260353335354) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 5903651732698609958920) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1080963975187660854) (lf 909834889216999492) (lf 1269787)) (node (lf 9076653869361651925158) (lf 15033172054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 981901273039798344) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204357) (lf 3162439) (lf 7453250299084138692628) (lf 1204357)) (node (lf 12148056227) (lf 954862082686615576) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389089) (lf 9150611975841031946284) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 1035951066443415638) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217674757) (lf 3244399) (lf 7453376400973216923670) (lf 42334217674757)) (node (lf 26941055131661) (lf 131948912230424) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090799) (lf 82471224475670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 12080734260) (lf 7453250308979743342630) (lf 12013707411)) (node (lf 3959857203) (lf 131953610063926) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 8412724206189379584058) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161204) (lf 6272631650169745866760) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302559) (lf 119855827861576) (lf 882809985938522174) (lf 1302559)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1008926169741606984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 6272586616372495335436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 7305793440084505690132) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1080963973643681816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 954862082686779444) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8486511200076538052698) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 3375481) (lf 101165405175834) (lf 385035)) (node (lf 792728653582860428) (lf 1144039658134208536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509478091) (lf 1008906378532274230) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 15301927012) (lf 855785095679164458) (lf 10182981059645083369476)) (node (lf 1387172460461703188) (lf 123158187999296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916739) (lf 918839882871832640) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 828759097586614280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095707) (lf 136348502523990) (lf 12819095707) (lf 12819095707)) (node (lf 1532077) (lf 139654620758136) (lf 1532077) (lf 1532077)) (node (lf 140202699612367) (lf 1080990361923141704) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 828759097855049740) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 6272613643467817746454) (lf 13221666949)) (node (lf 1515687) (lf 1008911876090232856) (lf 1515687) (lf 1515687)) (node (lf 97926681079912863791333380) (lf 981883680853770292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 8634112177562782056544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 3359103) (lf 7231916398394055458848) (lf 1433759)) (node (lf 11745452199) (lf 11543429164) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 9150611981338590085174) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 1080958477897957420) (lf 101166881570864) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 16643981384) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 8855473088855513284672) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 8191210127429340741640) (lf 3482023) (lf 3482023))) (node (node (lf 123156108132496) (lf 1117021359509012586) (lf 123156108132496) (lf 123156108132496)) (node (lf 96114251527134608856825886) (lf 7822284272944942678060) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 9150593979034708475980) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 6493929535256949604372) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548869) (lf 3309887) (lf 828752501322055700) (lf 548869)) (node (lf 15235113123) (lf 17046683672) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588483047582) (lf 8855392013067104190508) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603345245797105732) (lf 9371981933915436531796) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 79174032212100) (lf 3457381) (lf 792716003158392854) (lf 79174032212100)) (node (lf 129204361732267) (lf 1026932871938015256) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630687883331) (lf 8412553067204515938358) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574767) (lf 9150666053121420951658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879587985) (lf 123154362794008) (lf 828759099465662500) (lf 11879587985)) (node (lf 12953460909) (lf 128654940913716) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 1080966172667084858) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 7305604282303086018568) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368998033136959498) (lf 981886982408585274) (lf 909835988728627270) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 16643981398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 1053958868151468104) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3293511) (lf 7231916391796985692180) (lf 1335431)) (node (lf 11611185285) (lf 1026919677798285336) (lf 11611185285) (lf 11611185285)) (node (lf 12953460897) (lf 9150638997438796218412) (lf 12953460897) (lf 12953460897)) (node (lf 13208400238163494748198) (lf 1035953265466703958) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887797121270329483274) (lf 3375473) (lf 6125039693076896153626) (lf 9887797121270329483274)) (node (lf 1351106279510458380) (lf 1026940568519524376) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1477220814650114056) (lf 1116992771199664182) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203773485287) (lf 101166210785318) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161207443) (lf 12483387450) (lf 882806693175001126) (lf 14161207443)) (node (lf 12550840499) (lf 12482838586) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 9371972912422530613306) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 7305649318299359805448) (lf 2040055) (lf 2040055))) (node (node (lf 6375612447) (lf 126452897726536) (lf 8781541996272953114686) (lf 6375612447)) (node (lf 1414162721943142426) (lf 131956697071716) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909938767) (lf 1117012562409111624) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 7305631306099873546252) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 891794095449096212) (lf 4630618117)) (node (lf 15503515811) (lf 102259413696536) (lf 15503515811) (lf 15503515811)) (node (lf 15235342531) (lf 1026919677798449204) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 9150612001129799385178) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 882790194729222170) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1144040757645852696) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 1144014369366655030) (lf 120410416439491) (lf 120410416439491)) (node (lf 1657386792661942320) (lf 828739306377019400) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 98966046916740) (lf 15704612970) (lf 1071957877793341482) (lf 98966046916740)) (node (lf 12148170917) (lf 131954281152576) (lf 12148170917) (lf 12148170917)) (node (lf 981901281160872082) (lf 1080969471202082880) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203706269886) (lf 792708306576998408) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966841503) (lf 1117012563415990362) (lf 14966841503) (lf 14966841503)) (node (lf 105565599989932) (lf 9150395803058917769260) (lf 105565599989932) (lf 105565599989932)) (node (lf 1144037465621479582) (lf 1117021358502264904) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260711) (lf 909828289194442764) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 3440987) (lf 7231844335302459260950) (lf 73735)) (node (lf 1450149) (lf 1116998268757737496) (lf 1450149) (lf 1450149)) (node (lf 125908377247941) (lf 8265123228703135580212) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407411962059) (lf 9372026976508780085344) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 3473791) (lf 855785095008075808) (lf 1187857)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 100615985488019) (lf 918833289358835764) (lf 7305766433879904206896) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 123158993305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 9372062987713613070400) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 891787498379329544) (lf 3178761) (lf 3178761))) (node (node (lf 123158188531856) (lf 11543085080) (lf 123158188531856) (lf 123158188531856)) (node (lf 140200686117051) (lf 954857684640268332) (lf 140200686117051) (lf 140200686117051)) (node (lf 6778806307) (lf 9371972922318135263308) (lf 6778806307) (lf 6778806307)) (node (lf 3391797) (lf 675621313334919188) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 828753600833699860) (lf 286731)) (node (lf 55528894275619) (lf 1008900880973791256) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926223028272) (lf 1116987273641639980) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 9150666041026793046100) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 3408231) (lf 909828289865531414) (lf 352267)) (node (lf 129205167022243) (lf 1053958868151468056) (lf 129205167022243) (lf 129205167022243)) (node (lf 98531217821735768226848774) (lf 7527136373262611120182) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 792708309060026376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 131950455947288) (lf 101166076264484) (lf 1812111379)) (node (lf 132503030833297) (lf 102266795671606) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714443) (lf 8412634134196832010298) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 6493974564656153624584) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820755) (lf 105562176553024) (lf 111063023091786) (lf 120407194820755)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 119852807929928) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 6051207673089068548108) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3424585) (lf 882806691967041556) (lf 1597579)) (node (lf 15369281669) (lf 1144013269854748696) (lf 15369281669) (lf 15369281669)) (node (lf 4765294659) (lf 8264961099116549947444) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 1117019159478976598) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 3482023) (lf 828753601236353050) (lf 774698310208405636)) (node (lf 11879686315) (lf 1026943867054456856) (lf 11879686315) (lf 11879686315)) (node (lf 50033081294923) (lf 8855355989767643299894) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452495) (lf 12348989520) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 1138760) (lf 999900283486847014) (lf 1220629)) (node (lf 12282388643) (lf 123157785346106) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 918839882200711232) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1008918476045942860) (lf 8191246189211708604484) (lf 4228112407)) (node (lf 12550758555) (lf 131956831289446) (lf 12550758555) (lf 12550758555)) (node (lf 105785658228184424664121374) (lf 1053965465221333064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 1071938082557263892) (lf 9463472261)) (node (lf 11879637157) (lf 1035930175722176536) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 9371999951612480929882) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433745) (lf 3219847) (lf 7305649331493499338784) (lf 1433745)) (node (lf 7449468971) (lf 1144050653250650136) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 8855419040162426601526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175186096) (lf 6051198663690790535176) (lf 16175186096) (lf 16175186096))) (node (node (lf 116560313360516) (lf 16643981323) (lf 8781505956480817807402) (lf 116560313360516)) (node (lf 101716973625493) (lf 14227767368) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531287650685304852) (lf 8486511185782886891584) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195139) (lf 909828288926007304) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808763408) (lf 1035951068926492768) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956091) (lf 9150404810258172526636) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1144050653250650184) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7231979437793722482700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3211615) (lf 6493992586751244533782) (lf 1122439)) (node (lf 12416589961) (lf 5771952152) (lf 12416589961) (lf 12416589961)) (node (lf 1026937276964839618) (lf 8486511179185817124916) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857656139978) (lf 9150621013826612281444) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5435957261) (lf 100064618266635) (lf 101165807829024) (lf 5435957261)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758972044) (lf 864793387868880954) (lf 13758972044) (lf 13758972044)) (node (lf 1728691) (lf 6272568599774962565128) (lf 1728691) (lf 1728691))) (node (node (lf 100066162565254) (lf 1116991672695062580) (lf 999895880608383024) (lf 100066162565254)) (node (lf 105015642841255) (lf 119860995244116) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950549) (lf 1008918473160097864) (lf 16711950549) (lf 16711950549)) (node (lf 3293449) (lf 999873890375827464) (lf 3293449) (lf 3293449))) (node (node (lf 3422855203) (lf 12885426200) (lf 3422855203) (lf 3422855203)) (node (lf 140200686117039) (lf 1116987273641525292) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181459523) (lf 9372062994310682837068) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 6493947549655459119124) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 6494019607249497178132) (lf 548899)) (node (lf 10773132750418740527108) (lf 1116987273641295896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575609) (lf 8412724198492798189612) (lf 12953575609) (lf 12953575609)) (node (lf 61029808365639) (lf 1035947767908483158) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1400971) (lf 3391851) (lf 7305766419586253045782) (lf 1400971)) (node (lf 8633913990596238000266) (lf 123151745466392) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 126457193447558) (lf 8412580088802280210486) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361574202983892762670) (lf 81371712847892) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3422740499) (lf 11543085067) (lf 882795692287361060) (lf 3422740499)) (node (lf 132504104607889) (lf 116560447045686) (lf 132504104607889) (lf 132504104607889)) (node (lf 44535523156041) (lf 8855392020763685584954) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114783927) (lf 7453205256490795139080) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590588432522) (lf 116557292929096) (lf 130854232637520) (lf 981871590588432522)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 128649974693960) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227927) (lf 7231799293808627335180) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 999900282278887444) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 100061329932312) (lf 30239724199971) (lf 30239724199971)) (node (lf 5570617411) (lf 864790089333997620) (lf 5570617411) (lf 5570617411)) (node (lf 16577781927) (lf 1117024657037197398) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 3424627) (lf 828759098794573850) (lf 918828891447050372)) (node (lf 11611234445) (lf 1035953265466703896) (lf 11611234445) (lf 11611234445)) (node (lf 99740291233317385855918090) (lf 8486457137089800208438) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8855513644349823500462) (lf 1071961172771455038) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 1106006) (lf 882796791798988838) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 12885491776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1026926274868215872) (lf 6107619411) (lf 6107619411)) (node (lf 14093884494345342271550) (lf 7231889363602151653384) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10805829783) (lf 123154362794070) (lf 999907975236288582) (lf 10805829783)) (node (lf 102816351084699) (lf 136355146301546) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862875) (lf 1080989262411497544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 828755799320117260) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 6493947550754970746902) (lf 10000375941)) (node (lf 12416589991) (lf 105557948629016) (lf 12416589991) (lf 12416589991)) (node (lf 55530505183301) (lf 8412670159695316156468) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040037) (lf 8634103170363527299168) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 3441021) (lf 7305658338692754096160) (lf 1695883)) (node (lf 11879702699) (lf 105564659515436) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 8855446061760190873654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 918828891312324652) (lf 8781541985277836836906) (lf 30238650343447)) (node (lf 34638307680295) (lf 15301640264) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 8855464081656258527296) (lf 14295916693) (lf 14295916693)) (node (lf 3318163) (lf 7231979435594699227144) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516176400) (lf 1144039659006836836) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 69823350956063) (lf 9150422824656682041388) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818464) (lf 8855392030659290234956) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440941) (lf 1071933684510752780) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3342687) (lf 828753600967917590) (lf 1122313)) (node (lf 828759099600830600) (lf 126450682888216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 9150611980239078457396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071985919098699946) (lf 9371999957110039068772) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 1105944) (lf 882793493264105504) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 12080185396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 8486367067296275890234) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 7231799291609604079624) (lf 958549) (lf 958549))) (node (node (lf 18143619768329) (lf 100064886964278) (lf 104465953325118) (lf 18143619768329)) (node (lf 135802505322663) (lf 131955623329876) (lf 135802505322663) (lf 135802505322663)) (node (lf 2031828) (lf 1080976068271767624) (lf 2031828) (lf 2031828)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 704536) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 8486421102795223040044) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 1144030862041071700) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 8781343814799604269076) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3162431) (lf 720657309608706068) (lf 90117)) (node (lf 12013854883) (lf 15704342552) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588751548590) (lf 8412670155297269645356) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 8634112179769926238370) (lf 9371972926716181774420) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9740205138888510980100) (lf 3375461) (lf 7453250300183650320406) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 954875276826345496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834058006599) (lf 7822257256844736544822) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 9150639029324633423974) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 116557292929048) (lf 8781650066171335786528) (lf 11879456909)) (node (lf 12953460911) (lf 123157382692916) (lf 12953460911) (lf 12953460911)) (node (lf 6375989323) (lf 981886979388538938) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 6125012661583527231496) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 1116992772206690358) (lf 107764488208452) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 15301640278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1008922871206674504) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335429) (lf 3211591) (lf 765693305882492948) (lf 1335429)) (node (lf 15369281699) (lf 98961818288152) (lf 15369281699) (lf 15369281699)) (node (lf 106115691323553) (lf 8634112148975479734316) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427854647335) (lf 1080987063388209238) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 891795194960723990) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 136347495612440) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 918834384642572342) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735783) (lf 792721503199559712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161191059) (lf 12214951990) (lf 828759099599880230) (lf 14161191059)) (node (lf 3557187619) (lf 136351656640566) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192777) (lf 8634085135074296856634) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161204) (lf 6493992579054663139336) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846491) (lf 123154362794056) (lf 8781532989073698357310) (lf 2214846491)) (node (lf 1414164371814629418) (lf 139653010145376) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 1026940568519524424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 828747003226963980) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7453367392674450538516) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1116992771199516696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235326147) (lf 98961818452020) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 8855446081551400173658) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385031) (lf 3408249) (lf 999900282681540634) (lf 385031)) (node (lf 1433647) (lf 1053968763756265496) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 1026920777310191670) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 6124949611188743929864) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645284720644) (lf 15301640203) (lf 891813892698193962) (lf 10182981059645284720644)) (node (lf 11363716796102272647188) (lf 125357211287616) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271902) (lf 7010555456314998652936) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966579355) (lf 136348770959446) (lf 14966579355) (lf 14966579355)) (node (lf 1581237) (lf 810742495758942252) (lf 1581237) (lf 1581237)) (node (lf 140202699612319) (lf 1117019159478976584) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 855785093665898508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 6493974572352735019030) (lf 13221798021)) (node (lf 1368201) (lf 1026926274868150296) (lf 1368201) (lf 1368201)) (node (lf 117111747289283) (lf 1008905279020646452) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098570) (lf 8855473106447699329120) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 3383707) (lf 7305703374689027883040) (lf 1695903)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 9371972910223507357750) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 666607517010395144) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1116987274648551468) (lf 999900284157935664) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 17046683720) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470487) (lf 9150620994035402981440) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 7305793433487435923464) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531870) (lf 1117021359777448042) (lf 123158188531870) (lf 123158188531870)) (node (lf 96114251527134608588390430) (lf 9150449846254446313516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 8486529206778466173004) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 828744804740546580) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 7231862348601457147924) (lf 155655)) (node (lf 8338730055520019054755) (lf 94562832187416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371806279240076607646) (lf 9150539918246993887276) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1603345245797105700) (lf 8855491114249139077204) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1138699) (lf 3506533) (lf 855785094336987158) (lf 1138699)) (node (lf 129204227498147) (lf 1080976068271767576) (lf 129204227498147) (lf 129204227498147)) (node (lf 56630687948871) (lf 8486340043499488362550) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 9372063010803357253738) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 792721505079361672) (lf 125353386082328) (lf 855785095276511268) (lf 792721505079361672)) (node (lf 11879686289) (lf 131953475846196) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 1116994970222919738) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 693629114774667272) (lf 8523800631) (lf 8523800631))) (node (node (lf 10404369013426501148682) (lf 1116994971229945914) (lf 108863999836230) (lf 10404369013426501148682)) (node (lf 12416639157) (lf 17046683734) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 1080980466318344264) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 666609716033650700) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3342663) (lf 7305703368091958116372) (lf 1597575)) (node (lf 15369347237) (lf 1035926877187244056) (lf 15369347237) (lf 15369347237)) (node (lf 106115288670369) (lf 9150666019036560490540) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 1080989262411497558) (lf 16040911075) (lf 16040911075))) (node (node (lf 112709673787525) (lf 3408241) (lf 828750302701420570) (lf 112709673787525)) (node (lf 1351104630041640972) (lf 1035947767908483096) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1477224663142154248) (lf 1144014369366540342) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407411994799) (lf 855777395541000234) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 12885426187) (lf 891813892429758502) (lf 12013756563)) (node (lf 12148170915) (lf 112162668904506) (lf 12148170915) (lf 12148170915)) (node (lf 101553901283135817486237712) (lf 9371981919621785370682) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039993) (lf 6272640657369000624136) (lf 2039993) (lf 2039993))) (node (node (lf 2080595991) (lf 131950724382792) (lf 999903577189777470) (lf 2080595991)) (node (lf 12819325099) (lf 136354743648356) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451415) (lf 1144034160575987784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 720652911562194956) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3260753) (lf 8191246162823429537812) (lf 2483200005)) (node (lf 12282355879) (lf 954865381221548056) (lf 12282355879) (lf 12282355879)) (node (lf 14161633475) (lf 1080962874132201524) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 9371972930014716657754) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187979) (lf 3506553) (lf 999883785980477466) (lf 1187979)) (node (lf 7449485359) (lf 1117021358502264856) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 8265123229802647207990) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792661942320) (lf 5534689829625983565832) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 116558232961156) (lf 16107044875) (lf 7231979454286396899370) (lf 116558232961156)) (node (lf 12148170901) (lf 136352327729216) (lf 12148170901) (lf 12148170901)) (node (lf 1744981) (lf 1116998268757917760) (lf 1744981) (lf 1744981)) (node (lf 1148553160883421374) (lf 855785093397463048) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1318945) (lf 1026943867054456839) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 6863008545114027376684) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1144042956669141064) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 101164465651724) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3473755) (lf 7305631311597431685142) (lf 188423)) (node (lf 12416491657) (lf 1144019866924613656) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 8634058110177997701172) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962027) (lf 9372063005305799114848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 3506559) (lf 882806692772347936) (lf 1140957193)) (node (lf 16040583343) (lf 128654404042796) (lf 16040583343) (lf 16040583343)) (node (lf 13758972100) (lf 9150666024534118629430) (lf 13758972100) (lf 13758972100)) (node (lf 2023603) (lf 5903633718300100444168) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 98965106901044) (lf 7305793455477668479024) (lf 819742003734659206)) (node (lf 105015777091751) (lf 125358016593996) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104422856248672326) (lf 954875276826345544) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 8191246156226359771144) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 12080021528) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 94563771940908) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 9150621000632472748108) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 8781325800401094754324) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 7305658332095684329492) (lf 548875)) (node (lf 55528894341157) (lf 1026915279751708696) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028256) (lf 1144008871808516140) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369543845) (lf 9372026969911710318676) (lf 15369543845) (lf 15369543845))) (node (node (lf 614411) (lf 3424615) (lf 101165136740374) (lf 614411)) (node (lf 6862972516324592599178) (lf 1080980466318344216) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821735768159698950) (lf 7822284278442500816950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 891787500862357512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 136348502523928) (lf 999900283352629284) (lf 3422724115)) (node (lf 12953460881) (lf 105565330604086) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 8855355991966666555450) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 828750301493461000) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073901723) (lf 105557948629003) (lf 999910180299456586) (lf 120409073901723)) (node (lf 16711622839) (lf 131956025983066) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 123151745466440) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277077) (lf 6272568601973985820684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3457353) (lf 891813891221798932) (lf 1335443)) (node (lf 125905692565637) (lf 837769590141796376) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730115) (lf 9150404814656219037748) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 1144040757645852758) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3506545) (lf 828755800259641370) (lf 918813498284261508)) (node (lf 97318390292621) (lf 1035951066443415576) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 9150503894947532996662) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203773452463) (lf 122058139672670) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29138736029715) (lf 13691314252) (lf 1071957877524906022) (lf 29138736029715)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 954868679756546112) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 7305658325498614562824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 1026932874287022156) (lf 999906875724660804) (lf 6375596055)) (node (lf 105015911276715) (lf 136354877866086) (lf 105015911276715) (lf 105015911276715)) (node (lf 105785658228184424395685918) (lf 1144037459110920264) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 7305658327697637818380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 5903651740395191353366) (lf 10000343173)) (node (lf 12416508069) (lf 1080966172666970136) (lf 12416508069) (lf 12416508069)) (node (lf 55530236715075) (lf 8855355988668131672116) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974503) (lf 9372026973210245202010) (lf 1974503) (lf 1974503))) (node (node (lf 1695889) (lf 3375485) (lf 738678305187987488) (lf 1695889)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 8412724203990356328502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974965) (lf 6124985639985762959368) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 16644137080) (lf 882798990822244394) (lf 1237015)) (node (lf 12148056213) (lf 704584) (lf 12148056213) (lf 12148056213)) (node (lf 12544308434414017740820) (lf 9371954901322555981888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 101164197216264) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884619280) (lf 1053965467436007520) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 35738356211759) (lf 9371765739143089799212) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 954875276960628812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 882782498147827724) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3244383) (lf 828752501456273430) (lf 1237127)) (node (lf 1515697) (lf 119852807815192) (lf 1515697) (lf 1515697)) (node (lf 954875284410613892) (lf 8855446060660679245876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130857656139946) (lf 9371981942711529554020) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731785) (lf 9060286475) (lf 999900283084193824) (lf 2214731785)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (node (lf 112713499443340) (lf 7822284280641524072506) (lf 112713499443340) (lf 112713499443340)) (node (lf 135255098540210) (lf 6493929528659879837704) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 819742003734659206) (lf 1116991672963498036) (lf 882809992917844030) (lf 819742003734659206)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 16644833492) (lf 1026932871938015304) (lf 16644833492) (lf 16644833492)) (node (lf 3326217) (lf 5534689831825006821388) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 589848) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117023) (lf 1144008871808401452) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 981901273039814740) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 828747003763834900) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 828755799856988180) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1144008871808172056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575601) (lf 8855446056262632734764) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365607) (lf 1080983764853276758) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1663115) (lf 3441003) (lf 7305793441184017317910) (lf 1663115)) (node (lf 8633913991695749628042) (lf 125351037157400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 126457663250566) (lf 8486367065097252634678) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090855) (lf 765694407877148694) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570224147) (lf 11543863340) (lf 891802891542118436) (lf 5570224147)) (node (lf 8855301943827497320592) (lf 12214517814) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843434569) (lf 9150539925943575281722) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 720650712538939400) (lf 16577781943) (lf 16577781943))) (node (node (lf 981886983952621706) (lf 5771952135) (lf 1071978769453793374) (lf 981886983952621706)) (node (lf 1116998273120780468) (lf 126458870415456) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 999919527894007962) (lf 131948912230472) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 7305586270103599759372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1071957876316946452) (lf 1089541)) (node (lf 56628540137507) (lf 1008906378532012056) (lf 56628540137507) (lf 56628540137507)) (node (lf 6644359235) (lf 8265006135112823734324) (lf 6644359235) (lf 6644359235)) (node (lf 15503777959) (lf 1144046255204073558) (lf 15503777959) (lf 15503777959))) (node (node (lf 253969) (lf 3473779) (lf 855785094605422618) (lf 253969)) (node (lf 97318390243469) (lf 1053967664244621336) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 8855392018564662329398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762365821102) (lf 5460866824533992112136) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46732801122309) (lf 1138774) (lf 891803991053746214) (lf 46732801122309)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 1116998268757803072) (lf 5839151171) (lf 5839151171)) (node (lf 140204310388959) (lf 7305676339897124077576) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819112095) (lf 125353654517846) (lf 1071965570347958342) (lf 12819112095)) (node (lf 855786745484361882) (lf 139653681234026) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195679) (lf 1117018059967332424) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 7305676342096147333132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 828747003898052630) (lf 11074117765)) (node (lf 11879637129) (lf 918839882200645656) (lf 11879637129) (lf 11879637129)) (node (lf 55531042054213) (lf 8486457135990288580660) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040049) (lf 8855464099248444571744) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 3473789) (lf 747685504442744864) (lf 1302663)) (node (lf 11879702695) (lf 11543314476) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 8486529194683838267446) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 7010429355525432049672) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 954857688331354156) (lf 855785096081817648) (lf 47830836387863)) (node (lf 34638307680279) (lf 15435874376) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 9150611986836148224064) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 1080990363466727526) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148527) (lf 9371783753541599313964) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556703776) (lf 9150539935839179931724) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457325) (lf 5682272796012252938260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 7305658333195195957270) (lf 40133852209157)) (node (lf 1400875) (lf 128649974579224) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839556) (lf 8855473082258443518004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 9150666049822886068324) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1138712) (lf 891800692518862880) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 112162266251316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 9150449853951027707962) (lf 5436465223) (lf 5436465223)) (node (lf 958517) (lf 7305586267904576503816) (lf 958517) (lf 958517))) (node (node (lf 18143619751945) (lf 981884783385329718) (lf 999903583229689918) (lf 18143619751945)) (node (lf 135802505322647) (lf 136353669906516) (lf 135802505322647) (lf 135802505322647)) (node (lf 2031840) (lf 1117004865827602504) (lf 2031840) (lf 2031840)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 14630469656) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866527) (lf 8633995055385167888428) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 8412724220483030745172) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 6493974571253223391252) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3211583) (lf 6272631656766815633428) (lf 155653)) (node (lf 15235080355) (lf 16107044888) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751548574) (lf 8486457131592242069548) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1876069) (lf 8634112170965712289876) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277830) (lf 3391845) (lf 828759098526138390) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 112155958018072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630151028807) (lf 837769592020877366) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897071) (lf 9150666050922397696102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10805715081) (lf 9060401176) (lf 828753601907441700) (lf 10805715081)) (node (lf 16174686383) (lf 125356405981236) (lf 16174686383) (lf 16174686383)) (node (lf 7449731147) (lf 1008908577555415098) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 828747002958528520) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 102263641669690) (lf 999906881764573252) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 15435874390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1026937269984591944) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597573) (lf 3227975) (lf 8781415872393642328084) (lf 1597573)) (node (lf 125905692565667) (lf 981883680853491736) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953526449) (lf 8855473077860397006892) (lf 12953526449) (lf 12953526449)) (node (lf 13208400242012121219142) (lf 1117015860944044118) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9887797105876965343236) (lf 3309935) (lf 8191246163922941165590) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 139646433148952) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 954863182198407222) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735759) (lf 101165808132128) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 12482723847) (lf 7010555472807673069606) (lf 10403111059)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 62127843385361) (lf 8855464078357723643962) (lf 62127843385361) (lf 62127843385361)) (node (lf 206716307161204) (lf 828752500516749320) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846487) (lf 123154631229512) (lf 891817185193279550) (lf 2214846487)) (node (lf 1414164371814629402) (lf 126459138850916) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001951) (lf 1035947767908483144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 6125039685380314759180) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 882786896194338836) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1144014369366392856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 981883680853655604) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 9150593986731289870426) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 3424633) (lf 1071957876719599642) (lf 385055)) (node (lf 3288719403) (lf 1080990361923141656) (lf 3288719403) (lf 3288719403)) (node (lf 129206375243971) (lf 1080963973643943990) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723713616) (lf 6272523563778688778248) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117110136283283) (lf 15301959780) (lf 101166478917674) (lf 117110136283283)) (node (lf 1387172460461588500) (lf 126456722931776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569923) (lf 8634031095177303195712) (lf 14698569923) (lf 14698569923)) (node (lf 140204243271870) (lf 7231916385199915925512) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12819095703) (lf 139647037456470) (lf 12819095703) (lf 12819095703)) (node (lf 1581229) (lf 7822230229749414133804) (lf 1581229) (lf 1581229)) (node (lf 1144037465621479630) (lf 1144040757645852744) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211559) (lf 882806691430170636) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 828750302432985110) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 1035933474257109016) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311491) (lf 1116991671688151092) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098538) (lf 9371981940512506298464) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 3408255) (lf 792721500716531744) (lf 1695919)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 1495239061920104516) (lf 8855473083357955145782) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13651122103079349665842) (lf 8191020976244990836744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 84023517546404981246148614) (lf 1116987274916986924) (lf 1071957878195994672) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 9371981922920320254016) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 8191237149027105013768) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 1117024658312331376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96114251522628260181950494) (lf 9371810775139363586092) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 8634103159368411021388) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7231799298206673846292) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 7305649324896429572116) (lf 548871)) (node (lf 1351717) (lf 918828887084204056) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9371900847131911159852) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 9150639019429028773972) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 106507) (lf 3539301) (lf 882806692101259286) (lf 106507)) (node (lf 129205167038635) (lf 1117004865827602456) (lf 129205167038635) (lf 129205167038635)) (node (lf 98530627489893313900199942) (lf 9150422830154240180278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 9372063014101892137072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 125353654517784) (lf 882806693040783396) (lf 1204243)) (node (lf 16174686381) (lf 136351522422836) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 1144016568389795898) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 6051252706886319079432) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404369013426299748362) (lf 1116994971498381370) (lf 999907981276201030) (lf 10404369013426299748362)) (node (lf 136901614297269) (lf 123159932829786) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 1117009263874179144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8191020978444014092300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3375433) (lf 792714903646765076) (lf 1204363)) (node (lf 12148056197) (lf 1080962874132037656) (lf 12148056197) (lf 12148056197)) (node (lf 869299194036617376) (lf 9372062976718496792620) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 1117018059967332438) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 3441009) (lf 7010483408616565243930) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 1080983764853276696) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1477224663142137864) (lf 7822338321638029361206) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203773485263) (lf 1071950177655177258) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161240211) (lf 1105992) (lf 909828290939273254) (lf 14161240211)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298487312) (lf 9150666026733141884986) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3113076) (lf 6494001586253917896712) (lf 3113076) (lf 3113076))) (node (node (lf 4228112411) (lf 139647037456456) (lf 1071961172301447230) (lf 4228112411)) (node (lf 12819325083) (lf 139653278580836) (lf 12819325083) (lf 12819325083)) (node (lf 69825364418639) (lf 1026943867054456904) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 828752500785184780) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 909808493958610964) (lf 4630683653)) (node (lf 15503646887) (lf 102260353220632) (lf 15503646887) (lf 15503646887)) (node (lf 15235375299) (lf 1144013269854912564) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 9371981937213971415130) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187975) (lf 3539321) (lf 6125057710773940551712) (lf 1187975)) (node (lf 3154468903) (lf 1117024657037197336) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 8412697182392592056374) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723467824) (lf 5682263782215928414216) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 116560313360530) (lf 16643981319) (lf 7453340383171314171946) (lf 116560313360530)) (node (lf 99517816152213) (lf 139650862661696) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1144019866924793920) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 882806691161735176) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 1026943869671735392) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621381278) (lf 1117024657037197384) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326247) (lf 999900281742016524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 3490139) (lf 720658409120333846) (lf 319495)) (node (lf 1515685) (lf 112155286896664) (lf 1515685) (lf 1515685)) (node (lf 125907840311429) (lf 9371927873127721943092) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 8634112179761805312100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 3539327) (lf 891813892027105312) (lf 2214731789)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 112713499443340) (lf 9372026953419035902006) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 6051207670890045292552) (lf 1859795) (lf 1859795))) (node (node (lf 86871553228934) (lf 981883683873701940) (lf 882802289357127728) (lf 86871553228934)) (node (lf 105015777091735) (lf 136353133035596) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 112155958018120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 12214255640) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 981879282807144492) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913024067) (lf 9150639015030982262860) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 6051225691885624573972) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 747678907372978196) (lf 286739)) (node (lf 55528357404677) (lf 1035922479140667416) (lf 55528357404677) (lf 55528357404677)) (node (lf 1441187619047604256) (lf 9150566939844758159404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909249589412) (lf 1008926169741606998) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155211) (lf 3457383) (lf 999900282413105174) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1117009263874179096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113263053914246) (lf 864791189785149494) (lf 113263053914246) (lf 113263053914246)) (node (lf 110621361578709332567638062) (lf 666609718516678668) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5570207763) (lf 139647037456408) (lf 1071957877390688292) (lf 5570207763)) (node (lf 16174817457) (lf 12214403126) (lf 16174817457) (lf 16174817457)) (node (lf 16040714439) (lf 9150503897146556252218) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 7231844327605877866504) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073868947) (lf 981890281211904064) (lf 1071967774337515594) (lf 120409073868947)) (node (lf 12953526453) (lf 136354072559706) (lf 12953526453) (lf 12953526453)) (node (lf 122060489244826) (lf 125351037157448) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162391) (lf 6493929530858903093260) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3490121) (lf 909828289731313684) (lf 1597587)) (node (lf 8412526040113556504708) (lf 864791188308672536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570601027) (lf 837768491569725492) (lf 5570601027) (lf 5570601027)) (node (lf 16040911015) (lf 1117021358502264918) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7305676349792728727578) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 1080987063388209176) (lf 11611234469) (lf 11611234469)) (node (lf 99739700883462732043010058) (lf 954863182332723254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762366017742) (lf 104461457031230) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801122323) (lf 13691347020) (lf 7231979452087373643814) (lf 46732801122323)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 105558888218688) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 747672310303211528) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 1035940073541779532) (lf 909835981749305414) (lf 6375858207)) (node (lf 105015911276699) (lf 139653412798566) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 1035953265466703944) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 747674509326467084) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 6125012669280108625942) (lf 11074084997)) (node (lf 11208532105) (lf 1116994970222805016) (lf 11208532105) (lf 11208532105)) (node (lf 46734412128323) (lf 9150503893848021368884) (lf 46734412128323) (lf 46734412128323)) (node (lf 2040039) (lf 9372063002007264231514) (lf 2040039) (lf 2040039))) (node (node (lf 1302667) (lf 3391869) (lf 6272640670563140157472) (lf 1302667)) (node (lf 7449468967) (lf 100067101294636) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226456714) (lf 8486511180285328752694) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958563) (lf 6272559592575707807752) (lf 958563) (lf 958563))) (node (node (lf 30238247673875) (lf 17046757502) (lf 7453376411968333201450) (lf 30238247673875)) (node (lf 828761849185206420) (lf 14630469704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531287650685190164) (lf 8486529200181396406336) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260675) (lf 999900281473581064) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516225552) (lf 1035953267949748324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211743) (lf 7084387488397454164012) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818512) (lf 8412670172889455689804) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 891789697402585100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3277151) (lf 7305649325995941199894) (lf 1368199)) (node (lf 1450121) (lf 123151745351704) (lf 1450121) (lf 1450121)) (node (lf 1026932878448541828) (lf 9150593965840568942644) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857655943338) (lf 8855491123045232099428) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473609) (lf 9060401163) (lf 1071957877122252832) (lf 3288473609)) (node (lf 62126769446957) (lf 102266661453876) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758922892) (lf 864793388808405050) (lf 13758922892) (lf 13758922892)) (node (lf 991349) (lf 828744803935240200) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 100064618414134) (lf 891817192172601406) (lf 18143619768341)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1835220) (lf 1035940071326974024) (lf 1835220) (lf 1835220)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 3422871587) (lf 13690830872) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309471) (lf 7822338316140471222316) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 1026937269984608340) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 7305604288900155785236) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7231889370199221420052) (lf 1106053)) (node (lf 10773348927598900822020) (lf 98960878764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575585) (lf 9371954890327439704108) (lf 12953575585) (lf 12953575585)) (node (lf 56631493189671) (lf 1117012562409111638) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155085) (lf 3457387) (lf 7453367393773962166294) (lf 1155085)) (node (lf 1417261) (lf 126450683002904) (lf 1417261) (lf 1417261)) (node (lf 1035941177349128326) (lf 8855301946572114755638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735787) (lf 792716005641420822) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 12080701492) (lf 999889283538616356) (lf 10134659219)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 9371900854828492554298) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144050661371723958) (lf 8191075019440519381000) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 981886983751221386) (lf 9060401224) (lf 7305793463174249873470) (lf 981886983751221386)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 136347495612488) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7453160222693544607756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7305766418486741418004) (lf 872488965)) (node (lf 56628540203047) (lf 1026920777309929496) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 9371810779537410097204) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 1144050653250650198) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3506547) (lf 882806692369694746) (lf 385041)) (node (lf 11879686285) (lf 1080989262411497496) (lf 11879686285) (lf 11879686285)) (node (lf 113813212455107) (lf 9371900852629469298742) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762097385646) (lf 5534653800828964536328) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10182836929063844724740) (lf 14630871130) (lf 999890383050244134) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 12885606464) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 1144019866924679232) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 7453250292487068925960) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966595743) (lf 126452897726550) (lf 999910174259544138) (lf 14966595743)) (node (lf 1581243) (lf 136355548954736) (lf 1581243) (lf 1581243)) (node (lf 140202833862863) (lf 1144039658134208584) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7010456384819777716246) (lf 13221601413)) (node (lf 1450151) (lf 954868679756480536) (lf 1450151) (lf 1450151)) (node (lf 55531042086981) (lf 8855392017465150701620) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 9150612004428334268512) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433735) (lf 3506557) (lf 828755800662294560) (lf 1433735)) (node (lf 12819243183) (lf 112161729380396) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 8634103147273783115830) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 94567060389932) (lf 882806693846089776) (lf 47832447000599)) (node (lf 30239992635415) (lf 15704342600) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 9371972915721065496640) (lf 14295802005) (lf 14295802005)) (node (lf 3416479) (lf 7453340364479616499720) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454609) (lf 1117019160485757030) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823216705591) (lf 864785691287486508) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 1008918473160179788) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 6124994653782087483412) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 747680006884605974) (lf 40133852274697)) (node (lf 32438747504683) (lf 131948912115736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630279) (lf 9150620987438333214772) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 9372026978707803340900) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 94567060045848) (lf 8191246169420499304480) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 116560312827956) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 918836583665827898) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7453160220494521352200) (lf 2023543) (lf 2023543))) (node (node (lf 1261025489527685128) (lf 1008906381149601846) (lf 1071961177267748926) (lf 1261025489527685128)) (node (lf 135801968320663) (lf 139652204838996) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644833492) (lf 1144026463994478664) (lf 16644833492) (lf 16644833492)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 15033171992) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833775) (lf 9150503889449974857772) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 8634103163766457532500) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 828750302298767380) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 6493992585651732906004) (lf 286725)) (node (lf 12013887651) (lf 16643981336) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751483038) (lf 8634031084182186917932) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 55531981545509) (lf 8855473099850629562452) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9731907717) (lf 3424613) (lf 7305703369191469744150) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 1008918473160097816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687899719) (lf 8043618185729653817398) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574799) (lf 9372063008604333998182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879456905) (lf 119855827861528) (lf 828755800930730020) (lf 11879456905)) (node (lf 132504104607919) (lf 126455917625396) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989319) (lf 1026922976333332538) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7010456377123196321800) (lf 8523800679) (lf 8523800679))) (node (node (lf 10404224882845061103626) (lf 102263641784378) (lf 1071964475802632260) (lf 10404224882845061103626)) (node (lf 9076653869361651826838) (lf 16107044950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 1035944469373550664) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3260743) (lf 828759098391920660) (lf 1204359)) (node (lf 12148121765) (lf 1008905279020367896) (lf 12148121765) (lf 12148121765)) (node (lf 12953526433) (lf 9150620983040286703660) (lf 12953526433) (lf 12953526433)) (node (lf 13208400242012121219110) (lf 1144037459110920278) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 909809593470238742) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 1008926169741606936) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1477224663142154308) (lf 1026920777310076982) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 140203907735727) (lf 855771897982861344) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 12482723851) (lf 855785095410728998) (lf 12013723795)) (node (lf 12282405043) (lf 105565599039546) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 9150611983537613340730) (lf 62128917192721) (lf 62128917192721)) (node (lf 25233924212) (lf 7231862342004387381256) (lf 25233924212) (lf 25233924212))) (node (node (lf 4228128799) (lf 125353386082376) (lf 8191246185913173721150) (lf 4228128799)) (node (lf 1414164371814563866) (lf 128658162139236) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701855) (lf 1053962166686400584) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 828750301761896460) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 7453376399873705295892) (lf 2483134469)) (node (lf 12282290339) (lf 864793387331960856) (lf 12282290339) (lf 12282290339)) (node (lf 14161600707) (lf 1008905279020531764) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 8486529214475047567450) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 3449251) (lf 8191210137324945391642) (lf 647215)) (node (lf 3288719399) (lf 1117019159478976536) (lf 3288719399) (lf 3288719399)) (node (lf 129207314784459) (lf 1116992771199778870) (lf 129207314784459) (lf 129207314784459)) (node (lf 202317723713584) (lf 6493884492663606050824) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117110136283269) (lf 15435874315) (lf 999900283755282474) (lf 117110136283269)) (node (lf 12416622771) (lf 128655746220096) (lf 12416622771) (lf 12416622771)) (node (lf 14698569875) (lf 9371900858127027437632) (lf 14698569875) (lf 14698569875)) (node (lf 140204243140798) (lf 7305703361494888349704) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14966579351) (lf 1008926172627337306) (lf 14966579351) (lf 14966579351)) (node (lf 1482925) (lf 8264952087519248678956) (lf 1482925) (lf 1482925)) (node (lf 1008928926708908190) (lf 1080992560946430024) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 891813890684928012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3391835) (lf 7010483406417541988374) (lf 1105927)) (node (lf 11879620745) (lf 1080969471201902616) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182403) (lf 1144013269855027252) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 9371999954911015813216) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7600842271574581133446) (lf 3441023) (lf 8191147090228696973344) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 1495237412451287052) (lf 9150620988537844842550) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279781031942) (lf 98965106786356) (lf 7231979457584931782704) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 13690912844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 9150639008433912496192) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7453376393276635529224) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079184) (lf 1144050654123114616) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405495) (lf 918828887084433452) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806339) (lf 9150611993433217990732) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7305586274501646270484) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 738671708118220820) (lf 155659)) (node (lf 55528357404707) (lf 94563771711512) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356162593) (lf 1080958476085805100) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245796859940) (lf 9371999948313946046548) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 221195) (lf 3359079) (lf 891813891356016662) (lf 221195)) (node (lf 129204361715875) (lf 1026937269984591896) (lf 129204361715875) (lf 129204361715875)) (node (lf 98531217785703672605851654) (lf 864791188845625398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 666607519493423112) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 126452897726488) (lf 891813892295540772) (lf 1543675923)) (node (lf 106114751766673) (lf 139650057355316) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 7822338323837052616762) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 6125039683181291503624) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 105557948628999) (lf 1071965575314260038) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 125358956118106) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1144030862041055304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3408201) (lf 855785094202769428) (lf 1335435)) (node (lf 15369412773) (lf 1116991671687872536) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 819754093060210740) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 1144039658134208598) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552835717) (lf 3457393) (lf 828752501724708890) (lf 112711552835717)) (node (lf 97318390292645) (lf 1144034160575987736) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8412634131997808754742) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 855780694075883568) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 589835) (lf 101166210482214) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 9372062984415078187066) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 112159246434380) (lf 891820483728162884) (lf 6375596059)) (node (lf 12550824107) (lf 128658296356966) (lf 12550824107) (lf 12550824107)) (node (lf 105784551419033653416149022) (lf 1035951066443415624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 6272640659568023879692) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 999880487445594132) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 1026922976333217816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 7822338320538517733428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892581) (lf 9150639022727563657306) (lf 1892581) (lf 1892581))) (node (node (lf 1302673) (lf 3187075) (lf 828752502127362080) (lf 1302673)) (node (lf 4228243499) (lf 1144046255204073496) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 8486484158687564480566) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 5903624711100845686792) (lf 16175194289) (lf 16175194289))) (node (node (lf 954862087049461892) (lf 16644104312) (lf 855777393057972266) (lf 954862087049461892)) (node (lf 12416622741) (lf 13690830920) (lf 12416622741) (lf 12416622741)) (node (lf 1531287650685304900) (lf 8412724209487914467392) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3187075) (lf 891813890416492552) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 1035951066443415559) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356244527) (lf 7822239236948668891180) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144036915530023070) (lf 1144046255204073544) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162411) (lf 1071957875780075532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3162463) (lf 6272631657866327261206) (lf 581639)) (node (lf 1351817) (lf 116553870278680) (lf 1351817) (lf 1351817)) (node (lf 125908377182341) (lf 8412724202890844700724) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207851638955) (lf 8855473108646722584676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 9059893259) (lf 909828290536620064) (lf 3288473613)) (node (lf 35737416622125) (lf 136350985551916) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713499443340) (lf 9372062982216054931510) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763))) (node (node (lf 100065692762246) (lf 1008905281906409524) (lf 891809488611885104) (lf 100065692762246)) (node (lf 101717107859607) (lf 14227783764) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 981896874993221704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 909801896888844296) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 12482723864) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117047) (lf 1026915279751938092) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913024035) (lf 9150666036628746534988) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 6125012668180596998164) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8781397857995132813332) (lf 548883)) (node (lf 55528894275589) (lf 1080958476085461016) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926222913568) (lf 9371927868729675431980) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1026940568519524438) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3359083) (lf 1071957876451164182) (lf 1269899)) (node (lf 8633913991695816810634) (lf 119852807929880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177349128326) (lf 8265006136212335362102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110621361578709332299202606) (lf 792710508083281932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 11543830572) (lf 7231979450987862016036) (lf 1812127763)) (node (lf 16174686353) (lf 112162400469046) (lf 16174686353) (lf 16174686353)) (node (lf 16040845519) (lf 8412670162993851039802) (lf 16040845519) (lf 16040845519)) (node (lf 17114783975) (lf 7305631303900850290696) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 112159246352456) (lf 122058139484240) (lf 837756402512576650)) (node (lf 16711622837) (lf 139652607492186) (lf 16711622837) (lf 16711622837)) (node (lf 122060489179290) (lf 126450683002952) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211543) (lf 828744804203675660) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3162443) (lf 101165002522644) (lf 1597603)) (node (lf 1368103) (lf 100060390408216) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 9150422829054728552500) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 1144042956669141078) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401546) (lf 3391859) (lf 8191120065332397817882) (lf 918828891648401546)) (node (lf 95119232770189) (lf 1144037459110920216) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 8412670160794827784246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762366017710) (lf 999903578733396030) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29138736029701) (lf 14228217940) (lf 7305793449980110340134) (lf 29138736029701)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 1008911876090298432) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 6494019600652427411464) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829787) (lf 1080976070084001868) (lf 8191264204709729747014) (lf 10805829787)) (node (lf 105015911211163) (lf 131957099724906) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195727) (lf 1053967664244621384) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293473) (lf 8781397853597086302220) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 6272586621870053474326) (lf 13221568645)) (node (lf 1368229) (lf 1144016568389681176) (lf 1368229) (lf 1368229)) (node (lf 46734412161093) (lf 954862082821095476) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974501) (lf 8486529217773582450784) (lf 1974501) (lf 1974501))) (node (node (lf 1433739) (lf 3416479) (lf 828753601639006240) (lf 1433739)) (node (lf 7449600047) (lf 102266124582956) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 8634085132875273601078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958547) (lf 6493920521460625080328) (lf 958547) (lf 958547))) (node (node (lf 47830433718291) (lf 94562832187399) (lf 891806190077001770) (lf 47830433718291)) (node (lf 1499191) (lf 15033172040) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 8634103152771341254720) (lf 14295916741) (lf 14295916741)) (node (lf 3293443) (lf 1071957875511640072) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919787536) (lf 1117018060974129252) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823350956087) (lf 837764093523214380) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 8486457149184428113996) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309867) (lf 8781541968785162420236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3318163) (lf 738672807629848598) (lf 1630343)) (node (lf 1515657) (lf 125351037042712) (lf 1515657) (lf 1515657)) (node (lf 1026937276495052932) (lf 9371954894725486215220) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207784521898) (lf 9150639028225121796196) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957257) (lf 136348502523915) (lf 7305793446681575456800) (lf 5435957257)) (node (lf 62126769446929) (lf 105565196386356) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 8412580091001303466042) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 7010438362724686807048) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 100064618528822) (lf 909831590682116158) (lf 13745439023113)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (node (lf 16644833492) (lf 1053954470104891464) (lf 16644833492) (lf 16644833492)) (node (lf 3195149) (lf 5903624713299868942348) (lf 3195149) (lf 3195149))) (node (node (lf 6644097059) (lf 14227767320) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866551) (lf 8412634126500250615852) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 1080980466318360660) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 693635711844433940) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7305676346494193844244) (lf 1138821)) (node (lf 11611185315) (lf 918833285130780696) (lf 11611185315) (lf 11611185315)) (node (lf 106115691389105) (lf 8855464070661142249516) (lf 106115691389105) (lf 106115691389105)) (node (lf 65428391780423) (lf 1026943867054456918) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42334217707533) (lf 3162479) (lf 882787995705966614) (lf 42334217707533)) (node (lf 26941055131685) (lf 128649974693912) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453701) (lf 9150449851752004452406) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 101165137043478) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 12080021515) (lf 828755801064947750) (lf 10403094675)) (node (lf 3691421747) (lf 128655075131446) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1144016568389910586) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 6125057697579801018376) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 5771952139) (lf 7453367415764194721854) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 139646433149000) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 675616915288408076) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 855765298430066708) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1035927976698888216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 918833285130944564) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8412724223781565628506) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253963) (lf 3252619) (lf 891813891624452122) (lf 253963)) (node (lf 11611185293) (lf 1117018059967332376) (lf 11611185293) (lf 11611185293)) (node (lf 120410416455883) (lf 981884780365398070) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372022478413690945710) (lf 5903588682303826657288) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981044251920580612) (lf 15033524320) (lf 828759099868315690) (lf 10182981044251920580612)) (node (lf 1387172460461703204) (lf 119859653066816) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698586323) (lf 7822338327135587500096) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 765686708812726280) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579287) (lf 131950455947350) (lf 10671579287) (lf 10671579287)) (node (lf 1532085) (lf 139654083887216) (lf 1532085) (lf 1532085)) (node (lf 140202833862815) (lf 1053968763756265544) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227941) (lf 765688907835981836) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 6125039690877872898070) (lf 11074183301)) (node (lf 12416508041) (lf 105558888153112) (lf 12416508041) (lf 12416508041)) (node (lf 97926090784102505085681668) (lf 9150539922645040398388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 9371972933313251541088) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 3539325) (lf 828759099197227040) (lf 1695879)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921869) (lf 8855464076158700388406) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 47832447049751) (lf 1008900883859898412) (lf 891813893100847152) (lf 47832447049751)) (node (lf 34638307581975) (lf 16107044936) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112082825364) (lf 8634112159970596012096) (lf 117112082825364) (lf 117112082825364)) (node (lf 3449251) (lf 855758701360300040) (lf 3449251) (lf 3449251))) (node (node (lf 105563922088080) (lf 1117019160754192486) (lf 105563922088080) (lf 105563922088080)) (node (lf 96111964126363120197550110) (lf 7527136367765052981292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313184) (lf 1117004865827684428) (lf 15101313184) (lf 15101313184)) (node (lf 3211569) (lf 6272568606372032331796) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 6494019608349008805910) (lf 9739988966106397196292)) (node (lf 32438613270563) (lf 136347495497752) (lf 32438613270563) (lf 32438613270563)) (node (lf 47833655337027) (lf 9150639001836842729524) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574827) (lf 9372063007504822370404) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 9060286488) (lf 909815091028377632) (lf 9731940489)) (node (lf 11879702701) (lf 12080300084) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 954865381221662778) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 675614716265152520) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261025489527668744) (lf 1035927978913873974) (lf 891820490707484740) (lf 1261025489527668744)) (node (lf 7010591510958326464662) (lf 14630469718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 116554004594760) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 15301640216) (lf 15235063971) (lf 15235063971)) (node (lf 140200551833759) (lf 9371864818334892130348) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442819) (lf 8855464092651374805076) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 7231844334202947633172) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p38277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15862b091dea50b4a141205327a64e032245bc8d7116e1b9296ec0a325ba1f2a995c06926554cbe3b687e0a65b03cc042c06901094cae020807ea65301a493c52c18ba614ba94dc069258221dc3e5823f002a001c94d52c180d21dc43ce92c0a56f4adc12153278f0e201e45188068f9303243e481d6a547006c06492a30ea11f5e43b87d6a64b07141c05323823a4c8603981c702d9207645f881c9057202c415531f90ee1eaa96ad2d501911e0e3c180c8a3df032429791ef0f014c7601f806901e602043c7813ca6374bbc0e8531980d203ac0518081262f1db43bc4283873e0a0a98ac5390b3e161a989c2dd080d4c460488282a61f0f44208530d91ca1fee46b87faa6171e643d947d591461f52984c84f10161dfa983c7d725bb21dc3be42bb812a040c15d92dc9023231440847598eb2213a982c8770ead1c8e39188d58e5a230c46b88d4a53b4a740ea525791ca219e46b88668ff3495c3fc48c5918e23123c4c78901914c0e431888111d5214e46b8852a4330c841a047cf8f9e486417c525d882249743fc530186420cfe37d833ea5ff1c242d18736a5fb070420552fb8dea1bfc39152f982024ac23c7c78f11a21daa939d27318294b4607f92d0a4ef033c06a9276a5ef04140ef52f5850a4bce06492a30fa14bc646787ce8f8f22fc3e352ef8f661db645f876ca5cf01b497352ed80d6032495c8166a5d7238c3fc52e980a621ba973c03f00fd1dde4688776a4fb49f417d51df8dca1cb48ef88b4a5cb499439b51e58dea4792971d1d111054b86305928f8dca4a3c44152dfa412182a96ec05b01614b6e46887d0a56f4adc3e352c580da4b1296cc1a325af032405292d58f02233c3ba52d381de0a9417d52d1812a014405852b395d22c1c1098ba48f8719fc5da475b90561d66064875b0f151d3e3e187cb0e9e1d643b4882925654b3e3c280c8a5674acc04152cd8192123c3c292cb917e2092964c1c500e60db40b852c78f9621dc41452c583e60902961c0e7005a05b2960c07f000a058295fc0a305f24af63bb92bb91a21f7a95ad2b501911e6645f8798a5731e6495bc8bf0f094ad63c3921302c11f963ac87e4a567002424752b1812a49da3cac8cf0f294abe035804101e605e493cc07f019249e43b452ad91461ea2955c8210f5d4a5e94b87c2a55306ac0b052a7919e1f0a3d2c8d10f494a9628785ce9043233c41052a391a21e0a950c423080d4a7e3d781d2a51b4a343c4529d81921f2693c87ae8337025c0cd479b8f36228c3e4529b82c201fc94cc795252f233c3b4529583a204f4949c7b1252323443c7528f91c622d2941c0992505480604d9200a51b08fc945c7590f954a262f2866324c7498c44b528791ca226646b8898a50b1f2c06487590f114a0e1718296833f025c0cf528183e608fa0cfc125033d49fe17c927d819249ee3ee9279919e1e0293bc059016149d606780d1081522be36387618ec222ba3b3c6ff0ece1cd2939c5ab182149c69328734a3a7025c0cf44058dfe474a201c40501c2100a3fbc6a30e891d963b287f6a49f493c3fc42038406081437948e1a4c217523b3c8e10ece230439051e5a4ca4792937c7010e41479637f87368ebb230c3ae88d523c9490692087f8a4db230c3f4c8d70fd11d7e462875f1022104246cc8d923c949ae37c85330aa149a638684870ad5499e0e4840701ca1732932c8e124c71d9c469c8d30e594986923887aa4bf481401c525d8ece203292dc70b0e6d49660e78412a4af1d9c4068412a4ab20343f8c8e30fe1215642a875f24a7236439647eb8fd6104c3af8810a4a32384927c8e30fcd49361a092078e5a481c3f5524b8826492640792478eba235439651bb8d06121c8dd524582ba0d9a45cc8b90dc9490e46388548f3f1c4c3a247638ec61e7a432c8e310c9490647188c0a47f1d7c3fa8366a47b1b9443488c7117148ee2b5885110bb238c42e5239a46e1bca18cc8c70fd50c1e18c830701cd48de01980350c0548d6388815d0ad948ce1718292a4630b8414a522f88d213aa916c4c709d548ae39986c511c2238c4545229918a231c43e43658e160f5c1b252278df214cc2a75225804200d4239522383f60ad41495221869a04840a451e9888a47a290fc09b0a1a111426c521d823a052290dc7c32433233c3ee5217819e034c2e34803919e200a90ac0d301c6078224ac0770929484e451879aa423125c907c62d0c6e1bca906c0d901be00e2905c6f70c1e48263968887240f231c46c520583fa07fc379520380ee143424a52018a1e13622bec72b0af947fe08281b903bd47f628b80e6a3f7048c2a451f9837a171a8fbc4f90a5921be082808980e202220f4c8cf10dd078e0f480cf03c547d607081e4a3e7042418d51f18a5220848f7c8cf108947b638987170cb947ae16f86bca3d3026c28684d08b9301dc21e84968b8b172407185c4a3cf1cb420888d511ae203a8f2c6f50e59478e25991e18b0a1cb443291df91c6234a8eec2e5052d476e1008292a3b31bd4391860b23af230c442c8d71109475639687db1162236a2c4c4b30b11474e39187351182474647188e08e4b1bd43818724a39f1bd43828724a39b15042a18038a3970bd436651c9864a0f341d151c784020b8412751c58b3e470e29c8584a38314748df47218dea1c826f0c51f0a4637828dfc487094d) (ReplayFast.packedGroup 6 0x74a9ebc43d27ab144c24a53d38e824f029c7c2a3271d4f169e2813ca7a30c841d153cf89c602923ffc7ff10da16129e6d2eb11a54f2e21e8494a79300dc23a53c78e5615e29e2c7950f194f0e2b38166a53f220494f533f91024cfa9e0c2eb0d794efe20583bd08111a5643b8694a7574eac20053bd81ea4eee150803d01454ee611f828706ae0e7420053b7838a05c29dac1870f520a1a9d9c39d030d4ec69028234a75f1db404153ad8a2a17229d5c2eb0e854ea6218848ea74f04740b953a5808a028a9d1c8450a514e863a082eb08114e7e904860ca73b184c23b539b90c61b929ccc8650b094e5e1ce840d08014e563b68084a7271db403f5391834600fc98d52bf8c2610f423b47cf85420b1404892bf000e1f3a9c7c04703de4dce051930705094d96048829f03de1f3a9afc81508254d5e22184410de54d4614e80b0a69306bc440534780fe4a6495452bb80b64aea9a1c1bb03bd4ce63f887e6a66f21fc2ea5331858e4c760778047054a4afa98cc84311794b6608e816c870f1f1c11f437f86fe1bac1c352c7a58e123a3c0c0fd0f011f3e16287cea57f023495f5281811a4a02960c08d26c94a160369284a56f01b495b52af81da4b62908c0772421238e07e935e91bf14049ab474f80de1d3a46ec1a5255d0a0e048828291b703dc9a848d789fa4b02468c093266d233e1699348918f044498e48bf811a4c6245cc1a526e522c60d29338914f13ec9a148a5811a4d1a041c069010501fe034807e810301a4040460d8dee18320c3c08f030d08fe036823e814f0234053428581220a120c4c08f0311063e047818e891f01bc24740a3811a028a25bc093096d1236037848c892701bc249449180de12420c5c08f031509160368244848701b4121416780d6059a0b1c06b02c50596035816482c301ac0b044b5812612d225cc0930971029604680a48153023405448a38a4213921a1c6fb06850d0637d8340868b1bec1a245558df215522a9c6f90aa5154637c8550850f024414344bb812612ea393c6f50e4d153e37c854e831b023c0c6460f8dee183a304c6f70c11182e37b860a913f231c45c4893918e224a430c8c710c120c646388308feb231c3fa4887918e221a41fc8d7107d1d4e45f87528f7f22fc3df4791917e1e42440c8cf26611d36467874c906f233c44f4817919e20da40ac8171029200640b88008fdf205c3f747a1902e1e8243fc88110fd21b6440886c90c72204431485991022162421c881108520d64408834913b22c444e489591622252420c8b1108120ce4588832911322c4444475791c61d5a44bc8e3112d223e471888e9017202c4534879901621e2427c80b109d207e405881e90ef21dc45247c190ee1f0243ac8a310e91ed645187b48ea323443a8481b91a2206a3dec8d10f791cb646f872c917b237439648bb91b61cb2372c8bd0dc922d645d86e48eaf22d4372401b8eae006a3aac75500351d4e3a9801a8ea31d4400d474d8e9a006a98dc0f300d24c6a9c6c39f035a0b3c1ef535580da4d52954c11700d64aa29c4c1a32711486637d9218a46302649185233813248ca910c05f2441488e04c922289a3026c26840b9812a02e205ac0950169134e04d84d289af026c26b424f80ea093a14dc09905350a4e04c8292852b026414a429781320a5a8edc09923b50a6604c829882e701cc0b940b3812a02ca058c095016102de04a80b682db01cc0b64199812e06620cbc097032d067604b819c893301dc24c449b80ee126a901c44524054e2e02b886ea38f01d48e347cf8f9e0a1298dd31b00fd4e260478111030d4e1e2ff8038a70b04740b7c07302dd1f6e45887daa7070d3c0a452e781ea4b9a9c0c09526f602c29bfc1b902e301cc0b852bb8202025415f80b082d701cc0dc816a8fa34aec3e8537b878a077a9b4c61308e91e069b484fd0ba61e0446787af108a075c17a852c892f009c01a8496a64f023c9bd45a98b5616a499383e4a6fb06f42ee81e0893b01dc24e537b831e1ea414353798e5615ea9bbc5dd037a173298fd2150b994b762ee81e28fab1a743a447a98faa1ea2404c87710111f2e98f87ca907b202c41e47a3919e1e8a940c2c701de4a0415092dca6eb023407782a5008e028a982c01b260a1f2a9b9c10f02ea05829b8c03508f14dbe0dc80e6a5e74bcc14351dd813247729b6c2e50d7d49ee2d7870924e1032606486c324f54dae2c191de848301b4120536981fa13f406447878f0e03229b3c53923c54d9696a80a6964f2c441eb8b26a6c70c0c0735361860a039a3c9c8a30f254d7e251935d8d8614aa9adc09125d94d664108768a6af01a4049875b26814c2e98581d6a66f10dc99b52b7a56e03229aac2cd250120e6468883889ab026c26a534f80d203243c088cf0ed2020c003928486230c4407352b982120782412c0c92572058a3c2c0c90f021e1446788bf0ed220949a7848ca6a70ddc20544d9813613629a8c4a50a514d260d6808f26914d3e0048082a69b103c59c534b86be4a6a9a4c11706be4bb299ed33d09b14d1e01e80a6a68b0974368534189f201a421b9340a68701a49a0c4a3091d4cfe422852aa67b00ac073528da51a03223c5c78b01914cee0648781119e1da4041533980d205e40b153378cc212ea8f7c5d323dd4cd63b68848a6670e848ef53318f02032293dd27b05f9)) (q (ReplayFast.packedGroup 6 0x14c4a9c808b12be256c4ac89610df2027e29088e0811724dca9c809f0df2022c45e887f0baa148449a409f8df21c44192809b0132269404f80a113a249a442f88b70bc617ac4e693dd13a5028604d80950062007c3269544813f269437c89b108ae5462045c08b0cb626da045c0d9012a022c018801f0132025c24a8473013e196c4d5409f88ae1474864909f22a646bc7e981ab022e01ac13e827f08fe120c050809f2545258632d896092f349842ec485590aa49aa435c6f529ba21ac4bc50af9f460a8c8575551a3a21cd2aa7c3dd2955553622e8608aa971b94aa4c8590a9d551ea8888c2872b0e541e2891aaa8b11dc27955438c16550644487ecaa7f08ac1605061863e0d021cac929084e0e541cc89530dea546c04d809912462484830828112924f744a282132a79418647d802d003e052404c90612a823f7a830c8fb0196007c04c953f20c255060ae893aaa7f05d40bd80891de154f69039300aa77230c3f49300aa73026c04a84f0aa6f026c04b85b90b2d54d62598584aa5f026c04b952ea48b23ec4908139126d45363889244a2430a04259914d21060d7c8905533868254c63f7885aaa5f14fc2cc552d8c561bcaa95c8bb2a531d843625527913a1ff2457c8af1175549645d88890c111b2645d87610d91548e04d809927f554862f2860aa47f48fc473551f8642493299cc705064a0d0499c8366aa3b0f34925551b805a03540b95473a8e6494aa8cc8550a9d545e34e86d0aa2b17848ef55138db21b7c2b555118df6491aa87c2812a1b234c97583a2aa17081c10486f2aa1347142cf886790ce21ec2ec550780da07b43a655058a0a10dc3108492aa0718842485501822e2092a7fc0930a062202a7ec1ed043153ee08182b3016953e60e083b7032d53de3838734a9eb0424a79c1bb01cd53c608494ef837a039aa76d037094a40c2a75c515093553a616c82af29cf07ec14954cb8376532aa72d0ed22be45d4a71c1bb05ba108c2004489822e06ac0358783259e4bb43a887c709120912a70c055011126ce30791d70e41269e2f2860c932f269c4cb845b1365269e22e8457134d537e26f84dd1f09537637a88d5239d536e17a91e6a9b31d844645439a872123292bd2570b0d1e3e09e878f0101535e0808f8aa02f0b1c1659016a9ab00f426f80a4a9a7160425a54d1854253427d7c2c5058e3ebaa68c0a3260e4c42a67d2ad0ef60292a66c1ab022e061aa65c2dd080153269c98778a98f026417180e6a98b03d403f54c3821e045c7ba54c18256474aa5fc7510ed552f64078412904b01ac41254bb80c600e2a5cc71b0de51f4616282f90fa24c42a5bc2c503de0a7c14254b5a57a0beaa59c6c305f952c60df812502e552662869498a95f07041db82e3080152b61db9232a9570a0433f9150a953474439954a78bc6182aa52c6272947223c44154a18bc61d5a970c5e325c1527e43f88ea82a3047c0cb414d82a200840a6549d8cfe1cd2a4dc6fb11a55266222849ca92f1824443889aa92b21542aa447b8df622ea238c471004a11eaa49c8bb0ec21b32a48c05d09d210fc239548f863e52363f7833e89cf4c64273485390a6221430486df0a9d522e29f855e8553023404882a8a91311a42af5487863e0f5c1b35485917622743335483864e0d52a40c4690c2951fe37f947d8dea1c8aa3dc5f50ce151e62638592a8ef214c2d1947590f61752a39d2430aa151c61718406a8df17e42fb8038a8db14fc2c9431186020c42a35c6a701cd51a60e585de85530bd4154546788a213aaa32c3b528c704ac0cb54618796104aa2fc28d0ce50ea637d88d306424bac1d4486b8e061c8a420c84110d5517619083a8a8b71bdc469545983f60a52a2bc869118a1c82a2ac5110d714bf617183b725f9514e036882925964a2ca28d2cf00220902a27c0930a0a2202a26c0950202039aa25c6272893225445a544780ba02ca1f2c39f07c9511626a84d9087e13d2a21c777104551062479359010550fe2fd8670a87b0b24207878910120f7aa1dc0430942123ca1cd359010150de02880b282d704940b55435812e16f42dc80e7004e0662a19c1bf024a065aa18c1b106be0582a17c11f285b06dc0cb5373859a07cc9b9542b81e2012427180a6a853065c0cd812d0b25509e9828240a51b023c03682d3035a4a32a12c1b9270f108c0f351bd838a05b28dbc601270d46d62bf85c68c87190c27e85072369190e8de84fb236d18f631e86430de5508e30186f2a843108c0ef541f8852507608481dea8370b7418d54198e321d0a224c449088e1bca979c091059e0e7c9795417a5b60a1a94bd297048150561af810f26aa1e6c0b05413a6ae11caa08c6a50e85503e29a8584a81b07b4995940ba52e08fa8cac4ff09f646548c486330939502627e8880a80f040c958540580e607140735403807a1294271808128034c5c05253ff8d5a1d0a9fec2bd01614fee34e8674a7730b340f9809100da4b3c3c487c70fae4ee2184c30925a14dbe039936ea7f303ac01e807ea7ef0b4496753f5839210029f9c39f035a061a8fec1c923f94fc635e86bb27df17ec33b53ed886212329f5c69f01cd202e40587cca7d305b49f3c03509294f960e980a50eee1ec29f1d35708ed4f4e28b93d2a7c3144c24e51fd85d647f29efc51309354f762fa8676a7b71e443bc53d9a5de) (q (ReplayFast.packedGroup 6 0x69494241f583ee07d43ab440580e201d476980731d963a3c03388f5138210e420282d306be4b3c97692cb002e046408d84930c46187476d440580e23b9c74784048873188416a92cf2596124c00b843b08724bb41b1835d1db71c843ab88c0880b3b6c2028741138956ce2e888feab631c9c48955af8e4e12b441a88caab5b0b1c03387830f1255fc3a8928b0c46187408c811b047e1d5c0aa88c10e42244a957c08f255d56ae013801d270556a641c87c4a6970b4c9a555a78e822452807c26d201d5626139902ca15306948545547a11a05e48755503a31654062509182a73b00ac00e939ca7b71b8c36e856aa19301dc039906b02ee400276ec5e10c1126d62638670935f01d403b80711e660b541698f6d0e823d6a4ccc1ed2afd264637f8722930b10dc25a497f835654024bac2730da1259e37a88d591aa1c9a4a0c8c30fd20cfa499c9af090e26d248ed5470e4d245e1e183c5129e247448b89330e4e11a44618941110a240e109860e91ff0e342bd47eb814a4f6c09f45d791ea20921c6c0db019a01c42eb897f0e560e343f581e711fe128c24f8f4d0aba260443e8651113d23fe395890321911fae03b8071005600743f58f4f2b1256923f5c07100560074251849f1db91d6ead28f4e871b23fc394872b12fe036c066807500e6079c4c081310eb60e341bf838507960cbc4c289911332259c3f592188eb7036c4bf80cd03ce1cac2eb807700ea01cc038806711e626644ba90ed21ae3c4c83290f309f60d7c07b815902ba43a49d090f505aa1d6ca8154418032001ca20497f92fe43242eb559780860204230881b0ed556162f18608a193196c43e88fe9dbb56247a649ad80ee26b44dcc4a3094a41024d6c07700e2267676f849f1db9260603980712b2d25fe039872b00ea25fc1bf83cb071a56142eb80df01b617344c0899d12ce26b437d870925c92606864807109463d524bfc72b0bae15d44bf892d0946129403b8073211e45fc0bb855d206525fe4bf89752b4e26724bfc72b0bae01dc03889b90a4656a4ad389810ca225fc2438f4eab4f0574ad355a98cb626faad3c72b00e601c477a49b992fa26e4039807102ba3bd20aac15902aa4a8aad2c4a3094a45faad1c4a3231921f64848523122108f69958769047a22021c6c715071a21f2a1dc4312875568649194a6ab3f4cbc17d559d9036117aacdc70724571a0c91555978f36565c76c807300e256660ba8ef4ab2f01cc3cd80711e255656013801d02951e6e3cd817902f63f8a3cdcffd02ee41920b3c2450f36059aac9ceff02ea3b8aac8c1772125563e0bc90f2ab1b036c06681e0ab170e640f353379eaa42540bb90388baf1cac2eb80df01b617348cb50c980ee46324d4c737266e23aa4d1c411102a23b22ebc72b0bad26863f483409333268c47f81cf1321265e0bc817b1fd1243e03a807307ee0cbc1c445d78bae036c066807700e601c432a909323163d4c44f90c902ee40dc2ae918303ce1284ac2899d02ba25d2481c07700e601c48478f4f02f243b244fc90f11fe121c482487d80ea01cc19383848baf036c066802b003a195432d865908ee240c86481cb03ce561403b807500e601c47589093231644bc7a99183132e12844cc89a312ea26a44d085d70e1e0d7430e8535113e21f2864c07300e2424c7a9817921e1240e47f89091216432448155898cb211da4cbc0711ea601dc8c580df01ba460c25089990caa19644d489970c4248b435c9198a8eb1c342f191dea1934324a3a55878e1a4e6c934558580ea01cc1f7837eab0704e493555818ede209c251848d00120202abfc2c725091d3e3a78240a4ab4954209557d85360f0414a557b837e05b2abcc1ed2aef0b5412055758a5255ce9d78848aae3014407f8088aadf207441d556da41a1272ab5c51509394d4e1739352aad3034c06887410d7d559e2749565887e1342ab1c5dd03c955860888188aabf1c643a254d18ea61f4c142458d8b1a474a3d5c39f05421eac0c38005002a53423d5c7ab255a1f5c3bd8283000e028aaaec581031d534616294d0aab701ac0d98788aab31134379555783ba177aaaac5110cd2113426947ff8bf61b7436d943f0ce612bc13d87ff0745554ea2284f0aa8b06041d24b05960a27fc09c8b74a58701cc961553d9186221430454978d46523638b8742a7df1b841a1537188b64c662f28608a52f1c641f78746a3af116430451af8376531a864c45b10a53f4e36f854d0c193ee626384f29f3f19fc7ccc5e5292e198a4e9c5e51106225c33148a3a632228a4e8c67d0bd6198a4e6c02126e126de02e80b89363026c04c93ee93571beca9e49a59e5e44a4250912a9293447c8968661226524de44388ac925317943058923a91a223248dd297010521ae93791d7294d022e0458928872b21742b6408b9246022c435891b072a546c49d893712920a0404c88fb02ba420249bc93b013600c400f809927ba25142b8893711f624c423b815d08b64232435c86b12a5022e435808b12a51fde38b87f692c31bf44afc3cb0e89256e37c832507ba543a4acc2a51f7124fe43d8eb1248d022e045893a926b147c362427f8bc61bdc8ef40a181423e7c26e8f988143137c270909e8117036406a808b0b8e248c1ca951b014224fc2cf893c814323ec0ae90948117248ca8d809b012e54bc2cb85990b3a) (ReplayFast.packedGroup 6 0x1cbc36080df01ba01c430b86830d7a3b9a3c0c21d0946260c0388e8f0e56013c0398ecb0ace06cc03a8ed309b6141c3c087a10d82149432e861704da514c768849303da004c94247a180e23a3c39580731d9606cc06f806702fe3b3c07d852d108a07a4a7f88810b5e3b84046857f2ace3aea0bfc1cb120a27040bf87a1119a1c9a3c0c02b003a11dc4c1821d00e2128c39584db08a2013c06d80cd0ba2174c767891703cd08764c1804f00ee4144824821d0ba2174c81f421d80ee01c476f89c90e5601cc7f381b309fa03dc03a901300ce00ac00e8781137a4b3c3c587bf0f8e213c10e847509b614b4360865d0c2e09b412081ed201908763028613201a01040f6821d11ba08fc19d900106ae0d7c1cd842120791e0603b80711dbe01cc7f389e1200205e44be807700e63f9c0388edf02f227240d980f70b3a019c26d87811f0e13a4823859329fe14fc3b4939d265640323c0c07700e63f9c0388edf02f227240d984fd01ee019c046803d25821e044e249e181b6033421381de93bb07b411f49c980ea01dc80982c7138b09cc81549bd81be01dc04680931f0e559c82349af850247224c5c6830c49262634183d729ed261e76c9033094640da4c1c98320a240da4c1c98300e2128c8288ed8930701dc828903292f749b41a0497781ea0b1c44088250ed2001403f497184da011c768496d83e64a124b5d5410c1d243e16692c4920f09ec8e448f78f7a1f7a30dc0cd003a02ca1b1c2c703da0a941b14435819a00740584363a582029c242877906a31f1c12041f780ea01c416382c51e55046e06e807100520a74149811b1d820a7c762411b85420a9479041198b32173a027c1f72b2a013c08c849f00e256ac8288f4c823307dcaca8071004e00749c18f52809f565403b80711ed2046c08c959500e201dc7a7872b11fe3dac2ee8f1701f607dc03a8f3300e63bec06f80db004e15e42e7855d135e3d8c027835111ee244c4e4897102ba14e44c18719121e474c4c58f0924320c843f687e7113a4bac42e951324d227741b1867b09fe1d1421d83cb03e60e8a1b1c07700e23db43a086a91eb627841cf866486a31c0c39088c311821fa442e856b0a72241c4b6815d243225ec4c48719121d013e03880771ed6036c06f85cf135e03ec0398efb034a01d47998f4f01ba03340338351286a3ca4784804f03da023c08b894f0e061c8446488c1112a21742b5853b0a721d4c00d8907259e4a2c0ae84ff048a0d76a8986248237565403880771e9e1cac4e081192b2a01c403b8f4f0e5623fc7b585dd1e2e03ec0fb80751e6601cc77d8e9301be036c033811b06ae0d8c1ae835f0e423d6c46188c90fd220cc25485cf11ea24144d787410e7e3db427f861b116e10d44b583511e52013c0f6815492d725ac1cd921907d2261a30dc07700ea178430d86491379046e03880770bba3c5c07d80731df6069406f80db02363d6c2e7807100ee01cc77d80db004e26bc3a0873f11ea25dc7b6890f09fe474c97681171e11046e03880770bba3c5c07d80751e6601cc77d80dd01b6009c01483cb023625dcaaf8719121e261c8e98f09119e0e7c27c8f3b1ece19b414d411b81be036c2e74119ab2a01c403b8f4f0e5623fc7b585dd1e2e03ec0398efb034a01d47998e9300ce16e4ada95a71382271437f92fb118623048e887370e660b4c1af84ff25da4b3c00a811902361f1c45b861b0489569e038959500ee3d3c395894f00e2565403b80731df601d479981f71e9e23fc7b585dd1e2e069407d872b0b72569c2bc855d1ec61c0c39088c123a221742b5853b00e201dc03a8f331e9e56cc16382731e8d56ce038807700e63bec0ab8f6b11fe16e40fb895500e201dc7b595b501f61ccc27f95b2ab6b01dc0388093011e3d9c2c78f08ab6701c403b80731df6069403a8f331e9e019c96795b306a23ca402781ed0ea556ce013801d0291569e03388ef1226241448a870325f623048e8885d0e6e1ccc2b582d306be13fc29e92b4ab2b23fc0fb807700ea01ccad384a5094256542b891b92276428c2ee90fb01e605e40d28913120a1c0c39088c123a221742b58539120e16e448a934b0e6d569e0fb80772b4e4144ad29182ab4f56ac0fb50f9a1e2128c87650f7a1ee128c87c50518aba5652825d101094643f2772cf4d093e3d4a0fbcee503ee01dc0388edf00e63f9cad9890902f240feac690009dcb07dc03b80711dbe412425280f7135a412c0398fe70bba40040bc897d00e201dc76f80731fce412c2ee900102f240cc39580752026244c2bc88ef00ce11a4482890b0e061c8446188c1110a2174a89856b0c1a14ec29e804103da52fc995497d935a00ac00e84751202147c32b891083ef07dcad98ee50946036c066807500e63fa481b9015121205e480181e708420e3c81f835f12f93b960fb84a300e6413c81b872b0bba400c07989971d3201d480a80731fd224144778913090e15942b484830e4223040fa843b05aa0b4c828903f0ece569a76dc64f08ed10163098ed083ef01c477288ff00e201d476980731d963b6406f85dd1d9e069477189ad09f6127c07d872b080a121c2b2856903ee3a3c21d808d0126023c75d8ee11d9a163cab34e8f80e201d476982c713af09cc76b41f780e23b6439580751da63a3c0f681f703ea3b4444188c10c26183439089d68877)))) (q (q (ReplayFast.packedGroup 6 0x25f6066801d047123fe0d280f9104923c61ab94ae91731ecc3d787991102120c0b1417f80ea01c40bf8f308c370694079810f25ce0b1c3b4876d0f2a4a9c4588487090651422ebc4a1094600fc087807700ea019c87b90db0c363eac04680eb04da434c0f685d7265611fca5f461b8c3609b4869461b80ea436c01f806703da186c274827321fe43940498437297e4b9a2ebc1ed011a03ac99587690f2a4a9ca83816309020314120442b8a921bca11cc3c10161046e027823900e201f4039811b1dea128cac8411b809e08e40bb897d0472013c098898101b603340ef85d7081a01c411c804f02ee04c44c08f53085601f427d80751e5e17747aa8f2903663b2421483bd02363d022ebc239009e04c4ac68980885708e402781311302036c06681df0c26007401483c5078608d211cc0710856013c0398ef5021e3d4c03e84fb117206cc2b385d71e8208e406d80cd0852077a2ebc07100e63bd403a8f2f058e03f42eb48b9847210ac0388f550bba23fa11cc42b00e23d4c03e84fb009e01cc77a810f00ce3c4c47781a501f63b4c47887991172058c23f929f11de01c40398ef5021e01d47978067058e08e47a08753009609a479248f180e201cc77a81a5138110ae21580f500fa128c8b0842b01d601f425180cd003a4ff47e547c18f82086a215c04f007e01fc3b5842b11e2013c03e84a300e6424c08792910eee00fc015801d1d3211cc30d854b1d263f2a74cc4db09d202947e548f1809e01f425180732126043c03a912f0ed61da401f8067005600748c88093086e541c74c9111228a184c23a8ecf09e11efe8cd91930cc2451a3dec1a903a51e860d9856702c510ae03e84a32a0101f6027807300ee01f4847842b02ee00fc8c580f70f4201f4215804f00e601dc8478177021e1ef48c580f70f7e17748c681b309fa23c41e581cb0f2a1e8c0b083571e7653941ce8e8f299a42fa79dc07700ea44ac038806700520bb41638f628f7f10ac03e8077009e01cc8478177231603dc0878075225601c403380290f7e46340d984fd11e23cec8af82c725ce1da47b1c8810122023404791431f8e42fc13c82b729593cee03e842b009e01cc03b908f02ee043c3de918b01ee1efc8c681b309fa23c406d80cd270d23c60398077211e01d4895806706fe45d4169835f11e24ad23dfc59d11fd01f6027842b0f7a09cc03b80730e5609b447c817700fa421c83a87bf1e523e6a3dfc07300ee01d40bb907b007e0a940f682c7263a3b9c20687790f7e1f1ca7e823f06760d5c1cd4f2981b6033400e93809dcf0a9405149d78366058220bc2f5082d1ef603b89d721da1ef413990e29dcb06c49a547bd809e275c215807700e641ac0878131219201d486c92e70ed61ef49488777007e04fc2a590fb00ea01dc86c80f5019a00ac00e84a521ee4e74239847721a2136c30281ed014a086c9a88fa89da7174476949d78856013c0bd88f88eb306943ac49c98a66561a4d6d3930f6510ae03b8071009e3d3c4eb842b1e2e26b47b485d100e201dc0398efb02ea2722769c5d311fd3b3e066801d056e02c274cc09103e61d4247ac04501da0292215c07100ee01cc77d810f00ea01dc0388f3300e63bec06d80cd26fa077c7b5842b084206cc7a38f5b1ed20b1c07e835f09fa23d49764e93808a04fa747c0db004e0eb40cb49d780e201dc02780731df63d3c4eb817513c23c5a4ebc07100ee26b47a793c70ae2244c381807700e23a4c39149c981f601c403b80731df6069408780751e66037406d806703a61ecc3d887990f4a22e4a1883571eb61064200839d075a4e2478449c5808a03b43f549c18f66074a4dec6ed0abd26b60388077009e3d3c038807700e63bec06d80cd0af60e347b489ad2b163c5a4d6c1750ba624224c1c07700e2245e78a8f1b093e3c5a0bfc49f1e69046e0468067058e03bc08d927e809f013c0bf89832b56245a4c1c04f02fe25f603b80711dca3d3a4bbc49f1dfd245e03889ad1dc51d660798916809f1d64252804f00ee462cad59048922f05e49ec807e8f431da403f4781854a029a3acc04f02fe01dc8bf95ab208115f6419891311921c9a21cc56712090876139916c809f128c250817f009e01cc10e89050ace427a10ec17f0942128c039821d213d08ee1ab92b6843b01f411d872b09461284027850702fe01d40d9856711ea270437a826d04e644e488c916d03da087211dc4a302fe01dca81421d84761204abf417f93061cac015801d0afa11cc2ae8475009e0874283807500e6019c0bf84a30cae3fa480a8e990366159c47a89c1120a26fc393807d119210e4a94417f93061cac2bd801d005615f403884730aba0874027859d00e63b2c2b3817f0bbd15f64c1857d0aba4f1a2d9c727138115f62be821d009e01cc2d985671fd116ce2be804f043a141c4c1807500e616cc3958fe9202a3a640d987591f1613a4826843704e640b4049823b858e03d40338977259e01ec96595ad0926005411d92ec8eb3136cac480eb007a01d480a806706c6403a2d9c0711dc515f6027821d0a0e260c039807109463b2c2b3878108d216cc2e8857c8b6701c43d086131da23a3c0398ecb0366136c03385b30eb203f44eb47598eb214b22d9c5250b651e8604680931d7613a477045b380e201d476981ed1d1e01cc76581b300ce1e2c43c85b3250a) (ReplayFast.packedGroup 6 0x3c7e07b95809e3303f4a5943e5859e0f92780c1b128291f3e07787ce91c713fc47148df81ee237a778c10928493a4e0888e928f03011c3c04ed3835e5572767c0f1279d3b0e16e94f49d7f03c4a014ea182f64e42141c2cf0505235e07d88d691a3140446848c782f6231a45fc03d117d0e3627c838c82ff070c0bf4e9983863ca203ec10300f937160dc816c93c307149a949db824a55ea4dfc3d724b5260e0e493a0914b03ac452458d838616324c0c2e31d3125f617091da92c7455c8a984a11e7d257602d823492ab1354269853f126710fc2af49158c42186a489c08f01225172488c0d101a60a5401b84d29217145c484c2e501cd24162f59484920314842ea42a9a3aa0aa2155c213055523f6381947c91df1bec93148cb865e0e02464c8870c150fa61f4874491730fbcaaf489f820202c243ec17926951eee36694d90e4d1d8e07a861a8e9f1bc41c246b7a532020235ac51105ca19b435c461ba8821d3a2e5c51703921d042e545e98e1a1c0c3848e868baf16cc6e2867d1b9516ce341867f1b7d1636096858c8afb07b4169823e8ad303fca1b456580a604740a5448995ba2b9c22e8ade887714fc2ca44398386054221ac6f326ae17f401c438d8866137425a43878c6655aa10ec2012461086e2039419080105fe287858f0b9505f62ff84c50ce1046e01f94c481bf07e412740dd8d6a039435b40db8bc6529c34194a480fb0acc03ac05d0161019e02b808880571c04015404f863e477a015c5e32a7a1c82014c6212aed0076039801d00e200ac77f811b00fa1cac1398ef301fa01d477782c709f6036c06680270052013c1e283c1078e077c0cb839b1dd63ba41ab81a3256e121c49c404f803a00ac03e807300e23bfc08d872b009e09cc77980751dde09b477681ed0052012c07e84fb00ce10d475e82a512c623f406f895c80530374039807100520244046808f1de23af477482b907620a4a06fc2c7090e11fc381957f04821c843e288c111961d4442e8763022a05f40d4856c805701f400e80730236013c09884a30e562784836899701e6007403e80730946046c489802b04e64222015c8ef003a01cc03e84a300ea41f4750804f007e046c03382c725ce1da413692a720ee07b4a0682410e0a120430e87210e9a230c08a8113116d007603e8077003a037c25084a30056086c87b85dd02fe46ca10dc11b00fa037c25084a3003a01d489c804f02ee019c30d821c805701f406f804f02ee00aa0bfc04f01be05dc21c807c81bf0074027811b01be05d40bf41f5893e3dc20bfc9e11305037e03e80df005700ac2bd40df8236037c395891281bf1744477801d00fa013c098807700ea01c438f8905113e15e42b385690abe1c8437486ed11922304324876123a219ec39989150d46244436286c7093e05fc7b2821b0bba3c5200ec11b009e114400e872b01be05d448995af01be03cc027803f02361cac0ba891311de1144087807d00ce241444f847f0ad21c84461888500fe193c3b4890b0e9a17a430440df82361cac027801d03ea037c22883870afa12b21c3c04f00fa046c00e81f501be175a0fac11b0e56007403e804f04da0e1c0bb838d03ea48a4ad8438d82ee23bc01f810f00ea1774482847f0ace44f488e95070ed24b9c1399170870f046c395801d08a201f403884ad10662324ac685dd1ee2159c2d941f78a6a153a0fac5db1211037e03881771e3500ae21c838c803b01f4027802b003a037c0ba81f508ea240444f851f0c9624420fac04f01be05d476980fb034a136c0fb81f4843705d41638f9a83ef01149f241f5809e037c0ba811b0e56244c37a8ed311de03ec0d2807d09f6128c0878067120a121c23f85690aca1c8446088cd102a09b40fa804b03ee086ca8388b90f5e0b4c20881d6843701d40388f2c83ef06940ba80dd00ea01c401489991d863cec0fb897d05720a4a0fac07500e23c7c13981f51e460b1c21d40df82364de406f807d0236013c4f084a3019a01c400e8ebf0166128c038821b00963b3a10dc07109463afc2748f19086e136c39584fb021e086c917857886c71f1411f421b812601c403a8f0f04e63c4416380fd0ba2086c360852d108e09b44c0421b80e201d478780670cba185c1368f6d1e19037e03e80df0056007410d84750cae193c499851f137e121c4ed421b813a13c206fc04f00fa046c0788045094601d403880df0436136cac68f0f04e609b47888f0d058e0d8c15287810d8252d21b1c4a300e201d478780f100ce21f41b18ece8437037c015804f00fa046c022810f003a11d4302808d094601d4038958d1e1e184c1398f0d1e2207b416382a504361eec95395070902090206fc11b13c2013c03e811b278e15c401580df094601c400e838708ea13443098f0d00fa128c03880751e1e07b4078804f008a023427d811b0bbe09cc2ce858f0b723c4478082c7129e2554998848907ae47921c3c4a300e201d478780f1008a019c26d82731e2209b478688f906c707b4163878106c61de40ac83869e5b09cc7964f9b81f63cee0d2810f00ce3cea45cc0fb034a13ec45c92b503ae0d7c2084f6d83da509a7b1d2610bb53cee45c81d29e53163c0cc4ecf84da3c3274cc3ab2445260603a807100ce20e43a884b70cbe260474c81f303de3c7a74cc07500e23cac0f68f209303037401482b90529)) (q (ReplayFast.packedGroup 6 0x157ab24c221045a00e2b23d3090a514ff640b8774912f1bdc92388d327fa22ac44b86c7053e58c2b22c0fd0d860b2c93e56438dee2352372c711063e1b92b20c45d08b635e2420c84109c94e669cc8882aaa35544454563f8f0e21d42d7563d911a221440a88ab0822580436349a385ea268ab12d00d2c4a171a99ec09b2679471641a888a90cf167c0e78867238958eea8888aaac73203c20b563788a2183270dc5a10b46386ab1ac6f7248d274637b89d0ac6716842d18a96ac631794332562f88b607dab16c6fb042658ae9298319110e583619f86e10c15472e17a91cb2c1a1042b14d247079622acae5d5cb0f3d589e172879eac4b1e7c28b900cac47170425f8596ac43143c2e3561fa412269ab0ec51129421362b0dc0370a91541ea839252ac3304e4aec5617911620d4256531588ba55ea65bccb7151e05746fa48618a72167c4309314ac2b112424e56138dee4ff2b08c45d03ee4984307554988ba5522a99c1392a65583e28f84e4a8e71be4a394c6798ce1662b06c7611025582e33d859d29d9582628b85c6ac0f04a40b7560590fe1752364c2f50d91580e38b87448d931b248f396018cf60f2c3cf5543aa864712affc4af09d551de28784d4a8cf12bca3348af85ea22ba364c2f50d9122cea3b922690ff21fc45955fd8a4214746c555fb8b3a0f2c80652358a72167c91a55f98cfe4b12afbc7071b2d57d633e95c8a9fb04e4a7e55f3911e22a2af8c0d30b9957be28784d2abdb19ec3a155eb8b3a1d1aa5cc5f3297157a6310957eabcf14cca8155e5a8fa1bfc382870119d1578e0b6837eabc317e41118614abbf14842918c3eabbb1354aedc50f0a2253b2636c5eb0cfa1992633c50f0b9931866308c6d0b3e319a630c5a30b423182aecc31f24990cde19a83370071575e54f84b31509575616c82948b13234c4328588aba711a421f84d2aba34994399522b8b461c2491552f38a621b8c97955cf93461cd2979d2f30abd46ee28f91baab9b19fc33186d90e69572e33d86c6ab930bd43634869890e262a430c86910c248d2ae3c43f09ad52a646987070d06168ca54554390c221a2a5ac377077546e636e8922a36746cc8dc84a11ee1264632d94b5161252d44c8865707822ee4a4b8ba715d6550c5d74991a96a2ee4a5a8991177557161828278a72316849c8524d8df64932ae1c6f728e952d632d94b4ab830f5c97f55bf8bd639c22fec71b0bfa1bca712c5ab0b423892aded2d109e956ee36c947cab73018423a54b58cae0f044b38b0d0df652d2adbc967175556d612485fd041556ce243815d211d56c60ef85deab5f03e44cc44358e3610d2ad6c53f2b57018ca7bc05f0abd517637d945ca90b0f5c8f352878d16521494394f6ab4f0cbc38a86f2ab2b14e4600475f8ebe1c82aa4d5492631564622d93712a935524445558d8a6a14cc70e558b8426482aac4c45d08b635da2a8c1390aa152d657794b5175556060318476aaf714d4a81557788ba214aabac5ab1c3d51461269450aabb221ca535437a86e222a1c8c71507220e021fdc19307f61654aacc6e90e8d51860e59460aa87084c435553d863e1c3c3ab55318bd61a2c868552984261bfc8ecc72111861fa419f86e123b1547eaa08344aa33092c1bf55138e360e12918c53324624182a86c0e103bd541e4439370aa071be4a8c51cf827227ca4a0c941239d53f6a999582a9eb0c543685361862e4d82a76c7130e85539610985e32a865292a6cc213063e24a2a66c6f70e45531637d94b4a97f19ec36854b584264ff2a59c213294b0c7c19f54a188965562a47c1810b2952162f5868b0cc551d62f29524a8bb523c39654518e36232aa20c50b24f950de42c8554a86b168c8f25427889a180aa12c547032a1652a0cc3f70e321d1aa0ac45d244d5036222850d09a54d7e9af88eca8070f5c97253fd8bca4b7a4a0c31f12814f3e17586d0a78f1c242d592e4a743148c8784933813600e40a48932a73b038c20453918b46385a9c3c38f06fd4e0e2af9381823e052263cc6f50dee31e29bcc0e509b14da60e08406a6a70c84a3a53518e1a477a986c035004a053a979c13106814b1638583d70e694a0622684d8a4db0c4436852638df6547a920c3d125f649049e8526190b2222a924c51105ca4922927c7170c91492614d803709b148c6a988550a453193c5d9520790b2154a8edc5e32a49475638386830e6545c68b88e0aa32753b476c51718d0638128abd16121be174c8b151538cfe1a2c6e051438cfe1a2c703513d8272282288ed1fb0de5412e38994109c4316ac7104f1da0963c7288cc13913e143fe07e933ea1cb14443684415a4921052871d45d249e4c0286cc67d1c11434e15886d0a1a3121c31250c98bd642263868756a10f0f44693507d88b6489a2d9c5b31b8d215637c8854a0f71c34a5050778642543283ad1d120a125ee4bd91ce846708cc30a49918df62642828c68329ed411e0db80e6a08308ac30a503f8ff64722496c6f5125940f6380872293a3481c1a2492da4c6274200ec01d125940b61bf871c9ec7148c7b1502b890e2d6280ac1cf13d5404e10082e10535403e0198196a01b1c4c3a34fab836e07927d4d30d0e693e6e37b85e529093db617286ba9e7f03dcaba47ab85921eaa79dc06326d13cb60d692f29e5301b49404ee781f23b9a4c5c7071315) (q (ReplayFast.packedGroup 6 0x10342e8819b032e5b5c2c78033006a0434095840b09e20a4c23a835729724f7460b86d12e9a0234848806b034a1fac813901b206e40d481d82a109f259128ddc1a526151fae0ba87eaa12342148489081212e19843e747eb8fd627cc50289f9141246ec500574d9f2e5d2e0d2974926174c2c0b0574982ea3e02ba3c091058a0a7c93f5745a10a420416282fcae8744ac1af9174ae83207c3bf4b9b973628040e78b44ae7f04140dc81e6a43b014c90e573d80a6053ab9dc10503cd5ce60b8816f019e5cde0108088ae6b004cb99c01925095cc62d1972f967a073c4fc572d969a2e8c0e78a08ae5710fcaf746998a161a62b94c4c70b3147662dc8594934304e44d051b9a3b21b648dc559f81ea567c041572785d2037ab92c4f90a555c8e0318234ae431bb42ca8599089a57bab8fc50f09a15c7628f8459126f1b1449b8608a893512431245ad8b5a1e1ab8dc27b27a15c661f6842cae2f2254474475d96825c5c46188850eba19545cd86591732529c1e297188ebb2d045d0875d2e2f4bec5d08655173619645cc85e3078a5c64b8b860aae332b9410983c316055c5e44687ef077a0f0c598930116054b8e82892e3294d5c5607e84fd24fd496e03196a28ec70b1c3b1523f8e1648fc92d5713836e065c013944ca6bb03f49ae52a183764a8299dc06926755c4631d85c8ae1f140421b848cae1b04440d1818884130a5c14982090ce15c2e0928e98a78706cc9e1570982f605e47f057078bea19cab82c69d0ce557ae1e595eaae0703d404152ff8e1248fc97f5701865e0e122b6c10f0a7a15b2ac7d0952b1e3d52b7fd17d0c4245d2963c50903da4b1ab7ec66d09a51c9619083a48ad714cc2b54395872a1c92977c0f303a24bbc04056fb8dde5be63738384adef3cbc3108f4eadeb159c78f56f3937a1852b78c66d0a2e00dc198820909b2162c37985fd0e764db2982c1ed260a15f206dc70701b53b9e0228ee69e330b2c78c43e5835a0f92b76c1752dd9190e2ce8642a49319b4924478181de1e029d2c0ed274931e637d8c78addf04746e2404f8df6013a11ec06d047905560358154a56b01ac95a543d834e50f28cac4f923291fae02287eaa58f18849638028addb0694b4e5439894a010c0404f1f82f23c7c25192131162005c0029438a4bf015492f54958df25252a99d583064254cab75c061244a052ab74c7130e860bac80656e780a60222359c7170d661d12b72c3070da15b8e0308472adc316fc2ef56d983ba5b62b6fc6f5207951ae352946aadbb12fc2c956db85be53c2b6cc3f307e2039ab6bc5b90bbd5b5606880d30d755b4e339897d0c915b4604a809b09e55b3e04b809b0b315b36a4c84ea9ca30e0c12983889c6f38dc733859f1ca15b2e37486eb025d5b26b5185988f5703bc3d556c787a230d2779c17b02ea3bcab62c6ef0dce0e0ab61c7a50ed55b0606a85ccaccf1bfcb3346458c8a1bca519c3d114655afe0e48406ad0b4734b4251f581a247d28b7c061029d314e8b78d688bd317a462956bd982e1b42accc6a12d5a1b42153c281054d1e6e3cd8f132b323b62b5dc4b3250d4a4e949813ead73121c71e56b788d213d2b5ac10b0b76039ab59c29f082144fe23385410abd441e34d867292b344fc4ac9106ad47026cb514bcb87ae0f445e556b187a20e92b57c2d9052d5ab616c82df0ce55aae16c8292ad530a041d1510ba2b63f0c152910a9d9f012476756a783f60a62b52c1c123a55a8e21f8038ad434394268569f81ca0a4ab4ec10f02c5190e2818642ad370b8c14d4c7f98fe2f22722c44b09a107e62af86e90de2150c8e681f91c4b0e148de83809c3b389470e85a31c8959560679654accf17a4b33569985d61afab45d68b1859521e385948692ff159c4bf516f9a5e0f34677516d87a2104a7a4cf4922da12848b750f9a1f23c4ab4bd5ef0b315a5638d9685983a1bcab3cd6792d0932061e88c80ad2700fc0405691870a5a3e09486f2ad1b0344067840698ff30dc1408c7ead173a2c1408d2ead075a0c8cb56898cee1a84149568786560cb401c4c1d86625a1a60bc0d101a61afa609cc1d182e167c6095687866600e2b42ccfb07ba327ab41d1990e6245e2934c5390b5649a2b40c6f1070132161e883d7190959fe51285ab144546fe28f91beacfb05dc9a35633879a295a553d633154e16ac54c4aaf955e167c552567b8e3a1bca649ccf307ba324ab3cc3d707a23232b3bc7152ce159d609081230de5596637f9658ace7034c07181e6ace30ccc1c0566f8376101ab36c72b23053cb60f98f2cacd70f448284c538e0238ca625cc530a3a312ab34c54509a512f62789445097a480284fc31f042625ae4b5833ea137427c77c84a3213513b690084ecaccf1c1c718566581a2033c2044c7d984e084c63e5663811209e2b30c4dd1e7d597e21e8498acbb1794331533d8a224cf2b27c45d2c9d434633e90d0acb74c242964c4f989e116462055cf85ea573ab2cc7090e16331a9afd35f2589595e41c8846a4af1c242d5853924ae1ccab2ac0d30b9d594e1eb9651a4ca4142b27c45b1af5593622e845b1add565629a9594ac971bdc10992deac6f19f444b55ed8dee25e28dcd1b90c15248e231855e91834c0c2b64395872a2302370c923134d0c6637b82130632494a1a2c59d2bd90c664438319068a0cfc09886e12c6e) (ReplayFast.packedGroup 6 0x12c421a4519811a137c7b38f5d09f610d69c6843511020f8ca3f894c886b0b0c16982931e5510967848f051e1601bc27d836d06de3c1c78181a705a64a721cac1cb081a174477f879b072a069c20c8ef6880b143c2c79564872b011407681d50f621e943bb80a509b6137c77e850f2aca15fc2c795611dd10bc60e083b728510766076800b019201142a585d1081a17f413e81cb03b21ecc3d887910eee04fc74980a5021a177c9908eff1dd2137c74c8efc84fb174420680ed019201140bd89ad03b103260e580ed001610342e885df0ae24f5c1ca80c9007a10140ea87b10eee02940e585df27ae00f420280ed081a17440ea87b10eee028c1788fa30fd609f428c838f206d10160d181a51de6276c7d08fe884fb0a7426d803d00d2072c2ef93d701da023420685d103aa1ec43d787a511020b0c1788fa313b64c8477983bd006604340c38293031209f421a857f1fbd0bc6206931a819303b400581cb0ae20e542ef93d7013a023420685d11dc63b7c03784fb080a3b2c0d282f103aa27e449c893b0f5e032444082c312e2136c26f8ee10a1e559421296b4880b3b8c9eb8edf09f601bc076808d081a276c9908ef3077a00cc0108035021a068c0ea87b10f5e1e943bb8881030e23e405480a309b6011c202847491f30b0c14e827d163d0bc6076800b039615c41ca85df27ae3b7c2438ee309f601bc046840d0ba206940ea87b10f5e1ee43bb8881109e2c5450088f90a5a0294054804705e23b441348ed691f323ec47c8ee30bbe136c26f851f1dc2281421f850f2bde559434d85bb2dc92c5620680ed034a07543d887a502a63b8c9eb8157019225c426d84df1dc2143cab2857f0b1e062477949718f621ddc4b880a4872b072c2ef859d081a17444f98b5316c20e547718ecd1d9603240ae838f16293b369eb8edf09f603b44ed93211d9a04340d181d50f621ee43d2884f031214a42bf84db09be3b847efc50f2ac90e5607685d1007a05e47ef87030396069c8f28b632dae2d5429c83949fbf07549d787b29fbb00f43ac4fdb888611d27ecc6132e453f5ea8592329f6f4cbc17c47c985921f227dac1a720b93ece21b8501091d3ebe01e80809f4705e44cb8fa189463f9a794c1970673008419c4ef39fea3fdc2518ecc9dab0c941d24b1f85263b524a0c1c3032d1fae0e381708fbf5c247798ed68193072c3cd400b839610342e8805700ce033c07f81070bbe4f5c2ab855d0016276cb9c816d06ae0ef41c78333006600d4086842d078a0fbc1bd837724665954b48857f0b32184423a84c7284e185c315894101922c7c3f590b3058a1f7a58fc1a32166068c06287df85420be43f087df0f8e1ddc48793a51fdd03267d7897b0192068c7d1497b8122023c7d040c981923edc7ec8fd709f64ada064c97b256e3ed47d9806f019125ee27f85091fa9250685c81a30fd707540c487a50f61002e13b800a81930b2c06447d183de0a7c3e845fd821e17f221ad02309be408219cc03508e9002e0e5806700ae03fc2ae85570ae2177c9eb8107019e03442e8854b085a0f0c1de909100160ce43a087eb08160ccc0974339881a3e5c0d297492986075c8dd87b30f6e1e443f283391efe3e2c78c8f8e8673281c4f5813f00962502005c54b00ae019c07f81070396177c9eb85570aba42441de83c5078610b42b880d3019e0344038840d0ba210d41ab840b2dae1cfc3a0800b12f60a4c19c81a50bfa07543db87e5204e40dc78c903a92f717442a5950b067217f458f81a503aa4aac4bd4b1f89e24c2c25e497b840600dcab284750bf21bcc18e897b02ba40d4819903b2a0a40424bdca0712f627aa2fec1a502ea011494981d68673416c0d181d50f6e1f94842909721261b0cba2400b811a072c216810d002a0ce41019205001510d6046854b00ae019c07f81070396177c9eb85570aba42441de83c5078610b42b88071086a043400a87eb0da20ce42fe897d03f6002e0058fdb0222416a005c00b011a3ca219cc0cb126600e42cc96550e7e0fbc19c93568bfb002c086808d00ae041c0658071006e17f439f925f04062c7c794c1a5021e045c7f88ff71ff23fb427f82a52c8917f606980cf01a259542058599066217f498595d30cb92c7e00a8005011a3f6c088905720b23ca482a47eb819e0344065805700e21d04b2a840b0b3210fcb518c1d048e5bc41c286e71fb910d62a5805700ce03fc08381cb0bbe4f5c2ab855d21220ef421680d3019e03440658071163e10fc3f587410816307409796a3086a091cb7896990cd23f76137820a8fd7019c07f81070396155c2ae854b00ae177c9eb9091163e02341de83c5078610b406980cf01a2032c03886d11fbe48cc4be820703d6542c39f840b0bfa1fac842905b211e425c8499079034613ecaf44fdb9fd23f9c7f08fdb1fd63f7427d901703464d9a3f5c08d034a1fac8139037206640ec808901709f64d9e31092849fbf10fc046854b261651148ec840b183a04bc21a96a3048e3f7c03581a50fd6409c80d9037206640ec15084fb2c893f7e04693671fd23f9c7f08fdb1fbe3fac03784fb03460a84b225367808a42148408f2920f14c2e33986ef0c0204bc4994b1f83960ef41e283c3085a177c2ce80d109e21664b2a874107de082433a8b1f15e62c7458b8b1b0df64d9a848c1cb077a0f1421680cf01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x551e30b86cf0d7954d6038810701cd537e0d382c9110152ee04882cf259d504627d84f909fe3e1c7c48f8f251b18cca4c4c99a6ae52ea557c12502d905ae0f682c709f601bc07e80d30a2e14447c68f89012605ac7bb81a90ba622044228aaf093e019c7c24aaf89f614a403394de82d7024c27d806f0b4a4a3441492cb25164b3c11f81b3035e0d5c7b9816b1ee905fe2d2806f1efe03f402080830ed24a9c0bf8f7b058e07b448d823f1f1e0d5c28b85111f1a3e24a7f81b3035e32647b9417f8b4a3dfc07e804101061dcc4278769104213dc0bf86171a523e3c28b85111f1a3e24049970f0ace3dcc55789db06ee3dd47c181ad282105fe27b80fd26823e242888f8f0d8605fc297552d820a535c75d85a50082505aa82c1731ee54a3621b85012e1e123c9468f8f0c42098c7bd528daa0a54b47b981b9251954b62b38f8d271617748fc948b0ae94a3608289db02e24b0c7ba835705be0bac17282e91efe3e0c7be8f7b1f1603f40f9928caa0b038c28b8f8d0ace3dcc0b69469804221baa0bc0f701051696251849f1d764e2c7c244e7853e0bea1b7c36f1f0105fe2518509114e4d0424884e71f1216940bf8f8c8897143c225436b86d63e0299fd2031f0d421e036878b250a20f400c84ba92db02444b650719efa40a6a578f74a03b246c405500b803200a248dc0fd05aa128c3f148a189f63e2a41bc2c7250a26640f98f7913023df2405cebb04d709ac7c046978006004448d440989b610247c181ad03623dd4b858f728813143c05d80c503421d049e99699083a101c360865f0cda0e742958f7d282e211a0bfc4fb02fe228441b92cb108a123c9ae842f003210c426d880b1f0905fe0d082cb0d8603f427d86930d2e197c3978409091e4b2c424935d0a5e136c2e895ef02fe00d47ba81ad03563e0c7b9837702e510260d0842f2402163c7ba81ad034606ac7c18f771ee60b9c20e83770811202e16586c309f63f7caf7858f0cbe3dd40d681ab1f063dcc8058f7b0c421a4c4058240a0170ddc67144e780260b2c36180fd09f601bc99f843708623a542734d2b84a63e02694cf7f059603f425187e319ef3dec674c2611f01338e0d08170993352c47ba4c8b80523e1a644c2771f01314e318952c97cb402c80e829f20512f568438d5a80572f545ed88f90056314a47cc8f91a560f346744bdb99c635741e68d2897ab59e45e6802b17a72f4c64c83dd19ed2f4e1eb83d119112f3647c83d707a2322a5e5cbcb179a2f541ee8be497972f2c5e983cd17b52916519963314d528ce5198a449f2b59e46294f919f220a8c14f8f949f233e44150907095bf27a456f813915a55116aa38f4ca873537c822504da87241342708f8aa873138c26e8f88a8230b2499d53c981ee55cc9cc53af8b7a50429ccc4dd2e494d9e0e0812ea6b34c24295513d887e11da6a6c01709192c1e5008b7702722c1a519ca3314692c3e89e8b0e99030f5c6404cbd997a34741e68d469a3f347c66483cd1a994cbe38495f6a63b0f0c0a6530b864a0f34a8752ab8a42176a28cc2f50a314a7623496d0a52740dc8049027203603f43e8500785460a8480352898dee4a22932c03d26b21ec2791d0e902f2422a790c177205d3b1e06c80d52a5e15c42e34ec19e423c8c760829f1d8d3c8e15082a31e45022e06b80d50116100292fc28112b1497604d80990ced48ee2ae84769e6f0364b604f219d8a3c841528f36a1a71a748699704937b11a44de9480a3771cac83251b9806a15144a0c5991282164a883cb49169a41445a250c789ea13c422884af1f3d42e604c809b27b908ce2378232a167040c05950918bf20894a40505da62e229282cc4af2cb9415e08294e0a06b0f1404550218b1e47e20b2c10f02c9405e94786088ebb1d745d14ff983da3fde16382409feb093c13c4ff183625a727f7c0f728713fb626f8f3e956f2dec09c8b0c955f05cc019824e954f2a9c5578ab69fd71c2c1ee92709fd317ec3394fe1911e1f9a7dbc5fb1f471aa43394fa186e21bca7b7c3ff02d9112e225858b09b13d9eb3a80389ebb0e041c281c52d2205b2795c6f724113c2e2cc84390b25257e33d895e9e13084c8dc4f078cf654aa781c02327913bfe07a932a9def016405c4ef3820a0782774c5172db53b8635494ec9dbf145c287943e91ef01a4035806f1df5086607a82c503de010414f82f911ee08620eac5d303a93b5e03480f5058a1e1a768c40f05924c72766cfb72655230638488c10e6d3b2e21984b72ade1182749c5350bca117430484b3273133e691385332475326e1ee832507452c7e29c95348963145c2584b158df21bec51049ad8bf6441a4b8c11f0246165249dc69b287d24e60d181a9034e431a48ac6e92d0123e66b28cf907ba326a3f1c50912291ede1408cfd0966340a3d8c0eb01051b5606e86b90a2e1d1a369c2e5053517f62fe889d0cc6573436a92648bfb23a445d86d30e6914668e483cd24b912c617586ba886b1ed43f1400b8aba002a212c03302910e56018847482c7045c0b1427dacea05220ecc11703110326a858292801703240ec80ed001601142a585d1081a17f413e8571011a51a49eb839513b61fac99083bd006610940d181d50f621edc3d787a50eee2024b8680a5014615fc26d829d1fbe10d47a984df1ea110d61ab808d06da0dbc28c8f6f1ebe) (ReplayFast.packedGroup 6 0x3b4c7c685131f0e3e2c3109341100f022475d46479f123e3c27b808f017a01b43c5883d259e4b2c3c488770cbe51ec18785811f1a144c7c38f8b0c4210dc349848f0a3e12da187c4f7006a008425d84b90866136c23a8f84847713dc08680330a2a145c2888f871f1a3e242c08ed3086e0c3a0b3c36f1ef601b40928f75011e02f40868033035a08ec9e193e1255a059c27b85150a2e14443c58f871f1a3e2441e85811da610dc1cf86470975059e9f092ad04764f0c0928f75035a0dbc7bd808f0252049c05e80330d6e059c30b863d1f0e3cb47be957d100e197c3368f8d1f12141c2c090869e5b06b405e810d006a07cc1cf896d121e063c28087c50afe3e2496d84d90cbe0a1a403d57d0cd619b437985992e65059e9f092ad04764f0c0928f75035a0dbc7bd810d006a00ccae99709100e3e24b78957d24023df42bf8166900f00d411d97092ad63e1c9e181251eea023c05e81ad06de3dec03681270252574c3c5883d27c2201c956810d00663a5421b8f2d2afa1afc7be872f0e760e7c1f286f3031e0d841ac85e126d53cb603686b70cbe12ec2bf97330de619ac79657338e76173ab84c23b278604947ba808f017a06b41b78f7b00da00d409495d30f1620f49f092ad021a00cc7c697091f121604769839f1efa55f432f9725897610dcb2257099eea5bc4b7ac59509b15bc6036865f0cda3cb67968f7cac8b55ac7c355d3aad655be4508f86a7c308ec9e181251eea06b41b78f7b00da023c0948127017a1e1c7c584fb09f23e1c7c4863d293108ee11d93c3aeba3e2a323c65f2afa3df211dcf8f0c8e08ea320d733092508ee0928f75011e02f40d6836f1ef601b49e1878910ee00d411d8f8d0c82188424c8f868c831cc405e86990cbe190211dd3c3006a4f847c387eb06de3dec31081251eea023c05e81ad04754f0e28485052ba5191e35b86470e3605c2320c1251eea06b41b78f7b017a00cc32046478c2e3e3c0928f75035a0dbc7bd8129024e02f401986f30bf61906abe8f7d2e8a25b21b7c36f0c811916131863f1d75190609481270066093c3228f870c82191c37946458252049c019824f01823e3cb228ebb1f1618fe12e8d28861f12ec1ce956e855f53c469440bd85860abc7c78033017a0c3c31a824e86d71adc9e181611f1a17342ee97251eed0c3e05e96f11efe0b241b542afae1202f2063ced31f11030e251974e818318fc32240bd9ef60b4c1668f831efa0eac7bd82c71efe1adc01682c3018254d475d82d31f06009c7618f7701ce3e2c1668f7d05aa3e3c06380bd006a00cc14d9233061e1004a3883330e825d843548f8d025255ac7b996f51f0d03067bd8f8b059a3df41638f7f05a63e0c16a8f8f017a0b0c08680330d6e145c7c680c10186102c950840705360d5c1998f77081a107c33585d32d220decba58f7281870b347be82d307563e0a060c2d51f1e14447c485151f0e10dc28b8f8d059a3df41638f7f05a63e0c06180c10586043401986ad052a0a6c157839d076e3de47ba81ed1da61e9c3a980412e9d5d8639e866b0de55d6e3a186e70ce15d5e0d981af1ee63dd409294c38d6e05b28f7c1a923dd4d3e27f82d7259d1adeba786b71f16530c7c380e3094a5b9235bcf8b0d6e13e47c494c3267d1ade35b8ebb29863e1c07180cf092a21f601280888d6f5d847bb8f8b2eba33a47bd887d011e000c0078f75037e07047b98f8302f21adca18487daec23ddc7c5975d2eb633a47bd81a11d2a21f49a78f8d05a60b1c2e98f832eae02143b787b523ce075abb1c84f0a515d867c5975d2eb633a47bd81a1191206dc0dd8ebb1eea3e0c04782d3269d5d7607b974eaeb7185ca618f872eb3038c24d54c399d23deca618f73038a3e0c1698f8b03723ddc07d97591d76128c27d861b0c423e3c7c594c31ee606e47bb80fb09f606fc7ba808f034233a47bd806d038a3e0c1698881108a071c7c685d32eb23aec251852909b647bc360878710ea038c07086170d7a1cbc2d8857f0b023e2499d956500863e12baccce91ef601b47c594c31ee606e47bb80fb09f606fc7ba808f034207147c182d3259e1f1cbac83572e714fb624f93eca9873e2c27d8ce91ef601b40d0975b1eee03ecbae85671f1a07240e18f831eea530c169835f011e4b3c95a87c702f23aecbaccce91ef6033ca709758aebf09dcba4575d9f165d6c7bb84fb01f63c7cba7575b9f1613ec6748f7b191206dc0de81bb1d763dd47c68f8301ee159c46757598afa3de2babc1bb038a3ddc0bc8f72aeab542c14d487d99d23dec0d081c7039206f47b98f8310fa3ddaba9c0f52e9d5d469e58f8686d70dac7c1574f99123aeaba6c4470abd5d1628485051f0e480c7c444918ace1242b92c1792e17591475d5709859659e2b78c2591f015b969e58f84adb703dc99d56c1838a05cab5ac0412ae55a3e084936ead0313e421984b6acf309747bf564584be3e02122cf7f04e63e020b3c39f031d00560d8806b06be059c96792ed0f8e00541224167801e00440b3521b8d8603f416182e705c63dec7be901d1ef2243c90d84e6a1ff1b0c87f5633a622075aafbc1272d1d574e7c494991f0d4e5e20f8982a62305e4a824ecd858a0a7c7669397262157362b39504a3df13f48f7411983921d04336811885f71b0c17d55739f02094c7bc556f8cbe0a6a135c26b1ef1)) (q (ReplayFast.packedGroup 6 0xc3c7c0835f1f060d5c13582651f1e1adc2b08f8d018e3df49df8ce91ef607cc1a88f8702ce3dcc2b381ab017a00d435b872f0b6a15fc2c08f8909b2197c143839d08321002063c3511f0e059c7b986b704ca3e3c7bf826b061e0d5c6748f7b06be3e0c7c085611f1a159c016802701ce5d4c0d580bd011e01ac1ef878b10f21e0c3d2810d006a031c39785b50afe16047c4866d09b1031e35b8c17081619b41ce80c68ac310644c143df82ce3dcc6748f7b061e0d7c7c183571efe09ac1328f8f06a23e1c35b85071f1a1d049df430f86a23e1c4508f7f04763e0cba982651f1e059c7b981ab011e0d447c380bd021a009c01692ed0ace3e3428b91fd0e824ddc644810a847709acba982651f1e33a47bd81671ee606ac04783511f0e01ac05e8027005a00cc35b830f0f061e24467856107be1e9441c88090ace3df41ce8f8d04760a6c073865f0cda3e2421b84bb0afe59542e3872f0bba0f8c2078f76861f0d44ab7426baea609947c78ce91ef6059c7b981ab06a23e1c05e810d006a1adc07282eb05ca3e0c7be835f073e0c3c2b0818f0a0e14042bf8f8d1f12136435785ce84cb4f0c1a88f870a1233a47bd862102ce3dcc0d5808f00d602f43c4878b251620ac30d82651efe09ac0148ebb0032001c249815d24f109960b38f7319d23dec7c083511f0e14240d580bd011e01ac3c4928b0c420994abc8f788c370d447c3850902ce3dcc0d580bd011e33a47bd8621256d125e3a0965487bf0d447c381671ee6023c0d5810d017a4bb42b38f8d00d61e24404943d092e0f7a2b0c3511f0e059c7b9808f0356043405e92ed0ace3e34035878910120e7c9c6943d092f103496e8f7686a315841a8863b1ef50d460b38f73006a0d440d993d51f190d460b38f73092e0d7c7c180bd0ac2185c30d83571f020d447bf841f1f165d744b68f7d295e3dd4047928503da26047bc4351806a0e1c05e97530c36158430b896d1efa059c7b9849706be3e0c1ab8623106e0d44047840d2051188e7c786c31f150d46ba9883705fa00441a887e08c3700d427b84948ac300d424c4497806a12649f385131f1a059c7b984f703663e2cbae80bd0a1a3e24049806b0f124a2c30b863b04863dea1b6c36d01050dbeb81836d800e08fa187c7a70f8e07cc16cc35f047d059e01a82d91f1e0db4b22816705b23e3c1748f7b061e0b947be935506ae1adc0b8430f82ce0b647c782e91ef601b40928f7505d63e0c1728f7d073e07cc16f8f7f2ea60c3c072808f017a043401a87c50f8e4b6c3d292cf050e063c280865f06dd0db60b382d91f1e0ba47bd82e51efa07cc16f8f7f2ea60bac7c180e5024a3dd40948127017a185c31e8f871e5a1f2c12042d982ce0db47bf82d905b63df47bd85610f8a125c30b890e892f15843e2816706da3dfc16d8f7b05b23df40f98c8b02ce039424b4561824a3dd40b3836d1efe0b747c182d91efa0e7c16d8f7b03e60c3c07280bd021a00d496d87a5050e063c32f866106df15fc26c8f8886db0db47bd81251eea059c1738f8305c23df41cf80d10d6e0dbc206840f03be3dda1b7d7530fa255ca135d7530c422664135436dae8a5d4c18781251eea023c05e816701ca00d435b84951f0e188495b835702e10c3e0b380e501a204947ba8129024e00d4013802d035e068c0d68f8d1eee3e0c8fe8c891d860b9c7c78ebb1efe3dec9088f8712363e2a0b3c129024e00d4187816724223e1a0c1cf890c2e52620b3c1831f1e00b401386b7061e039c07481671f060dbc7bd81251eea02f4310850906da3ddc0d1862286db03a464494d7060f16943f18eba830700b401386b7061e039c07481671f060dbc7bd806d024a3dd40478129024e02f401a83070c8e197c3e68f890c360db4ae986f30cd64efc7be835703e64d543e287c725b620e49678287030615821b6c6b702ce0db47c1461b8d6e049c09481671f06191c3e68f890c2e18f430d8f868f9b19a41b686f28c8f0c1c18781671f0604a40938c532d31186e01680270d6e0c3c07380e902ce3e0c1b78f7b024a3dd405e85010c46068c7bb8c8929ae169430d8eba8c47023c95b8357276d0e861ce8ed2860f00b401386b7061e039c07481671f060dbc7bd806d024a3dd40478129024e02f4086803500661cf43a086f31f1a06bc1d08f890a0653fc2c087870f121e2c3ee92ad251620f4769839d0ac20a6c7be896d26aa185c1ab86b908021b04206830705fa3dfa2b0c65f0bf65c921d0c6692de90db639e837b277d0c3e1b78f7b27860db47be81f309ee059c7c1806d024a3dd4047812902a602f408686b707423e1c289850d0a2a3e342cd8f891f1e06bc2c086610f121e2c323932727724a2c41e9355061e0f0c32c8c6b2672393a1d0cf8b06de3dec9e1836d1efa07cc27b806d024a3dd404780bd021a3a543e68f8f0a2e14447c68f89035e030c3c392cf250a4ab4965861d0c463b4cb8783a10ac11f360f984f7024a3dd405e8021005218843e6896d105606bc4038f8d086e143c7c4436d82ce3e0c8058f8106da338a805c4f706de3dec03681251eea023c05e80210f0e1e24967878b255a4a2c965883d04763e3c843850d1f0e3e2c310900b100f034c4538806a10f04947ba808f017a13dc1b78f7b00da1e1c956878b107a08ec7c792cf2596034c086802100663e24323829b073a) (q (ReplayFast.packedGroup 6 0x3e3c28885171f123e34049843701865d5c3c48881259e4a2c3b492cb091a57341ab836d1015059e16382ed0a223e2428b8f8d0186024cbae84f701ca1adc0b58ebb008205fc99d81a91eed04b62fa8614818f05b47b940c1a9f23dd205ec43d070d009e0d494fe80334d2c7bd401586a23e1c4508f8b002a063c7c78265278604b41a88f8702ce3dcc05e810d00323ddc0d28f1f104a5d7c75d4019802a063c7c7826504763e349e1812d01823dec1a88f8702ce3dcc03580bd004e00b46448ee90b4a3aec7bf8785003220a4415928b0ee60dbc0ac808480330d447c380c11ef616940168027031e3e3c11d8f8d1dd23dfc6448ebb0ec6185c0b38f73017a01ac0968015278609943c28517018e3dd401a970f091a3e2400c858f081213420c7cf8b06a23e1c0608f7b0c424f0c09681671ee602f40c781a51eee32241834015825a03047bd83511f0e059c7b980bd278609647c78621002a3e0c16e8f7f24363e2a12cc12d01823dec0b38f73017a043417582e51f063df40d8835f26b504b69e183511f0e059c7b980c11ef608ec7c680c71eea009c016812d034a06c47bb8f831912177420c8ebb1f1e09647c5891b1efe53c4211967284b3177406880e526ee0fc47d5412d81823dec1a88f87055e3e0c09682dd05c60bac7bf8f7d1f1e02440f995e8825b04b413282591f1d04b60b38f73025a05741ab82af1f060d447c3806b017a4b3c3b6825f01823dec0638f7502ce3dcc03580bd006625b49428f7d03da0edca5694af1ef253a414e840d24fe3dfa12fc487010a5d3a096c2af1f06059c7b9823b1f1a02f40868027005a04b412f8f8f04ca145c20c874123fa4ad41438f772a8e5d2413b810a855f0d447c381671ee603047bd806b017a0d7c096825f1f1e0994967876d0f8e0a1c243857d06da202c7bc4287817a030495b8f7a84bf04b40608f7b06a23e1c05e8621256e09661a88f8701823dec310867b04763e340638f75006a009c01686b70122024c4a38f7d1f12143c2c784d901ce5954337924e825b03047bd823b1f1a031c7ba83511f0e00d435b80e5025a02440498f7d1f120b942c784d91f1e173c3378621249e251a096c0c11ef6059c7b9806b017a4b3c3e3812d1f1e0b949aa8f7c825b0d447c380bd0c42090a060c23b1f1a03041708f7d05d23e3c04880bd05b63dfcba981671ee601ac1738f8303621e2c41e825911021ebc3c48809259e1e64072810d0d6e04b47bb840f050e2094458974904be3aea143c1b10b8e173c2e8872f03ae05741f14259818e3dd41a88f870afe163c4688f88825b03041708f7d012202f416d8f7f2ea6059c7b9806b05ce3e0c0d8878b107a0ba47c780e504763e340638f7506a23e1c2ee83df23f23e242bf88d0818308ec7c680c71eea04b409581671ee602f40868027005a00cc35b93c304b20a1c7c780c104ca145c12780e706ae4bb40d281b11eee3e0c3a096550b9a06540ee8406850f3e2c1318ebb06a218fc7c342599f160d447c382590c8a3e3a12cc1671ee60a1c0ad815d04763e349e180c71eea04b409583511f0e01ac05e810d004e00b401986b70182099428b824f11021e1c073876924260dac3a087191ca20e0c7bc825904be54b40854287ae160d447c381671ee63e2c11d8f8d2786031c7ba80bd021a00cc1878287034a06c47bb8f830bba10647c782af01a615842e28195254234a22b0c23b1f1a17740638f75025a04ac01986b70e7e1bcc317824f1172079a157c3511f0e10647c78027005a0aba20cc5170e824dda1efc50f20410c3e1a88f87094608ec7c680c71eea00d435b809300063e24040850f0b1e13443b985c709b6213c2e88528850f01ac95a878b26520d5c4158009049e185c4534271a91a4bf211dccf727860d447c3823b1f1e18840b38f730366159c05e818e847708ec7bf81671ee606cc1a88f870ace02f408686b705be4f0c13292ed04e20d7c7bb8f8308465072132c0c71eea00d4019809101263df41328f8884e308ec7bf93c302ce3dcc0d983511f0e159c05e810d104a05e4ba482711d7508ee11d974e84d719b4369423baea6059c7b981b306a23e1c2b380c71eea02f401a8033031e18847c7823b0122024c7be8f8905ca0996288866d0536065426c423b82ce3dcc05e81b31f020d447c38567021a1adc41292ed02f20d5c1af8f770e563e0c210839b05d60efc200418fa8a65cd424940c786a23e1c0b38f7300d602f404781ab19d23dec1878f7f018e5d4c30b818f1f1a159c283878b105619020c7c3511f0e22841328f8f04763e0c3a0802d061e3dfc13580270d6e5d4c14380e702ce3dcc0d5808f00d602f408687830f4a0f7c1ab840b073a063c2bf965487bf023c6748f7b02ce3dcc0d5830f1efe5d4c0638617017a4ada11dc30f1efe33a47bd81671ee60d7c11d430f84ca3e3c6748f7b02ce3dcc0d5808f06a23e1c05e810d004e00b435b82df27860a1c073953502123aec7bb8f8b02f213ec7c0897f256a3e341ab835f272e3e0a143c2651f1e059c7b981ab011e0d447c3806b017a13dc28885170f163e247c68f8b10560a1a063c2651f1e059c7b981ab011e0d447c3806b017a3dfcba983df0f1620ac06385110a2e3e247c68f8b050f10dc2b380c30919031e7bf975302ce3dcc0d580bd011e01ac1ef878b10f21e0c96d8ce91ef6) (ReplayFast.packedGroup 6 0x22c604e82a112b1228601e804700923c9a43cc449092921060118033029520f617393f4906f0344a86482980c24f8a412c101016d202e02e93e2900f1c5c3a34803a7561d1a3eec1c505ce10023e8d0cd1f4a0a8c86a47cd9a0a073c67847cb879a0f7469e47bb8a06534a0f2c1bb03ca034420047ad850231b23d4c6652a4e0e8a3c5c11f036e06623c2c1010ec7016405946b78892126234bcc851929191e70e8e6a8c8b147c3dd4641806e0a4c14c82e502f918fe26393fa8c7b18040634623809203b4a6781888b1b0edc2c6461b8b8a07243fb45cd8a421b122dad3ef0c15169634e87448afb529492892c48ac31a849f5450d88d6157a273c27b074511f644588350951108616083c1249213c220fc43f09b1106628f952a881300d4012814887c72de409c8b0a87bf026c28794ee86df424c81b81771ea50db62cf8e3a86d738642d18e4086a3390c70d8e52861f00d4268430783865882170c6e90de20e0a16dc25d08590abe4ed857b0e2a0e0a132c5fb0bea197212fc08d058a0a8493e42598bc624da129c4b310822c7a122d47b1fb619c2121c181073e16642579286848319f4362423d8f5206220c7c281193505fe0e485cc82d70a3433b40cd8072180414880c7898e19da061c0b101a248b414a40c18dde1b9c1c040bf89fa06d4440408585d653ca03dc14d0f3501de07c816a80e728cc52283d707ba291a004c4fd01e2137c2c081890f5a4ab441e877b096a0024052401981f6502200ac05d2d45004606e86bd0a2219da007c4c1287d001e67b8f81000e0b1c1398f7e800f001ca088f8a800f33dc00780c71ee6001c07480d119123aec00a86b700ee3de40f6807b0ed24bc4953823f06ae3e0400880191efe3b347be807308423ddc46e808f018101ce6448ebb0d6e01dc7bc81ed000e03a4068800f00f61da4953823f06ae004497880191efe3b347be8241018e3dcc03994af047a06ac7ba4011818e3dcc03b8f7903da01ec3b492a7047e3e04007800701d2322475d806902f2030c7bb88810842004203dc0771ef2322475d8041018e3dcc00380e901a601fc0bc8f7729ae0a1c11d97511f0901de1368f808023024404780111efa3dd4478823e80e7031c7b9800701d2322475d8091011e02fc7be8f7511e24a6a00cc00f018e3dcc00380e919123aec0848f77034a4a6c7c08357083e0064048808f20e100660638f73000e04247bb81a51f1603a40698c891d7601a444092790ed2010c0428f8509465d42007c0c71ee6001c0748c891d763e0c0d8800f1efe04247bb8179003259e4007c00701d2322475d8069018e3dcc7c181b1001e4b3c3e388810ed201cc06980cd1f0a01dc7bd835f26964adc1b78f8b0c2e01ec11d85c91f0d01de6448ebb2d6a01cc0638f731f0606c46448ebb00d2001c074800f11021da40668f85002a1adc93c93111eee3e0412980771ef103366448ebb008605fa007c0731f06031c7b98007019a00540488093000600447be8f89001e3de40fd925b1f0a05fc3b492a705b234ac7bd417f800e03a46448ebb002a1adc143807f29ae05fa007c0931f1201cc0638f731f06001c0078f7719d23dec1af857d254e1da4a96933e801f322475d808f1eea024c7c4800f018e3dcc0d8800701d2005435b8179081e4cac3b4876f032e3a6440187950f6a0e747c688b12c66168c1f0407380e633da03bc00701a601da0c1c16125324caa03bd52d2e223e1a039c0c71ee63e0c0d8800701d2322475d934b06ae031c7b98f830362001c07480d319123aec0bc8f7729ae04247bf80731f0a4f2c7c384a304ca000c008940b2e0501ce0218287094a4cec3b48011254e08fa003c0731f0e060c00385132eae3e32003c0731f0e09146748f7b0306001c7b981b11f061adc0d58f75012e01dc0d98f8d23fa3e3c7c586c3298e3df4163975304be1dc43f284e71f0209b47bc40079f1609640398f8700ee09146748f7b058e322475d80150d6e05cc1ab825f0ed24a9c9aa823f04863df40038617013252642e480e71f123e14172818f1f1d097e7c580731f0e322475d82872dc9060e7c5825900e63e1c1228ce91ef60b1c6448ebb2ea6097c7c28043094a4cec34b80930305097e0398f87087a01cc7c3849504b201cc7c3824519d23decba9850d1f12024c24c861704be20dc7c1428780861294a0b425f84b209146748f7b058e5d4c00a86b704be4ada12cd7451f1e01cc7c381598c6653aa063c0152985030e1ab80150d6e0564a8240739f1611f41228ce91ef60b1c6448ebb2ea61adc48d80c3094613ec7c780c71efa026417280e700e63dcc12c88f304cb01a444092cf26761e143b487c7000e02140ae823e84b306c41328f82818f33a47bd8c891d76091448d8f8f08fa030c00a82591f060bac06382651ee6501404b8f75035e4c847c6426585d61adc0d58f75012e3a3c07340c799d23dec0f9809109f6322475d84a3048a0b1cba98069002a1adc44092cf0f0a1da43e38085047e0574063425999d23dec0f9809109f6322475d8245058e5d4c03480150d6e096496787c7047e097e1af80c684b3005435b81b1018d08ee2519416831f129482693c90866505c33e8769102e12da0bfd3111eed05ae16592ce82cf13ec24f93a881873e1c7bd80c31ef2059c7c7891b2e9d030e163806f2eba13dc00a86b7203a)))) (q (q (ReplayFast.packedGroup 6 0x14fc121923a861b0a2c10541859fc22eac1e38b0d07822cd419086fb129a25441e28b4b17120a740c2830d0da22d84329867b17661c342f184871ef6224444287e90ff622dc19f85310a7214ec29e92f30422085c5ca875308a241643d387d326321c949e88189018a0a120c2cfe11756136c4a6895107822cd41e28b4b078e2c345c4829d177a4d6c1088217100e2f0438483d1111a1a1c90c88b508a2291447288ed110a1fec40a8dd90c1248ec9e8930f047a179c0c282c529a1291638487350e6e527433d85ab17722e54263943e8d0f0f443f387e923a24bac40787350e6e52749e8916d261e1a2434381a91c7522d61e8870924324bcc098855f0a7e281c5ca85ab0e6e230447681751489223619086fb1766178cb3588e5110a1fa445b932725e5201e7f08bab078e2c341e08b3506421bec5c4880717661c34396827f23b61fbc22892f2900f15ec9ae8fa31106223444492eb102a0f145a588b5100e51842ef48b58d620f1c58683c1166a0c8437d894f12a62e242df85b9172a14e445a87111646139caa980ad01ce0ff4359535d8e2e3f845d5857b07820f142f085e517721aa4a4687450ce616fc15c82e3080209348438648a50321e43244fa38af61ac47f08bab078e182422884f509d60ae405792810dda14fc2a08fa309b14a0638b86b10abe052408f967523b217ec940535b878e2c341e089ab16693f8623483c1166a0f1c5868b890c9e08ac32b8bb3290226f40968b61177a1c342f08131177248647f090d0a0b32ecc5d58b3507960f341e88b2317821c64aaf85a50e8e19ec5dc85c31ef64a6c4488599113241629a5c5390b3e561a99fc4870e1a220c44794bf1ef54ce6386827e920f0f1c58683c1166a0c841e28b4b0bc217945dc84e70d5219cc4838b22a65709fc5d5532797661144234958517554c7e2918240a623070c0cd47f9879a1fe495b52ff8c9e2eaa969c5210d994af63c092bd25a534366408d0ca4b31aa4a1f4395803e0e522ecc87b101e073c2ec92589c7703e471d44e78d52557c2738fe88bb357ac2ec52dd81e24b7297ac51109a14bb60dd8802a57f025416052a1880e0b749e74b0f961e2df25a6c02d02912c9e355943e886b018c95f422996262c9a10fc21f045200e217cc0f905f210d40eb4b13a5422d341ee8b12a5bb137c27c92c0956f2adc50352b7879a3b52950c3d1079a2c9211ec3d10479456e8bc915b0d8645f294dd4632472065a94cc615025a5c82942d02f21d205d4845527f8672157a93ec33912812e7616982cf223d0b660f68ecd05b1280e5018b9ca4c327cc59c81cf16ad2f6eaaa8592847b48ec987916d034608f25e9cbd317b548ee1e88724a44b1bac3789754a437049cb604cc982560672382c8fd28fa1bfe38286ff1991395670e8e54a0eb068c83a4ebb8e0e3aea16cc2d305b112462838490a373130c8dc4ed781223b5a908c4ff26b91eae0d687aa930b14044c251c589ba5a028e0c4fb27d91f761bb87dc89631d042584faf81d63eba3d8c03d0f61465616e92a092f71cbcb3345e98e3e17a20dfc08d12f5067e0df819ea2931be4aa550d586665a42866c4f7232917a637f85e887f7170c1fd509d887a5d326d0cd911b56168c6d05087a40613c2484c6710cee1454484507f8202511a183c58f060d41d607681d282c706ac0b14375806a05bc1ba837d089141c602e843f09d211d2837c58f240140a6172866d28b11d3e374874e8eb71d6c8c54f7d8dce1bbc35b4b478bc63df2501ca03039e2d1a408d16d10224bea810c2f30d0a1b1a80ed1c5238126a62d189a8a0171bdca494fdb879a3e321a2d2470a4621eca9583450ba93eae341952a9f1f05747c74fa5a3ae1164b0b4f7d9efa489a7c9c72b21e13e460de931e9f1f0f7419292fe9f1b0c948a64f8b9efa41f22f9c5f329013e2612693869c871a0c3838e429f0f1a0c7214f858382066a7c1c1bb083a077a7c0c6f70bc648248eb4f7f80ba227a7bed2610c113dee2f186249ef302b425e4f778b7253b27bac6f1065e0cc40cb96c89ee711c423b805d09e13dbe30595411a513cb68a48fcf05424592742cf2d1d0a1a2c7444f2d8cfe1a0c7414f279d0e3a3433e8e8a9e473c8c7a54f1fa1ea425c0bc8f569da70cbc095942c9d9b1f143bb93749d7717ac34586269d2b1c641c08f6f07093a3e37b86f91b0939ae2638f0b0a8e052c03080591f71394e2f191d52e2e262a727c6770ce20b9435e4e43aaa21b1212cc68304b123462ae88d09c77024497a4e1980c248ea467c8cf1f223e4a6ecc45116da11a498c8baa9a7b1a0c82897170c4d34ae030855d244a053a694c32106853416a8f94a699ef4c848064ce9a1ae41e40bc8f2e85cf0b9c1274ce3a0ea220a64dc1e30f35105637c84152bf625e2273c3cb09cd325619288b6847b0cf4b58811127a25ac411e94b6991713ec2954c898092117cba080a498db1becb154c6b842622143f4960c948f031c3769728948b20548b64a33aa764bea4bfd1b70ced25b627c84df097125aeb208d8b08b2376249bc1a503a5246e09c8b3a921f1024301923700460522479c32112d523c629f84c71e16157a061c5f5018e04b47dc81fb00b60adc06146b18e2e16f4358874286bb1c3442e888f06b9107e287841e91bb028484e48d180c24c3423b48cf813a3e4483782a520fd) (q (ReplayFast.packedGroup 6 0x25f48a281ef053e0a0a15dc2270432424c1df903705760d54a4183c707860cac96896ab06de4514a6591791e020974897433f8e8a3ba43a3422784320efc7e5822722220d54a4183c707860cac19f91612d5645141518ad515ae2b641e694cb22f10cfe81b8fcb04320efc11383550dd61bc41e183c729064444849833b054a0cfc56a8ad715b2192c1e681bb22f1089e11390370432424c1df84e722c253a41289145225e1b643ab8f0122f11d5e0dd842305ba465420083270e320e1236cc26706dd139e81b8fcb008a023410c9093077e0cec07784e703f625f4a73923305ca44bc07082c322f246640d8835f0db243043ab83c30c951d5e08793c525511b6610c90372126043c1df819b0786192c95a85050a161b62273cfcb04320cec27391448db3465c2c791908c974bdc1b744e7854203bc81b80452126043c05187790f2204f482b836e843340dc849810f06763ac48788175034a0f1c10c8fcb008a03b409e92950f221de405184e70c9645e48f3898105424512273c3bf22220d549ba82a306564584b55914484330f0c1e390f1077e0cec9688f53023644441aa94830656139c06880cf02060a4c2009161228a45e4207821889cf0f1c08d83550dde1bc487892d11ea603cc81b909302ea02c405b850d00ba460c30a90371ea600fc19d89ff09ce116c4fb411b80b6046c058464b834e043c09e92950f1a103c3ca916128620944897411b820243c481b80ff1ea605ec01f810322c203a41df833b0236424ca1990c10222068c09e92950f261034207876f22f24b9c3ee912e8237040407f90f1206e043c7a9817b007e040c8b0833b027a1e4c3b7811a8aa712548c5453b807e03cc0bd807e89cf3d4c81b909306de043c3c7433f821e03bc022813d0f1a1e443ca877901460a848a2897d1fae44bca189178861b024416292ce85173a147934243812202347dd424188ba50dcaa6423d8dee1cb2119c4f100ea13aa0c2cb89030a2dec29983c716c208cc36c8241047a2eaa120cb7b08b618244458859156e154a11ecb8904661c349144233830a2dec5c485330466540c5b0818516f6116c97f4233830a2dec5c48533078e2c341e08b3506421bec5d9827f1756579c2289515208108964d094bc830b0f1c58683c1166a0c8437d894f12a62e240c28b6d047a09045de8b610486157c29886ed0a7e1504145830d17661c3429d8bab0c2a08cc11291cc85172db45ca86fb1712139c5dc424384822ef40c28b6d0af60f1c58683c1166a0c8437d83c516962e2409892190fce0cfc5dc828b04862e5219fc18516da0f1c58683c1166a04c490c87ed111209045de8b61067e2ecc39b865717550cfe3f392eb0fda22241208bbd16c206145b6864b0d362eac19f91d68a771cdc2f1928e89cf0a2c469430d935a24ec15896a084832d8412086c10cba09045d5818516da147c18686c50cf611641e38b0d0df6139c30493cd067d139e58686fb24110cfe1e08b35078a2d2c1e38b0d0bca241c5dc8bc11fd20f44b8d430d878e58ec5864241830a2db411e8b890c9e08ac5d98615025a2d8438685e11772147c86895f304810a2e29c8865163e16742d58bc1292e43245d94243861a14ea11ec3c7161a1bec4698b89047a14e412183c7161a0f0459a83210df64bac14585e10bf61d5c3868bb285170f142bd8185047a15fc403833f16462e2429c8243078e2c341e08b350642253c4a98b4b0cee09ec14583a307a22f0438c84e717662034386932a901b119c2379684900f3f7cab287d38bbe1cd606980e303bd0cfe5c4823d0a7215fc1218185078e2c341e08b3506421bec1e28b4b0e220cfc97587572392178413d86730cee1a1e2889564867f0f1ca4d8b0c847b15ec1e08b35078a2d2c5ca823d061b0f343438b22847b0f1c1e2857b172a281c29f82430cbe2c341e08b3506422d2c5c4853b0fce203490c833f061a2c8c8a687f30ff64adc11e81810e690c365c4818516da11445ca853f16c2220c41682430fa6201c5d983c10e361bcc186833312810c365c4818516da11445ca853f16c2220c41682430fa6201c5d9824d129e254c21f969500420c32403c7371756195c8df8bbc8fa717d42fd8bab0e6e2eca186cb950a7e480c21f83c7161a0f0459a83210fce0cfc10688a911062d84121818516da253c4a9830d08de2eac39b8bb30e361924329867b126a2ef239bc5e323ad0c361e38c1d061a24ca343c3cb07a22f0429ec7190b721d1a29dd2eb23a214fc392818123b210ec5e0859d0e121cda121c185078e2c341e08b3506421bec1e28b4b17122ee429d824316460f3429e868717291cd68ec8bc08d0f14fc190855d140e45343f987fb0e4a06042cc843b0a1e255229ec7110a7232543f9914d140d090e5dc853b078e2c341e08b3506421bec5c48243006a150421f89410a79090e5dc853b078e2c341e08b3506421bec5c482430a7b2e5429c853d17821c248ef453d830a2db429d84b3078e2e2429c86870cc619ec58686fb0e3214f43a14687878e23bc58642438aae2ee40c2857b04861c642dc87430b26144426942438aae11440c28b6d07822cd41e38b0d17120f145e0870904862ecc3278475175600844a08653095e3e7c5de453d8b3a478a29dc5e50bd648a45d542438bd60c845a58bc107a21a2c94387a90e6a12cc4728b950ff6) (ReplayFast.packedGroup 6 0x40f46c394970b3a161436d947c8e0324b441e8e8f0e0236343968801207a361ca4b893b0fee26b42ce84af079609ec8f086e307451c0698a8589925a20f47478d851b7614d43ff8db7096616248f1859d292e36d438085eb266624123ffcdbb0a6a1a7481e8db5292e24ec3fb859d095e0f2c2c287ff28ad24b66838d03262a33fa41ecb4f107a3a3c5ac892d1b0259346d3492d96b224b47478e931af612cc469928910ca19ec84494ec9d272d6441e892d1b12562471d86551b7d35ee22e84b31d26582c7cc492d925a33f66bd947d0e0635b2496c83d1d1e33f46c08d891b0a3634259892d1b0e1c5c469928910ca19ec3a190898b3a470c6bf492d925a362a6d3d4751b4d33f6747883d16b21174a3a8dc91176222467e4d91a4a6490ca0a8d9099fb56ecaa6483d907a41dc92c8cfca0f700ccb0d50778dd239142c593fe907b20f432a8cfd99fa2d3a7dbc8af2c16478267ecb511d1e33f46d18da52c9a476a67ed31516b120f667e91e90cba3edc2fd86a9249e09344be8717291a1d141e2883c99fb41dc83d8cfd22da35e45f38d75211234c46b98e8f11762224a538213232b0f0c61f50899d1e42228b6d07b19fa45b483d8e8f16b24c546c58be9211234cc6c388bb1112529c10983c31881422692388ab2b9219ec33a4d6f8d5a53b267ec3c70cee17848448d6f19fa35ac6b98d75187e35b429a8321267142268b68e8f232a46dc67f8d87188235fc46983210a7242228dbc45d1c762d6a8cace8f1a0e36146da8c491b2a14d41909350a0f717ec3548678a0ef41dc92c91950e261e7c33586f3063a3a3c5ac8b5316a22d6c469853320f5465692c865ca2db368c6c08da52c9a38ea89cc45d1c7541de1719077052608241039760a0ef0f2c13d8e8f078e2ca483b8af8818744e437480c2a273131c2fa867707625ca2066c46308d6033287fc0ab09e143ee05c89b700b2157a868cf7324590a4626380c70cea17ec9e940c3803a42e42fa829101850bc626380c705e2165a148c0c708da0a441d788dca1933634b278dbaa16f16e437686e70b2619a484c50ad8e2614fca76900d087651b433484550de542a657c821316b1033600e84752e52065406650a7803a46da84cc5b90e85419eae496351155411e1fc86af0e89105e8238416a0bf1774a7650598bfe5c7a82ac6a9291921fe43f85cca0a71faca58843aa08f204c3b095c8830703d40c15041876e066a141c047054607bc0519307050517c62b385f0a04b57dc0b65007894244e27f4c5eb21a13f86218845e9f7b10c49634fb59e56529a7d1d0cf2226174c8884f9d9e263d542e98f529f17128487d4f6788b6178c7c54f01822e3c02793c4fb09193c862bf84d09e0315fc0c44eff8de2157a772c31f29f920161e696b323911a06363867d0d02201205dc0bb01013ac62f184870c12528c4c54e85ae86426271dc6f723b50ee637983b90191378e338867705ca0322689c2e3244934266898cfd0a423422689c51d0a46344a6ecd6010821375e3f593b7201932561fb85a498d3137c4524c61971a2e042d58ba2962713ac2b44b11812e411a167cc61059e31a256ccad91f9603f47e04ad981de03c48b0429f853e3eb2205c74308152b5e21e80d30929162e2c5850f1c892916048808f216d009e2e9802693432f045ca85ab1711253e06a83bf080d17f633f85fc926b19fc6f849258dee1be470046ff8e061bfa485c4f909be14a498480a6920f024404680931f7923be8e6855e900b10c4037850925990f960d683e5073e20143d2818a91bb1bcc45bc5470a8a00e245ac3cd1669028605088dd1f3a138c85348a98e8a173a446c4ff0d8614ba406c10908460c6a403c0e309a11f7622c960e8f57396c71585a31cf91e4e2ae814c8f1f5c34b61853a8ef71dec0d181ab20bd1dee85490548eaf1d5c0d581a5036242b23abc757034606b483347579f6a414a3aad1c70ce51b667908f4a8c971444b7e45f1a382510ca1545378132242a273c08f2691009e27c80fb004e4e8a22ac1c128c90d8607a80690596142493c43599aea375c22d8de2845308a45898b36859f31dc2d58c62857755d472f42518b42167c6cf407180e2014c7b34227842626aa0f9c14103e508661f18a0483e7406481286c32045079627f90fe8283401c003411ba06e0cec1df81e52866430408883c7078605041ab948302363f2c0228219027a1e343c987a3254e089c4c087dd03e64512113c111011e45e40d693f32ac245142bf94e912fa539c1729161225e038407282c32332557c077806d0f0e173c285919684330864878817b04de3d4a10cd433218206e48ff883703be3d4ca7380e9021245148b087ab277645e43bc87dd0f8e07ce9aa912e82830f0c1e383bf03ca0cec81b8219024e0d5408d8fcb276e50cc86080450222023c8bc81ad044e1e9c95687910ef6050415d91450f560e7c1679161124a2c441288267225e3d4c0f9835906c203ac9da8755014a17c429b845522910aeea1990c1011e53a44be94e705ca458489782c3233203bc03687870a161fac8cb4227a86643048bc81ad27e6061c8a28b1329ce0b943f58748843305bc0f2c2bb22c2089c10c9093077e0f1c1e192bb113e4b448888355290600847a9836f0dd650b486084e722f206ec20181e50bba200a273ceff0ed24bc407a8ee5225e))) (q (ReplayFast.packedGroup 6 0x2be41de8b29135642a41e28ada96ab1aa42fd92590e2e2d5259cc3c3013d1b5636a87448aab14845a7409f9672027c2aa8b590ae22d5c93086f72bda57ec92545558aaa2d626b8d02506fd155637b85549ad704bc286803885ff0bfc18580e69a6f1bccb0e855709d534c63a481bb0435341e2b881e29a073e5c83982a3210133fe67f8d0309be13747e24d03a302138c7e44cff9f964644270918299fb0b1488f4ca38b7e1ae43a44c998b7e1d1a624d55d24a531169ab801c986b084c4794b538e2653b4b748b53100530be1e681cf24aa3e3260ec8d507092fb6033827897af041c0444b5d8dda1bc49404b5381c61ae249dc313127523be1d586da803b00744774537803a14da588c01d1621237600e88dc916f007445b433f803a0cfa10fc01d043d242600e890894e700747ba4a59803a4d824bfc01d12fd0f7e00e83de8ac300742b04015803a00524d6c01d1931263e00e925a810b00740424961803a51ba49dc01d26c524ce00e96d8925f0074a35492d803a3ba2480c01d2d4507e600e81f891c30074b4348d5803a3072451c01d2c910cde00e833690f70074499485f803a46ba429c01d29e120f600e94c68fab007476147a9803a5132392c01d23f9039e00e80e68073007401c46e3803a473219ec69d051a0cf2364c89911211a0613486d0867b1b6c3a1409f96a2027c41e8e8f16b222f49298859110e2be432a8b53067a2d6a31fc45d14d915562aa88fd16c116262dc94788aab23546ce409f877e027a2a8c5b923b259a42cb409f813e14c632d83428a4f14cc38685e32291105634e84c70c7e26d410486e705c616921d2c0b702061b421d1d2030c91089e34e87d50e861ba437387190b2a52bcb8242258d3a16e484c90b70faa1ba438c9705295e476204fcb5116be089c04f8225078a2ca47478b5924a6221c92183a307862b6c5a98533074a1544584892d11710e96a628b5c87470f0c56d922d08a2489c4818c42844b2d7c59c883d044a027c59482271d1e491c45e885f115621645ab83a305ea1b2445784150a4e19ec2e981cd0f3e2d4c49783cb244e11449168b5d2a1e1a049ed43a395b62ca441e8b59078e2d4c29989ac844b2d7c41e82271652027c7478b530e2616e43a383cb1eee5ba41d183c7044a296461c958310a24bac39293d10caa060413d9623148e1ae2112c9f3044a2be21d1cb390e2616e43a383cb29b62b6a13fc2810f51089611281cb2dad027e7478555013e35ac6c195fd04fe1674470427f813e362c2aa8d831ad657f441e8e8f0dc5027e2aa883d04fe167404f8b4f08ba0e8c6cd941510ae2224ac286551b810e8eabb887b08ba167442983a510ae2224ac286551b5d027e7478db91ae6027c6d6427f91460e8c41e92970aaa2ca474785311ada162465185330e22477c13f85e51aea3b846bb45318a62366c4298d928a63117429994152a92215c44485312b0a214c6d78ee11b61228e41e85551d1e36e46b98dad0a4236e4371cf0729d915561d1883d044e1c4c2dc874707e615542e6d4290b2d155600e87130b721d1ca9b95db2db25b5a1d1ce8f16b20e8c6c58d7924a6490ca0a8d9a8a635524ac28960844b0c8411243a3844e3a3c1d1859d0b72491c43d85311ad624046c145319d1e2d6492992430a6234c4a0a8d348a632ca441e8b59044e0e8c2dc859d1d1e494c9219247115621ec1d28d6d1ae225e453983cb081e572a1d2d4151202364a1d1cb59107a2ca41138e8f29da19ec49d924711560e8c6b585cd1b050e8e7478227165220f45ac893b11a64bac9299243110e491c455887b201a0f2c1d28d31131e34dc22e92d312024aaca818555114603e40d486e31fa6140cba383a2874b089c594883d16b23a3c80683cb14e635b446992eb201a0f2c22e95030a621b8ca4783a494e7536c9299243282a2f9c9299243282a14cc32a83c71aea4d4c61f493ba9da19ec49d8d331afe234c9759247115629cc1908c41078e57245f44a73a01a0f2c53983a5030247642cb85452bb6134c77093391b0d24ee80683cb11a64bac539950308ba24ec6b64a738a621b8caa291d89277494c9219415169d225e38194cc90a71174429887b11562404b0585cc867b14cc93594a70e1a0cf413f4311803a54e42df83110da21a747bc946a844f20f432d82268da71bac377832b0b4a48ccb8245b585361b4c17187448b0b17ecb69434392ce2d82113c585068633fc6c283c318820f141138be88aa330bc1928896868733f441e85850aa22f5c61a893b188a2fb453983210272084c1a187ed1112529c2da493b97ae14d449d48979786225c5844c35989229dca998d9497af0f0c2c245b58caa36922a8cd071a062f5c29a83c3186a292410981390aa2215c42d88890fde16d267ec3c50b0924ee57c89f3027251ca2c2cb51107a161449d8b2896ab480cb69493b96aa3a3c49d8b590a6a26b657c83210caa2d6c13f870d16a524ee1e38b5512762d7a4b0cdc71dc2370249dc5352af62b6c59c84512bfe3eda44bc5e5112e543c8ef867b12c124b633d8896920b519cb2e486d92ce36a241ecb611d1e23523ffcf7309d51fde00e93af24d91c06171820920ee3f5a2c2c5850cb620f236dd3fb20b25c122c2c58519f9162619091948b0b3a3c2c28da31b2236022c2c83d1d1e162438093151b12363425988bd10da) (q (ReplayFast.packedGroup 6 0x36cc614526b852e082a506c15d119d1f765098a170fba28327afca7d14da148453a4cf1864a33c27adcf5b093e3d7a55ad20b157d18d631a8278951726cc8f28ac0950f2a2c55a851f150d19e69018678a4c3480ca75947aa4b339242d58e2ca13749647974ff782ee423a4bbd09b1fee25da53dd2731859282e366809e92ef25dc77d45d7941629ea2d9c5d70b652a2e28e85231515496e67f8b4e82fb11c423b843f02fa17fc33b82e5077e0a4a7f5d6db267603ac7e54a3794fa29e45408683146d292688982a3228d19e6a7586788c8b2814503864513e928de5248a371fd62a0292cd12b094644ba7b2c0110ce507d67b281f51ed549561728292a49f19cc33a809b214d44ee39e871ca26f018423b50a3a20a3ec4151911ea00f45ec84a835f22613d1e70684571bd936867a38da09e6b00d4012814a9e6718dc43c4f3181a203840f04db398163d346104da19e623cd2686cd0d1b4209446d949d393a65482798cf31093e3cca7a3cf47094a128c89b4f47a00e44ea7a2c03f007a001a6e7cf45093e3d1a2ebc5d71b9d282e5058a7c9fef129425090a28eb72b3471c8c2b19d6057468146cd8eb61b34a808f5286db07b47668ff686a30db41a8523fa7be53aca76521b82ba33828a9d3b7154b1fac3a34a0b94f2282cb1b8a76953b454c5528a9d14720f745264fa58a3e3e9254eca9d141e28e452685eb0cfa09fa8a9c5332b221b2690d8a1315721b2452747ad9a2e0a0460146c98d921eb27a6c45b286e4dc2734c659013d373e8a98dce9c370a0460547c38cfa1f0a1a8ce231cd216ac1a8436d9c360db41a846cdab4a127c7a645558d9a148c2aa46cdac0a1b3291dd5a3232d399e0308e19006a052a730d3df089d348e2ac86f299af234c8e88f6319ae398469191ff1ccd1b7e22d86f91176540c44486df0c1116ce2d98dcaa45f425c84986c3210909062f18240937b13ac26c92010fa5016e02d89bca1230c442ef405ba53a11a489f84f500b6007484880b101a61364917522999321c6491485b92132173428884d30aa200d40cb522987ee14f2482c719213122664428899120a4c628f0d46d087612bc0a891e11f31486e55e8fe9157137ee29f8dfb087e166290cc2e90e8947fe1ee905088db2dcc5b795c116f91196196832b0c2a11942368038a3fb52bc3a443d596de2ddc2438b5086cf14e48b6415f87aa057c1b351e394b21b428f0c4512915473e38b91cd9f921bca8e4c5b9291946fe234948a9bf714fcb4b843a9bab37542908dfaa233119c4704e79a402264248dd11912362972736c2c92e29262673a8e6d131239e2705ce0b237e38126e0cdc1029546fe4c48e0e95f3473c57c50419802121c6024d8f813e363a66ec1710fd606e42ef45f7a9024a742fb89bc973f3a0417a8c2296932d240e78b9e9987337c66d8cdd1fd2330a188c5b90621223607e888c83ab03ec0ea4fc98dd63f226dec1c12081203616e880c924b027c6de46f58dea2492689c3b31a2546de1b9921a9247150449151af8dee494a8cac06d260929ce1998a7284bf03bc12f41198a2e04620f2c2cb03c922c617688b0a2ef03e4a6f401983520062004c1af00111f8e16a87e2a2db1beca9e41d5835207527f4c70d1fd1179e22985e70c1140565a189ff039e2e62581d0151605374e3748b5c9507116c22c8cad150605746e94daf9b4a134c07181511b5d3f263788fc923b111e60308478a293116c22c8a82a177038c6d350a98de64d5c2ad96e29ce71bc42a1854111460d52687c45b08b2343a5dfce7319752ede5998bb716422bb40c78bbe929f035c4a750898de2248c1958d850a1a2382840c3dd1f1941de2dc96d720b34bb43a34d4796f249ac5c34d1d9c1e34746a389af181939ce7058e131812063c68c4e21806a134a5f0cbe11a8d351633f8e728be343cc8788fa721d643b42f8906485774e4415d4bcd8dda1bbc373812f038e07143a3478fa17645dc7a5917b21d240bc2c0878e91f32f3447c4cf38e6a5b5a1b5c36b0b4238825f0cbe119e6063c6a2503d80be00e213fc32504fd2f6e3738bda8ff71fec40a88049f9316e47e44fd3acaa177a7e4c4550e8d34964ad8d249f6f115c6f44bdb8dda16e45ed90989ef303048124f758b7a039a7b9d70727ba1ab42684f07acea052a774c0e120493b861fe86a72abd3b5645b8592844708c411180388bf30fac1bf45f78bee17e46c24ec38a2e1f4a749c0e30a2e56c2214c4290bbd38feaf789909b8348dcb3a4c998e320ffc64c4db19b4608ca15dc2bb1c7d36be21d850f1b4909f6487827c9b5b082433a4da7a9163ca421d4da58a7e3c2a6d1c0cf2be1364e29f86f29b23014c2af4d8d8a8a151c269942d0b2d36160a38d849af3424c0bc8f52901713ac40584f0833b14fc6bc411f823e06726c4d2970a2e22e26c2c1450071360e0ee8d7b871e0c4e189842c9af356b49d840bf859202fa6bac11d070932066408b609a1b36842d085ab1b2532ae0ae832507ba45343f9923f0ff616746558ed499e305742d5923e9957060421d4c8f895e2502640d47f013e537465547cb9902323c64087cb19e1320668683cd190232aa1d1c3a3287d35cea85829896af1bdca924b398b8640340e0843a9653171c40143118b7a0c424d5c2250b722642380c2812c611b6e2d287430e021b6a04fcb39013e) (ReplayFast.packedGroup 6 0x3d92121c6550af50826a0384f480e70f0c1e383bf0af6196432a820901ba01cc1aa86f10dd60cb46b9824308e232b42368d77191e1eda236c403195a375446992eb23a203742019107176e11b48be87c30dbe2e9a121c0dd0806157c52e81e302de25042e28e750f3609d4114928e80e701cc2ba420f9eb2126c24c80e501a600dc66840738af6195410480dd07860efc20180731c7201cc1e1857b0caa082406e83bf08063d6c10780371b5e12642e28f5904ea4a3a107c5591eb601cc0a383c3028a0d2c2bd86550412037432c83bf08061ca43798449284e3d646d282750b8a4a3a039c3c70af619641e183bf0f9619545e988f904121bdc92988872b0a11440a38697090e2f2cb1a88910e1a178c31482370bce189416b8fb5042a083c4178f8100e602e49c2834b01ba15643948d730de63df4366824300f2022413a87d1095603a44678cb109fe0552104c3c70af619541df820906aa1bc4377832b065a37fc07080e5032e319c7f3855f0ae9375637b8dd51b6d11b62368b189adb11746b642098aea0d2c1e183bf078e15ec32c86550452100c0a381e3270a3a9c05c820915b628dc7918d8f8112041c8854209828e363c01b86011e0612647ac82630112082c06880cf01a6371c6d1820902a210ec2684d8f828a051c615925d1caa37fc6c280d101ca38740448fe71eb130ae8538d8f0132493a52ed5c72e5642ec4aa4a5b9bc230aa100c0e501a63d9418d820104f126be4d78d148893112490696148483298c52e8a5b04822992702c10b01cd380e8a5911705463f424b2cdc712c92a2e64f8a6917c628346a5496599ea334417482788d771aec4b246ff8dfe2a2a4f3c0e52739259604c840313c625944c689e713ca3e54a5549af9a8632cc5fe89af1bd937f622d8d109abf570c7414d1b86a20dac33e90511c6d345e2f186252946182a688ce0d1c36346a601cd171c0637f4a558c02973f45f4688914322e119868d1919d2296467c8b391350cc218845cf8d5e97cf116c70647b788061eb42d98d77235a468c8a88ca5194e562426e87b717cd35de3e58e8f080616cc6528ca72512468c22e8d769c0308bc096495b9a4e39fc6708c2112b638026dfc5ff0c8319046df4ddb9c9e03946ff4dc781a2034c35e4d8f81ba429c33580d71b8d347e2ff900a99eb0b7c18d4c8584de1b323d6c6f70f591a5e68f869707ba321467a4d119c264364707436b86d63442653cdb51b72249465396531a7134ce30794a708ba0d62652ce8f1b0e362c6c78d332ca6329268ecf61234e128c8d54cbd9bb64b9c7004c9392ce3e549714c83ac26482c93c8caf08b6178c7024be1997a324c1e883d719051eb637c8eab0f5a37f25dfcbbf163234745f095f91c152ebe37b9253110e49e4a5385e5175d375637c8dd51d6932b665687caa5db259c1458e871ac64b1467352e39a4e338473b832525c5453ea5389a71d053d1e1378f589bc311c46f091a1229e3d1c6ed92e70f59495633b92550ce14b9e22b845b1bcd376e22c845b1bb5256e4ad8e76a5c7349ca878c209a7f34fc6054eb78c8e171475b8b8917824f1c5ca44c992463a244a084c912a94b765658a55159a2864a558ad0a5a71bdc37c8a8e9d4f078c37b90151d4d4a0607080cf19a13cae376925d0dc5397e80a90e89c97429c34d967a9c5f405415d8e2f1c96542472f4e398b6645f2675cceb02ba38e269fce0d2a1e346a364ca9b0d922af2687c403250132b65e988f91e56178c304873708b6343c65683cd1a7d4b3606e89671f2a0a2c8be52c792ce3e5295bccff16d94ad64b38a06956b05bc20189671f2a1b6455a4e618bbe51dc73052a98b9e177a548c6df2c262a42953d20b17a54a7632d857aa52b2f4c7dacfb511f14a3e8ad835122f54a1e068824ea5031f2c7478f23146d384619488e10c82384293cc6f725bd49ce24e956b293203946d6500bad1219c2803c9012d120912744c0351bc939f607080cf063539d64f489f113e628144ff8a871ccb0bd48054ddd880608a47ac4cd99d1e28da668c31b1fe933164be82788fa3078c47c8bd30f962f2c46787d12e5a1a0c79647d1842a1bdc3e8835f232a3e047b181571bb9219e1a89007193a3364668886719893966553917a9cab126cb4f86789c9b5634a394e338d5a1d2270ec4cf1b4938463778dbf11c137fe1498f649bd31a0c9384de5899e25026e5c1b32185198eb2e95bf0cc5371e2ff924f241a1af26dfc4c50ced36de37b86f91bfd351633e8d449a5b529c55f4c6798ce16521b5c36b1c9a167c7194d1186d63992323ce1d0c8e39542cf8e3c985730ac7448d2d19d638444ad8e8c995f36dc6df8dc725c6372a5fbcd11195e37945fb895b1bd11b6636c908a9a4b349460f4d2199a6348472c8c192a9e397a692cd2519bd301e6118c0704822fea692ce7d1bfe349473a51a588b645ca8b5d539214d18ee31d8278a09b11c45055049808e4b72822c55d0d99410e251908e95272af422d8a929eb71574b7549098bea24227accf591eb6128425291a49eb346847ac84a3233926764ce89769fcb1c94368499d9fca245c0ba899c9fcf559472749b99372411425090489ed3141c27e8f689fcb05dc7f28fe69dc71294251916a933b26747715001a09a50e48214fe79ffe12848004fe582f605e47f284a11fcd49b601a84769b67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f4275463b8dea259c65e920b192517f610483c3077e0f1c32a8249041a08bc0c884af12ce2ee45d585fd1bfa3e6a0c8c20904de0f0c1df80730caa09241e3858504120d4c110822f045a0d247398191003a5a9c4b38f95080618ec4a0905306721b6411996d525b918ee1e183bf00e6195412483c70b0a08241a98221045e08b41a48e730322007431d833909e208cc95d8fd28c770d4c1168221003a1144117820d077e0f0c55a4191803a11444b38f95080612bc21f890114ba175c8298d6b032241bc31d85df25ee1b6231dcabf159a2b2c7cf8ad08bfb259c7ca920b1cee39ec2fe8e7e8baf10fc20f87d309b116164b380d701b21aea104c6550492259c327820909e711445dc95c31755082632786550b0a1bd41e183bf0492259c7ca83c70d56082432786550b0a1bd41e183bf0492259c7ca83c70806175c96884f3197a467c7e8872d100226bc26f91a08baf19541e383bf0262193c2758f59197a18eca0396af1c0636ca104c64f0caa16141e183bf04920f1c1048355063a1bd44b385d684130f1c10492d10b0a01cc12492e909ea177c79a95ee8413193c32a85850dea0f0c1df824912ce3e541e382090d570d5418e8bb91756541c69f4209878619541df824912ce3e5420183c71eb25034104863a8b0b09240398655077e0f0c2c286ab12b6015c2ae83550de20cb44a0886f1fa602224adc3bf12ce3e54201855d06aa0cb40b786d9140d1aae327855d01360d548448a5c8b0b19542c286ab0eb5225e04492e91fa51d6e77f83548d570f1c0a3896709d602e495b4585878619541df824912ce3e541e384030136480c7ac85850c8b39cc2af4585ae724b444b38f950806051cade80892daa2444083915b0eb5092632782490caa15e224ec45908b62d92232c7051979092603989b107860efc1e382491ce6157c2328221069212744c783390982131c31a94e70b0918d60708837255116162fd8c530ce512762fd8b2729ce19da232c249136239cc2af83c3077e195464085fb078e0d54375832b065a42246f1816f1202480c02b85850c6a1aac17691f30f361912124c3c706960d4c1e183bf028e12741248989080611944ad889717a526262ae886692b73c0c8b94897877e0f0c32a8f95112e1a5a232c353028e0efc1e3834b093a09242fd820b07861954640845110ce56dc22c86f708c9219e104860dab7a09e2232c5592a161bf4232449d8bf626c43718c530ce625f414996ab01a2598a232c72d28fa1d9468a8a8d1a8632cc7ed8dde80e70f0c1df83c700e608341a98221045e08b42329539093a0a644ad86550c1a219c64184030f5a03746928ca71176491c44a88e522fa351466189891aad183600e8451045218324d3c0dd1c71183620181e31cbe100c75388bb111218344d385e31d02280c66b8cae92b70f1c039822f093a0efc11082990786259c106840319023e5452d87ad12b622ec90588892a422f9a52dc073045e0efc11083c308ca54e41168353041a007422889671f2a32049058e7b1cfe397471696590a4626a2417cd27050230823e8d61f192512762328073069208b41178221078e0efc1e1849d105e1f449f189b388ee1b9c32047d1841a1f447478ca711762224a538b5a8fa3083443387d108063d1a433c7cb17a62f8422d92a6905f0efc039822108ca12741a4822d045e0d4c1e184031e5611f422882290cba1ca41e1822f1d4e48241e181e3045e1bcc2f086091cbd191e2638db128f1127611083bf078e19542fd9255098e15cc2e2920307860efc1178c812a720d24116822106a60834201801d0dc6114437986fd093a20bc3828646905f09bc68e449d97a626cc7ca446580e608b4117822106a608341e183bf08060f1c2328299105e037494a849d08e237545d78d25194e3484601852317ee115c8d0449d87860efc039822f08ca0d4c110822d069220bc24e847526ae1ca432e449d8abe00742a080d9126212741378ddc905f0f1c1df82990786259c201865519023e5452d89530dc6007423a833909923ada232c3c700e608bc116822106a608341e183bf08061194236847d195a375492988870fa23d1c6538d3319491f4693985ff1ca911f6795855e88db11d419c89010bfe376a232c22f045a08841a983bf0caa26c42fd8573003a0ce44808677164e488a039c0732a7211b41aa86ef08ca11b41aa8073078e0cb4195847d25a213d43dbc05709572404278447d88da0d54375831d00e654e4844847d0f6e03741e183bf08060f1c25586f11ae61eb4196832b1c721f0c2289281032e234c92991d125d6490c6338bbf0dbe07dc9138e168f87100c107c4ab041d1ede1df83c312ce0f1c32a864f19021bd42ebc95b1f2a1b7c69f447d88da0d5419586ef00e654e41e383bf0786384423e85d70c5325946ff86732d5a33122ebc0732a7211b41aa90890caa15ca23ed2d100ae13d2236c57504860d2c03983c3077e100c1e385f7028e05140f193850af611b4314847d1e46175c2ae8403041d18a696880892b7a13c406780d31b46118c2ad81512de911f63e5855d0ab21ca43798f7d0d9911b69c2840308da11f431492d1011209d42788dc71b4612bc2638e5922b6219a23ec7cb0d2e2f4c47c84870c5201e4ade845108fa5612314c2790bcf157410444ab8f962f4c36f8be088db471c8b5924f05d2) (ReplayFast.packedGroup 6 0xac1cb83bf0dfe0e8c32782730e091c7617a91cb082244947a19169102603dc25187610fc65722382c7051f2a100c1e38aef05ea3abca6d47059f2a29a46b18c9f19f6414419288e70fea45346a546ff8746193caf246c98dee594a0c7c9671ace327c5f1818f19f514664b38c2d1a5e3a346b48cef2d16146234bc1bb0bbd0e8e01583970746197233cc55d1ccd1926a4c93ad0ce118ce7be8678874700ac13b83a289e724d46f64465919e05dc76043a388ca00ac1cb83c304c21a5c3648705074613cc1df84031f2a32042af86490c663d62324c6ed0dd22d7432485130fa50e8e1e1802b0d2e0efc20183970e0a3e5423286c9190209841d185570dfe3c0c38e834718a51c762fd83bf078e19cc14980e5166a2e245038b23178232ac31a46ff8bf60efc491846b13620f1c4708c530ce626d413d8a070dfe30b46978e8d1ad2146467746ff9f2a2cd45c48b9519e22c8a1d1c5fb0abe1ba42a083a3070e3d62364c02b072e15e2355cceb15991a5e1a7802a88cb00ac1cb857a8637297493e427fa93249cc01b8d1e84932e0c2438ba480e75b44322402b80e6196c01541ffa27a13c2015c57900e6196c232807304fe195c18d846b1246114412483c3077e100c640857b2a72597c38e8cdd1ce62384379835503fe180c10686810d4219a406f84f104de4aec015879b0bbe167437f8a43158e2a8c2438e848c5351b4553431b88ca114413f824900e60f0c1df84030cb6195c1ca833908e200ac739831b0c52015c9c5806708ea177c26496548c7f26b41aa462982de1b6495a446580e6195c32d84648c0329bc31f8a7688cb0f0c1df83c704921804640862908061a5c96884f508c91a5e640862908061a5c27594991eb11a5e6408629080611968b98465190118a65f08bd308b600aa300c27f0c8a12264b3895284ff01cc32b827f1cce157413fc0730cb615e418d82490ae20f0c1df80730cae32040a3840304fe259c7ca848911f23d6213fc31b0ae201cc0a38145069609fc13a80890da2032c2ac8e4a84ff092418d85710e3a0f0c1df80730cae32040a381450696100c963855904fe1bcc9278099214d122613a96bd01110c6e94e807284ff53ac7ac42498ca601ca107c75b0abe08841168f2a841318046154191ad5a0c6a039c3c3077e100c039819104121f2c1078249134e122432c83c7077e0f0c2b8847104fe0d5411686c884ff0f1c1df86f10dd61bbc19587548493083c1e183bf04121f2c0c883c7190208bc12489671b9216cc6e18bf11952342c2f5827e841f0f0c1df8209032201cc1e386970cb218a41a98221045a083c3e58403134e08341378cd90f96100c36c8e8f02e203846ff87ad194d18a610483c3077e1f2c0c88403134e0f0c1df82090f96064420183c70c525ce435583550dde0cac6ff8837250a27ca355d2d115b6014c6c7462980e61a5c2b88659041206441e383bf07861aac1aa86ef065618a2355c841270a4a040a886ab1082343c2ee88370b2a1bb46ff46aba70a3cd474787cb080628dc79192f90e6a13d4268925a8d2f0f0c1df82090f96064420183c7190208bc096896701ba16cc69d8bf11b9a3ae4457420983220824117822d06921aac32e86970e524f8a34bc3c3077e0644104822f0d5601cc34b84031e8e23e69ef87d309351ede54d848715711eb62f092788d934f8c4d984708d570824117819100e616162b8865c841f007423e85710b09082603983c70412196410786c906aa0cac196857108e21aac96887b68d570efc1e183c70322082432c80730d920d5437885710d2e083c37586ef065611c43aa84031ae61eb4196816f08a21b6435586608eab378c6ff84c1098e18d2364c0730412083c32c86bb8ae2399a355d2090bf919863648aba8bfb4c64ac28ac2891319641e383bf0ae217f4238420f841219640c883c3077e100c1e3848901ba1aec1aa875b0de21bac19686971ae6083c968826304ea1aac082886f26fa50b439a802509ea126cb7a8661093a2dac22b87548d574b441aa832d02de1d6c34b840311f21aac3aa9285153a2aea355d2850d5523e63ad8697080646943aac0dd173d083e1e183c7077e100c0c88073041219642b8820e8913082432c819107860efc1e386bb06aa1d6c377832b1bfe5ab43aa92d109111f4622d87d116fa2dc42d58b6e89131a5c20184f509111f4622d87d0891345cc88584888fa32ddc5be83d51ca51f0e6db8bb117522de45c385e313911d564b2875504f11aee03982090cb206441e183bf08060f1c2b886970f861aec97480530bbe052c04481231e16595235dc6bb2932014c968865909ea1ca413a8f070bc2456c3e88e6f1c56121c8ba47d192d62d5a35dc0531b8e0222355ca171526380a34bcbd311f22f847b38696841306441e183bf0806082412492cc8c7711bc88c4249849215e22fecdbf226d09260c882650cba4974237846711c20d542ad967a841306441e183bf08060f1c124820912ce03741458f951d72468c32e95e105324544688968b08ae17f48d496cd1bd6350c6f79653196517f624f91ac849306441e183bf078e1d6c0a381450412161432e89610c2908260c88e010cb9064632a81910c9e32020c8c3c30492259c32a83c7077e0824106822f03221bd42fe84510fa22ee22fec3c3077e0f1c32a82490412083411781910c76)) (q (ReplayFast.packedGroup 6 0x1d124f1c5dd20b11d5604f86e90abe11443aa8baa92ab379c7248d2719c239dc8908c208eab570c355ce831c6a11be99f958484a70f1c12942e383761d1a129c3bf04ca0e2c0c7839712ce0f0c1a382530af50a5e1718d5a84a709dc130827304da15e412985b928da33cc4aa42538cba1744b798611227e11bc24c8253052e33742a1812e852f066c0db81c30bbd094e4db816f04a6082c01c808b13be278c4f2867d0d55094e0b7827b23ba0a5c9418749106e2ef4641859d169626dc22882530fbe1d543fc874a8eab3a747518e971fba3a42129c2f50d862ff46148c1104a63052132c3c704c91d2ea6d8aee8e3b5b8c7004697852648cc07080e50d5e22a43a545779fae49243a24417ad4a474c0e1874885c71d5472e4265872e259c4a983bf0716063c1cb83c305c6099438e841705c60e2c1df818f072e008c2bb874524665c1c32e4577882e0b8c010838b077e0f0c0c7839704ca0d1c34b853f20ee15da34bc6f32aaa250220bc3c312ce0e2c1cb818f04da09cc1308277077e0b8c1328021082e1b44171826d04ee0efc01186e70786259c1c58397031e09cc130802104ca105c339829301a202dc34b44178dd21a7439d84170b2a02dc067819684cb00940118a5b100e09943a187452e3e48cc33a426584ca1522403c0250dce2f2c2a4975b0ce6201c3a44549804a008c35786ad0526134433b42e3877e0e2c0c7839714860b8c34e86db213215ea171ca43068e0e5c171854904ca364a2a4c347072e2a2c32e42e394860efc1c5818f078615243a187450392100407282e3179b19cc33a85ff09a115261c5818f14861524552d2c915492a2ea098e008a930e2c0c786ad0d5e19ec1df8a43038202e41a7834704ee0984139826d072e259c1e196150a921aac2008a8b0de6391433b4a8b979a429a355ca8b0d5630b20e0c19b0382070c3a34549872e19741df838b031e1abc1498033019200dc2a485571c01105e374873b0b2a164c0c094b12932105a403d23305c6100401b8806948702e43fd86968e3b08942bd46978716063c37386e9069e0efc13b826104e609b41cb8967078647b49308579227e15ec34b91d90b72164c8298181082e47f433944178cf61ad439e8a8b082e1aae5778ec1119e1aac0bc871d0ff329541e68a42882f105c5ec87f917a1105e46784170d551a5e3738bcb1ee6323c3a482e30d2e1002647c27b0cf61abc149803302de320e61681cb177a2bbc5a582f52b921f7c4558a55207e290a616caef1696105c5de4c2b84c61b32601d3f50e851f7e3ef8ffb1e2205dc8314bf7950e3d7a5f3c0890d990806193822f0716520c70085f521521c64030865721720f0cb758ac308ce36147f380d3011208025f1c04104752f860a0900488574d5c2154bd38de21bac6f1843f1f9213447ef80e310052f2e39d971f0ce12efe2688fdf1c652edeb46838097635714935455b828e05142ad4baf993224ba5d3c3172d792e7e0588b6582065af25aec7191d2a2cde91b8f5c964f180c88e464193621902592c74f025e3e141bf4ad188ea0ce44808d1e959b115c22d8b6a959709e496884f092cb0c9c1c2932512c92b0ea418145028e429c19383bf078614fc7448d85048e082c1478aba843719c4b8f84d101c6086caf14abb94d2578c1bf81c7286610ea55ac6ed14d25b14a1993210b292a7671282790dce1b3c3394a93849629a2537c03108ee5b42320d0a70c8200e22b2c97d24665aac2b2837e94d34da4b5f8594900b201492e497f8072133c4bf49b3828e051447c45e78bce1b42266c69d0da20c14b5580371365089e34e9523028e051485386710786089c26685c323c5296e34e86db0da21b9cb559704946f1a7434049c9844a15ca4d9d71f09a21d24071821a936303544a7925d02da5b124d7c2571c49259619383810786520c1df931312c9269e38c83fd04960e024d1c221116e37944514989911e234a4b2c3850acb159413c495ba14e00e4a5086710cee1abc14949178de6157c22186028ab7245c30180390de6156cb6849359ce6007437992370c7d245e23194a109d523e638c88eda14e1bcc7ae82470dc5100ea97840290030c9c73584c706aa088492a86ed0dce5ca4a3c943310025b12466c5e30c4d21ae34195c88c8f22dc32348138a7a32642dc890507fa51542e648058dda5b3a400cfd70521113e2ae88f9089d1fee1c5818f0d3a25d23e5d0b70a7e473c32e46db8d3a1b6a2c4c5b9216e162417895588f5b05746a4418f831e195c1e3802b072e1fec59187cb00560efc3fd818f072e194c59a8aef17561eb45d947fb878e063c3e583bf0ca651fc5928b37175a2bc45da926f10d6230c3fd88cc8f971f2c1e1802b072e2d2a3e5c3c328fe537465047ad8bc61bdc923872d101e200440292788eab2afc6708d27185e38b2385cedd0ce11c1673b8de71ce239fcb5d8e488dff3edc49246499b921a2c6e14519a9324f7ca364403a14e364a1d1c91721ee12947c5418f80560e5c4b38bbd078600ac1cb8403077e0e8c1e389671f2a14640c7864920a223b440a841105ea2bba0c7c9671ace327c0c7867f0e163ea2324c96719ce4bb461383d713450e8e32783a2880700ac1cb84030dfe2ef2201c3c3077e100c1d1864f1c0217d4324802b04ee098413983970dfe3e543828d690e3a0f1c61647058786) (q (ReplayFast.packedGroup 6 0x8bc1a38578811700bc129808b01be0c9c0a181f30cb248fc5ae8263013e41142ba41f3811615ea0c8c71907064c843a3414384a6037c193802f0237520c117822681bf022c2ba80df0786022c129814702361964389923f013e15741208be682370f0c4b3829681bf022c2ba82530786022c2bd86590e2648fc04f824101be088413786cd06720e541a489ac81bf1c4c32d83c707860d541958bcb0eb6019c13c928128365892045c02f04a6022c06f81430e26046c1938b5d048e095c19283548237050c38982530116027c06f8471005e48fc08d8dc100a61b3208dc14304a6022c04f80df08e248fc642825302860f1c045809f005e196c08d866101be45242fe888b106a0f0c3898471247e0d5418e84cd0b3a1b3403c84ad0f86147c4fa411b805e050c3898253078e27941e1865b13c6375c045809f01be11c491f95dd0d9a55c4137827506aa0c74266859d0f86064425881f302360cb428f864483e740040f98b6b180e3d345fa432d8236147c5b5832d0dbe2fd2196c8cf05ea05d454190e0864b3cd459341438af2037e045802f04a615c40a1809f01be0c94193871916ba269c64c93af0d6e091c193826312ce0cb44a980e6865b032c6c293570d990c964b3808b005e027c2b88b6d064a2eaa06fc08b04a600bc06f83272906089e12b8b5c81bf0f0c4b382530ae22d2c503822701be1bac8a989e30f36538406880cf08024a1445a8b2281bf089c11682210116259c1298571005e050c1e38a07078609bc06f855f003a1ba44f1951b0f35037e129826f0442259c50383c306720e5431f816f0f36571c22896a7041a20dc06f868122762554132c6f71829089e1e18967078e094c2b8802f140e0d543ad86eb136e27948a989e30f3609d413241438b0a022e04586590af1022e04589670cb2254c0a3814512c208bc05cc55d0c29022e117865904a6259c1aa875b12a618ea017c02f0696022c01780b91f9215d205cc08b0aea00bc129808b064e02e41178807247e09bc82640b9805e0cac19386eb04a60f1c34b86d301160cb40b786ef063a1bc44b383c31bc62f4c339809b23d204b435786ad0a9202e40a1809f13c613342ce85bf27a61b34a9a80790f8606444ff8a0113ea178c7d2419183222d0c32284590a3e59b20c8d2850322147c08d4191962e0f34595414397561bd45a58a8d24a61fd4521408b805e0cb4193816f06561bbc37586f104a60f0c19d854b01163f24744952f03c60f1c1a4834b0eb6250401c8bcb0da611444db863b095e00ec02b809f0f3609e454382ed2d560644502867301d219ec36588ab115a089c41f88310fba12b403f876b2522050c00382a32045090606780d31651089e45588ad110a20c430787b7094d022e017834b005e0cac37786eb0de2094c1e386970692378c339875b0d5a5592017c253005e022c113840310823cd423c82410e2648fc2ba8bdb2a6e01c450544cd93c6177a201c08b005e094c1aa8221045a0904389857517b654dc46e4241805e022c1e189c904a6022c32e8227845e3804b758354811700bc1298967078654bc0458241028a051c20188f90e26089c3e5829796962a2c5034241805e14fc744825306aa3ceca45408b84a608bc700855d06a900be1298297026200bc79a871d08f2022c38c8241247e15d464c92d9070a098c505424192ce02867268b7a81170a5c0178f350e3a11e4129813112ce022c91f809f190a00bc14b8f3523f60f0c4b38253078e04c477b884114b61c749c2808b0e261bcc2f086970aea278c04f923f08f2177cb8f86750cf61334366824100f209d432280a111f61eb464e48fb9f4a2d0a322cbdf1a82283464844cd899a2ea44b58609111621646a344cd899a1bdc36f971d115e2fd2266cb6b0a3e0284a9586f9196d022e37a8bab16f62db445e958d08ba481a017c29704a605140a3864501161c6447c8e95005e1124131809f072a1b32045c297028e05141e384cd0e2615642b886f3214e03540459624899b0a5c0a281470786259c4a990a7078e23ec34e9705099a19c247dc65d0c8b0a5c2ae8e00852f094c1aa820d045e0a5c38c864504ae027c7ae85e124f22e3c5ba8acd2af5191614b825306aa08bc12b8e95005a0ce4322429784a60d54117820d078609bc14b88070e2615d466e89e30f3627d44fd89ff2c2227da403c22f041a0f0c4b38b4b0dea494c44387f5148630a214bc25306aa09bc117820d07860f1c40381e3052e1c4c6eb81c10f3623ec4adc355045a08841e38e73025e256a14bc2530786259c14b8bd124f211442f189df0c89201e40386db0b09201e4ce8806951b2a345639139152930a66968ac6982b48248a74bd1a4160a5a4cbc9972b252f2e12782e724310c9637b845916462ee45d98b89166a2e5438785e5064a14e480b4ba18b721cd46c685510b263884a164aa58dce5c12545cb2317122cd46178ba094bb486c7164a4396462e247ed8b34900f1ba437388070abe19dc23a84cb2ac9267637486e7100e157c19c8f0312020a4c357867084a70d3c1294755975638ec6af4253878e0e5c2bc839704a615ea1a3c5b929162974a364253868e094a132cb2315de28345c44253877e09944b3839704a6195c503838b031e09dc13983c30eaa2a9435b89e3275e177c2df809f0da226743538395136e38124f2d1dd2506) (ReplayFast.packedGroup 6 0x3cac13f84c72e52402c12b94332df109fe100818f0716520c110822d005601cc228820d078e0d2413f822f07860c9c4b3864104de1a0434f8257164a05a495085cf24160d1a1a7d6b91ba10d1e73f83471b76496468e422f845e17da113c16926ce3942100c3c70401083e34e952323c508061a7820f044e1c640158349082a113c10087191b820184233c05909e9113e193802b028a0d4c71285f70893091c2ad4415864e1c6434e85a507fe4d1496c8384869f089c1079483069228dc2bc871912ce254c05c433b86aa088448b42278af615e41a4820f00563374a9c865712ce0f0c04f834f082a16e47e496d7087651b441b8735036e34c4b89942f162212bc52c84010cf613d41aa810508a2083419d86d9044e274c3554227844e356a1a7c02b07860d3c1a9855d09ea112401b8394889326f427a869d280e1b421d1c487211d0d3ea9c83c3211201cc1aa82210d020d3c34e80cf0bae08ca1cad2d1280e016413c928701610d3e7399089124605c40cd8d6a86931974100c02b045e0802107c3c704da083c2bc43258e96234c3fc87f11485083e192802b069e083c04f838b12ce0f0c2bd89750ff619ec35386a523ba0d242dc905329165b5c21d84512e2606dca0f833b072a233c52e91e10d550e566138c1108de30821a4c57b124626f4228875486772afc5638aa3267e17f2192c20f0cb90c3ea0d874884a7008c058420f805608062fb857882a709545db808882875ba435c40a181960222017c715135d00ae1df8253005e00ac10087150cb202841938153041e050c187822d1b810c3e0508253005e00ac1008715064e054c10781430cb20f0c4b282470496370479a85750042180c379834905c2086eb7793210bbd083e0158715064e0f0ca418221045a095c10d83850de650ccb90415384a600bc10080a102a60d4c107802b0e2a196c19383c707862594125832d0dda29a41c1811d1569083e015853f2a5e3a240a288a31585054e0508253005e00ac19382010e2a19641e19483041e0834110822d04ae086c1c283810de6054ca1983cb0bc216542ce9279175a0c3c97286f90dae23046fa430f8e121c1c714429785ba1b42132c4871a2d086e45b894f122908062bc80a10786094c017802b064e259c28c821b028a051c100857b04ca050c37e82971756095c37b855d0a7e2aec06880e101120544af185950796167497286cd1ba10a5e0508253005e05140a38265005608041e1829704960c3c32e42978a7e2aec32e80d101125712132d52f0056268c5614201828e05140508253005e00ac1e3822f040236bc23382968437028429f8253005e00aca41820f0abe08bc18d420980560d4c4b240b9864e520c110822f045a24d2050c253005e00ac0508209067602e438a8659064e210419240b984a600bc01580a10e2a0cec19381451c4a091c11b81470412196c32c83c30892098c2ae857103c602e480a86f714065cb492388911d762e6a05cc5c501ba0e8c68685b3220502864b380b9067604c405040b98786259c0178209017208bc106821b04c902e62bd83c312ce00bc129802b0412254c05c8479089e092c187421b84361bdc236924712f622441ca84591bd637b4a988dde872b25ec3248394861f2e9c1879344889f0cec2ac814704a600bc0158209174e02240a28327078e0f0c71286e7176236142278e610e6a135223cc33b0172195c33c446d9be237447c08e8681730cec32e8147028a259c4a9896101710cee1048253005e00ac19383c329060884117822d06761c5412b83850702253c0e28935080e039431a857486770824129802f0056520c11783c312ce0cec1068265197a432219dc253005e00ac104948312ce254c117822d044208341e1801d08a20996132821a861f3a4c35f421b868e1c12104c30f06a6094c017802b078e0c3c10d83c30412008c01285650af2196c38a857512ca092c19d867509a25c7c3e9433b9d861af2104c253005e00ac187821b064e0f1c1e1833b0cb61c544b2824b065a082408e857508070e0c1a4d66f2d7e177a19dc21b0af10c3e129802f00560f1ca4183c312ce080410d8327045a0c3c1068b61175632f4905430f8e2a095c1c283811302071420380e505d6493c1878674851f1bdc9cf421b84a600bc01583c3064e083c0a281471362429c147835304350a3e7ae86f3048e3caa10dc253005e00ac4b383c704020cec32d820f028e0f0c0a289b1214e0c9c37e821b0072401c80584cb0af60a3c4be924f0cf60e541318348872b36ec6e88d9d1b521bdc2d595d08693094c1e3827f0d990d1e5ea8e7e851f18d414988971539086e32d8037048e082c147821b0d9e15ec44b8278867700bc10781470786094c01581451362429c1e3820100560c9c1e3832d1eba1c5432e432d848e092c6ff420f84a600ac1e3820129060884116820f15a211b214bd2990c2a025c4b042418d3a300c2d242279a4e0f3467041f39ab639dc6938ce12616308208dc82f1ced037e291851f16d1022e37685ff08ea157a017c02f0116037c19387192452046c2ba81439b5e52846d2411b805e037c19382530235037e045802f0786037c0a1871320ee15d46d78da5069652820a1c57b011600bc1e18ba12dad037e045802f0786037c32c871320ee15d4a458b391e5237ea06fc57b04a6022c0178fc906aa)))) (q (q (ReplayFast.packedGroup 6 0x3b49f24635811e0792311d3170f61170629f85c12db9185630a8dcb20b518560d581af2129182e07e80f51ea518062f1916c819b14fc066922c8bff19ec44c45fd898e43422fbc5a316fd0cae0ed832a8bcf3c0cb9145d78e32326434e95230fed16d629f8bdb239916162f1964a8aef11646c345658bc621a22adca89151e115c53b4549a29218021a4c3ef0e324a5c29a88b9071e1abc12583491ae114d61c7824d1f1259c499045198a7e3a22276d0b9121108161998204899b364c69b44cb8dee405a23ec02b276111e607d91ee88df0ef44d5446d8e1226a2227c1a30c45112619c847c882b06dc21d440383ba4df21f9c43b02a2369a1c4cc6b11850c963549602863714fc192831b07110f364db88251dee02dca458fd2878f240476a43a581e2242a1cbc17720d50e562438b4485f314fc17c8d92871706e41bf4389864a522a1a9c3e72d350d2eb38932106fd0d261c786e70dde0fbc4d386d4868f071c21d433d885a0dfc0ed816c867712bca3d432b83ba1582192c4091b5d0be6a318c66851f542c7eb96ab085905ae26389b502d6393c28b80e30b990a3682e93f884ff0b2420782f8845b131c4da8dc70465089e7038df7090e362a014c1ed1d9a00a2110c0b7182e0e9210dd70728f60a4c0729564840b1c641024203a0f6080a104c6a92e0d08161ff81690711080605684e902fa19d20f9c28d154a0cf20c7d205284505f635786ad01cd046e388811a82a7542c2da414787e21aca0a2c14516de14e45b841458a6a14cc5bf411ba73648d205cc0b9198e1c3467340b98e1e1c44718405ba37e016a055c0e101c60fcc651402f90fe4aaa015c3bf00561954017407392ce2d2a017c0ab005601cc38d8327005e09341c09513038a193c4b38f5d25b2520c1068bab0bc21bd496f40ab92ce01cc015871b064e00bc12683812a2607143278f5d25b21bb4a41855f041a11449058baa80e700ac0c7871722a6193c1e38b550786259c4f2865301561bdc03940ab82362afc52e8e9b03e500be0158653005d01ce5de8325169500be1e18967071600bc1e38b4b177a2eac37b8324805f193c015c3bf00e602ac05c802b005e15d2015c2010e2a0c9c1cb8659005605142248e24817300bc10080ab0e2a01cc1cb802b2a7202e42ba402f80e6080405587150cb200ac2b8802f0d76119c6e0402f84020e5c38a83270cb2520c12b8b37005d02ae055857507860804039818f0cb62d4c05587130cb200ac2dc81470d76370479a805909d9051e039818f0786080432d8b53072e375c32c83c70e26278c055809f028e0834137879b152219820a3c201072e063c2de85b900560f1c389865906aa0cac0a3955317960094ab880b1020609e20a3d2010ffd02ae039818f04021c4c1e18147015608041cb85590cb219e401583c70e260d4c1a5855b0de6081443341478e2603547638802815700ac10083970cb24224739833a80e701cc104857480e700ac10080ab0e2a0c9c1cb953900e605140a388ec80e70804055865b00560824a9c83c71b7e12641e1817d0e2a0c9c1cb8659290601cc739820d044208b445184510de6191c11381530bc209a412b85c5070251c420382eb0cea12bc10d8b5f1a1a49e40f1901517de34e417a90e684370a3c2e281e3202a38bc78e420982fa02ac1e182010e2a0c9c1cb857104fe08241258403023a086a13fc17d01560f1c10083970056196c32c857110021c541e183272906083412b8f5d0bc20d1c74792791b722fbc6da8d3904fe2eb21a3c3470c16222c42c834916f258bc5c943498fa2482a1a3cbad16ea2e945738b4317521be413fc683115d05f60be857504020e5c0558327005654e44d982010156196c015817d2a720e5c32c8327078e0f0c38a94831ce6083413486f30bc249e40f190151752437c5a182f515cd05f60158201072e02ac19385710cb2027c91f8715078e05f4a4188292b7a1b320bec201072e1964110822d04de05f4366422f9e923b8c6e740ab878e00ac6df8201072e063c32c8713078608bc37886ef0696378c04d95db098e15dc8448e110ce615d435789e30156260c2ef40ab8e26278c6eb900d0b7e039c055808709ea1e6c2288a011c7627fa117c02b2a7208ba132c57108ed08be100818f0e2600ac117857504ca05140a3855922d61bca132c201072e063c2ba83c303c6375c389865b005619640398e7306aa256c228820d044209bc0e0879b28f2167413292330521099604f879f0cf609fc5318a65146a297c387826484ff09fc753920b156240544bc427fa416293c1e68a3c845f08040c7871300560e5c32c8571045e0d4c4148841072a13d2117c18f04021c4c015858903820f0c1cb89e30ae2375c32c865b06aa088413788a30d2e1e6c09792d30dda19cc33d8a0513e222bc4f44201877e15e41a383530402063c1a3827f07160d24015807308a208bc1e38967174e09a434082330cf612bc5d58f990d5637221a3c27f0402063c1e3834900560c9c1c59483028a051c22786e7068e1054236824b08de46e4a978d8488df4d1460b86bf0466038c99e446d84f20c5ca038233120213d220ac24717610d1e2ae95bc84ff08040c783c7069200ac193838b078609fc0a28147136219048538221048e082c2f3866d0d9e2b2a13fc02b069208040c7832707160f1ca418221045a) (q (ReplayFast.packedGroup 6 0xef44f0823707da0fac2ba838f0c7e196c35e817f01ce03a40cb838105760a3c20682db004a102462242db89b2180c3df86f3154e15643cd42bb8a7e0b6a147c41d0181065e1e2865f07da0fac07380e902fe196c32a86bd079615d41c787150c7e0ef4206923311821fe40cb82f107e5065e33985e10aea0dac1678351115e304c18c82ba81830e3c060827504c60e2c21640c1882a0ef41c783c50aea196c32a87150b6e1fdc19e838b01820d2c2c98de301c2038c147842d002221fc0cb849b05da43ec41284510dea0aec5d48555173120963668adb0b6634345248fce8b6f0ef41c783c50aea196c32a840d12fa095c12e85b7085a03740cb92151f22209424d946d15b21efc68686cd08a21bd415d47bf8f7e230237ac6f70de910561e285750cb619541de8715071e10543fb833d07160dfc06080e101c60a3c1a38f65032e135220ac38f0aea1c5431f8655077a097421692150b6e509c0cb841509a916de32d824b0caa0e3c12e842d242a1af47c881cb04ae0ef41e2897d0aea103432f85b70ce65b149b780e911820b3c686835118c21bec7b148c1a2c6451c9b29112916f40bc80d8ff3073e4a4a45ac5130bbd1d2eaed80e68287050ca7645f786a231842d08bb50bee2d8a0fac1f5236517de5c5874b177516862d085f683eb07d425184a5236122be3838d3c915b107417048a39fca177a38ecdc505c2157a34bcae315c216ac57845f9a7be526424c84470b25106698191d4865b5264b2f84ea85172d845d98bbd17822db4341841884630d2432983150c920ef434b8ba70e3a15941f580b083f30ef43278659069211a40fc82312bc20a2c06e86fb053231fc75642318cb2193c1a48469077a20fcaf0849903f2016c14580dd053208c46e88e3d1d0e5a2c2439158846325ecae8859d2aae4ac427a41f988d257841de83490bea04b46ff832d0462038496c81f8865b0cb42fc8dfe91331be437d8c408bab1754a4f91d4912f1bb41a396c515265bea3d5c9790f563d8c4928db52952365243fc7150c7e1fdc11a972329ed21a637c86fb18b10aee15d8bac90cf06e41c8469f8e361a7a41ac0ad02151fee0038141054a406220ac41505f10e2e1c5833c8f5b102484e473984322c1cb288b0e8d775b1433b46b386fe245493f816c8acb1c14119883f26f10c6e18a8649077a196c1a4802b0c0a194c2fe83eb083a20d47e985192916114418d8697158e28645518a7f267e240c517431b879a11d402b810a816300ac058831a86bb0c541de86490bfa0fac41a81dd0bbe1674368867b0796194c32d834906ba34a42b287e712f6474439c435d862a0ef432485fd07d620d40ee85df0b3a1b4433d86530cb60d24015821318fa28645f88c110bc61a5c243835d17fa220c8eb45fd862a19246c185610da1159669787ad1d0d0d662b88655069200ac1ac85650dbe21542fe8d99298a310a2b2c6f724a6224c43386b30ac90d66302835906061b7c42a8d6d292917f636f885517d50c0e38a863f0caa0d2418185fc86b31c5431f865506920c0c1a48571077a00ac0a687150c7e195437b86050c9217f41ac92531126159435d923312fa0cf22b2cc09181a2fa4602856518011aee3028471041a084c6278be48bfb0d241de86490e2a18fc2b8802b1b7e1ffc2fe85cf0ff6555c01080e7046a1aea433cb0918ba316cb1b8bc486b3482c93c85e306b11b5e7b2832d29ce09e2178c4c728f2165c37486ed0de2276c17883828723409491b816c85b74a6c36b4197877a1c5431f8655005620fc3018197068e0be41bf841505b5065e1e283bd0b8a065c2168d7b04ba0e4419e87f71992038cb7a8232832f3cc490a84d9032e033c11941978f52554a045c2f90dae05440cb8021011521062e283391a5605b43cd8bf7154e4404865904f1d423dc2417c82f05f120fe2048922906b039c2b090e51b5910567c884148b6f0d1c1bf96c506590cf6b3b95e281630f146c1802b0b6e039c49d824b067a00cc01080b1046a2fb427a45b78b6e12fc2e6482f8dda5bec4ed8c66900f07747e948018a7e5ca42e19463055d1aee04486ba8fff034c26082328ff705b42e795570ff6039a181c3bd0606106c12e80c11bfd1a5e1de83c5062a1b44195842d0bbe1a5c392853f098e5ca478584f113b603fc3cd4697ae32177c7e986968ff70faca8c47f98cb61bb419687f68cc3116c33047f78e2a1f7637686f11eb90d1e4ed83470dad1f4e2ba853f0e2a00ac916972911a211ac23189db11aa0e141318c9a8fa329c453a8a810f8629f2063c53f018e51e4b9486ef13b60e0c06692668f97338cac247c38dee52a23dbc459203a1cda265c5e309951eb62f18f6e8cc3121c386922719f2215c2ce88950cc21d0a3a5c74b263d1d6e2d18e528eab1c34265474babe63fa2322c7190c8915de6e38cf486b318141ac845d0aed1c763828c1729e91c1607390e50465031ea3c89b5018e5ca46d181c30a6d1bf638c8c950db51bd6ae1920b23b62c241098c228daf14fc63346d38a1a11f2365c9db2e511afe37b92e0869322e41f78d891932360c5d7834901cd1aee12582788d67084c4e846ab80be08d234fd513023a389234bd2a50465198633d8f7a815f02bc00e464983b65c621c0d69b20260e02323c01f14dd19161fb88ca8c83026495f463f80660cc41238e248c77) (ReplayFast.packedGroup 6 0x68435e86cd1a1a3d548b191972336430c034863481833d9406040f5849a197438a86f10d6e1bb412e826304961b5c060c6cd01810196032802f0416093432e95a70bc21c5419786b704ae097413180db068e0e0c1fa83ad18cd036e0f185c504be036c3668d0d1eaa3acc8b1911321e6563c8cb806901ea0104041972d13b60ddc3b6932f2ba2430c49c917b011e4d3a06dc1e308a207e475280da84bf17145fb8aa7232d08c619789db2969082e126865d0e2a0cbc35b95a704ba098c123802f107e180c063820b046219bc33c84ea8463171426d86790462016495892772706371c36692d90c2a343447b9163232e466c52281e4846319e427a420b8cba1c5406385c503c6569c2f0832f0d6e157c228820b21f23434879420b96ae40520fcd0151c762e6a0c6c3332471036e5ab80da82834da415740db8f56491c6a78e5b2c723062032c3c9005f259c01786590af20e3c01780db0cb20f141a4864f0cae07e414586fb16190076032801c81b719642bd40b79d9a2772058d1312226466c8c68fbd2309022e7aa90f32262466c8c680f30fc5017e37487dc805f0e3c02f871907de4a5c1a5825d071e017c38c83bd078a0fbc94b834b12fa092c29a8d89093622e433d863f013e0d24206842d039647e40de87a91de62b643668fd901160b841c18ed314e600ec03088b701622b7c286857b0cb600ba058c3571d8225646818465268e42ba017cadd005e303c60d8c250f6e307a017c51f005e0dbc508408b93b6097c0b68a470671017e02f827500be02c41c780db0e3618fc1f380b705760f149198653049a0fb404581412a261d3c2bc82f10666021c40388d5029213220a0c38f2ae20f1438d863f049a10341ab89db02da4b648128021021a04a42fd8089046a177c2bc96550abe15fc2cc8451095e082c8518959215e05049aa87c50f4a0634b8682811f4e1f3c86f420b95da2b9c5788f9f15d5017e05880db07ce0aec1f6808b08360e3c1e2871b0c7e093413c820d046a008402f816d0f36281c4f78a09146627aa06dc0b1016e022c15d80db04ea036cab88231071e0f141f383ed0cba228c06980e92d7a021c368849b0bbe15e4b2a826f0a7e0b6c1059233201e0462105c38f0a3223541c296fb0d8210341ab820b0cee25fc2c789672d9606fc098830321462564681806d26aa0b3485787c703561f8496782fd22c213ec8af4303871e30845e4835d17b10b6e29f89db06f605b496c97290c7e112206dc231071e036c1e282791302197445196bd0bbe042c2bc9655079a18f44ae423184c609742bc83e7071e0f141bc83710796197445196bd1fa61b446c9867b021619a41e68da504620b6c18185e90ece1c84560838914610c0e1c7831b157d0b6e50c876714350aee20e80b0842b00cc0108234816302dc04580b1042a1c6c29a85de844344ac2839130842b0e3c06d842c8163022c2bc80b71b060e3c0ed85dd042a02c438d824d1ef23e2210ad2e901124e2c010871c8163022c05880db862a1972058c0b703b60e3c1e28d8301160ef432e86c10bfa53d405891dd29d6066c2b2822115b2036c1bf92d90d65036e1c7840d0496095c073896709ee085412f80db2212458c7e082a314f5097e1be839081b723dc30a80da842b451c4ac8a7a81b75d1c12f8fac816f15ec045c3c5016e1c5432a80db071e18fc1a9865b01ba022c2b8814d081a0854ab8827504de098c15d902720224024998800685772b7c0cb8f2c851f40dc818849f206508561c7808b016e1c5432a80db07da0e441e58571029a08543cd82bb13fd085620e80db81160e3c06d827504c6192419e40db877a0e3c38a80b7078a022c32d86550ae20a3c1c7863f053203740a6840d06ae08dc12b825d085a19242ee8867115a4a6c45b8b0504322b7c5878b07032e036c91796831eae431410a80f72cf902de1c7808b0ae2053438a863f0caa0ef405b83cb078a48cc31982bb160a2e0c5d2902b20650aee1c785710cb6195437b873906b1065e10c8b0f0d062c1a05bc38f0ae2196c6c183c5060611c405b82bb04c6065a15dc715051f0e2c1a585de832f0f1432f838f0ae2053432d8655077a1034125825704ba25f421686330bba3d943fc86cd15b25b1446089db0b2a22dc57c8b0f1b0216ac6bf40c18b8a03742d98d0d2335022e1e2838f01161c5406083ed0caa0a3c1c8838506660c7432d80dd077a15d4417819b0b8a0f2c20682bb084609d40cb8131029200ec16d8aa7059e3c7c1a092511a350b6e30a8f5521e6563c98d42bb81160e3c3fb857505760bc406982da85e302240338d9085b70e3c06083ed04de022c38a8655051e0e441c283330c7e0d4c32d80dd077a15d441785c50fee0fac20680e701d2021c43d85f70f7d0aee1c7857510fe09e2147c3c5077a0fb41c785750e2a0fac31f923310fe106c32f83bd071e15d438a882f0b8a196c32a840d04f255c47798f650dde389401080890eba03a47d1915711824d944ac869682ff458c30588c081171c5432a80c106e21adc12e825704c60ef44f083ed0aea0e3c31f840d02fe48541e2923301160aec0cd8197121e348a0cbc5c50f362a9c7aa90f321863a8481c408b871e48541e285750cb619541de8715081a197c3fc87ff21f62b6404585c5033621043668d0d118105fe38a865501820dc412e825704c6))) (q (ReplayFast.packedGroup 6 0x193c04f8d9f25f6230c015951118850aee25182ba8143007c05042dd9d8a3eec2518fbe85b75b1c61c42cd821e275a15dcf4501010a467cb835f1f610a3619b83ba85171884284957e84f70b1c4ee425f9ea23d542c08f04845b07ec015823482d705ac116424d8bfe1b42123c2052cae0e32118c4e323e2059a10fc0d1019e1002105c0ef0619081627c84dd11b5080624f8c8a83f30ed4a6041c18f2a20842b385071a9a1e820c8c04301023fbc07990da831b41ec9024183837606f4806417fae5e2a620b4d00d0f3e16fc0be41418bba50b42ca411f916a21e207ac02124d9037e16e879e81b7400c78d817720d9031e24d849901a621f2060c7ad093102de7e38ec909463f2a057c02106664f8a032c2c7016d00761218065013e007405787190af6022c91f805300c21b32057c065003a15ec06f83ff0fee15d438c863f015e0304a4580c700ae0ce45398e94818315ec057802f003a1fdc32d87190c7e036c06040df8e320d2c80640c18c8a078cab887190af607042ba809f0abe0bc402b8339019e485c74a816d10f653b418e867b01ea40545cd86f70bc603045a480df2a5503d67fe91bb1f4e3e4c87990ab21de043c00440dbaae215ec3fb85750e3220fc28682f111aa00e490b8f5d031a53b433484f0815f0074322802f03c615ec91f87f70cb615d438c863f013e157c05784511672031c19c90f9099205b479d879b04f20bb480a8b9b140a27c42f1963d0c11031e41f850d007223540c686cb070902be2bd801d0fee15d438c863f0c8a00bc2af80af00ba031c85990fb057e09e2063c05d0e3220fc01c8205031a0f2415c8200815f15d400e857b0fee157c01781e3247e027c057833921f23a5480a8b9b063a1bdc2f180c10f360dcc67b40c193f627f49a589f8815f191438c87f70c7e00bc41f850d11aa00e44d38205031a0f240578168816301149b940af85620c2c17f817d2bb619d2045c409029223546ba40658af61954032857b0e2a0074017808b243a014c2048c1c811709bc2bd85750fee022c2e281e32ae21c5431f854b0cb6157c2288057011209d406780e9067a0f2cb46832f2b4e38949ab85e10c06043419c865f09b6036c1d581f9202a5cb45a48b9b19c61822032c02f003a15ec3fb80c10cb61c542ba81e3011601944688409015e02c410f92211ae902c62e28279018e097c3668d0d0162563c8f580e325b1031e15e84f4815f1c5431f865b0d5609e473e833d25b25c04989408b8e2a0d1c1bf96fb070a1154ad392670b290196045802f03c600742bd87f701821c5431f865b0aea1714057883f0a1a00e446a9677070a07141e0840705d60192045c02f003a15ec3fb80c10cb61c542ba808b068e0674b7d82792b4e39f417c40c19efa126cad380e501c6101c19e408b8b8a00bc0f1857b0e2a00743fb865b0aea02bc36982790aee019615d8d0d0115007694e801c80834f7ca758742803b0934017865d00ca010404f923f04c6097412b820b049a197402082630aea48fc04f802f107e007433c86cc803b093432e81e30aea136c12b826307820a7438a824b048e0074228846b0aae235406086f30bc2031c59c85c1215a20043e9972901ce0f2c1488181015a09ec07a90150c12220c97583a713dd03d6789828d1f4d031e38a81c108d6155c01c88d501ea04ba020c041005e095c12e8263049a197438a824b048e078c063814d08121264adc86cd0322047c1a381411b461d8c160817f0782052401d8da30ec61024adc814d068e14fc366813103c61c5455a8941087229a4379864b0eae3c8c18e8f1f05ae060cb9687cd07a2493461c4183a1da3c4c7d38f9309f602347f5417facea0f0444b4141829a14fc20481e3053a51b44b885952b1e21ec02c82c10be2192ca7c972d1e3e1cc4791411f8d9a171468683c11eaa43cc8c29197231a563c8b1811f00d203cc021808309f60ddc861876922f6023c8bb40c78aea078c063949927be12641ba946d0f36097a063c1e3015e0d1c0c18230815f078c2e2825f057634347aa903902f643ca020c02f048e0934131825d04ae02bc33c8409093205340f1865d0e2a092c27584f50d9a016437181492706235408e9675031a0e0c334866f0782031c20396bf1a1a06847aa91632226563c8c68a45233601041b040af8aea095c131824702820076057801c8283093412e8257107e126401782630cba1c54125824708d61b8c01c88d5031a1bcc1e080c7028204bc1bb85c50cbe078c14582b909d21e3c15d8d0d22c643cc207817e857717140f190f92e5a0abcb988c60855f48ec7aa428b89e219bc16042318f36064653b87d114f10196032857481b72a9c0c84065849a092c123802f04c6097412b865d00ca027c91f80db04171b3419c88d10416078c0c1c98706ae43e43cd8bf71ea645848889093021e06940c1420b86ee33da0fcd0df219e43747d382c5271d064681c8fcd138a43ca0b4c4f102161d2a07ac37702d2589206dc0db0de2150c0c883f70791036e41f871501820f241fb95a70f3e5b14335823081831b543018fa080cb019429f85c5049a197438a86f10d6e095c12e8263005e078c06080db0aae1b34686911321e6461430390148183091c371853f049a197412e8263049611ac07a846b09b614fc2e287150de21adc37680c107560ec4170902501c6) (q (ReplayFast.packedGroup 6 0x1dcc4109177109e4d0424691270a5e185c2b386c11b8e1ae483c873d0cd64092001c10121ae06a4081912300de44bc27e83e701d2000c3b487730eda2084427830d018a14a4446911f085e136c32591328007040486b81a90206448c037912f09fa0f9c07480030a5214bc44684db0d8244cc15c911f058a0c3400992cb01890ae632586b50c625282009c103224601bc07480d3002610c43c1912925b6017420d40c587ce44bc0819123111a44cc27e80e90a52136caaa852f0d82040486b81a901fe3cbc06980cf091a229c2b3861720f21ad46e3911f0e5e3b5c43a85b10afe391426886f3006a1c640b940038202435c07f8f2f00de44bc27e83e701d22114001810322460b2c1629133223e19b406282b91221031607f8f2f087244ba041d12f226213241f6912d088a03147d880ff02063cbc89182cb058a020c899911f1092192c3b6843989d21332062d13109920fb489683e7018a1de43bf876d109e020c8918109020e435c7978faf096205ec80840c5a26213241f6912d088a032c0628f2f020e041489190d705960b14899911f0c9619b426d921f0f0223d4882901112e207ec81e40c587da44b406283e701d21424891810921ae10e4808817b27b23eba284c3e70106212426cc76d0f6110e689784fd07ce03a406984b10ee6213c21c44b180f20f9c06785091f5d0fb689784fd07ce033c2588849108e1db441c877709b2448c0818109020e3ec486b8f2f09be23d41f68fae8a134b6467444d9a25e0b241629127223e136456b912889b30e342bf85811b7a42c2266c287225112c61f3912f01d214a426f84dd1f6244a40819123059612c2264d12f22620f9c0068fb101fe040c0808f2f224613244468083226644b405e820522511326797806921ae44bc27e83e701d22114001c00309ce33a4232c9db2161000e0348849108a1db400c80030101020e1f3912f111a4a34899400da25e44c427e83e701d2034c046800d20f201ac0d9888108c90036897913109fa0f9c07480d301a2032c00690d7020a5a3c7979123007a020c79f877309c6213c894888d096302f489943a59e5e00f489784fd07ce3fb2006c08d225e44c427e83e701a212c440b801900d200040068f2f020e448c901912d09be0e9425b829d054a0a8432f910528b2447a258c3e7225e03a40698465908a10e629484e308c90f9e1f3815907ce034c899843908cb4f2c8944439887244c489784ff01d21294797810701fe04148918fb121ae1b0c27184150ba6596a21cd12f09fe0f9c07480d3019e4f5c9019129225a1254252809309ba00d40128f2f10de041c07f816d21ae448c7d89079082a0b2c03581a525a90f9e89780e9213644ac08380ff020a01bc27d849f22463ec486b9129011a0f9c3bb83ff22660b2c212c78303460694203d0b113b641e21ffc107224601bc89784fb020a435c07f8fb1011a0f9c3ba9177224e1dfc427881725e2015c074842507fe44c4203912d086e261425b857f0cbe172c25885d10d8247da203c1072246041486b80ff1f6202348bb9127087e112488f8439080d0ffe083912301fe3ec402b912f020a435c1f3877525e210943bf884f09f603a42e981a90a5a1b041ff44498cda344c2258c532ad110e602392f1011a44bc06982c5296e4abc00c865f216244c42c784d8884b44bc06984db09be44b420dc43f0c96134c23a911f0cbe184ca5b910487cf015c20a84db09be44b421f83e708e6157480844158f02101e137910487ff44bc27d806f07fe101c89643e787ce3b9c3099104880f015c07f8fb1011a041486b8107224603a41379105008e0a942038775014e4e9426d8f5b2021101e21f80e922ee220489382c5223e192c33686b51a2618c4315864f099a4f8a1ffc05701fe3ec4046810521ae041c891912f09f601bc07480d301a2137c21b826f220a011c3c082a50eea4b0440b9177058a12dc893911f0cbe3db435c8d130e7a193c629935706a10fde302809e87eb33a40bd932320210fce79790d707df3ebc67483eb82f60faa1f6cce907d74b6480843e788ea386426d88f520210f3686b8f2f19d205ec9d39010876b56a44c241e78306079a1d3caf916a104be39a883716224dbc097438b907a14dc4544389866e48921c1c96717650e0632c837f92ce06121bec05b0cb906560ca897e86ef03cc94f4375960a590c55b436b8b1e5c7a1b0c0450222023c037850905961e1c3c192ad0eee0624052857f09b613421aec43309c21eec9fe80a486b315748b743538dee21a21a8c55708ed0d2623287fb17c10d1e0118424868302449fb43398d1a12da18dc02b005d0c0e0158303005d0c6620e85de86070f14181865b09110c0e1de830307d60fbc06c809b01324fc46d64303871e00ac0178099005a026c06a816d0d750bfe88a9165054a3f3a170c2ff05c2365c18196df1b390c0e18186591b290c0e1708d970c0a027c6cf932f0606340418c83390636366a19cc3d10df637a218dc99b133e0b846cb8605013e367c99783031a020c6418d865b1b390c6e1e8881124823c243b391e50ebe03e40d482d10d06510218ccd350606340419082e11b2e568410983c517d50c0e302809f1b3e0c646ce952906050c6632d8605013e367c1de8d3505c2365c6cd868320ce0c0e1e08bea85ff00ac62142f987265142170c6551b3a) (ReplayFast.packedGroup 6 0x4e0018f2f02ee0012008c175000b4044015812106b1000e0018013225607347d88011018a44a489784e3020e448c1f3800522664844423877708290016037912f09f6138c0859127000a125a085c10521ae041c891808d22ee1dd420a4005809244bc271843107ce15fc08590b10b1e44b41c6883b103a00141fb8460821744bc271810521ae0f9c074844f19120434088854b2022014c0a540c58022041486b8107224607347d8808d225e004c89584fb00de000c07480d300ae031426d84df225a10fc7ef836b08e615fc858855d03464044b868361255a44cc3c382b919f903160088107224607347d8912f002644ac1f380c5220a1e043bf884f24220ffc89940c5802207347d880132256000c1f380050c26027a002c10521ae44bc27d83e701d2368cb2a85d10afe14a442387a510721ddc118898511ea001489690110b1e4c8c858877b031100460e68fb1225e004c895800307ce034c06880cb1e5e009c86b8853002203140e8810b2251074689784fb0b3a0f9c07484310f6200f43b587731036213c23095ed0a5103168919105018a4c5c3c0410b8c26027c9bb4011839a3cbc7d883e709b2136c00181cd1f6244bc26f912d09c644a4b9580cb01a60344009912b004e435c429912307ce2124008852126ee545c5af401189b607347d8912f0006137c896858b002644ac27d83e701d20344297888d0d8244ccaaa82b918a61bcc39d8010804f3ec4797803d225e13ec1f380e90396009c085819f0ef21e9c3d9884905da3ebc3b481e522520744294907509b6137c142d0b1080a44b20e8c08d225e13ec03780e91d52174490b857f0462137c896858f2162068c0e8818b11020f3c8f3423181d202920f2cfaf0ed6206c3b48821007a138c8e088f510aa3f820e6c00307ce03fc0808f2f21ae067c996912f0006004c89580ff0202067c0f2912909f60f9c07487690ee21dcc3f2884f046214bc2e8810121ae040c891912f09f601bc1f380e916be082c893828522660734896865720e10736165806f289e073478c42858e82368a118c8210006004c07f8101033e079489490d70206448c797912f225613ec03783e70d821b0c899820b224e4f4c30b8c532682155ca48912c84170f2c2079177085a264a0f2c10121ae040c89180ff1e5e44bc89584fb00de0f9c07480d301a2010ca1d80810c2e1da43b9876d102e213c0f286c10d8644cc9e986b9224e197c0d394bb238a447c336912c83cb44bc08090d70206448c27d806f07ce03a49cc852f225a174418390b1011e068c8bb8077061a449c8998449223d067e86b83f51e5d004e00180d31e664f7a001c0d30006004c89581590936374c9074013819e0344069912f2262174c86b87a91f620414797803d0212448c1f38013225a067c290820b22660b2cacf912f09c644a4891829d054a0a84882911f00c60fb20cfc013225a033c06880d3225e174c86b87a91f6202340828f2f00d2042489184fd07ce067c14e82a50542441488f902928b244cc32f82cb0d86079447185a70d2a21320cfc0cf01a2034c89785d321ae1ea47d881051e5e020e1f386231149004e89785d321ae042489180cf01a2034c3d48fb1020a3cbc27e83e7086e137c0098c690ef21dd496588172e1e167c25a4013a25e137c1f380d1053a0a941509105223e516432f84b709b220ea001d131010644ac0018fb1033e435c0828013074a44b2009c1051e5e00f4009912f09fa0f9c79f820b8212448c0828f2f011a01bc89784fd07ce03a406980cf09b6138c15c9129223e10fc16284d30cbe082c96d87d70f06556c0d79079155e42c2105c2a1058a01bc14294b703d644144c784d9041606bc0d990b1024a41e20cfc013011a01bc89784fd07ce03a406981a9033e00649678783108a009c96d85291e5e136c26f84e3020e44b4894912300ae106a0cfc013225e13f41f382311e5e041c89182c9058a449c88f82b71092211c96588390eee0ce4896843709be5c3c3dd84b50ace42c42bf9079076e067a19cd12f01d2034433682b90f024414a2c829d01510ae626d84e30c9610fc89442b787ce44bc07485290a5e136c26f86c1057244b2118c1a9002619ec89784fd07ce03a40698ea9004e2124439852909b6137c271912d225210fcab2864b0afe2e7493d85b0804f01e40e583e7019e0fba009c06f225e13f41f380e92266004c8918109020e435c7978231225a10dc26f8529004e212442383eb10720ce2118d1330026448c0838f2f0212435c03783e7225e033c15b823111ae21241f7c76d07dd08c600991230212435c0d481071e5e44bc27e83e701d2034c3428689046244a41f5884910e614a42d884db0afe55921f5c3e7019e4b2c3b684911f5e0fac83c42b7a1ae023489783e7019e00643b483f280270234037912f09fa0f9c07482cb111a211444084e70366101a001c083225601bc89883e7225e040c080912321ae000c8968093002644cc16586c308f1004e89680ff1e5e44bc89883e7056e004c89442b789fa010cb304013a25a024c08090d70352040c89180ff1e5e01bc89783e701a60344009911f058a237c23c86170d82371c35c93dd013d004e02e912d0202435c081912301fe3cbc8978013018a0adc1f6c613045903167978be32209004e21b809300de44bc27e83e701d2034c06780d10ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x484414e82a1220a44cc88f81fb20520b9414a912d0cbe5a0202ad20f093100467d88011004a015404191048117371483c408389c60124078827522461e043bc877f103a213c9089133070e44ac27d8fe10a52152c2e88574803313fc27e9133125a44c2001c00100063cbc00c907902ea5b9c808406189c6322200cc0031e5e004e000973700025384ab891051f6209d48918ed1237a449a008c0010111000e0e5807902f633a4808811d000600440b7816d0d3e5d62008c079039605ec8088ce9023a03cc89580050a96157489489a5086200ac0a480591f623224271912e800b00ac0a6400380f2072c0cf913102f64044674811d01e61bac37780051f6200f4009835706e60cbc198832706b244a400c8061225608847748465007a44c40d480f306ba44b404d8181224e00f489880690022020c88f8b9d0005020e046829304d60a7489980a305ae4b52030c9db21620d74023d2032259006608e835922521294897401380f2072c0bd9011270a33a2008d0b1224e44c4008912900c215740a7834d06522384882842f087e0a0c246912d223e208c2c092251072197c25d401188624994246400d8ee61ec2002c079039605ec8088ce9270a016408e83270291000e1cf808f0b520e7c047818b07ca4ab42d640018196033c00186eb001a435c0008fb101fe3cbc002817b079a40441938059011500160008fb101fe3cbc034810322460044898800d21ae06a489785d3000a13f400183e701d2033c00c911f00260a74996827f0ed21dbc3b991270f6a213c0fc81d711ae42c417984e6803301a40d484fd061a1db4996401380023ec407f8f2f00d2040c89180112262003486b81a9225e174c27e80030dde1bac37880e901a2081c14983b9076642c4893808f081e1f22000c0112262003486b912f0ba613f41f380e9011a004c2948847108a212c3bb87b503aa02940008047007a00648828f2f04ce448c17780a8802744bc2719129000a44bc06984db09be5594896400d802244c400180d3019e03443d481091f62448c006901100261e9c041829d0542042c88f90b1035e081c14981112765020e0098779019e034406987a91f620414797803d000a44bc074942b18d2029c894912d09b65592009c00d2022033c06880d30f523ec40828f2f00060f9c3b68faf02ee005483c400d800a0044898878b216206bc001800d03fa033c06880d30f523ec404681051e5e00f40849123225e004489884fd07ce1ec47f5876b05920b2c1628777224e44cc88f8d1307660a4c336829d18d244b2006c0cf01a2034c3d48fb1011a0414797803d0212448c8978011226213f41f380e9220a1ec47f582a50ed60b2c16287772266447c63480a7057244b2002c57f225e0044898800307ce03a40098fb1011a001486b810502123cbc8918069007a003400a9079018a0764858810b0106028c89380bf0ee9031626c87a6810711540014015824e3712006c0112262000c0d781b3036a42c483c912706e652c2002c0131f6244bc008913109fa000c1f380e90ba606a40069127236e41e400a9129010616bc43987992dda0012041c0112262034c2b393cb2255005627196471d9d00360089131035244bc2e981cb00263ec400180e9019e00340e981d5081e448c0838ce9024e05b2006c011226206a489785d3011a13f41f380e90f5e1ee40f4884f0b62235c294872f0e621b0426f91332daa44b43368b9d001a2204037912a802744bc008913109fa000c1f380ff02060404797912321ae01a400991b7224e103c0ea820b0f5d004e89780112262040486b85d301fe03a483c8ce9126e1ecc3b680c48023000c1f3912f01d2020c86b8027002244a40098f2f039a064402187690ed61dbc3d187770f6a04ac8588ecf25de074c7d885d10206485c891857f081e06248938117002904ae008912907ce020c00981cd1e5e06443b48817000644bc067812b03323a640a54013802244a489780ff1f62138c08391230006020c86b802707ce3b3c3ba877f0f46213c9089133002646dc22a849720f23c048584013820e020c1f381d08023020c0098f2f020e000c1f381d1236e41e400889f283a3448c86b9127085a4d3208cc43f2259009e0d381a5224e00568db90788027020c86b81d120f2069403c81cd00d2000c89780e927ae44ac27d80270206448c009876d061a447c10381190126023c89690b10256005208cc00300f2020c86b93d72256009c081912300d2074483c81a5225e13ec07481cd00261db4186911f0de2079489380772266344c08c812b29f1079603c808321ae4f5c89580270206448c89784fb039a01a48bb87690189074600181272641073604180030dde1bac067902519d1020e00186ef0dd6033c0828f2f010644a40e6902520f205dc2ee90110aba15d20e6c0832252032c06980d110a6448c06787a91f62041479783e7225e073426f912d087e22fc00180d101960a7415282a1220a447c0fe8063066e0a4a0e6c3e71f5e1dac3bb803d0461020e06980d1019e1ea47d881051e5e44bc75f80cf01a2034c3d48fb1020a3cbc06588532246000c37786eb204a41e40bb901101060a949109104810744bc2718082829715fc0a5410b80061bbc37586f101a20a74150810a82970e34896410b8772447a062cf2f00270f9c99640118006004c082801121ad) (ReplayFast.packedGroup 6 0x22fc3b4876b09b60a743ca87a3252204fc2a5803d21ae031402191310f4241e46e289db0066273409490b1035e061c2ca839d0246571a021c011000603c404e920322560aec3b9884f09f610fc04d85dd00860c1c052403da25e0044808801708a2048401e91310ba20c1cabd970d216104660538016818b14845af4017803244bc0089011008a027400191291d9e1de43c88017093e44ac0629203027e13bc2a58047150d005e89791291d9e1de43c8800309c600448088045013a005c2a680c5027a0464895920309de2d3a08ccecf0ef22074965877509c6023403784312382059c230874d0e1a084419186be818b00448088061821e044420340179d9e1de43c880f1008a018400b813e814b15fc06290b080330464360912f01e200448088045013a00648959203225a137c27c80a50eea1dfc40b884f0a5a05249c593d721ae174c89841498ba2480c896912f000644a4277838d0afe0524898859f150905269ef85130c36171a00cc6c1225e0044808804509f6052489484e3093e00620a4c0a7023104ae32d857282331b0489780f10022404402280031e5e3afc894812b1f5e02fc3b4877309b6137c3d1884f225a026c901912b09f614bc2e8811922620c1c7ef90b10afe5c3406290d6823303c427d852f0006235c0e090d7023241e2095d12f00063cbc75f91290d8203c484d9203087a44b486694d509be1dfc427852d0ba2597c328857a82471a1c10d41218ba600f2062c011202204443b4876b0f461ddc0c48001035e06b489891270a1e217c3ea80c4823317440dc800103c1011e023843d0232015c23b864f2cbd04668978047087a480c896810b1e5e03dc0089011007e1744001811923ee4e4c4244119808e44bc21e9203225a042c1c391332cbe125435880e300020464843847109da259c32684f2823310f402e8eda8217136c26f847300ba3ec2083c003038e06f483c893721ad011e89485d1225e011c79785790caa031a023c003008d004e009907881ff2c4c7d84047808e02a67f793350409028e029802b0291020e1df814c8087143cb8f956709b63ec407885288023004489692030085004689780012dce3cbc02184f9010644a42ae80110145010e00080432dce3cbc2e8912b225e426c27d80f7010644a42ae80ff09b614a4054884881ff020c89480f7008617440018001288e5b8c7d8843f1f5e44b43b984df2ec503ae4b38b888107010c2e8800301063fbc99a88da807b03ac0018faf007a1dbc89887b50f79031688f93bd224502fe7d780eb280100f607d8003007a3ebc3b5876f0eee1ed405294d520ea136c1424077800201dc16491330e4a449a054cf2f00064e52041c00109b6020a021c0430ae9004609181210021028e015916e8087010c26d80a2808744bc2ae91290152152c00180012dce3cbc0218fef0ed6206c7f0845f225610cc02340a980021294b738f2e81471574894912f0a96000c00080a322565b9c9018f2f225a12940218fef09ba10cc05440a38aba44a4897849f014502a6ace876a8147000c0008a6d0107138c3b18fb0801b575c54b4009805600bc0b84003a25e000400190d70012020c0ef4009801255c4006912b0006435c0dc9079037a028c89840838106002400190d70002076c0548f2f017e4be444f9011004205dc0b69078817f000400190d70106076c9bd40a9a6f64b42041c00d225601bc004800321ae00040f081e3034206dc0de81bb081a42c48989127011e020c9688309053a39b489140838006435c00081e1037241e40f180091e5e05dc80883c525f1003600495710012000c86b8f2f001a020c808920309d61e12041cf2f001a44a400190d702ee41e40dc80151b8a00d44ed90b102e2017c252920327d21264170912d0a2652e4898859b013e16046d585a3048d0036004800321ae0004006901102ee41e40dc801502e2017c008d20f2cbd003697c937b01c64f2a004c00d2252004407193cb0012020c83c800321ae00440de91312256028e84d856705c1020e00680a72251004600190d70002077c000800d2252002483c80671e5e05dc808855d26390026008800d22523ec400190d7000206e40b8816d13b600b408690b10146029c84d80a90af617748988009225a020c89980bf06f61c64893873116c502fea109670815306e40b68035004205c4394833d21aa3bc43088264814f000403340a38006435c7d889db216206e40b6810d001a44a49eb920322620024896408385be14449b74055823a0d62008c00d225200040338010803303c49ac80a48023003489482790c26018c797801100563ec400190d700022344808817720f206e400c912b09f6015426d84df023211d202ac03d1e7e17440f04019887a00541a880548023000c86b800100ce3cbc84d8279087a10d42ab855d202205dc83c801500a900367d880f10002138c006849f094a44ac797826f011209d4882802522460a943c083870efa44cc3f282cb05f500367d884e3009211440088083001a006404d912d09de10cc22f802b0a9600b400f8969029e04e4808401985da3cbc03484e3009203c4046800321ae3aa400c82871e7e1dac3b9876d0ba21ddc42788a50a560a7436092b9117620340d08761224e4d3c363400d80223cbc7d8881f0019020e0088f2f22463ec426c84e30ef220ec42488a50f02)) (q (ReplayFast.packedGroup 6 0x3400082432cbd003600080bd087a0084001800d2cbe011c24a800f0c6e18b4235855701b203943798a9f07122522006c019225e00848968001017a000c00b8513087a137c0858fb128da0174122800c8033000c5424017a796000600990d7002e06e400880011b8a00b40948127001204ba00bd12b0026435c0009079002e159c9be9130802f006400b8021225a44ac0138797107226142bf804322621604858801321ae06dca348198808744ac010912d086e140483c80170086124c0138797107212dc2f5865f130a15fc3ce88090c2e004c86b8001037a012c29b911f00c20144893807721620ef49884077881a19ec010912d1d52160c9c6870f06b6512a028c5170e825a62025d12b004244b421b850120f2005c0218493004e1e5c41c84b70bd626143ce880900320044808810f00de024c754913312921a3430f868b04de4414025875103e201449b590b080c3004c86b81bd0002558a028c06f004244b404980112022043c21b804b0ea207ac00990d7037a140441c84b70cbe26142bf800100a2449c0d89563081a0f841ce819a80a30edcb4d4027804244b48959079002e10dc280801900224044087806f0026435c049800302ca1e840b18ff106ae44c4858912704de44140258027096e20ec3a981ef223e1074a5740278002025c39280210cbe009a021c0112022043c010912d086e140400180011046209c41c9213096e05943d081631fe2197c1ab91312162449c04b8725004f25242c692fd076e1cfc0a94019a0f244ac010912d002240440018f2f007e009c84d80192e1d009e797801720f244ac2b391312136004c86b85dd037a0044808803f004244b489584370a02000c89780f701021da43b98821102e213c7d98985096e14ac33e857f2c1244ca00bc017225d0066413882b24261dcc05d969c802f136c010912d0026435c26f84dd1f6241fc8944013802e3ec400980692ae23cba009c019225e174c07d8021225a140c0d4809300064a7c00b8fb1004e44a40218013017a44cc16582d1224601f488f4013802e3ec489580132ae2426a009c021225a10dc3b692cb225e03ec008901100063c9c00996931e5d010e00c912f0ba603ec0d480031381009e00b8fb1003244bc2e98021225a000c0548f2f08a22c4a009c0190ace004a00cd1310032009c00b80512135009e0018011202244c40308f2f007e03cc0408773109e1da43d187950eda010c010912d003244ac280806f012644bc00b8fb100ba009c83c810f034a0584440807703860724858912707b64e22013d1310086005c7d8805d012a44bc1708019225600848968501086e000c008901100c23cbc01f80f301021da4410848f0e1a1dcc427876d00de024c0008ea9038e01dc0d18027034e42c4893812529621c941bd913326ae186401c81eb0e9a044c08a939b0ad901de04a8021225a140421b8821091e01bc049800111020b0c03b80e72246145c89983410d0a447c078852a80c3029c021c021225a00648958501086e44a40528043108e0184247806f012644bc07d84dd273210943608617002240440268021225a0b0c34291330a2e1ae435e865f013e181476540a5a252008489680192256140400890110006174489780fb09ba02a42948f2f108e1ddc47a80fe80c300848968019225610dc28088232596212402185d1225e03ec26e852880870044808804d004244b4897803d903620e426e838d08c215fc302809f0b89006600893d70a261254223801927be19542898495088e00449eb855f0ae5008605280b30042435c030912f09b6004480880432252000c754803d2162023c08881a3018a043405a809b00020b0c07381c9224e0b5c5ce82c92266448c33682b304a60a52062c49f09f610c403780fb009a220496792a30f1a2064965813d08c2059c1088c48807b0004086858f1d3200f498840b5a25e008486b80fb000602d2030c02121ae000c89780fb00c202d628780c480c302cc03085691e5d018689784fb008644a4218806f00c204342ce802121ae03ec0089011009a12bc0018ea91fde50ec3b488210f46470438680b50ba20c1c858808f0222068c463818927121d348e18539064217bc91e40b5800644bc02191291fde1dbc3da84fb00de043401090d701f6026c000810701ce0b0c08c90b10b1e0dac2e784d5006a0094226817d082e517c05a4119811e068c1bb410d8042435c89780fb0006031689881a90ba6074c05987af00c2000c02191290f661db47f78f2f2262008486b81c1002501860219129093e02ca010d12f0166000c0219129017e3cbc7f78773109e1da4410876d01ee01a400b8fb10002059c06290791b8a01840dc8171004242c4047810d035e06b489891270a1e0f7c1fe9376821b13ec02191290136000496782c301ce144489983410d0a0b2c88f8201224603c626d94fa818b13ec0458003008644a405f8f2f1fde1da43ca876d01ee01a400087a12262177418383df21620b0c04781ab259d022e0089011021a043c04540bf802e01467d8800100a20222059d2032255010e02180a5802e3ec2030c1251b89010e02e800109d202ca01ec021047100662af8046802f00448088061225e03c40089011008a000c08c8f2f002e44b4a6494d4802f04647978017003244bc07880112022011404e8003240644ac84d82bb017e) (q (ReplayFast.packedGroup 6 0x1c044af96a8800b1cac81b4003800647247e4800d000a15e2006c53f18a5001632a8003adae16e40068971006a005c00190590dd20502001c5b900061ba42c99499001a005c002802b12e2028c01a839b06b21b341a14003801a00ac2dc8971006a000c84c8735029a0d6423785b5007a1ae2002c5710009005e2dc800d193250640a8843b000900362dc800d0e32506400b8fc90af214fc2da8d930282162402d9236802f003438c80030a7a24142dc9419193200d4a9b8017216e1ab434e87d50f523f242e686f30d6a151c3958e2504ae0d5416083c8802f00342dc94190cb6204a006c0350b72003411280170e26412c8068183100600dc1d68550802f00ac01a800d044a259c2dc8991030a0f22006c00d0b72403403f400d801a005c01a85b90e5e17440dd804701a603a40828101043e3f24a1281730cba1c4c2b88f77247e050c04f88f70cbe162485b83c108e21bcc117897703ea0efc04283b70cda165a042c1b30afe02142c881bf0116024c7b484fd13723f544b182a115bd024e0df85b110e221d43d28787058a42d4ab0901e811706cc28385670b6258fc43982c52596258c8e084a31e71021648386430b6221cc43888750eda20e43c382c7058a368416e89632e4e25b4450915504763cf203fc00d0cb9005e0848017008f06ec01a81de802f04242dc87470e921ba416f85930a2201fa006c0350b72195c0068109002e0f04a71874905be1cd403f401799ea0c3a006c0350b7200342cb8593036e1ba43a383ad1005003601a85b9001a42643a486e923b2005c1d68d30802f00ac1fc8016801b195c28886b5008e1ae4267807f020a040432c800c8103246c57b400d92ce00ac01a85b92a7e0f24a12800d2a6e088c0408a0680ff54dc2dc8b11010a55648ec404781a2543401ad5370b720ef403f96d703b624cc02381dd0b9a039c80687470e921a9c35786e923b250bca16803509a60df42bc408186922bba03fd6d701c616e41de85cd0a2210743a44061aa8648d2021c6fb1179009e01b8e78804300ac00a401787020f2200ac0171452008400a401780c219645174015802e00545188a1d004e28b40218a270a4648ac5114043802e15c40214069abe61b12021ca1d146228840348a1f00fe28a422e8027145a147c12c804280ff1964518947f145d01a658a8a3114461c240348723145d01a650e807f00d228a203fca1d0c9a28ac040872b00fd02065118027145a28c4512967f083249a203fca1d1446009c2fc807f0bea05aa03fca2b090e28c40138a2d0d0603748c7407d8182078c58180778e5643b2010c061004228ba034c6df1441010e51580610caa28ba01ecfb90a7e522c02197288043287400a803d0dee1c4c0108345144d008651180210ae22882030c71f002d017e389857880bb0e9c583848713f1016602c8f1702ea3bea02cc17b072d014667f86cd28fe35f2025cbfb0d162fe201bc037077e0f0402884c700ba030c11680112b5a012a028c037077e0f0432b801100b2014425f906f0896194c32d805f0b7201840c78069045a56b42b940618dd606742b9405f8cae017c1e08037077e195c008805900a241bc1348653089612fc0c7806100d1017e1e083bf006e0cd44ae972309e9014602c83c10cae00dc1df80110ca6012c0ce80510e761a02025d58109d500de32b804b006e01762638805148e18f433a8195032643fc2b0403792ce00da028c4f116ca08ca01bc65300a20f0427884eb00ba2e7c02884f109d60174a9c865b00be11dc07a8037078e16e42b9405f8ca60144275809f07f61144a9c865b1766170452c8bab2b0a570c99f8e3480a3012c1df809b097e130c4c8858f00d2017c01183352b6a0a3402881c923c501a64c8809b0dd60eec0e48a590ca60144368405f8ca6509c1df89910896130c25f809b095e1bcc197833700be1434235846680bf259c32d80b9176631e42ce812b0b7216ec52c86d10cf6017c2f586631136227444988e90c4a1ccc1a7405faba23a2a025c04b098e130c02c844b075e194c02f86f32a16180a02fc3c10096131c25f805908960eac02f865300c21cec3684061897e131c9b686d080bf196c329821d0132575452c82732a16170c0e3902c80b30efc4c8404b8762166429f86e9075e202a023c1dd03b6051c35880e680331aa40a390550e2e0062021c059270100f632d8a2c804f196c51796430cae28a2010c7130cc100661048edf12fa374c0644017944623f451740158caa28aa009cb89090e2d82008c037004a08d2007d6f71ead0036a5887eb2c0e1652001c5b921320bac3a34001a25e00848968001225210cc0089011017e3cbc01f800301ee12947f780a909ba565c3b4876b0ba2181440b803d013e0e3412891308003000421e800d092a0e1cb2f801321ae022c007801526fe017c907400f8002144c89880bf1e5e44bc07b913309ee185c0089011007e00848968093000641e40d98017001e448c1659328802f06cc05f8f2f01ee44cc0348021225a024c00890110006447c4a4834105a21db4aad87832d2621dc41c86990d2616ac28f84b8801f0004289913120f206cc05f8f2f01ee44cc07180e500d2004c86b8021225a024c00890110006003c3b4876d0f2a1e8c9a782cd224e0d5c211827108020e84858400f817e3cbc07b8011202200fc001807e801b) (ReplayFast.packedGroup 6 0x46008802b15f9004632a8b750006048432d802b0022027c1a9805f044e37dc70385390e1a178c1e080af1a31017e5ba80030022029404f83c100be2cb45bb8b6f028a0c842f1875480bf017c020845107aa1b34ab8827504de098c5b78fc722be443c000807f1d9a0bcc4ee40af86425124b0595868023196c04f8b7500be1954020811b0022063c1098b750caa30142f1800302425654600805f008200ac052807f179e326405792d915be40ca057c70d00560d4c057908f019a0c748ef407f86ae057403f418f8caa00ac62e8bc501720bd42f1963d22be182413a845101e5046e015811b18ae121c05c401180be1954020809f0056443c13780112b021b3208dc227023641020c5c14d221a026480440cd813e017c74a82631e9e1b340bb8829206502be04f805f066602bc615838481931a7436880cd062e032200dc5ef0bda1f0400d418990ba1fc418f836702ba0da430e856e830f1f9ca52418582ee15ba0c0c2031795042e4ac810b053e3f020bec5bd0bbd05ce3a385170e8905ae7b590a502f243f206fc0df18c216845c54167872615c400e40f9a58a26fc28583d7063e20543f787650822104ca52836501f206a40a741658732014207ec0fd09fa050a0a3c7070d06178c4448895294e09ec313408d828e0d8a01ec08d0079058e046828a82c30234ad7415f811a46520aac08d2545054e0469714829f02344cc414b811a23fa0a4c08d02a9051e0468750828702343c4401b811a006a0a0cd09166104f63cd8a06825f577c625412b8b7a0e2a092c72b0d99048ebaa907b05350486397865b0151044e32c8aa8815302a45b886df022502a605489fa82370bd46359067101e3762054cb9702262e4c3958571015204840918dd70caa48fc08d8e15199656cc720411b9726044c5cb872b0ae202a409081231bae195491f85232126462c08d8b7e824718140534121972e044c0658995138e079c0e793a081532e5c2b8860502424a5c76380a882431cac5cb87130ae22e4c08986f702420d1470a4121972e375c2b881130242332c32a815d247e0e8c720412182262e5c3898344823705742438cce82333b94a998c8682272e5c734886c821b1964054410b92b222c4151910881232ef45dc867f1781005e0468016811f121424582e0811b023c46288d90119023e393808d821a1bec085892b011e2464089808f1232254404680910cae19444a189470556084c2f188c90fb1044e154894a811f023c1e08926811f00ac48f808f01220ea2085c95102160436015891e8217042c08683bd124d0436046809112261ff43ed82ab0cb2250a085c3c5123101461de831500a24a7418190352a2e1b44195842d0bbe49d439240b792ce2ada028c65b0af6044c32d86530216043405b86570bba00bc0609297003e00c404a809b2a5e54e449882af134211d402841138cb615e205bc65b0cae320481a810b021a044c3298315081a1b0494e81dd03b6002408c85dd0c160f141b7933709fa046c06086cd00ea02dc046812105860bf43f2955b20863bd2090c3150e0a3c0c2f38ff482370dd48c989870b9214543684119a04e42140bb8f408227044c3298657062a0f141a386ab04f2093c1749344822700bc00f8b4c821b042c3298657062a0f14216810d068e4c7448786ab04f20b9c1bc83711a4504363cd81c5276e0dec1c8410b8cb60c541379571078a04342169283021504361379571078a041404480230532196c18a810b92ce2ee4577925f1669036e4cb80da82134e2c1b741078ce64bd433b40df98c2168c06f4101837a3bca07fc9ed163204e457940fb8faa0cfa07bc27501e709cc36640f18ae20dfa06fc59f172d018643080610b06046a066c5bf05c65b82064c92f01ce0a5c3a240c585be037a041c083285d02fe0c1973a817b41a478a81771ffd02ee67f8b16817300ac62d40b3816619540598a51017a02e459880bb14ae02fc05d8a5701722cc44f980c38a46175205fc5a3149902e605f80b9149d02fe05280b2817702fc05d40bd8cb6294a05dc9f30176292c92992430166293483e80bc817702ec5988571016502fe37d8020817702cc05d80bd8cb2293a05dc0bb14a61bdc0598713068a27ca05dc65b016502e632c80b2816b00ac1cd40b394aa23f452640a98726029e015801c814b27cc2b886df13ed028e32c8b5881331274582403da48e239440792530fea0f5ca42841305ee00f2049c8590dc9009e0138e3e811711041a84085977e135a03ec71102bd01365ac80478cb20d0a01ec31f258a26fca2e83650a1606a44cc4035806a0f1401e804d18e100f601e804718dd00f637b9209188e30ec30b958508b62dcc01e8c63090e01f201ed6df18e900de3878683010900d6623803718ea15d401a8659007900d601b8c7512de00d401b8c75009a1c4c0208c7118c6121c00a8c311bae0574395908e80ff375c847403d988e01346388c63090e31bc2f1803d18e601fc4b78c770d063ac4729971d08a20b3c62880cd11e102161eb95ce80ff00f40268c73161231c40238c6f2c6e2f1a026c0370caa31d2023c0370cb231d201ec0370cb631d200cc6a90e2e0fa400c4037a8fa1c0c63140358cb20e4c00e40178426179419082812602438c37087ed0fce01343ed889d25d60aac15386650cce4f4407784e105ae14140d692d6801b)))) (q (q (ReplayFast.packedGroup 6 0x259c6ef418b92ce2db20c1c967177906064b38aee82fb259c5dc417392ce30da0b4c967186505964b38c5e82a7259c605414b92ce32320a3c967131905164b38b348287259c5e0412f92ce3042095c967161904964b38b22824714fc017412185121a845e64107a91600ba07dc593005d031621d802e815b008c0128293020d026622b8046810f18bc31c86f280eb46148c085812179018e32a8498802301d4008812f008d004632d8659024202b4137872b00ea018c0238571002200ac0a6828f03162c1404c808707c6084cb36851f15f502b63958075008e15c401580ad029a0a3a056c571002200ac56f407580c615c40a94063802202b406880c500ea13c406280ad01a254e4031801100061c4c015841f208e05a41f883c8818b011c27584f5240655c409240ad8ae254e403185bf0b7a039c2ee80110cb21cac090806f00560534023812508a203d4990879b130e021e00a8b052b162b7a037d571010e07fc27a40638cb21c4c3a383190bbe000c39585710e26018c32a81810cb653b40ac8747008e0044015880d00de0494082934280df4e2c13c818d2e45018e1c994ed00c618ac377871302b2011c2b886590c7e01bc1318125088611c43018669101501be03186ef193215c438983851d2a4b6407a806e80c71c4c3a385710022000c01580630726196c32c863f01ea5c8c21585df06e24e2c406827880c700ac389857129da018c1c9806f808e1c4c3a394ed02b20494ab88011283200ac2b8828f04de09d4037810b15bd01be4be87f71fad018e023930d2cea0e1c8b7973d02490046008826f0242004415f801100061c4c2b8818d008e01bc092847100c603d4255406f84560046008830b002201bc38985bd02e6177c18c873480df011c2b8806f003e00c40508495015a11cc09240ad8702191a037c0c50e26039c07d96e08023000c38980ad0582004403796e90ae204ac6b783c1024504ae32080ad0e260b04008806f0e8e050c42f96e080df000c2df812a802302b40018147020a177c0a584f5000602b40a381050bbe052c1608659020a177c2ce80790ae2011c068829d000600bc38983c1078a048c32a81450e56098c0088acd0a9e215c42888891066219425684a90b0e503c0378249095e183c0be8165072a2cf20b2c16522e505f63a0870a82cb12bc38983cb035a0d2c6eb80bb05220f4c82440118ae2004459d414b810e15c40a581538cb211c20a5c38109e212f42628476828f15c405680030cb204840a38471106a108482f4147824a011a0a1c0e7107a589a056c0ad0ae21964023957108e204be09281218caa48fa056c641015a0f14090818303bd0486ab8857100061c4c395865504f2060464c824b02fa039a052c571014a2c1208dc1a302c1044e4fc8539022504665c18b1b29ca2b8208acb0501fe2c1ca728ade822727b44fc89ff14020c7c38884ca81fb000c01740df965a04e457a40cd96461c445c440c38d3a1d0a054d5ab08f9028e1e18164813f1b3402340938a661be40499582811b116402340698a3e011a027c45b008d00be0238069005e2dfc2b88b710cb219545c78f67172100be034865b172600bc59f802b16022e340278b2f011a2c745bf8c2f13f502365c680a3013e1cbc06f85c5011a011c29191968147013c5c68b2f013e0f44a1a8b7e813f027c48e8b94813f027c5cb404f81462c7402794dd1729013e0518b93018602a402740c380562c0458e802f007a2cfa051c02f12ce028c5cb8b93172a2cfc06183c115c60be45c8868320ce013a061c3cb00562c0437d802f167e2e4c1e094db15c5028e4b38b95013f0484027408d87262e52020d2971d8e059a017c041005624f40174041808201a64b38b9480830234020857100d232fc6f99619152d0236020857116e201a41de811913f501a60158b00809f19645c7404d8dbe011a020cb7f009a2e5c6eb812102262e5c09080410cb23332020cb9702421c4c023815d0caa0e6432c8e4700820e8a026cb8d009a2c747c783bd165d01362d180470caa2aac061865b1559011e0468b5b008e027c5b1404780d2013437b804f0a622d7c3418707008e00ac93883c105b501a6298804d0dee2d7c3418707008e0a74624945b2c6a3eac93895d10422223c45581b5119a1b1c03682d3023603f401e928b047d013e1e28047808e2d6404f80cd009e16145f9404f96b204bc4ab80cd01461bdc1a19247117622ac472804f0cb62d7c03486830d8e414481082f7028e0f649458142809f1bdc39687ef248e23943f987070bc6013c962906107ae521c4df924b290a0454348868f02ea158c0a5412f96b21614066c0a30056027c6268bc32c6a22ac1a1865b10d62d7a051c09f068603341e180a3189a1c1c09788991882011c5ac85e3073258d445e8891115621640a98c3f24f238ec10684510cb62d7c34186c7119a0bb411b860c82a75054170412f868619641a180cd05c20f0c0518571006a27cc04f8c4d16b205943e18b5e81470d0c0238b590cb62d7c0518957013e2fcc37d811b8d061c1c92992712c6a54acae88893115606d446686c705a6054a051c3430b0a028a066cbdd008e2d640158585187102beb1491e6813f39a41a140698bc61a0c383809f1ca6189427e8068813f13ec283959a811b19541a1407f825e00d201ec6fb2ca600f202fc2c70119) (q (ReplayFast.packedGroup 6 0x1668c18f53031a462a028c5111e41004e07280e70205003e0d4919080130ef4015801300a20c6c0158013001204ac007924c80a300240cf83bd24c6051a00cc0ad0ab5004e32c8012802f3b640c69032802715c432a8399005600240a68013206200140c981852066031c76c40138ae200ac0a6839900121954238965f206600140c38ed900de019a004c02b0012004c32a8011160e2c3c00b80ff077a002c00c83dd002a028c1f191ff11ce1fd47c68afe8033004c00483c50caa005c01586590229005e0158009248a0c6a009c02b001202da006c04f0a4d002e06f80b2801300242b892b500a200241c786530ae2002432b95b7256a002c1e1818b011a000c0a180eb078a06041c19585035a220c0b483bd0fe242040b9400b8ae20024075800d084e002a006c57100124ad409889230bbe4f54005838f12ea1fac00982770706032402c400b80a24ad2004c0190bbe15c400c81310016060c004855f0246016c0c58069232e003400b405b826200242af86ed00b6520495d96b680b715c401583c5030256dcb16812a801300340ee801900ce076c2b892b50262002c0c181430aae002400b80c501f6276c1b780690316522427480f32b6e431c0be40098ae24ad499b816d005a002200cc131001a15c4005802b01d6050c38480190b3a016c2af8451012a0f140c18143030202ac09586fb008657440c588430cf60244034833b09c902aeadb958b0255025609885710016006402d855f08a200aca44812b2b6e562c0da405b8aae016c27a858a80b713bc67f818a803304c400585712ae20064201813c8033025418d87ea8017109c00585de802f03ac2d581428017002c1c787ea801704c42b892b50016157c37486f1023e09dc06d8017017a06140c98f16802f05ec0ba8ef903263bea005c27702624f5c2b892b501b615c409892b5030603ac0c8818f0016005c0bb815b1e2e032413682611e1a09cc787814f0fbd005e775818720d5002e2b892b501d605ec0ba8efb01920e0c327857102624ad407580c902ea05ec0058ebd030601a40c8826d04c241c4776800d04e63bbc77e81430fbe046c7fc86c324ae0ed2009c69b078615c40958571078a06040ce86572b6e05f400b83bd028900362b8802b025615c409892b501d603f429c80030306122418d8125019a057400695b7078a060402d85f500320e0c0c480130fce20b4a52820d025a5204228818b00d2011a02dc3c5227e15c4244831b01fa05f402d818b029612cc0558717077a27948a981450502420a055c571091200ac1c180ab0182004c00490a0801b15c495a84890636049418f80eb036e1fcc8a683cb01e20604a7294b307061fb43f38717077a0c9444e92eb028a00340be41b78ae21fa4a5981b5878a06020d8c02b00ae09bc5eb8451006a084c4798b31077a09dc88482f5168106be7e59161054a44420d6d09f024906ae849817521e106a68cb85812181069e09180fa808f129c023419b8902011a0ccc47f008d065624180468327127c02341918a36011a0c7c525008d06362508046830f128c0234185894a011a0b2c453008d054e2918046829715fc26b412f8afe066a017c595005d04862cb802e8207166401740f78b3600ba079c4c7005d039e267802e81cb151401740c38a8e00ba05fc0ed271d02d600880be8157000c055405180560142056c6050a910216015812a804f013c71d40038cb6000c2bd400d86420032007c321063e052a001c653008e000c017802b0022021400781950a7202b40be86572b6e56440b280c3016a13d42789553097a118c01380e50d4a177c2148d30816b011c0618085065a02d4a9c957102060c140798f7f0bbe5b847ba40c38056004400780e70329003e001802f016a021400880c3025e14e4056817d0cae56dc07386cf008e03dc22882752632220c445885d10b207dc0a9855d256a25d4329825d07060cb4007870d090e06144c340f7808e0214056800309d6487c07b40e7810a02b400886572b6e05f42f2824d0da2224433d86a307061c3431280c9890e011a061c0c3015a00440be86572b6e536400881248187004432b95b704260214a9c8003015a05f438c8ee119324ebc073955302061b4433d86a312520e0c36e80131a2d02d6008837e815b1a7405683c5010a1b441e0909106220c046984085802202140c540ad8d3a0214001802f0022195cadb802b015a063c0c686fd032214e40c98213016a4ebc2d286db07562f3205ac0110e2e0e0c3008186815b1a7405686e70ce2130410785bf2dc206ec3a440adaa464ebc0644085800600bc00886572b6e021433d86a30d3a0e0c0be84b32cba226c4438737008d021600880ad02fa53d404240ad816a1c5c36894f5062e02b43a493430bbd02b6001802f002216742df85bd015902d6001802f00224ebc3a1859d0b7e194c056c3830cae56dc023873711061b444328b1f03322962042c4db010a048437390d2810b1a7426d8003010a030c3a288ef0db5021626d80030dfa1a7432b86e72e0a19c48f480b5008e545cacc82750d9a10fc23a8085075602b2090c00303e6175c12093af0241068e28e804683430f5c23640cd92ce033209ec967027902464b380908027259c009419f92ce25ca0cec967129906664b389c2832b259c632419392ce32ca0c8c96717f9063e4b38c54831b) (ReplayFast.packedGroup 6 0x29401c40f182ce00e2057c0af007103ae0028b9a816b001405a803881d3001473e40e7800a279a072d23f0071038e6eb803881bf3b1c01c40db800a5992069c005079103463948038819f1c5401c40c18e2600e205fc0051aa102f60028b448177001459e40a9800a2cea051c00515ed023e0028d58811b00146a74089800a078a041c00514cd01fe0028a6080ef00145354071800a30f2031c00514c9016e0028d5480b300146b04055800a3272029c72b0071010e0028c9680770014650402f800a3572012c0051ac900660028d52802b15c401c400f8032005481b800f005600e432c80a4803315d401c809d0032462c2b8800f004a00ec064802f156500ee0078a99005f072c02140258072001404e8019231615c400790f102fe03245cd40198072480c2b8800f27be48fc3149196802b00e4015879323061ca400a800f0cb219549ef9499232e126c28a8743003215c4314401989d6006200ac1310056003c00a8793013e55c413782751f96098c888916100023b34aec827a801f00ac012802f06de003c901879300b1003e01c803b21e200bc012836f00a615c42ee8083001e0482029c0050076078c878402f800a00e401d90f10372276c0b6937f0252341c01c871506661bcc01d90f1004a15d42ee802f001e480c02c861101e900ee01580251ea605ec6bc903700aa047404f93212406276c96c800f01c603149868494804b00e40158025007606ac81b80530ae20532029c039004a00ec0d5903700a62f5c8b095711f965b9c07490930aea15748c180490caa098c13780c7000244448c581ed06da0b1c7668431011e052411f403b8072016c015803b206e276c86081112ae215d4b9c8fcb00220d5c32d8045161e086432a826304de031c58380012222462c0cd815f1c85016e01c857101420434b9c403ba5b2033cb734025804a0d5c82b957104c609d48888fcb000201948b040258072041402d937f20ae5b9cab8808900ce424c8889037004a00ec8c1806b021e17748cb81b300e2018c8c540718862141c13182750002458456c81ed058e055202dc10500b600ec044405b80b6098c000405b800a5cfc849973b037645e4b39810523ea2c4486081172716460c02d94e12221016e1af815f085e10c42a94051807248fc06480768097001459d8df7196a00f462b4047809e2d1a020d65f2062061481b40238e0e1c245c2400982a648aa002c005001215d2009ced9030e40ca002c03907320f1401180050072004c32d8a16802700e40518aec800b00e401186550082196401c801308a215c40028a151426283c50880c902a602f402340058072004c2ae857115ca00e40a9800500a24dfc3f597391f2605ec7ce40418072008c32a801308a215c4206865900821d745788ae715d2054c12c40238072004c22883c300461c541de86590c7e196c7ec804b17522c2c61a8b32809700e40208571081a012c02d81530eb9010601c86590786010202dc0390cb2444418d82131289012e1e189210635008e01c86590072008c05183c3002611440258b0b1752427c590404b8072008c39483c300261954b2f855d0aae15c40259153015201440a980ad006a2e640d882131e49014601c8005021206aa025c0390e520f0c00986552cbe155c2b8840d0eba054c8c580a922224acc064811915fd010e49f85da804700e432d80390026008c23483c3002a19542288043007215c400983c3002a11a4394965f0aae02a44ff8a0113f227f410980c902a6446a021c6fb157a4824481402380720f0c00980230cb2179a011c0390786005400986552cbe15c401c865b0cb22fdc4ff8a0113f2084c064911a802700e41e185710e561ca432a80c1014255c413a826f018e0f141de80cd04c6008c32d8123020e0bc4204834725d2014c067831300e248cc27a827d02a2197c00986690216012c000809105aa010a025cadd034601a460d4043a1e23f2c88880bf2289008e01c872b0ae2030405083c3019a00741de83c504ea1954063826f2ae21ca404680a300a2157c3768541008610b490a8f31020221bc27a874700463c846ff86bd052633fc048810b00962ffa021d57100b6042c91984f5004602240d780d300fe3c8467f80bb16ce010c5b4405b95ce2b545698ae115d22b9437b831f0bc60182028c0390786030406683bd011a028c395857101420074ab8872902621024b7392e901a2033c069831309ea04bc8da840b00a2016c00740cd8cb200e2046c0390786005406095710142195418d84f513ea27fc0468112818300e432a872b0786030404f4091a30e46640c9918e80eb024403a40c3acbe45cc0c291788123097c0c680908087010c4319234816f387c6608e270d92388a04ec6550071021632d803880e703242d5816a807302141c0802b0072021432b809d00e601a40c1407380e6062a04ec0850cae06040c1812b05ea1beca494073813a01cc0c0409d8cae0212039c0b703061d84042857908d201cc10685f3025a0e0cafa817c80e70bd404285790fb60ab404e96b6807300e403940bd906246ba042d5b706fe0604b168084807300242bd40138026040c0618038816f11ec09540ad830e3fdc81940ab801e025612f81870123463485f8581231101be7a5806f030a061c07191730b9245d2037d0e91e963c8c0bd93a7205d016e0a0926300fd))) (q (ReplayFast.packedGroup 6 0x33c31f80cd013a0cb400b80188017003400280cd013a0054015800f07820cb400b8021160a2c1c10c80a500161f2c09c83d101450086002800d00060274007832d002e0054066802b029a033c31f8019a06203d402b8012802f00ac00a814d019a013c58280172ae209d41378263000e0002007c00d019a003c027809916d5003e00280cd002a11c4015814d001a02748188197160a2c1c10c918704b20564034917f15f604e402e400d800a005401580cd06a602740078b7516ee2de41ea85e30019003e002801516f900364c4898a800b0274002400780060d5c813800700ca4022002c00f000a181400180cf005618fc006801d0032025c00f802d0062026c050956d0129006e001802b01420072002c0cd000a24340538002800b000c015800513b20072002c0050006033c015863f001a006400e801f005a00c406580d501ae036405089bb2ada4b0c0f08072803315d4001802b018a025c00e400d800600ac79b801c800b000c01589d50039000e04280032c0e05c40b780e10066049c0028087049d0016001960701c605c40b78127276e0344379937f270a0014066809d246e197c00680e9057a0ac414e83c10031003604e800302de049c9db960701a21bcc06692370cbe4dfc9c280e3001a09e414e83c1057e0ad400cc03900023f0c8a0902f21d203b4058400d8056033410a8278801302ac07b4005ae72000e0668005013a000c010808500121cbc5c2800d003200947154019804e2e12006c0b7017500260028003010a008404e8023005600641a9802f001200d407e804d063e14cc064800d009a0c7c72d89cb008a1a0c01b813b026a15f400d9448801300bc2d180290012032467c856b009e218c66f88eb2b8100a60148e6f19b6054c0d040298a6600ac02792271166214442d815301e600a4672402f807600bc02c805b009e22ca017c5a300120324017808e807702fc023808c805f013c67c4029a3a2180407c4021810a000c3978019000a02a45b9809d004600ac1a9804b007a168c004940319750066001809d000a00640428a010052008455e8a9b00122ac2010c023004227f41eb802f1542054c7c3402f81921d6c5024029948228e451e8a3f0f8628ea010c0bb00c6020c3e1807e80330014044800f013a0064063957100061cbc042826304ea09bc0008ad9004200bc01f803b21be43ac7d390cf00ce00a46e390f4807f55c48468f97210a41cc03380291b8e425a01dc00f09f6031cab88175007645747e29031221a00a4b738dc7012100ee0d280c70aba019c81390090172371c06d96ff02c100be847917f21da15740ba9032804301b40c9908f21da3f1c8af910f034a138c02482c7054a4af40c892c0803300ac001872f013a1e6c4689445001e027c0c293df093653ac7aa8f5701ce1cc40374003800a00bc00c800f0006054c5c0400380062e1a00cc02f0042027400280190112014200cc0050aea0064017800300f2136c2a5802101920274072908f007640cc08789c51f8e55c47a7803f0a761dac948813e8077001400c802f000601e404e80e500561e4c04f802b0f2655c427a4019805e0274072802101920064002802b0aea423c035815702ba00ec0288175039e05e4819803519a63d3c3c98d0504c609d48bf8217042200048af816500bd00ee05a8f4f001e027c2ae80ac805f008400c809d000a2e8c01d81cf171600bc0428ba3004a33b201dc005174602140128ace805f03240ae908f20ca485424d402180320274002802f0076008451f800315662b1455c81530df6399450a83c101d65474059403b805e0274564402f813a2ed400c809d007600bc001809d000a395c0128e6e8077000c015800501e6003a017c6f701ca2e140018005005e273c7318cd502ba0c7c847924d18da08f40578199032a04cc09b82110eca0bcc17b807d02a900be06096350bb1006605d801900ee000c002807f004a020a00cc0050032010c01d800300aa00960a9800e80330274002815d0032039484780c901790066015815d1d3e009400c8071005e0c7c2f18061012602a409180c90102423a026c04d19a501e65fb800e808b334c9188e1e800b02740028011008a031c24d80e701863d2a022c015005603bc00880050ba2011403c807b00ba3d3c8ba803f01b63e0c3ac90ec80f700ac00a814d002201ec36c80db1f0501e602280ef000a0054008802b211e422c02e80db1f0601ea022c015005603bc07f8b0700222c3c00280790002011408086212116425c07380852781011600a80110ba201148474079aae200ac8e3825504b6042c1608ade808b55c403c91751f8e036c0228f8301f643b40ba81a513ee026431d4101960e0174064862102ea4d7c05d40ef800a00ac00a814d002240bc7f180e701b6126c7c190331ffa0694080957104de09d41318007010a4024813800101de4f040f68163207504060158015029a0014817801101ce126c0094005805600540a68011000a3f8c05c8ed9008200ac0088015000a05347f180b90027004c00740b9aae2001c137827504c6402481382d90001001658780ff07ae0012025c04b1bf100f60548cb91c1202e401e8e0681fb013472b405980b2054c05f405780ae55c425540fba2fe019c7a740f3806a054c63d4081a4064f7c07d4005800a020201cc005045100460088038814b) (q (ReplayFast.packedGroup 3 0x1c04b80310136036406f80a1034e125403a400b80020044001802b019a0072003c001000b00442ba4001810a00140668015000211c4005800d013a00ac0a6800f00260062000c00b00060274067802b000203743ff80d327821af412588ca800300ac0028015013a0334006800b00260534000800680272c3c56f8197160a2c1c10c8023009e005a003ced90082004a000c02b000a00540a6800b013a55c413a826f04c600040038adf032e0bfa00bd5850bc6220c442888f11561894ae480c90175002e005800d000a033400a802b029a2c3c00b8471003340c402786fe802f000c0028015001600ac587814d001a) (ReplayFast.packedGroup 1 0x53019a00040028007000600ac0784007800e00040088097003e00c404d80d9019a022c23b80df0036125400440078016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38277 : (runProg 6 (evenMask 217) (s38277,get4 s38277 0) p38277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h104 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7075,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,(R Z5268 u107 107),Z1600,Z1600⟩,⟨(R u121 Z2551 121),Z5777,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z163,Z3763,(R Z7228 u28 28),Z163⟩,⟨Z1032,(R (R Z4848 u76 76) u100 100),Z1032,Z1032⟩,⟨Z1768,(R Z5419 u100 100),Z1768,Z1768⟩,⟨Z2829,Z5863,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z362 71),(R Z4006 u76 76),(R Z7480 u104 104),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z4944 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u7 Z1990 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6764,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,Z4358,(R Z7742 u28 28),Z599⟩,⟨Z1389,(R (R (R Z5022 u14 14) u78 78) u107 107),Z1389,Z1389⟩,⟨Z2310,(R Z5664 u100 100),Z2310,Z2310⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3642,Z7112,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z4789 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1638,Z5301,Z1638,Z1638⟩,⟨Z2632,(R Z5797 u107 107),Z2632,Z2632⟩⟩,⟨⟨Z266,Z3821,Z7272,Z266⟩,⟨Z1079,(R (R Z4873 u76 76) u107 107),Z1079,Z1079⟩,⟨Z1822,Z5442,Z1822,Z1822⟩,⟨Z2855,(R Z6213 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4060 u14 14) u78 78),Z7572,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z4963 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6794,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4482 u100 100),(R Z7771 u104 104),Z705⟩,⟨Z1464,(R (R Z5040 u14 14) u78 78),Z1464,Z1464⟩,⟨Z2404,(R Z5680 u100 100),Z2404,Z2404⟩,⟨Z3439,Z6920,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7145,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4810 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5353 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z5818,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R (R Z7357 u28 28) u104 104),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),(R Z4893 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1900,(R Z5474 u107 107),Z1900,Z1900⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4098 u14 14) u78 78),(R Z7643 u28 28),(R Z465 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4984 u14 14) u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R Z5599 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z6829 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z745 71),(R Z4614 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5056 u14 14) u78 78),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2441,(R Z5699 u100 100),Z2441,Z2441⟩,⟨Z3495,(R Z6982 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7190,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4831 u76 76),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1735,(R Z5382 u107 107),Z1735,Z1735⟩,⟨Z2735,Z5843,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z3880,Z7436,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4928 u14 14) u78 78) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1931,Z5497,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,Z4244,(R (R Z7692 u28 28) u104 104),Z514⟩,⟨Z1359,(R (R (R Z5000 u14 14) u78 78) u100 100),Z1359,Z1359⟩,⟨Z2200,Z5644,Z2200,Z2200⟩,⟨Z3335,Z6853,Z3335,Z3335⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4714,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1577,Z5237,Z1577,Z1577⟩,⟨Z2507,Z5736,Z2507,Z2507⟩,⟨Z3547,Z7042,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R Z7085 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1604,Z5274,Z1604,Z1604⟩,⟨(R (R Z2581 u52 52) u54 54),Z5782,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3780,(R Z7243 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1053,(R Z4853 u76 76),Z1053,Z1053⟩,⟨Z1779,Z5425,Z1779,Z1779⟩,⟨Z2834,Z5869,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z368 71),(R Z4022 u76 76),(R Z7512 u28 28),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R (R Z4948 u14 14) u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),(R Z5529 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6772,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4390,(R Z7748 u28 28),(R Z621 u14 14)⟩,⟨Z1393,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5668 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7120,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4793 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u94 Z1646 94),Z5308,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2637 u52 52),(R Z5802 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z271 u14 14),Z3826,Z7294,(R Z271 u14 14)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4877 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5452 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2862,(R Z6409 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4068 u14 14) u78 78),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4967 u14 14) u78 78) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z5576,Z2052,Z2052⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6799,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4494 u100 100),Z7781,(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5044 u14 14) u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2412,(R Z5685 u100 100),Z2412,Z2412⟩,⟨Z3446,Z6939,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R Z7153 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R (R Z4814 u76 76) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1701 65),(R Z5357 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z5826,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R Z7372 u104 104),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z4897 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,(R Z5480 u107 107),Z1908,Z1908⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6721 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4108 u14 14) u78 78),(R Z7651 u28 28),(R (R Z487 u76 76) u78 78)⟩,⟨(R u94 Z1319 94),(R (R Z4988 u14 14) u78 78),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2131 u107 107),(R Z5622 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6834 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4642,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5206,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R Z2450 u107 107),(R Z5703 u100 100),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3503,(R Z6995 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,Z7194,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4836 u76 76),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1755,Z5390,Z1755,Z1755⟩,⟨Z2757,Z5851,Z2757,Z2757⟩⟩,⟨⟨Z334,Z3884,(R Z7444 u28 28),Z334⟩,⟨(R u71 Z1174 71),(R (R Z4932 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z531,Z4272,Z7698,Z531⟩,⟨(R Z1365 u28 28),(R (R Z5005 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z5652,Z2209,Z2209⟩,⟨Z3351,(R Z6864 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4734 u14 14) u76 76) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1583,(R Z5248 u100 100),Z1583,Z1583⟩,⟨(R u57 Z2516 57),Z5742,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3564,(R Z7048 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7097 u28 28),(R u1 Z13 1)⟩,⟨Z873,(R Z4777 u76 76),Z873,Z873⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5283 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),Z5786,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R Z7251 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z4864 u76 76),Z1067,Z1067⟩,⟨Z1790,Z5432,Z1790,Z1790⟩,⟨Z2843,Z5985,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),(R Z4038 u76 76),(R (R Z7526 u28 28) u104 104),(R u1 Z392 1)⟩,⟨Z1224,(R (R Z4952 u14 14) u78 78),Z1224,Z1224⟩,⟨(R u71 Z2019 71),Z5536,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6782,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z638,(R Z4422 u100 100),(R (R Z7754 u28 28) u104 104),Z638⟩,⟨Z1427,(R (R Z5031 u14 14) u78 78),Z1427,Z1427⟩,⟨Z2339,(R (R Z5672 u100 100) u107 107),Z2339,Z2339⟩,⟨Z3415,Z6903,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7129 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4798 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1663 1),Z5320,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R Z5809 u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3830,(R Z7322 u28 28),(R Z294 u78 78)⟩,⟨(R u94 Z1104 94),(R Z4883 u76 76),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1873,Z5461,Z1873,Z1873⟩,⟨Z2868,(R (R Z6549 u28 28) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z440,(R (R (R Z4076 u14 14) u78 78) u100 100),(R Z7594 u28 28),Z440⟩,⟨(R u121 Z1276 121),(R (R Z4972 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5587 u100 100),Z2083,Z2083⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4528,Z7800,(R u7 Z722 7)⟩,⟨(R u94 Z1481 94),(R (R Z5048 u14 14) u78 78),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2425,(R Z5689 u100 100),Z2425,Z2425⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R Z7166 u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R Z4821 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨(R u116 Z2697 116),Z5834,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3868,Z7404,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z4903 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,Z5485,Z1919,Z1919⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6734,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),(R (R Z4115 u14 14) u78 78),Z7659,(R (R Z492 u76 76) u78 78)⟩,⟨Z1328,(R (R (R Z4992 u14 14) u78 78) u100 100),Z1328,Z1328⟩,⟨(R (R Z2159 u44 44) u46 46),Z5633,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3319,(R Z6842 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z779 u14 14),Z4656,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1557,Z5220,Z1557,Z1557⟩,⟨Z2454,(R Z5707 u100 100),Z2454,Z2454⟩,⟨Z3519,Z7001,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,Z7204,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1759 u100 100),Z5398,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5855,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3915,(R (R Z7448 u28 28) u104 104),(R u7 Z338 7)⟩,⟨Z1186,(R (R Z4936 u14 14) u78 78),Z1186,Z1186⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5509 u100 100),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6752,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4306,(R Z7724 u104 104),(R (R Z544 u76 76) u107 107)⟩,⟨Z1378,(R (R Z5013 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u108 Z2280 108),(R Z5656 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3357,(R Z6875 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1588,(R Z5256 u100 100),Z1588,Z1588⟩,⟨(R u57 Z2524 57),Z5752,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,Z7107,(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z4782 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u94 Z1633 94),Z5292,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2625,(R Z5791 u107 107),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,Z7258,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R (R Z4869 u76 76) u107 107),Z1074,Z1074⟩,⟨(R (R Z1815 u100 100) u107 107),Z5437,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2851,(R Z6149 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4055 u14 14) u78 78),(R Z7541 u104 104),(R u1 Z401 1)⟩,⟨Z1228,(R (R Z4956 u14 14) u78 78),Z1228,Z1228⟩,⟨Z2031,Z5548,Z2031,Z2031⟩,⟨(R u121 Z3057 121),Z6787,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4474 u100 100),(R (R Z7762 u28 28) u104 104),(R Z647 u78 78)⟩,⟨(R u84 Z1438 84),(R (R Z5036 u14 14) u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5676 u100 100) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3425,Z6909,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7134 u28 28),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4804 u76 76) u107 107),Z928,Z928⟩,⟨(R u1 Z1674 1),(R Z5340 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2648 116),(R Z5814 u107 107),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R Z298 u78 78),Z3837,(R Z7343 u28 28),(R Z298 u78 78)⟩,⟨(R u94 Z1110 94),(R Z4889 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1895,Z5468,Z1895,Z1895⟩,⟨Z2874,Z6597,Z2874,Z2874⟩⟩,⟨⟨Z456,(R (R (R Z4086 u14 14) u78 78) u107 107),(R Z7607 u104 104),Z456⟩,⟨Z1282,(R (R (R Z4979 u14 14) u78 78) u100 100),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z5592 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3237 u61 61),Z6821,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4594 u107 107),(R Z7824 u104 104),(R u71 Z736 71)⟩,⟨Z1490,(R (R Z5052 u14 14) u78 78),Z1490,Z1490⟩,⟨Z2430,(R Z5695 u100 100),Z2430,Z2430⟩,⟨Z3475,(R Z6972 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7177,(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z4826 u76 76) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1724,Z5376,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5839,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3876,Z7416,(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z4924 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,Z5491,Z1923,Z1923⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,Z4212,Z7672,Z499⟩,⟨Z1352,(R (R (R Z4996 u14 14) u78 78) u100 100),Z1352,Z1352⟩,⟨(R u108 Z2166 108),Z5640,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3326,Z6848,Z3326,Z3326⟩⟩,⟨⟨(R Z784 u14 14),Z4692,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1563,Z5233,Z1563,Z1563⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5714,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3530,(R Z7030 u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R Z7217 u28 28),Z141⟩,⟨(R u84 Z1017 84),(R (R Z4844 u76 76) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,Z5406,Z1763,Z1763⟩,⟨(R Z2771 u125 125),Z5859,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z3974 u14 14) u76 76) u78 78),(R Z7463 u104 104),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z4940 u14 14) u78 78) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z5516,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6756,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z551,(R Z4336 u107 107),(R (R Z7736 u28 28) u104 104),Z551⟩,⟨Z1385,(R (R Z5018 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z5660 u100 100),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z5263,Z1594,Z1594⟩,⟨(R u121 Z2542 121),(R Z5760 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7067,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3606,(R Z7077 u104 104),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1601,Z5271,Z1601,Z1601⟩,⟨Z2556,Z5778,Z2556,Z2556⟩⟩,⟨⟨(R Z164 u20 20),Z3775,Z7232,(R Z164 u20 20)⟩,⟨Z1044,(R Z4849 u76 76),Z1044,Z1044⟩,⟨Z1770,Z5421,Z1770,Z1770⟩,⟨Z2830,Z5864,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),(R Z4010 u76 76),Z7487,(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z4945 u14 14) u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1992 7),(R Z5524 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6766,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4362,(R (R Z7743 u28 28) u104 104),Z615⟩,⟨Z1390,(R (R (R Z5023 u14 14) u78 78) u107 107),Z1390,Z1390⟩,⟨Z2313,(R Z5665 u100 100),Z2313,Z2313⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7113 u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R (R Z4790 u76 76) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1640,Z5303,Z1640,Z1640⟩,⟨Z2633,(R Z5799 u107 107),Z2633,Z2633⟩⟩,⟨⟨(R Z268 u14 14),Z3823,(R Z7273 u104 104),(R Z268 u14 14)⟩,⟨Z1082,(R (R Z4874 u76 76) u107 107),Z1082,Z1082⟩,⟨Z1825,(R Z5443 u100 100),Z1825,Z1825⟩,⟨Z2856,Z6305,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4064 u14 14) u78 78),(R Z7578 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R (R Z4964 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2047,Z5568,Z2047,Z2047⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6795,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4486 u100 100),Z7775,(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5041 u14 14) u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,(R Z5681 u100 100),Z2407,Z2407⟩,⟨Z3441,(R Z6922 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7146,(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z4811 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5354 u100 100) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z5820,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z312 7),Z3859,(R Z7359 u28 28),(R u7 Z312 7)⟩,⟨Z1129,(R Z4894 u76 76),Z1129,Z1129⟩,⟨Z1902,(R Z5475 u107 107),Z1902,Z1902⟩,⟨Z2888,Z6718,Z2888,Z2888⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4099 u14 14) u78 78),(R Z7645 u28 28),(R Z466 u14 14)⟩,⟨(R Z1312 u28 28),(R (R Z4985 u14 14) u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2119 121),Z5606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6830,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4616 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5196 u100 100),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2443,(R Z5700 u100 100),Z2443,Z2443⟩,⟨Z3498,(R Z6992 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7191,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4832 u76 76),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1743,(R Z5383 u107 107),Z1743,Z1743⟩,⟨(R (R Z2740 u54 54) u61 61),Z5844,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3881,Z7437,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z4929 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R Z6743 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,Z4246,(R Z7694 u28 28),Z515⟩,⟨Z1361,(R (R (R Z5001 u14 14) u78 78) u100 100),Z1361,Z1361⟩,⟨Z2202,Z5645,Z2202,Z2202⟩,⟨Z3337,Z6856,Z3337,Z3337⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4716,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1578,Z5245,Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z5738,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z7043 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7087,(R u1 Z9 1)⟩,⟨Z859,(R (R Z4772 u76 76) u100 100),Z859,Z859⟩,⟨Z1605,Z5275,Z1605,Z1605⟩,⟨(R (R Z2582 u52 52) u54 54),Z5783,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z194,Z3782,(R Z7248 u28 28),Z194⟩,⟨Z1056,(R Z4856 u76 76),Z1056,Z1056⟩,⟨Z1782,Z5426,Z1782,Z1782⟩,⟨Z2836,Z5871,Z2836,Z2836⟩⟩,⟨⟨(R Z386 u104 104),(R Z4026 u76 76),(R Z7522 u28 28),(R Z386 u104 104)⟩,⟨(R u84 Z1220 84),(R (R Z4949 u14 14) u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),(R Z5530 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z6774 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4414,(R (R Z7749 u28 28) u104 104),(R Z623 u14 14)⟩,⟨(R u84 Z1422 84),(R (R (R Z5028 u14 14) u78 78) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,(R Z5669 u100 100),Z2332,Z2332⟩,⟨Z3390,(R Z6896 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7121,(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R Z4794 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1649,Z5310,Z1649,Z1649⟩,⟨(R u116 Z2640 116),(R Z5804 u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z286,Z3827,(R Z7297 u28 28),Z286⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4878 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5453 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2864,Z6457,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4071 u14 14) u78 78),(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z4968 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2053,Z5580,Z2053,Z2053⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6806,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4504 u100 100),(R Z7788 u104 104),(R u7 Z716 7)⟩,⟨(R u94 Z1475 94),(R (R Z5045 u14 14) u78 78),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2413,(R Z5686 u100 100),Z2413,Z2413⟩,⟨Z3447,(R Z6941 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3692,Z7155,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z4816 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1703 65),(R Z5360 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),Z5827,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R Z7389 u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z4899 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z5481,Z1909,Z1909⟩,⟨(R (R Z2903 u52 52) u64 64),Z6731,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4111 u14 14) u78 78),Z7652,(R (R Z488 u76 76) u78 78)⟩,⟨(R u94 Z1320 94),(R (R Z4989 u14 14) u78 78),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2136,(R Z5623 u107 107),Z2136,Z2136⟩,⟨(R Z3263 u125 125),(R Z6839 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z758,Z4649,Z758,Z758⟩,⟨Z1553,Z5208,Z1553,Z1553⟩,⟨Z2451,(R Z5704 u100 100),Z2451,Z2451⟩,⟨Z3505,(R (R Z6996 u28 28) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3738,Z7195,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4837 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1756,Z5393,Z1756,Z1756⟩,⟨Z2758,Z5852,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z3885,(R Z7445 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z4933 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5506,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z6749,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4278 u107 107),Z7705,(R Z540 u76 76)⟩,⟨Z1372,(R (R Z5006 u14 14) u78 78),Z1372,Z1372⟩,⟨(R Z2210 u44 44),(R Z5653 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,Z6866,Z3352,Z3352⟩⟩,⟨⟨Z811,(R (R (R Z4735 u14 14) u76 76) u78 78),Z811,Z811⟩,⟨Z1584,(R (R Z5249 u100 100) u107 107),Z1584,Z1584⟩,⟨(R u57 Z2518 57),Z5745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7052,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7100,(R u1 Z14 1)⟩,⟨Z882,(R Z4778 u76 76),Z882,Z882⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5284 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z5787,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R (R Z7252 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z4865 u76 76),Z1070,Z1070⟩,⟨Z1791,Z5433,Z1791,Z1791⟩,⟨Z2848,Z6001,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z395 1),(R Z4042 u76 76),(R Z7528 u28 28),(R u1 Z395 1)⟩,⟨(R u84 Z1225 84),(R (R Z4953 u14 14) u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2021 71),Z5539,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),(R Z6783 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z641,(R Z4423 u100 100),(R Z7756 u28 28),Z641⟩,⟨(R u84 Z1429 84),(R (R Z5033 u14 14) u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5673 u100 100) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3417,Z6905,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7130 u28 28),(R u65 Z31 65)⟩,⟨Z909,(R Z4799 u76 76),Z909,Z909⟩,⟨(R u1 Z1666 1),Z5325,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z5810 u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3831,(R Z7333 u28 28),(R Z295 u78 78)⟩,⟨Z1105,(R Z4884 u76 76),Z1105,Z1105⟩,⟨Z1879,Z5462,Z1879,Z1879⟩,⟨Z2869,(R Z6557 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z443,(R (R Z4078 u14 14) u78 78),(R Z7596 u28 28),Z443⟩,⟨(R u121 Z1277 121),(R (R Z4976 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z5588 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6811,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4530,(R Z7809 u104 104),(R u7 Z723 7)⟩,⟨Z1484,(R (R Z5049 u14 14) u78 78),Z1484,Z1484⟩,⟨Z2426,(R Z5692 u100 100),Z2426,Z2426⟩,⟨Z3471,Z6964,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,Z7173,(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z4823 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1715,Z5370,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5836,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3873,(R Z7406 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z4921 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,Z5488,Z1920,Z1920⟩,⟨(R u57 Z2933 57),Z6735,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R (R Z4116 u14 14) u78 78),(R Z7662 u104 104),Z493⟩,⟨(R u94 Z1331 94),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2161 u46 46),Z5637,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R (R Z6843 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z780 u14 14),Z4660,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1558,Z5221,Z1558,Z1558⟩,⟨Z2463,(R Z5708 u107 107),Z2463,Z2463⟩,⟨Z3521,(R Z7011 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R Z7205 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4841 u76 76) u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1760 u100 100),Z5400,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5856,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z3927 u100 100),(R Z7450 u28 28),(R u7 Z339 7)⟩,⟨Z1191,(R (R Z4937 u14 14) u78 78),Z1191,Z1191⟩,⟨(R (R Z1975 u110 110) u118 118),Z5511,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6753,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z545 u107 107),Z4308,(R Z7733 u28 28),(R Z545 u107 107)⟩,⟨Z1379,(R (R Z5014 u14 14) u78 78),Z1379,Z1379⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5657 u100 100),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1589,(R Z5257 u100 100),Z1589,Z1589⟩,⟨(R u121 Z2535 121),(R Z5753 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7058 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7108 u28 28),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R Z4783 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u94 Z1634 94),Z5295,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2626,(R Z5793 u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7265,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R (R Z4870 u76 76) u107 107),Z1075,Z1075⟩,⟨(R (R Z1816 u100 100) u107 107),Z5438,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2852,Z6185,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4056 u14 14) u78 78),(R Z7547 u104 104),(R u1 Z402 1)⟩,⟨Z1232,(R (R (R Z4957 u14 14) u78 78) u107 107),Z1232,Z1232⟩,⟨Z2036,Z5549,Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z6788 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4477 u100 100) u107 107),(R Z7767 u28 28),(R Z649 u78 78)⟩,⟨(R Z1443 u76 76),(R (R Z5037 u14 14) u78 78),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2347 u125 125),(R (R Z5677 u100 100) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z6910,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R Z7136 u28 28),Z35⟩,⟨Z932,(R Z4806 u76 76),Z932,Z932⟩,⟨(R u1 Z1675 1),Z5345,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2649 116),(R Z5815 u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3839,(R Z7353 u28 28),(R u7 Z304 7)⟩,⟨Z1114,(R Z4890 u76 76),Z1114,Z1114⟩,⟨Z1897,Z5470,Z1897,Z1897⟩,⟨Z2875,Z6713,Z2875,Z2875⟩⟩,⟨⟨Z460,(R (R (R Z4088 u14 14) u78 78) u107 107),(R Z7613 u104 104),Z460⟩,⟨Z1288,(R (R Z4981 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z5596 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3254,Z6822,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z739 71),(R Z4600 u107 107),(R Z7826 u104 104),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R (R Z5053 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2431,(R Z5696 u100 100),Z2431,Z2431⟩,⟨Z3488,Z6975,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z7178 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z4827 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1726,Z5377,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5840,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3877,(R Z7418 u104 104),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z6739,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z500,Z4216,(R Z7688 u28 28),Z500⟩,⟨Z1353,(R (R (R Z4997 u14 14) u78 78) u100 100),Z1353,Z1353⟩,⟨Z2171,Z5641,Z2171,Z2171⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨Z794,Z4698,Z794,Z794⟩,⟨Z1564,Z5234,Z1564,Z1564⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5715,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3531,Z7037,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z156,Z3759,Z7220,Z156⟩,⟨Z1023,(R (R Z4845 u76 76) u100 100),Z1023,Z1023⟩,⟨(R Z1764 u100 100),Z5409,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2825,Z5860,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z7469 u104 104),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z4941 u14 14) u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z5519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6757,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z557,Z4338,(R Z7738 u28 28),Z557⟩,⟨Z1386,(R (R Z5019 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z5661 u100 100),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1595,Z5264,Z1595,Z1595⟩,⟨(R u121 Z2544 121),Z5768,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,Z7071,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,Z7083,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4748 u14 14) u76 76) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1602,Z5272,Z1602,Z1602⟩,⟨Z2560,Z5779,Z2560,Z2560⟩⟩,⟨⟨(R Z166 u20 20),Z3776,(R Z7238 u28 28),(R Z166 u20 20)⟩,⟨Z1046,(R (R Z4850 u76 76) u107 107),Z1046,Z1046⟩,⟨Z1771,(R Z5422 u107 107),Z1771,Z1771⟩,⟨Z2832,Z5866,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4014 u76 76) u107 107),(R Z7491 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),(R (R Z4946 u14 14) u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1993 7),(R Z5525 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6769 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,(R Z4374 u100 100),(R Z7745 u28 28),Z618⟩,⟨Z1391,(R (R (R Z5024 u14 14) u78 78) u107 107),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5666 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,Z7117,(R u65 Z23 65)⟩,⟨Z897,(R Z4791 u76 76),Z897,Z897⟩,⟨(R u94 Z1643 94),Z5304,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2634 u52 52),(R Z5800 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z269 u14 14),Z3824,Z7275,(R Z269 u14 14)⟩,⟨Z1088,(R (R Z4875 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1831,(R Z5444 u100 100),Z1831,Z1831⟩,⟨Z2859,(R Z6309 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4065 u14 14) u78 78),Z7579,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z4965 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2049,Z5574,Z2049,Z2049⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6796 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4488 u100 100),(R Z7777 u104 104),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5042 u14 14) u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2408,(R Z5682 u100 100),Z2408,Z2408⟩,⟨Z3443,Z6933,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7147 u104 104),(R u1 Z40 1)⟩,⟨Z943,(R Z4812 u76 76),Z943,Z943⟩,⟨(R u65 Z1698 65),(R Z5355 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z5821,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R Z7361 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4895 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1903,(R Z5478 u107 107),Z1903,Z1903⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6719,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4100 u14 14) u78 78),(R (R Z7647 u28 28) u104 104),Z476⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4986 u14 14) u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5613,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6831,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4618 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5198,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2448 u107 107),(R Z5701 u100 100),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3500,(R Z6993 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3733,(R Z7192 u28 28),Z87⟩,⟨(R u84 Z1007 84),(R Z4833 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1744,(R Z5388 u107 107),Z1744,Z1744⟩,⟨(R (R Z2741 u54 54) u61 61),Z5846,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3882,(R Z7439 u104 104),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z4930 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5500,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6745,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z517,Z4248,(R Z7696 u28 28),Z517⟩,⟨(R Z1363 u28 28),(R (R Z5002 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z5646,Z2204,Z2204⟩,⟨Z3339,Z6860,Z3339,Z3339⟩⟩,⟨⟨(R Z808 u78 78),Z4724,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1579,Z5246,Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z5739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7045,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7088,(R u1 Z11 1)⟩,⟨Z864,(R Z4773 u76 76),Z864,Z864⟩,⟨Z1606,Z5276,Z1606,Z1606⟩,⟨(R Z2585 u54 54),Z5784,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R Z7249 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z4857 u76 76),Z1058,Z1058⟩,⟨Z1787,Z5429,Z1787,Z1787⟩,⟨Z2838,Z5872,Z2838,Z2838⟩⟩,⟨⟨Z387,(R Z4028 u76 76),(R Z7523 u28 28),Z387⟩,⟨(R u84 Z1221 84),(R (R Z4950 u14 14) u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2016 71),(R Z5531 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6779,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z624 u14 14),Z4416,(R Z7751 u28 28),(R Z624 u14 14)⟩,⟨Z1424,(R (R Z5029 u14 14) u78 78),Z1424,Z1424⟩,⟨Z2334,(R Z5670 u100 100),Z2334,Z2334⟩,⟨Z3412,Z6898,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7123 u104 104),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z4796 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1657 u128 128),Z5312,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2642 116),(R Z5805 u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,Z3828,Z7298,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4880 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5454,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2865,Z6489,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4074 u14 14) u78 78) u100 100),(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z4969 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2054,Z5584,Z2054,Z2054⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6807,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4510 u100 100),(R Z7790 u104 104),(R u7 Z719 7)⟩,⟨(R u94 Z1476 94),(R (R Z5046 u14 14) u78 78),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2418,(R Z5687 u100 100),Z2418,Z2418⟩,⟨Z3449,(R Z6949 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R Z7158 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R (R Z4817 u76 76) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1704 65),(R Z5362 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z5831,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3864,Z7398,(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z4901 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,Z5482,Z1911,Z1911⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6732,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4113 u14 14) u78 78),Z7654,(R (R Z489 u76 76) u78 78)⟩,⟨Z1322,(R (R Z4990 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2145,(R Z5624 u107 107),Z2145,Z2145⟩,⟨Z3317,(R Z6840 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z768,Z4652,Z768,Z768⟩,⟨Z1554,Z5209,Z1554,Z1554⟩,⟨(R Z2452 u107 107),(R Z5705 u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3506,(R Z6998 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R Z7197 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4838 u76 76) u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1757,Z5396,Z1757,Z1757⟩,⟨Z2761,Z5853,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z3886,(R Z7446 u28 28),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z4934 u14 14) u78 78),Z1182,Z1182⟩,⟨(R (R Z1972 u104 104) u110 110),Z5507,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2961 121),Z6750,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4282,(R Z7707 u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨Z1373,(R (R Z5010 u14 14) u78 78),Z1373,Z1373⟩,⟨(R Z2212 u44 44),(R (R Z5654 u100 100) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,(R Z5250 u100 100),Z1585,Z1585⟩,⟨(R u57 Z2521 57),Z5748,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7054,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R Z7102 u104 104),(R u1 Z15 1)⟩,⟨Z883,(R Z4779 u76 76),Z883,Z883⟩,⟨(R (R Z1630 u30 30) u64 64),Z5290,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5789 u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R Z7254 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z4866 u76 76),Z1072,Z1072⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5434 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2849,Z6029,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z396 1),(R Z4046 u76 76),(R Z7530 u28 28),(R u1 Z396 1)⟩,⟨(R u84 Z1226 84),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2022 71),Z5540,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z6785,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z644,Z4440,(R Z7758 u28 28),Z644⟩,⟨(R u84 Z1431 84),(R (R Z5034 u14 14) u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5674 u100 100) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3422,Z6906,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3658,(R Z7131 u28 28),(R u65 Z32 65)⟩,⟨Z915,(R Z4800 u76 76),Z915,Z915⟩,⟨(R u1 Z1668 1),(R Z5328 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2646 116),(R Z5812 u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z296,Z3833,Z7336,Z296⟩,⟨(R u94 Z1107 94),(R Z4886 u76 76),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1893,(R Z5464 u107 107),Z1893,Z1893⟩,⟨Z2872,(R Z6581 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z450,(R (R Z4080 u14 14) u78 78),Z7597,Z450⟩,⟨(R u121 Z1279 121),(R (R Z4977 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R (R Z5589 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6813 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4534,(R Z7818 u104 104),(R u7 Z725 7)⟩,⟨Z1485,(R (R Z5050 u14 14) u78 78),Z1485,Z1485⟩,⟨Z2427,(R Z5693 u100 100),Z2427,Z2427⟩,⟨Z3472,(R Z6966 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7175,(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z4824 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1717,Z5371,Z1717,Z1717⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5837,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3874,Z7411,(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z4922 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1921,Z5489,Z1921,Z1921⟩,⟨(R u57 Z2935 57),Z6736,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z496,(R (R Z4118 u14 14) u78 78),Z7667,Z496⟩,⟨(R Z1338 u122 122),(R (R (R Z4994 u14 14) u78 78) u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5638,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3323,(R Z6845 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z782 u14 14),Z4676,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1559,Z5222,Z1559,Z1559⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5711,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7017 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,Z7208,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4842 u76 76) u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1761 u100 100),Z5401,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5857,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3939 u107 107),(R Z7452 u28 28),(R u7 Z340 7)⟩,⟨Z1197,(R (R Z4938 u14 14) u78 78),Z1197,Z1197⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5512 u107 107),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,(R Z4322 u100 100),(R Z7734 u28 28),Z547⟩,⟨Z1381,(R (R Z5015 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z5658 u100 100),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4740 u14 14) u76 76) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1591,Z5258,Z1591,Z1591⟩,⟨(R u121 Z2538 121),(R Z5755 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,Z7061,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7110,(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R (R Z4787 u76 76) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u94 Z1635 94),Z5297,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2629,(R Z5794 u107 107),Z2629,Z2629⟩⟩,⟨⟨Z247,Z3806,Z7266,Z247⟩,⟨Z1076,(R (R Z4871 u76 76) u107 107),Z1076,Z1076⟩,⟨(R Z1817 u107 107),Z5440,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2853,Z6189,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4058 u14 14) u78 78),(R Z7558 u104 104),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z4958 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2041,Z5550,Z2041,Z2041⟩,⟨(R Z3069 u107 107),Z6790,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4478 u100 100) u107 107),Z7769,(R Z650 u78 78)⟩,⟨Z1447,(R (R Z5038 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2401,(R (R Z5678 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3428,Z6911,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7138,(R u1 Z36 1)⟩,⟨Z935,(R Z4807 u76 76),Z935,Z935⟩,⟨(R u65 Z1689 65),Z5351,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z5816 u107 107),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3840,(R Z7354 u28 28),(R u7 Z305 7)⟩,⟨(R u94 Z1116 94),(R Z4891 u76 76),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1898,Z5472,Z1898,Z1898⟩,⟨Z2876,Z6714,Z2876,Z2876⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4092 u14 14) u78 78),(R Z7624 u104 104),(R Z461 u14 14)⟩,⟨Z1296,(R (R (R Z4982 u14 14) u78 78) u107 107),Z1296,Z1296⟩,⟨(R u57 Z2099 57),(R Z5597 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,Z6823,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z740 71),(R Z4602 u107 107),(R Z7834 u104 104),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5054 u14 14) u78 78),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2435,(R Z5697 u100 100),Z2435,Z2435⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7179,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4828 u76 76),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1729,Z5379,Z1729,Z1729⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5841,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3878,(R Z7424 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z4926 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,Z5495,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,(R Z4218 u107 107),(R Z7689 u28 28),Z503⟩,⟨Z1355,(R (R (R Z4998 u14 14) u78 78) u100 100),Z1355,Z1355⟩,⟨(R u108 Z2177 108),Z5642,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3331,Z6850,Z3331,Z3331⟩⟩,⟨⟨Z804,Z4702,Z804,Z804⟩,⟨Z1566,(R Z5235 u100 100),Z1566,Z1566⟩,⟨(R u108 Z2487 108),(R Z5718 u107 107),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,Z7040,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z7222 u104 104),Z159⟩,⟨Z1025,(R (R Z4846 u76 76) u100 100),Z1025,Z1025⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨Z2826,Z5861,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),(R Z3982 u76 76),Z7471,(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z4942 u14 14) u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5521 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6758,Z3018,Z3018⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4342,(R Z7740 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1387,(R (R Z5020 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5662 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1597,Z5266,Z1597,Z1597⟩,⟨(R u121 Z2548 121),Z5775,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7072 u28 28),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7084,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1603,Z5273,Z1603,Z1603⟩,⟨Z2570,Z5780,Z2570,Z2570⟩⟩,⟨⟨(R u84 Z179 84),Z3778,Z7241,(R u84 Z179 84)⟩,⟨Z1049,(R Z4852 u76 76),Z1049,Z1049⟩,⟨Z1773,Z5423,Z1773,Z1773⟩,⟨Z2833,Z5868,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z366 71),(R Z4018 u76 76),(R Z7502 u28 28),(R u71 Z366 71)⟩,⟨Z1217,(R (R Z4947 u14 14) u78 78),Z1217,Z1217⟩,⟨(R u7 Z1995 7),(R Z5526 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6770,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4386 u107 107),(R Z7747 u28 28),(R Z620 u14 14)⟩,⟨Z1392,(R (R (R Z5026 u14 14) u78 78) u107 107),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5667 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R Z7118 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z4792 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u94 Z1644 94),Z5305,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2635 u52 52),(R Z5801 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z270,Z3825,(R Z7278 u104 104),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4876 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5448 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2860,Z6313,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4067 u14 14) u78 78),(R Z7588 u28 28),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z4966 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2050,Z5575,Z2050,Z2050⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6798,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4490 u100 100),Z7779,(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5043 u14 14) u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2411,(R Z5683 u100 100),Z2411,Z2411⟩,⟨Z3445,(R Z6936 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,Z7152,(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z4813 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1700 65),(R Z5356 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z5823,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z3861,Z7367,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z4896 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1905,(R Z5479 u107 107),Z1905,Z1905⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6720,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4103 u14 14) u78 78),(R Z7649 u28 28),Z486⟩,⟨(R u94 Z1315 94),(R (R Z4987 u14 14) u78 78),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u121 Z2128 121),Z5616,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6832,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4624,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5201,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2449 u107 107),(R Z5702 u100 100),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z6994 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7193,Z88⟩,⟨(R u84 Z1008 84),(R Z4835 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1746,(R Z5389 u107 107),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z5849,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z3883,Z7441,(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z4931 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5501,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z519,(R Z4266 u100 100),Z7697,Z519⟩,⟨(R Z1364 u28 28),(R (R (R Z5003 u14 14) u78 78) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z5648,Z2207,Z2207⟩,⟨Z3341,Z6863,Z3341,Z3341⟩⟩,⟨⟨(R Z809 u76 76),Z4732,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1580,(R Z5247 u100 100),Z1580,Z1580⟩,⟨(R u57 Z2515 57),Z5741,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7046,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7090 u104 104),(R u1 Z12 1)⟩,⟨Z871,(R (R Z4775 u76 76) u107 107),Z871,Z871⟩,⟨Z1614,(R Z5282 u107 107),Z1614,Z1614⟩,⟨(R (R Z2586 u52 52) u54 54),Z5785,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R Z7250 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z4862 u76 76),Z1062,Z1062⟩,⟨Z1788,(R Z5431 u100 100),Z1788,Z1788⟩,⟨Z2842,Z5957,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R Z4030 u76 76),(R Z7524 u28 28),(R u1 Z389 1)⟩,⟨Z1222,(R (R Z4951 u14 14) u78 78),Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z5532,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6780,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4421 u100 100),(R Z7753 u28 28),Z625⟩,⟨(R u84 Z1425 84),(R (R Z5030 u14 14) u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,(R Z5671 u100 100),Z2336,Z2336⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3653,(R Z7128 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4797 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1659,(R Z5315 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2643 116),(R Z5806 u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z292,Z3829,(R Z7310 u28 28),Z292⟩,⟨Z1103,(R Z4882 u76 76),Z1103,Z1103⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨Z2866,Z6497,Z2866,Z2866⟩⟩,⟨⟨Z436,(R (R (R Z4075 u14 14) u78 78) u100 100),(R (R Z7592 u28 28) u104 104),Z436⟩,⟨(R u121 Z1274 121),(R (R Z4971 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5586,Z2055,Z2055⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),(R Z4518 u107 107),(R Z7798 u104 104),(R u7 Z720 7)⟩,⟨(R u94 Z1478 94),(R (R Z5047 u14 14) u78 78),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2423,(R Z5688 u100 100),Z2423,Z2423⟩,⟨Z3469,Z6959,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R Z7164 u104 104),(R u1 Z45 1)⟩,⟨Z969,(R Z4820 u76 76),Z969,Z969⟩,⟨Z1706,Z5363,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5833,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R Z7401 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z4902 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z5483,Z1914,Z1914⟩,⟨(R u116 Z2911 116),Z6733,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4114 u14 14) u78 78),(R Z7655 u104 104),(R Z490 u76 76)⟩,⟨(R u94 Z1326 94),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5632,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3318,(R Z6841 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z777,Z4653,Z777,Z777⟩,⟨Z1555,Z5212,Z1555,Z1555⟩,⟨(R Z2453 u107 107),(R Z5706 u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3517,(R Z7000 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,Z7203,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4839 u76 76) u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1758,Z5397,Z1758,Z1758⟩,⟨Z2764,Z5854,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R Z3895 u76 76),(R Z7447 u28 28),(R u7 Z337 7)⟩,⟨Z1184,(R (R Z4935 u14 14) u78 78),Z1184,Z1184⟩,⟨(R (R Z1973 u104 104) u118 118),Z5508,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4288,(R Z7713 u104 104),(R (R Z543 u76 76) u107 107)⟩,⟨Z1375,(R (R (R Z5012 u14 14) u78 78) u107 107),Z1375,Z1375⟩,⟨(R Z2213 u44 44),(R Z5655 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,(R Z6869 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1586,(R Z5252 u100 100),Z1586,Z1586⟩,⟨(R u57 Z2522 57),Z5750,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z7055,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z7106,(R u1 Z16 1)⟩,⟨Z884,(R Z4781 u76 76),Z884,Z884⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5291,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z5790 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R Z7256 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R (R Z4868 u76 76) u107 107),Z1073,Z1073⟩,⟨(R Z1814 u100 100),Z5436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2850,Z6057,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4054 u14 14) u78 78),Z7531,(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R (R Z4955 u14 14) u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2023 71),Z5545,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3055 121),Z6786,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4470 u100 100),(R (R Z7760 u28 28) u104 104),(R Z646 u78 78)⟩,⟨(R u84 Z1435 84),(R (R Z5035 u14 14) u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5675 u100 100) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3424,(R Z6907 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R (R Z7132 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4801 u76 76) u100 100),Z917,Z917⟩,⟨(R u1 Z1672 1),Z5338,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),(R Z5813 u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z297 u78 78),Z3835,Z7340,(R Z297 u78 78)⟩,⟨Z1108,(R Z4888 u76 76),Z1108,Z1108⟩,⟨Z1894,Z5467,Z1894,Z1894⟩,⟨Z2873,Z6589,Z2873,Z2873⟩⟩,⟨⟨Z454,(R (R Z4084 u14 14) u78 78),Z7605,Z454⟩,⟨(R u121 Z1280 121),(R (R Z4978 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),(R Z5591 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6818,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4544,Z7820,(R u71 Z733 71)⟩,⟨Z1487,(R (R Z5051 u14 14) u78 78),Z1487,Z1487⟩,⟨Z2429,(R Z5694 u100 100),Z2429,Z2429⟩,⟨Z3473,Z6970,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z7176,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4825 u76 76),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1723,(R Z5373 u107 107),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5838,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3875,(R Z7413 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z4923 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,Z5490,Z1922,Z1922⟩,⟨(R u57 Z2936 57),Z6737,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z497,(R Z4205 u100 100),(R Z7668 u104 104),Z497⟩,⟨Z1341,(R (R (R Z4995 u14 14) u78 78) u100 100),Z1341,Z1341⟩,⟨(R u108 Z2164 108),Z5639,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3325,(R Z6847 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z783,Z4686,Z783,Z783⟩,⟨Z1560,(R Z5223 u100 100),Z1560,Z1560⟩,⟨(R (R Z2476 u44 44) u46 46),Z5712,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3524,Z7021,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R Z7210 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4843 u76 76) u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1762 u100 100),Z5402,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2770 u118 118) u125 125),Z5858,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3967,Z7461,(R u7 Z341 7)⟩,⟨Z1202,(R (R Z4939 u14 14) u78 78),Z1202,Z1202⟩,⟨Z1977,Z5515,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6755,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,(R Z4334 u107 107),(R Z7735 u28 28),Z548⟩,⟨Z1384,(R (R Z5016 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5659 u100 100),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3373,Z6886,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1592,Z5262,Z1592,Z1592⟩,⟨(R u121 Z2541 121),(R Z5758 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7063 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7111,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4788 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1637,Z5300,Z1637,Z1637⟩,⟨Z2630,(R Z5796 u107 107),Z2630,Z2630⟩⟩,⟨⟨Z263,Z3818,(R Z7267 u104 104),Z263⟩,⟨Z1077,(R (R Z4872 u76 76) u107 107),Z1077,Z1077⟩,⟨Z1819,Z5441,Z1819,Z1819⟩,⟨Z2854,(R Z6193 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4059 u14 14) u78 78),(R Z7568 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R Z4962 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R Z5558 u107 107),Z2042,Z2042⟩,⟨Z3071,Z6793,Z3071,Z3071⟩⟩,⟨⟨Z651,(R (R Z4479 u100 100) u107 107),Z7770,Z651⟩,⟨Z1461,(R (R Z5039 u14 14) u78 78),Z1461,Z1461⟩,⟨Z2402,(R (R Z5679 u100 100) u107 107),Z2402,Z2402⟩,⟨Z3437,(R Z6912 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R Z7140 u104 104),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z4808 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5352 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z5817,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z308 7),Z3854,(R Z7355 u28 28),(R u7 Z308 7)⟩,⟨(R u94 Z1119 94),(R Z4892 u76 76),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1899,(R Z5473 u107 107),Z1899,Z1899⟩,⟨Z2877,Z6716,Z2877,Z2877⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4096 u14 14) u78 78),(R Z7633 u28 28),(R Z462 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4983 u14 14) u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z5598,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,(R Z6824 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z742 71),(R Z4610 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5055 u14 14) u78 78),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2437,(R Z5698 u100 100),Z2437,Z2437⟩,⟨Z3491,(R Z6977 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7189,(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R (R Z4829 u76 76) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1734,Z5380,Z1734,Z1734⟩,⟨Z2719,Z5842,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3879,(R Z7434 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z4927 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1928,Z5496,Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z512,Z4228,(R Z7690 u28 28),Z512⟩,⟨Z1358,(R (R (R Z4999 u14 14) u78 78) u100 100),Z1358,Z1358⟩,⟨(R (R Z2187 u110 110) u122 122),Z5643,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3333,(R Z6851 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4704,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1574,Z5236,Z1574,Z1574⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5723 u107 107),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3546,Z7041,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,Z7227,(R Z162 u20 20)⟩,⟨Z1028,(R (R Z4847 u76 76) u100 100),Z1028,Z1028⟩,⟨Z1767,Z5413,Z1767,Z1767⟩,⟨Z2827,Z5862,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4002 u76 76) u100 100),(R Z7474 u104 104),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z4943 u14 14) u78 78) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),(R Z5522 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z6759 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4350,(R Z7741 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨Z1388,(R (R (R Z5021 u14 14) u78 78) u107 107),Z1388,Z1388⟩,⟨Z2295,(R (R Z5663 u100 100) u107 107),Z2295,Z2295⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1598,Z5267,Z1598,Z1598⟩,⟨(R u121 Z2550 121),Z5776,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,Z7074,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38277 ok38277)
