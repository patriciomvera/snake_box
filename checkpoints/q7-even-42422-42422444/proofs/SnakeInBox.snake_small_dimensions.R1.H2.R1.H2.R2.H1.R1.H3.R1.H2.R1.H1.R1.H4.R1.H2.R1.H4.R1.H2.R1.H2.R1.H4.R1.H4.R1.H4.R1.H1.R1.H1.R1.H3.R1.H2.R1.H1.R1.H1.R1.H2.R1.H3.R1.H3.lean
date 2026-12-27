import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 1116992771199516700) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904068) (lf 1026922978078392378) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1035953273856082082) (lf 1103496267982045206) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155211) (lf 102263909990428) (lf 1155211) (lf 1155211)) (node (lf 3288703013) (lf 810742498040643628) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 868359) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 7896125296833490157620) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 8412724223781565628506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 1130534362313244752) (lf 2105595) (lf 2105595))) (node (node (lf 981886983952621706) (lf 963880281621315656) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150620029098) (lf 8265096208204882935862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558295504352788506) (lf 137997836812296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 7453340371076686266388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1008911876090232860) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 9150503900445091135552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 1103489671180615706) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 1026919677798285319) (lf 139275) (lf 139275)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 1008918473831350348) (lf 5167996941) (lf 5167996941)) (node (lf 974899) (lf 1103486374122078256) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 123155503644700) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 9150548929844295155764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569923) (lf 1026943867457142880) (lf 14698569923) (lf 14698569923)) (node (lf 17248821441) (lf 738665111585325064) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 14228324436) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 1008906380545622070) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1103475376589717516) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 882787996242837526) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 15637815461) (lf 1117004865827602460) (lf 15637815461) (lf 15637815461)) (node (lf 126458200178888) (lf 1026926275271098432) (lf 126458200178888) (lf 126458200178888)) (node (lf 66527500755045) (lf 1130500274499485732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 918836587893719098) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 11543593004) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 117661971955796) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1130514569895690302) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 981883685014552628) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16577454263) (lf 98964503085108) (lf 16577454263) (lf 16577454263)) (node (lf 1098995421161226388) (lf 15301853284) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 1297071879068286992) (lf 15033630816) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 864796144299262110) (lf 7822284280641524072506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195735) (lf 1103472078591655956) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408183) (lf 1044926379995103270) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 1026943867054456860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 7896161336625625464904) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 1103478676869480486) (lf 15638241481) (lf 15638241481))) (node (node (lf 663569) (lf 13691347020) (lf 663569) (lf 663569)) (node (lf 12953460909) (lf 8264979113515059462196) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 14228111444) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 1130525565414785092) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122707067016) (lf 981886983549435962) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581209) (lf 7896071254737473241142) (lf 1581209) (lf 1581209)) (node (lf 66526426882133) (lf 1103472077786349576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 15235080355) (lf 918833285130780700) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 918836585679126586) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1103509461987557396) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8191291225207982391364) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3277145) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 918836583665713180) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 102263037968442) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258149) (lf 1130525562327777302) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 119852807454727) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 136352864600136) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324271) (lf 1130507971483648042) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 9329164394) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 918833287144243252) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1008926171754922074) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 134706147213400) (lf 2105565) (lf 2105565))) (node (node (lf 1946378253) (lf 13423018056) (lf 1946378253) (lf 1946378253)) (node (lf 9224227823600260169882) (lf 954863185017077814) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 1130531058946473992) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 12885426204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167501956) (lf 9150539929242110165056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400238713586335782) (lf 134700509888538) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 253963) (lf 12080734260) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 1026932872340865100) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 1130514568956166192) (lf 2023669) (lf 2023669))) (node (node (lf 117110136316053) (lf 1245212) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 981883683269722164) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369477) (lf 126458870415456) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 1026938372986011734) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672799) (lf 1026920779055136822) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 1130507969470382092) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178801) (lf 747682206444732442) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 1008922871206674460) (lf 1450121) (lf 1450121)) (node (lf 57729796874309) (lf 126456722931776) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1130514568150859812) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1695903) (lf 12482723851) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 11543756844) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 981901275455766612) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 138001460691006) (lf 2040053) (lf 2040053))) (node (node (lf 118208171548823) (lf 12080840756) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317923927) (lf 15436071014) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 1297089473536049168) (lf 1245290) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 4362592305) (lf 8412580091001303466042) (lf 4362592305) (lf 4362592305)) (node (lf 122610245099679) (lf 1103475377126588436) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391803) (lf 855780692129726512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989885118226438) (lf 3539327) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 102816082649251) (lf 1117015860944044060) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107132035269) (lf 9150539933640156676168) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960523) (lf 1103489671985922086) (lf 7449960523) (lf 7449960523))) (node (node (lf 14026940557) (lf 1026940571136852058) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 8043645206227906461748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 8412724221582542372950) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 1130517869235929162) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029725442067) (lf 102264782962746) (lf 50029725442067) (lf 50029725442067)) (node (lf 1116998272919437464) (lf 864791191127326774) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332287332425) (lf 1103475376321282056) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 909804096448970764) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 1026919677798285340) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 963872581952913466) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1130488178931875862) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457353) (lf 1044946171204403274) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 102261695397916) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 8412616123096857378880) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474425541) (lf 1103472078994309146) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 81000834017446539126980612) (lf 9329000476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 864785693569187884) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982156300426) (lf 116561923440716) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13503584176538181550126) (lf 1130517867088445482) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 1032203) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 8412670159695316156468) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586627) (lf 126458467762266) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 1130534363252768862) (lf 1810621) (lf 1810621))) (node (node (lf 253979) (lf 1008918476918358092) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 8486484158687564480566) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029609626) (lf 1130484879725854732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 1044916484390453268) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 1026930672914726940) (lf 15637733541) (lf 15637733541)) (node (lf 15503843529) (lf 8265123235300205346880) (lf 15503843529) (lf 15503843529)) (node (lf 15638257831) (lf 1103509462390210586) (lf 15638257831) (lf 15638257831))) (node (node (lf 385055) (lf 864791193341919286) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 126457528238156) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 138000521166896) (lf 2007219) (lf 2007219))) (node (node (lf 954862087250813074) (lf 11543969836) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578662) (lf 9150593965840568942644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531272257522515988) (lf 136354475212896) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260675) (lf 936823495189987336) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552459926) (lf 1026940572009267290) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405495) (lf 12214681654) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701855) (lf 1130517865075179532) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 855768597501820954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 1008923970718318620) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835916005) (lf 1103503965503078436) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1140957193) (lf 105560230330379) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381430828) (lf 8043600170231632674868) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 1130531062570352702) (lf 8523817079) (lf 8523817079))) (node (node (lf 819742003801809042) (lf 864791194214334518) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1581239) (lf 8264979114614571089974) (lf 1581239) (lf 1581239)) (node (lf 14967038163) (lf 1103458883646619656) (lf 14967038163) (lf 14967038163)) (node (lf 3195149) (lf 8559955859918876213260) (lf 3195149) (lf 3195149))) (node (node (lf 6644080675) (lf 837764092583575580) (lf 6644080675) (lf 6644080675)) (node (lf 12953575601) (lf 864793391492759610) (lf 12953575601) (lf 12953575601)) (node (lf 1008928926708908190) (lf 1130507970007253012) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162431) (lf 1071953475720118320) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13490069641) (lf 102264783069242) (lf 13490069641) (lf 13490069641)) (node (lf 837764100167843978) (lf 1117018059967332380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1103496269055787046) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 936845489248239752) (lf 1117012563684425818) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187619) (lf 9150449850652492824628) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573321) (lf 125358687682646) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 1103509465611436106) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85231410240267290920763402) (lf 1026926278358106176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 7822320307239519846454) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691900407449987498068) (lf 1103486371437723656) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3277079) (lf 6272586620770541846548) (lf 3277079) (lf 3277079))) (node (node (lf 10773132750418740527108) (lf 837769590141796380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 981886980462428218) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1103475377260806166) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 1071984262045827160) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 918839882200645660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289221) (lf 8412634137495366893632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004452) (lf 1103478676064174106) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 918813498284261508) (lf 94567328989228) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 9150485875051465343020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448843) (lf 117661435084876) (lf 5436448843) (lf 5436448843)) (node (lf 16040706222) (lf 1130525563669954602) (lf 16040706222) (lf 16040706222))) (node (node (lf 46732801122309) (lf 105563317338140) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347742228) (lf 954862085505450036) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 136354072559706) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 630578720528236552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2080595991) (lf 963886878691082324) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 981884782781349942) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1103472078054785036) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 738672808166719510) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 1008918473160097820) (lf 1368201) (lf 1368201)) (node (lf 15503909071) (lf 981890280339488832) (lf 15503909071) (lf 15503909071)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 12214255627) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1026915280154820652) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 136353133035596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1103512762401538096) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 900818891721736244) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 1026919679543509044) (lf 12282388647) (lf 12282388647)) (node (lf 117112149942421) (lf 15301689444) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 4362313745) (lf 119856969007194) (lf 4362313745) (lf 4362313745)) (node (lf 105015911309471) (lf 12214845494) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 1103509461450686476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 1071941381092212762) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 1008926169741606940) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 8043699260418551283784) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 1103512761596231716) (lf 16712016103) (lf 16712016103))) (node (node (lf 139273) (lf 105562445430848) (lf 139273) (lf 139273)) (node (lf 1369129474381414416) (lf 9150404814656219037748) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1827023) (lf 126458065109076) (lf 1827023) (lf 1827023)) (node (lf 8523800679) (lf 1130514570298343492) (lf 8523800679) (lf 8523800679))) (node (node (lf 84122774184073) (lf 12215058486) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711606425) (lf 9150422830154240180278) (lf 16711606425) (lf 16711606425)) (node (lf 16577650839) (lf 1103464381204840456) (lf 16577650839) (lf 16577650839)) (node (lf 3162383) (lf 7010456379322219577356) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 819754091852234780) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 8043699252721969889338) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 1130517865612050452) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 8191291221909447508030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 1245195) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 16643981340) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 123158724870216) (lf 58829979623499) (lf 58829979623499)) (node (lf 876589) (lf 1103503965637296166) (lf 876589) (lf 876589))) (node (node (lf 1812127763) (lf 15301959780) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 8265042163909842763828) (lf 3959840787) (lf 3959840787)) (node (lf 123709085524113) (lf 14362165334) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018089) (lf 1103503968455868496) (lf 17249018089) (lf 17249018089))) (node (node (lf 120409073901723) (lf 1116998270905679936) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559979) (lf 8265060179407863906358) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1130514566271811592) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 747678907909849108) (lf 3195163) (lf 3195163))) (node (node (lf 15369281699) (lf 981884780365135900) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1103486372377247766) (lf 15369789635) (lf 15369789635)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 100064014286876) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853827) (lf 126456320278586) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 1130517865746268182) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 105562444922908) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 126457259802696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1103478677137915946) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 868363) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 8043699249423435006004) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 1008926170412744794) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 134705073340504) (lf 2056413) (lf 2056413))) (node (node (lf 981886983751221386) (lf 1008916277895102536) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 8412670160794827784246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765570287405265141786) (lf 1103503963624030216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 855765298966937620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 1026926274868150300) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 8043735284817523802176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273482279) (lf 1130511268944838682) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 253969) (lf 1026919677798285323) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 125354526933020) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 981883681927544884) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875)) (node (lf 141303889002688) (lf 765686709349597192) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375858207) (lf 1117009266021957716) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 1026920777712959542) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008927827197329612) (lf 1130496974353940492) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244331) (lf 909809594007109654) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 112158642372636) (lf 1351817) (lf 1351817)) (node (lf 126458200178882) (lf 125357211287616) (lf 126458200178882) (lf 126458200178882)) (node (lf 57731273498697) (lf 1103486373316771876) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 981886982677020730) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1116987273641803820) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 9150548947436481200212) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1103496270666399806) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 1008905282778824756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282290327) (lf 136351522422836) (lf 12282290327) (lf 12282290327)) (node (lf 9003002017000365523092) (lf 1117018060370149476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471254331408) (lf 1117015863091724384) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 864796144030826654) (lf 7896071256936496496698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 1130493676355878932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 792726998811541546) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 1035951066443415580) (lf 96218878664867) (lf 96218878664867)) (node (lf 15638077641) (lf 8265096218100487585864) (lf 15638077641) (lf 15638077641)) (node (lf 16712016073) (lf 1130500274633703462) (lf 16712016073) (lf 16712016073))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 102266661453876) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1117009264277127252) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 1103509465208782916) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 1008908581313708090) (lf 1269787) (lf 1269787)) (node (lf 2040001) (lf 8043645207327418089526) (lf 2040001) (lf 2040001)) (node (lf 53332287348809) (lf 1130493675550572552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 765688908372852748) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 954862082686615580) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564942032) (lf 1130531059751780372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 954865381221548060) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 12483280954) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 1103509462121775126) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42334217805837) (lf 119852807454731) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 7084387488397454164012) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 13422805064) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438291535) (lf 1103489672254357546) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 16643981319) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 112162266251316) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 125358956118106) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 138004682096728) (lf 2105533) (lf 2105533))) (node (node (lf 1946329101) (lf 1117002668952191048) (lf 1946329101) (lf 1946329101)) (node (lf 12953559227) (lf 8412679167994082541622) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 1103512759717183496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 909808494495481876) (lf 3277089) (lf 3277089)))) (node (node (node (lf 873787397950750852) (lf 3457383) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879637157) (lf 1116998268757737500) (lf 11879637157) (lf 11879637157)) (node (lf 14430052547) (lf 954868682575216704) (lf 14430052547) (lf 14430052547)) (node (lf 15638257891) (lf 137999044771866) (lf 15638257891) (lf 15638257891))) (node (node (lf 385035) (lf 837769590141796359) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 9150539918246993887276) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 125358016593996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 1103496269726875696) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 136349643374620) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161687) (lf 8412724202890844700724) (lf 65425170161687) (lf 65425170161687)) (node (lf 48933972369429) (lf 1035951068054077536) (lf 48933972369429) (lf 48933972369429)) (node (lf 3219847) (lf 882780299661443080) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 14362542166) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1035927976967716918) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 1103489670241091596) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211569) (lf 765696604954247194) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 1908913) (lf 14227767324) (lf 1908913) (lf 1908913)) (node (lf 44535120437257) (lf 12885770304) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 1103496268921569316) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1695919) (lf 12483387450) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 6863008549512073887796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 1103503967247908926) (lf 2007269) (lf 2007269))) (node (node (lf 118209782161559) (lf 1116991673835913268) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 7822257256844736544822) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 16643981418) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7674512144379207122956) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 10201579626) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 864793390150582330) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973774) (lf 1130496974890811412) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3440955) (lf 882802289893998640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907717) (lf 9329000455) (lf 9731907717) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 123153758814236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 954873080621727816) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 1130511269750145062) (lf 7449960491) (lf 7449960491))) (node (node (lf 11879456905) (lf 119856096428122) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 1008923971389489238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1117028512710705334) (lf 134703731114058) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 50031738724379) (lf 918839887301017664) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 1044912086343942156) (lf 3162391) (lf 3162391))) (node (node (lf 55528894275619) (lf 12080021532) (lf 55528894275619) (lf 55528894275619)) (node (lf 1859779) (lf 963872583295090746) (lf 1859779) (lf 1859779)) (node (lf 140752589668560) (lf 1130493676490096662) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195211) (lf 999913472794493008) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 12482723868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 109964048269376) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425509) (lf 1130493676758532122) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552868493) (lf 229387) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 105564659515436) (lf 103915728511117) (lf 103915728511117)) (node (lf 981897982089117834) (lf 9150539935839179931724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040902862) (lf 134701583630378) (lf 16040902862) (lf 16040902862))) (node (node (lf 29139004465171) (lf 98966247473180) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856932) (lf 8486457135990288580660) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430150867) (lf 14630600794) (lf 14430150867) (lf 14430150867)) (node (lf 1153058959936684220) (lf 1103512766159634536) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 253975) (lf 1026932875427872844) (lf 253975) (lf 253975)) (node (lf 12685058221) (lf 981884781439172662) (lf 12685058221) (lf 12685058221)) (node (lf 9224362949183415074970) (lf 1130485979237498892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 1071938082557329428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 1450151) (lf 13422362652) (lf 1450151) (lf 1450151)) (node (lf 15503909065) (lf 8412697187890150195264) (lf 15503909065) (lf 15503909065)) (node (lf 16040911075) (lf 1130531060154433562) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 918834388870463542) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1008900881645305900) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769924) (lf 1035940072937799756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 819754098428919860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 8486529193584326639668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531270608053633044) (lf 15033417824) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 8560226073697495678984) (lf 3285391) (lf 3285391))) (node (node (lf 4362330141) (lf 119856968843354) (lf 4362330141) (lf 4362330141)) (node (lf 106115691405487) (lf 1116992771199942710) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 134699570364428) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 8191210137324945391642) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1026938369496236060) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 12885934144) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608659657) (lf 1130525563267301412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139277) (lf 12885426187) (lf 139277) (lf 139277)) (node (lf 1369121227842879504) (lf 8264961099116549947444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695947) (lf 1026937270387376212) (lf 1695947) (lf 1695947)) (node (lf 8121147495) (lf 1103512763341062206) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191877664914) (lf 981884784526180406) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953510041) (lf 8412553067204515938358) (lf 12953510041) (lf 12953510041)) (node (lf 14430134423) (lf 1130480481410842632) (lf 14430134423) (lf 14430134423)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 864785690750451740) (lf 2886000675) (lf 2886000675)) (node (lf 17248559295) (lf 900822188511789114) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926440472734) (lf 1103489670777962516) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244351) (lf 882809986475393086) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13490135177) (lf 105563317952576) (lf 13490135177) (lf 13490135177)) (node (lf 837765199679471754) (lf 15435874332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033081294923) (lf 9150548940839411433544) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355938164155175485482) (lf 1130517866820010022) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1204243) (lf 119856096591962) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 864790092957876276) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 9150611998930776129622) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161176) (lf 1130531063375659082) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 1035933477612863552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691900407449987481672) (lf 1130507969201946632) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293463) (lf 7010456383720266088468) (lf 3293463) (lf 3293463))) (node (node (lf 10773348923200854310916) (lf 864791188308672540) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 119859250413626) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1130496975025029142) (lf 7181475939) (lf 7181475939)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 954868679756480540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 8486421113790339317824) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 1130500273828397082) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580123788) (lf 8265060173910305767468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921869) (lf 119860458373196) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 1103509463463952426) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182981046450943836164) (lf 109961363914780) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170901) (lf 8265105214304626065460) (lf 12148170901) (lf 12148170901)) (node (lf 14698602707) (lf 14630764634) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 666607517547266056) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112411) (lf 981901277200597076) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 8412724203990356328502) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 1130493675819008012) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 747680007421476886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 1908903) (lf 1026932871938015260) (lf 1908903) (lf 1908903)) (node (lf 117661570236610) (lf 123158187999296) (lf 117661570236610) (lf 117661570236610)) (node (lf 16577781927) (lf 1103475378200330276) (lf 16577781927) (lf 16577781927))) (node (node (lf 1302673) (lf 100064887291958) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989720716) (lf 13691240524) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 10256632915856606773254) (lf 918833290231250996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388631) (lf 126455917625396) (lf 12282388631) (lf 12282388631)) (node (lf 121510330671253) (lf 1117018059967381604) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 5682263784414951669772) (lf 3449251) (lf 3449251))) (node (node (lf 6509797393) (lf 1026943870544150624) (lf 6509797393) (lf 6509797393)) (node (lf 7084410014100092207262) (lf 1116992771602710582) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105785658228184424664121374) (lf 1130534357749841932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506485) (lf 792723700276658212) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 119853881704476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532535098593321028) (lf 8265060189303468556360) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638257865) (lf 1130534359360454692) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473609) (lf 13422911560) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 819754096684089396) (lf 11879702701) (lf 11879702701)) (node (lf 1958095) (lf 1035944470984310868) (lf 1958095) (lf 1958095)) (node (lf 8523800663) (lf 1103496271069052996) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 100065759707190) (lf 10268893333) (lf 10268893333)) (node (lf 1581237) (lf 837769594705231926) (lf 1581237) (lf 1581237)) (node (lf 1108007568553951382) (lf 1130485978969063432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 693631314334793740) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 837768490630152220) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 8265060181606887161914) (lf 5033730115) (lf 5033730115)) (node (lf 6510338137) (lf 134700107235348) (lf 6510338137) (lf 6510338137)) (node (lf 3375425) (lf 999903577189843006) (lf 3375425) (lf 3375425)))) (node (node (node (lf 221195) (lf 100059182235655) (lf 221195) (lf 221195)) (node (lf 3288703019) (lf 1032220) (lf 3288703019) (lf 3288703019)) (node (lf 58829174300739) (lf 9150593976835685220424) (lf 58829174300739) (lf 58829174300739)) (node (lf 827469) (lf 1130525563401519142) (lf 827469) (lf 827469))) (node (node (lf 3422740499) (lf 15435874311) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 8412616116499787612212) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322191048) (lf 136353804124246) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 1130525566220091472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120409073868947) (lf 105563317846080) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 8486421108292781178934) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 1103496267042521096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7010528441314304147476) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565667) (lf 1008906378532012060) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1008908579568877626) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 864793387331960860) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 1035930177333149754) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139264581) (lf 134700241453078) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1400971) (lf 109960491499548) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 9150395803058917769260) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291233317385855918090) (lf 13422641224) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130500274902138922) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 1138794) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 123159932829786) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056381) (lf 138003608223832) (lf 2056381) (lf 2056381))) (node (node (lf 8043618172539877081226) (lf 1026930676404617288) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150619963546) (lf 116560447045686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350171) (lf 1130525561388253192) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 8191210134026410508308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1035933474257109020) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670170696942895236) (lf 954868681233039424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 1130514567479771162) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 918828890439909420) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1103489672657010736) (lf 679987) (lf 679987))) (node (node (lf 99516071190661) (lf 126454038577180) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680279) (lf 119858847760436) (lf 34638307680279) (lf 34638307680279)) (node (lf 8043744303020015894674) (lf 9150612004428334268512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 116558434123860) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 125356540198966) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 1103478675124649996) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1044917583902081046) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (node (lf 1908901) (lf 963886874261880860) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 9150611986836148224064) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1130507971080994852) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695883) (lf 102261695397895) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 94566456573996) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1130517868430622782) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 1026919681288339508) (lf 100615582834835) (lf 100615582834835)) (node (lf 16577388711) (lf 12080627764) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653250196) (lf 15435907174) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 1297089473536049180) (lf 15302066276) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 860289795624386718) (lf 8043645209526441345082) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1103473178103300116) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522871) (lf 855777393594843178) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 123152416636956) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399305) (lf 8412670170690432434248) (lf 14027399305) (lf 14027399305)) (node (lf 1117020816129425608) (lf 1103486373450989606) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940489) (lf 14227767307) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 7527136372163099492404) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 8412697199984778100822) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 1103512763743715396) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029859676187) (lf 102264782798906) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711688345) (lf 8265006136212335362102) (lf 16711688345) (lf 16711688345)) (node (lf 66526963769431) (lf 1103473177297993736) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 792710506137124876) (lf 3178773) (lf 3178773))) (node (node (lf 15235113123) (lf 981883680853491740) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 918836587021303866) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095056) (lf 1103512760522489876) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195205) (lf 999906875724726340) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 981886979388424220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1116994970625966138) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549))) (node (node (lf 80999653353768227677749252) (lf 119856096296988) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 7896161338824648720460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 1130514568553513002) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 918833288486420532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1026940570264436826) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 1103509466953613406) (lf 2007261) (lf 2007261))) (node (node (lf 1279038238836817932) (lf 954875281389813836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 117659958689846) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675210) (lf 1130534357481406472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 936830092259754004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 105561572507676) (lf 1368229) (lf 1368229)) (node (lf 15503794371) (lf 117660629778496) (lf 15503794371) (lf 15503794371)) (node (lf 16040927463) (lf 1103503964831989786) (lf 16040927463) (lf 16040927463))) (node (node (lf 647179) (lf 837769595577647158) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 117659287601196) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 9150611993433217990732) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1130517867491098672) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 10201579548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424633159703) (lf 8486511179185817124916) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 15033253984) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 8560172030501967134728) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 1117010365533585494) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 126456051843126) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701911) (lf 1130514566540247052) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 792718202718519322) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 1117009263874179100) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 1116998268758081600) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598311496) (lf 1130517866685792292) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 927837191354318986) (lf 1116994971498381370) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1450033) (lf 7084369478396991160372) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 8486511196778003169364) (lf 1712335) (lf 1712335)) (node (lf 2007253) (lf 1130525565012131902) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 98966248079412) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7896044233139708969014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856315822162) (lf 1032298) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3326217) (lf 666609716570521612) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 16644243576) (lf 2617548835) (lf 2617548835)) (node (lf 12953575613) (lf 105565599039546) (lf 12953575613) (lf 12953575613)) (node (lf 8265145767599913156766) (lf 1103478675661520916) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506491) (lf 909823887658270768) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778629) (lf 10201686044) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 1035953265466703900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128106595131529) (lf 8265105225299742343240) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181459499) (lf 1103492970520854566) (lf 7181459499) (lf 7181459499))) (node (node (lf 14026940553) (lf 14630469643) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 864790091615698996) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 123159664394326) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 138002265997386) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 954868684320047168) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 9150449851752004452406) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1103478674856214536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 1071933684510818316) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 1116991671687872540) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 8265123232001670463546) (lf 14161633475) (lf 14161633475)) (node (lf 140752589652176) (lf 1103473178237517846) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244363) (lf 1044949469739286608) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 102263037575196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 7822338327135587500096) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474179749) (lf 1130494776270176282) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835717) (lf 136348770959388) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 954875279644983372) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 138000118513706) (lf 16040902830) (lf 16040902830))) (node (node (lf 46732801122323) (lf 100065759117340) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856916) (lf 116560312827956) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 1117012562409242714) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 1130534363923857512) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 516127) (lf 13691453516) (lf 516127) (lf 516127)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 1103466580496564236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 7010456384819777716246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 109959619084316) (lf 11879637129) (lf 11879637129)) (node (lf 15503843523) (lf 119859653066816) (lf 15503843523) (lf 15503843523)) (node (lf 15504007335) (lf 1130534358689366042) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 981884783653765174) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 13691076684) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 1103509463866605616) (lf 2023651) (lf 2023651))) (node (node (lf 954862087049461892) (lf 837768496938434612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 125356405981236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1531272257522401300) (lf 1117015861346893920) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 999873890375893000) (lf 3293443) (lf 3293443))) (node (node (lf 6509813789) (lf 14630977626) (lf 6509813789) (lf 6509813789)) (node (lf 106115691405471) (lf 100064014712886) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 1103503963892465676) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 909811793030365210) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 14362001436) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 1116998269160849472) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257893) (lf 1103509463061299236) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 819754095341912116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 125358553464916) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 1130534361105285182) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386419859607) (lf 1035927980054724662) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1499289) (lf 837769593363054646) (lf 1499289) (lf 1499289)) (node (lf 16577716439) (lf 1103463281693196296) (lf 16577716439) (lf 16577716439)) (node (lf 3260685) (lf 675616915825278988) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 11543085084) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 7822338323837052616762) (lf 141300197744817) (lf 141300197744817)) (node (lf 1004422578034032798) (lf 1103492969312894996) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277119) (lf 909831584239665214) (lf 3277119) (lf 3277119)))) (node (node (node (lf 900803498022609028) (lf 123155503997024) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1417261) (lf 126452293746716) (lf 1417261) (lf 1417261)) (node (lf 58829174317131) (lf 8412724213885960978504) (lf 58829174317131) (lf 58829174317131)) (node (lf 876645) (lf 134701315194918) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 15301640199) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 7822320306140008218676) (lf 3959873587) (lf 3959873587)) (node (lf 114912724066449) (lf 1026938371241181270) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307046488) (lf 1130534361910591562) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85232590957989897477251082) (lf 105563317682240) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 109963377180726) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 693635712381304852) (lf 3326231) (lf 3326231))) (node (node (lf 10773348927598900822020) (lf 900819985864507420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55530505183301) (lf 981886981804605498) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1103478675795738646) (lf 7181492323) (lf 7181492323)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 963875879145439260) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 918839884214009920) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 1103486372645683226) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918828891648401546) (lf 1116987274916986924) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846771849111306380) (lf 8412634126500250615852) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996997) (lf 981896877409255500) (lf 5167996997) (lf 5167996997)) (node (lf 131407076245678) (lf 1130531061228175402) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182981059645553156114) (lf 116558433779740) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 99517816152213) (lf 8412679166894570913844) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 1117012562812010586) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884026638398) (lf 675614716802023432) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596059) (lf 1008922874964869204) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956079) (lf 123157516910646) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 1103473177566429196) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 792716003695263766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 1450149) (lf 112157300195356) (lf 1450149) (lf 1450149)) (node (lf 126457663258818) (lf 9150593972437638709312) (lf 126457663258818) (lf 126457663258818)) (node (lf 9076870068535266394278) (lf 1130496975964553252) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 864793387331960839) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1103489673596534846) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044682629126) (lf 954862087250280500) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819292327) (lf 1035926878798266420) (lf 12819292327) (lf 12819292327)) (node (lf 1098999269653364932) (lf 125352782151780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 6510092317) (lf 1035951069798908000) (lf 6510092317) (lf 6510092317)) (node (lf 864796144299327662) (lf 7379562422871689527354) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105785658228184424395685918) (lf 1130485979774369812) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522869) (lf 855774095059959844) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 14630469660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399365) (lf 112163608428616) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 1103475378334548006) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957257) (lf 981896878281670732) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 7084387492795500675124) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 14227947604) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 134703328460868) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893321) (lf 864793393237590074) (lf 10268893321) (lf 10268893321)) (node (lf 1482905) (lf 7527136373262611120182) (lf 1482905) (lf 1482905)) (node (lf 53332287348821) (lf 1103466580228128776) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 738667310608580620) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 864790088797028380) (lf 11476983971) (lf 11476983971)) (node (lf 6644392003) (lf 8412634134196832010298) (lf 6644392003) (lf 6644392003)) (node (lf 6510338129) (lf 1103503964429336596) (lf 6510338129) (lf 6510338129)) (node (lf 3408193) (lf 1044939574134636606) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 100059182235659) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 136347898544156) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 8486529204579442917448) (lf 58829979639883) (lf 58829979639883)) (node (lf 827437) (lf 1103509463195516966) (lf 827437) (lf 827437))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 109963242962996) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 14362329174) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056411) (lf 1103509466014089296) (lf 2056411) (lf 2056411))) (node (node (lf 837756402512576650) (lf 918844285347528776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1130517864806744072) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 765693306419363860) (lf 3277083) (lf 3277083))) (node (node (lf 12148121765) (lf 100062672109596) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 125356808634426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363)) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 900822184887795740) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289283) (lf 12483117114) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806309) (lf 1103503964563554326) (lf 6778806309) (lf 6778806309))) (node (node (lf 1663115) (lf 116557561364508) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 819749697295401004) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 109959619362888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1103486373719425066) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 136348770959466) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8412634130898297126964) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 134705744511064) (lf 2105589) (lf 2105589))) (node (node (lf 1946378261) (lf 109961364193352) (lf 1946378261) (lf 1946378261)) (node (lf 9224218816401005428890) (lf 9150539923744552026166) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066955) (lf 1103509461182251016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 882786896731209748) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 105560230330396) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 116561118134336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012188368994) (lf 1130517866014703642) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 647185) (lf 12080021515) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 8412670155297269645356) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301387) (lf 1008918475173527628) (lf 121510062301387) (lf 121510062301387)) (node (lf 1666396739890462770) (lf 1130511270421233712) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108257235077) (lf 10201415708) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 9150566944242804670516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1026943868799320160) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 855758701897170952) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 1008923974476496982) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672815) (lf 9150611981338590085174) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 1130500272888872972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 738675007189975066) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 981901273039798300) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852101) (lf 1026926276613275712) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 1103489671851704356) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433759) (lf 102263910383674) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 136350985551916) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 9150566961834990714964) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 134702925807678) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 98966247915572) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577388695) (lf 1116991672091082804) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 136354877866086) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207314882576) (lf 15436284006) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 122610245099727) (lf 1130494775867523092) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 1044928579018358826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989884648439812) (lf 3506559) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 102815948431523) (lf 15033171996) (lf 102815948431523) (lf 102815948431523)) (node (lf 15638012041) (lf 116561655005256) (lf 15638012041) (lf 15638012041)) (node (lf 7449960547) (lf 1130507971215212582) (lf 7449960547) (lf 7449960547))) (node (node (lf 11879456909) (lf 14362001419) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 9150566962934502342742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437539397651) (lf 12483493946) (lf 32437539397651) (lf 32437539397651)) (node (lf 2039961) (lf 8412580088802280210486) (lf 2039961) (lf 2039961)) (node (lf 66526426882121) (lf 1130494775062216712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 855760900920426508) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 1008905279020367900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 116560715481146) (lf 1663171) (lf 1663171)) (node (lf 140752589668572) (lf 1130534358286712852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 1044942872669519940) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1026922976333217820) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8043681241621995257920) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 1130534358420930582) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 837764095804915756) (lf 103915728511141) (lf 103915728511141)) (node (lf 927853687049044106) (lf 8265096220299510841420) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538449985582) (lf 1103496269324222506) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 1035947768177016922) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 1103512765488545886) (lf 2007229) (lf 2007229))) (node (node (lf 1302559) (lf 963882480644571212) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 963870384271835190) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 1103463281961631756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227941) (lf 8191291198819703324692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 1008916274136809500) (lf 11208532105) (lf 11208532105)) (node (lf 14430101705) (lf 963875881829974080) (lf 14430101705) (lf 14430101705)) (node (lf 16577798375) (lf 1130525562596212762) (lf 16577798375) (lf 16577798375))) (node (node (lf 647175) (lf 864791188308672523) (lf 647175) (lf 647175)) (node (lf 7449468971) (lf 981879283881033772) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 1035940071595622476) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 134701986283568) (lf 2007251) (lf 2007251))) (node (node (lf 954846693886673028) (lf 963864888458526764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 123157382692916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1531272257522516036) (lf 123153758896224) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3252619) (lf 909801897425715208) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 1008926173499752538) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 1035927978309894198) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1103496267310956556) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260721) (lf 7231979445490303877146) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1908873) (lf 116556688949276) (lf 1908873) (lf 1908873)) (node (lf 48933166948361) (lf 105561572851776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361843598295112) (lf 134701180977188) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1187857) (lf 1026926277485690944) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 7822239241346715402292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 123159530176596) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 1103509464806129726) (lf 2007221) (lf 2007221))) (node (node (lf 118209782210711) (lf 837769596450062390) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499317) (lf 8043618185729653817398) (lf 1499317) (lf 1499317)) (node (lf 12618104419557713788950) (lf 16644030584) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 1245310) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973726) (lf 1130500273425743892) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522875) (lf 1044931877553242160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10268844169) (lf 94568201674796) (lf 10268844169) (lf 10268844169)) (node (lf 837765199746654346) (lf 15301640220) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1044949476249731208) (lf 963880278534307912) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7181262891) (lf 1130514568285077542) (lf 7181262891) (lf 7181262891))) (node (node (lf 14027202705) (lf 14630871130) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264484952) (lf 1130525565817438282) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 50031738707987) (lf 981890282084319296) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 864791192469504054) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 1130500272620437512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 675621313871790100) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275589) (lf 98964502642716) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 8412697184591615311930) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1130494776001740822) (lf 1859683) (lf 1859683)) (node (lf 3293515) (lf 1071978764487606360) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 900825483422728220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 8265060184905422045248) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004484) (lf 1130496975293464602) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 774698310208405636) (lf 1026915282369413164) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 109962706092076) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388921925) (lf 8265105227498765598796) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 1103503965905731626) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 102264782405660) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 119855224012890) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 5460866824533992112136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 778271) (lf 1117004867975446604) (lf 778271) (lf 778271)) (node (lf 35738356244535) (lf 9150566945342316298294) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305051) (lf 1130488178260787212) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 693636811892932630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (node (lf 15637815463) (lf 963882476215304220) (lf 15637815463) (lf 15637815463)) (node (lf 15503909059) (lf 9150566950839874437184) (lf 15503909059) (lf 15503909059)) (node (lf 16577847527) (lf 1103473179177041956) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769868) (lf 1117004865827848268) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 1130531061630828592) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250813060) (lf 864790094702706740) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 9150611980239078457396) (lf 12819292339) (lf 12819292339)) (node (lf 121510330785989) (lf 126459138850916) (lf 121510330785989) (lf 121510330785989)) (node (lf 3318163) (lf 1044909887320686600) (lf 3318163) (lf 3318163))) (node (node (lf 6510092319) (lf 1117012564556841050) (lf 6510092319) (lf 6510092319)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418639) (lf 1130525561656688652) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 1044919782925336602) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 1117010363385823260) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874249) (lf 7896125307828606435400) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1130531060825522212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957261) (lf 105561572507659) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 100067638165556) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1103492972534120516) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386419851410) (lf 100065759543350) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2039991) (lf 102266795671606) (lf 2039991) (lf 2039991)) (node (lf 14967038103) (lf 1130484879457419272) (lf 14967038103) (lf 14967038103)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 11476967587) (lf 1116987273641295900) (lf 11476967587) (lf 11476967587)) (node (lf 1153027620231151792) (lf 7896125300132025040954) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 1130514567077117972) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 936853182003937342) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1138699) (lf 10201686122) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 868380) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 1008916274808094792) (lf 50032947060803) (lf 50032947060803)) (node (lf 876621) (lf 137999850078246) (lf 876621) (lf 876621))) (node (node (lf 1812111379) (lf 15301640203) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 7896107282434980642868) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556881) (lf 126458199326806) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130793) (lf 134704133767248) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590957989897410068490) (lf 12886147136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 9150485880549023481910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909905947) (lf 1103492968507588616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 738671708655091732) (lf 3162395) (lf 3162395))) (node (node (lf 11611185315) (lf 954863182198259740) (lf 11611185315) (lf 11611185315)) (node (lf 55531042054213) (lf 123157785346106) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1130500273559961622) (lf 15504023779) (lf 15504023779)) (lf 3293521)))) (node (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 981890277923356700) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099005867796758692) (lf 1130507970409906202) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828891447050372) (lf 864790093830291508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846773498580074636) (lf 918828889097732140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8412724216084984234060) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 117657945423900) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056213) (lf 117659824472116) (lf 12148056213) (lf 12148056213)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 17249018081) (lf 693629115311538184) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 1026937273474383956) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956063) (lf 9150593966940080570422) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 855766398478565398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 13690830876) (lf 11879620745) (lf 11879620745)) (node (lf 126458200129730) (lf 1008911878103760960) (lf 126458200129730) (lf 126458200129730)) (node (lf 1908841) (lf 1103478676735262756) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 864793387331960843) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 8412679184486756958292) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 1130511271360757822) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044238822162438) (lf 963869286505037876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12819292311) (lf 12080463924) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269653364884) (lf 136354743648356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 6510092305) (lf 123155503726688) (lf 6510092305) (lf 6510092305)) (node (lf 864796144299327646) (lf 7527136375461634375738) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105785658223678075989245982) (lf 1130488178797658132) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359031) (lf 765703202024013862) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 119855223881756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15638012101) (lf 9150503904843137646664) (lf 15638012101) (lf 15638012101)) (node (lf 16712016101) (lf 1130496976098770982) (lf 16712016101) (lf 16712016101))) (node (node (lf 401425) (lf 13690830859) (lf 401425) (lf 401425)) (node (lf 12953460911) (lf 7527109350565335220276) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1103503967650562116) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876937) (lf 954865385785163834) (lf 10268876937) (lf 10268876937)) (node (lf 2039989) (lf 7822284278442500816950) (lf 2039989) (lf 2039989)) (node (lf 48934106603593) (lf 1130488177992351752) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 747674509863337996) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 900818886352863260) (lf 12013854883) (lf 12013854883)) (node (lf 1614019) (lf 8486421110491804434490) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 1130525562193559572) (lf 6510288977) (lf 6510288977)) (node (lf 3440961) (lf 936856480538820676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 614411) (lf 100064886702108) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 125357748158536) (lf 58829979607107) (lf 58829979607107)) (node (lf 630829) (lf 1103512761730449446) (lf 630829) (lf 630829))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9150485879449511854132) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 1117010363788755030) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056379) (lf 1103512764549021776) (lf 2056379) (lf 2056379))) (node (node (lf 981871590588432522) (lf 954873082366558280) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911211163) (lf 8043735279319965663286) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 134699301928968) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 792714904183635988) (lf 3391773) (lf 3391773))) (node (node (lf 11611185285) (lf 12214255644) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 9150611983537613340730) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p38201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x59c856c2c50e670cf41e24167a1be424c1488ebb0486363406d828b1d3e3a040e9805d0e6642d471a804d21ce020404c82a300fa09d437f90b1215a0ef41e382cf21461ea47808727095a12a4392879f1dce3bd412d803507b6059c00a50cba1961e4a86bc19902751cce39982431b191cce86f909305163a7c87b82c51d020a4475d82a30dfe42b41de83c70e6542b686f909305223aec1458e9f03a60a8c19190d7215943ee1679047042543e642c8792a1ef1bfc877c3c506a20f0286fd0df018243da86fcdbb212643b406980790e0a43bc74f829d21ee06bc0d581a71e22383c71a818900b6427485890df016e0aac1158e80a1ef424c87690f585761bfc879c3d1078143c642d8778a1df36ec84990ed01a642c415d807904ea1bfc37e828304e6396c01280290072437471a8189011a1d3c393877721de0f0406481af0356124c7888e0f1dea03e42bc8172a1df424c1e890ed8e0a1bfc14d829f010a0b0487450e7a1261c1437f80b9017602f41e082e521ce0a6c875c29f21d3075c13950e7a1261bfc05d80bd07820b9475d83c7213202fc05c82750dfa024c07480e509223c046c68ef521620cf402c807f1d020a9485150e5816e1de4871c85b0eb5437e07c805b21bd379e6f38189010236ea849d0a11d3e1bfc8498ebb07a20ef4191833f067a383c740805b03a60aac11e82490426396c6c687930066036486ac7270e860182849d0a11d3e424c13b8e5b04f236ec026808105461bfc37e90b1012e02ec84c818106460cfc19e8e351c1e3a0407c81d321a9438607c80b721bf1d643ad875d0e4e1cac39787850ef21dbc0e181730b4e04f286ec1a720dd436e0268096a1b303f40a8473381be42c40e0878b0e661ebc16b50d780ba084c3c987270e86036c85890d50006018286ac05d0276434e10990d18ee220e43cc50cf82760184866c76b219721643a150c98f0e431e42d8766a17f119403a50b9892a1202849d0930dfa2ac2849d0a121263a7a85bc4cd0199428637f8085216d424e85c83c7212642fc858807d218e02f406180cb05420b1415d8e811d76017485050c78dfe431619f83c4a18712a424850b9a172424e85f90b10dfe1bf470790c71e2243141e080cb0582175474f8547218603cc07c9092a18b383c02d90bf21620f1c86280bd0186032c15082bb05823aec74f807d2141431685f86ff2189431e85f909b0af242d471a50c586a20f12861c05b0dfe0ef41e0832305420b140a18e810ee6074c10990c18e6e1e6a84dc6fd213542fe37e81af034e3c4471a90bd8af2426a85dc79b016e1cdc3b050b98dfe0cfc1de50a98dfe1bf485450b7858209ba85ac6ff0dfa42ce0418180a163063c37f86fd0322064c71a8e0f010642a2857c1d3042542b619f8e0ea1571bfc37e8180a15304140c250a7859e02dc3d490a590b21d62851c6fd01c60b3c3d487270eb202dc25f909aa1431bfc37e80df059e1ea43d787270e661d643c580b7213a3c442e885d7038e379c0c08e349bcf061c0c48de71b76427e0258096a13b1bf4262909ba09a3bd284cc6ff017602f41e250978da21c6484ad0050ddd424e71a906f8dfe1bf4414c08303091d0642587411052189a804c6d120110efe35e86b3087a10fc26c855a877b0efc06383bc8f8b1b3420685a10a791cfe39f87c483c341bc3e341df83be078436350918d92195c37d508f8a621cf640086f30e7a215283fd07f10bd42361b986a50af9422e36986450ddd422640082ef0e7a1eec18a50878da21c6a834d0690f8d421618a9083909a1ede42e87b6a1032134379473b909e1cec3ef83caa0ff1d0442586f2a0fb1a9418a507b8da21bca83cc1db005541de3a087daa0eb142c2be50738dba1c6a3dfc8610f7d41c642f906f90c21ed2836c2ed0629211642286a68fff21443ff506b821a042c36347fb8ff62036430880ca0d3218442550678e761f0c19950658a9a1fec402c86110091ee642887b8a0c700940138600a0c30794161826ca0bf0b04135505d857e09b2410c5a1082e12ca282c5e1109e214441044fb89f602fc28246178d96185a82dc6dd07360cc282cc55f20af1424297505583b2075c821505383ae0a2413550518aae1544087504f87ce408a826c08709a60f9c249504b995632e43208cb0a0930b4c823c793208b21643d443878dfe0e3c1c350438dfe0e1a2e6c4d9035a155c2e647d190b21f42820c3910e2540fe21e86e5087540f641c8770a07710f4317c62b0c5e1b1a81cc0c50055076e0ec81db0d8d40de37284d3087940d6269843aa0671bec36f86e1088540c626e80cc8a4b040c292502f8d6a1b042ad481790b2205a816c59f09752a5654a838f179d40ae2678502a0531bfc604502790b21fca812c2bd0d35408e04384d3091940866bc85791b09407e36782030c3d405e04383e1202d4076266845d0b9f0f7c21e45cb8b9e03242e55013899a404a80dc4cd08ca10f280cc0ed08d601d280bc4a50996123280ac4cd08ca10ea809c4650a0540460ee826a904f2174413500f8b3e1c4a806c6391fe9402e27884f90199402637890078e324016425900390c2217a800c10d02fd3ffe7ff8ccf0ac233b27ffc5650ad633027fec6d70de53fee28b851900553fe67fc867904062cfa7fcc20104062a0a7fbc2f5072e0dc27fac1dd057e08a27f9c50d0af5) (ReplayFast.packedGroup 6 0x3a642bc819d00fe017413a9099016e033c06d80d51ad645346d1509984ea01fc02e86ff0eb61d74395872f0ef21fac3cb8219042a0c8c007801321320f140b9848101861254045809d1b452abe0d5913f2152059c05082a90012456c8ae867122c638545578e7aa2c701f402e81d32162458612e87951a1f216c3d04aaf82ce002405081ab22b6457433882530e0a1bf435d86b30af2343c557863d048a0a5a8aec07d035644fc37e904d215238947378eef033a074c2649106a247448c3cb51579c7201348ab515ba27e42a4154915b098e19c434688350e5e1e5c8ae8e7b22bf0174858515d8dfa240468990b10af238528adc27904ee09d403e913f0dfa413485482a91b5a38947378e491dde0174858804d099206743cb872f0eba02dc0718ee922b302048abc0e9012d300e37f8c031a8945560c88189016e023c8a9c75910b21d3a8a7c0d504fe0b4a8a6c0810086025a861c4cb218545163ae80b6a27b06ac37f82c1218944e639b82d2a23b072c13950b183a60852050c00902ce447405081ab229e42c489c50c381021bf486140a1a23a028489cc0d91add028600481670142453c858ce631d0a074c8a182b300ba1c1437f86bb0d66093c121863d1d6e0a5c31282150f2e1cbc41a8abf0d1a300e12b8c02814337dc88e80cf0146028489c81672286002473182b30d761acc06381a71c3603e407080d91d5a35bc85882430c7a3adc31280430102017438286ff1c82073410a87950e561ca480d802907b209cc00a82970082026c2568ea6a23b44e404081672286002473182b300ba1bfc88e80c7031e06ac0d38e1b00f602dc3ae872f0f2e42c475b8625042a072c0e982731d09447689c80810012398c0b3914d229e3a1487b80cb227a44748a2513d8dfa42a470d904d1d5219c489e8eb322a315e4689514f8dfe0b04877514d8dfe01ec03e8e1b1d0a452e83782c1229300941395145a2860acc02e86ff016e1d743978797228a0c8c1e282c11d0a074c10a86251d6e42c6122824f2161451602e86ff042642bc0e58e85058209ca89cc1672286002473182b300ba1bfc8768da7214201e47429139228e45248a280b7078a032c88e86fd2152386c0ce913b1d6545260e980790566017437e875b0eba1cac39787a10f2e08543128eb7209a3aa4338825d04fa0914720514781a6369a89cc0091cc643b48508e8503a6369c0b391430566017419182130f2e1cbc3ae9139228b01e40c79144a273398c87690a11d0a074c159805d0646084c3cb872f0eba369c03c91432272451606980b6a2871bf42639141a09a3aa289cd1392152064470d50a9810642a289fc4d9227b1bf489dc5570ba944e60c7911da16a4472004c6ff058a00240c790eea26f42d47135111957e44dc5604733938e273c34189c88013059c8888733001144de3418ac8815f02dc3ac87270f520b4a004c2af00fa43b485082c50dfe08b419e8239077a0f141e381af035602bc85880091b26366c88b8d52a16339046b791171bed002603e827901aa0022057c6fd015e131c82690b0a2231ccc87690a1058a059c37f833d22220f1289ac76f027544ce8268e24a2630184001813aa25f1d44896c85b0f5544ae04384cb01991cce1168732a253449405b5121a24202da893c8490edd44963b7912390921d72890c75f207a04ea39bc7370f61002615486fd059e429c3d4800900b61c9c6f9879f209a097488fc6711bfd370e03d807d1c2d1cce16286ff1b861cca88ece1b033237da88dce17033237ca88cc081213d444e42c876a9b871c14162808121260a5c0b380bb031e06bc0d581a7222201f415791131c8237ac7098e5301be13248708081030e025c0258dc2a227059c162808121264444157807d035606bc0c791131bee3acc2649117047235ba870c05b21c1445e02d803301b2445603090a5816e42943a1511382ce0b1404090932222073c157807d035606bc0c786ff0dfa09dc06f833d077a0f1c16787a9209a1c9c3cf825d0ce237fc02d90b0a223069c0d581af031e3a1470b8df31d320aa403d805b0992037c05b87590e4e1ea415486ff067a443e1de910d878e0b5a86fc8390ef942c6157807d1d523924777827701be132485350938dfe443a0b3c7050dfe424c86f808102ce42c4162910d052e443e0ee8272a21b439c858510b88ba108a87ec1cf00fa12b42548ee71dea01041ed8014a1cf1bfc1e890fca16342c4873510586460f1c87d5047a08e0b3a873c1671cb63a040e6805d21be020487390930dfe441475d82bb050e3a7c03e82ab221644341e2832304261e5c424875d019a12f405b510da126437c1438e9f055601f402e86ff035e3c4484e80b70eba1cbc3cb90af06464422885d1051d7603641248d8ca2130f441de510582ce396c74081cd21be020484982750e0a1bfc1668297058209cc01290dd1c6a01ec882910781be43fa882c2c121be020487384bd213a03340d78f10a1ff0a9402e86ff016e429c3ae83c70e5e0ef43cb83230425059e86f909304ea1bfc14582911d3e3aec03e82a302ce063c0d781ab1e22383c84e805b01be02dc3ae872f0f2e43fc74090a7220742bc880c3c706460ef287fc167031e437c849828b1d3e01f41488ebb054606bc788909d0356383c02d80df016e1d6439387a904ea0b3c37f83c721fb0cf41de41678dfe)) (q (ReplayFast.packedGroup 6 0xbe617c83950e4e0ddc17b82f516830bbc1d290a9233a0e6456a8aed069e2da21d2c2750dfa1bfc70b808504e209bc00d802903ae077405e80cb05420adc16184931c26385470d8e351c4a09fc02e821300fe131c6cb879b0136207424a87610fde120c1ed8e23095a389c07180b7074a3532393c25523422d046a68399234a467c116823d1abe385470d805901b642bc3938792a34b384c13b8e1b1a7b1aac35d824b0c3231045b48ba303da2b52620c351069e2bb40f68c40968346841ca87050e020e8c1cb8c4f168208f41eb4b418d561aec709835b04ee2d0470d81ed1a7a092c30c51a1a342468e1d18d4ca34342a41ca87050d7e1acc380919d07324684116823d069a0f5c5b451a1a15246845b4836112ad468635586bf0d761acc1a683510476186433e8c40a33b1aac35f86bb0d662ed41a6822d0476186433e8d3c85f30dcc1ba82f905ea0bbc12a9197a32e46748838d5f233f09241218e1b04ee384a8cec2751ae646748be8da8a33b09f413c8e45047e3a8a8cbd1971c3e03648ce50a9834a42a28ced19b00b209d4030874310b21e4c8578e67030236a413e82791c8a08ac751418181061bf437f8181030602ec00c8096a333020c37e86ff2331466e04186fd0dfe00c46e8919981fe060a8cbc05900fa1bfc8ca910715aa0f040c781ab035e37a471780d902761dc441c875f016e0b4626282d095ab0d441ad8ad4a32b0b2415d80a0a3270bd41d18372a3230b248c7c4d10d31217e430885f210d1d9e3b3885b0e89463670b86711c4940868108d5ea317137434c5189859a02848c3c2c9230b136c34c518389a203328c0c2a3054a397a8bfc6210d2942662629098a18b1bfc0d590c4a2fb03948a6509f8176030484f517ba2f636440c38d96a2f7062c0c48dbea2f3032434c517783560cfc0a84e5785de395a8bac193032237a2871c25d016e438c3d0516590b21e7a8add16522b6368a8b9c6fd209a3a3287fc08505821bfc137827304ea072c87f5171805e023a8b7c8490f2d45b609d8df2a2cb09fc13c8e3ca2971e24899c8490e8d444602e9150a21f1bfc03b807b00fa385472f81a7229543be37e84c72131437602d80b7224a050a123c0f301f24372050c0090dfa091c0509098a1db02dc779c7590e4f1c9c3d482d68143091c0b380090d761acc8b580a1048a18f47198ef30c4a271a72bc31303c20dca601c8610f8d028612380a10012059c38286bb0d6644cc31e90ed1c92395c8778625052e38f46019110a1db1aec355861904a245ac87650ef810e1bfc37e82c104e600a424980c921dd43b637e904d1de6443c31291111a6e43b430580e500863b642308074a267091c0b380a105521bf4127904d1c9235e406d8033221e0b4c02e872f8f5a1cbc3a38060a21f09d413b90a11d19440e8268dfea1bb437470a4e338dfa4132395d04d1c91091e05080df02ce091c33891652266131c03f80a105520024887818f03321cac13b8e33048a42d47094e338d761acc31e8d450c4a42d4719472b83a6017437f825d0f3e1e84393872b0f521e5488182cea2d71bfc1b0916986aa0ef2887c05d05521bfc05b87590eba1c9c39787a90f2e443c857511ba1061bc2123d165226601740b384c700fe028415482472142037c0c980b70eba1cbc3cb911b1ad6093c1218e9d1c7a18940e68214a23701740c980b70eba1cbc3cb87590e4e1d0c88b8e3d00c209140028e9d0c4a0852883c1a72169091e899805d02ce131c03f824701420aa43828275220e0a5c1218d6b01b602bc0c790b52235441e876808104ea45948998167098e01fc05086ff058209cc0e58193220d45968998167098e01fc12380a100121bfc8b28df3010a0b04137827304ea00940e590dd01be37a40c890fea2cb01fc154867103a6459412782451ab637ac06d827704ba459e3d0912d05a5459635d86b30c7a38348aec6251a89456e13b8d9aa2a300c40305085a10a1bc2899c1670012028412391331cbe19c46f7805b098e01fc15486ff01be064c05b87590e4e1ea416b83c7077a44f61aa89c8a26737bc02d84c700fe0aa437f8085058209bc1398275004a437470a8199155f037c0574247a27a002437e8247155e42668268e6e8ea3216c3a84aaf82ce002455782472132028437e8625209a45747798277048a392239cc323215d0b4637e9132848f42640d590a91b862abc31080a10012059c38187010dfa131c33891511c2a01743128e33227e38bc168827504ee09e47098d97048e01346af80db0e72344c6a685ab0bc634b239cc08108c603a4266901d087a026c71183d9092a00d47158483089e1fc403287390e990b460e9805d05a145460b390990ce206ac004915b22a244fc73d51518dfa45428adc167213206ac8548dc3014209ec8ad5163a27e3bea8adc1d300ba19c4168c2a90dfe09743cf87a10e4e1cac3d48795215e0c8c1de83c705a142660d590a91b862abc0b380a10552002437f86fd1cbe385c02e904d227e037c7468e99098e06742bc80b70eb21d6c3ae87270e561cbc3d487eb0f2e4264109910f8646443a84cc6fd209a3a342638013090e1a0c68d4aaf835642a40b380a10552002437e904d227e2abc89e8e5f1d32385c74684c900fe037c02e81ab227e3a6437f819d213202dc853875d078e1cbc1de87970646086284cc1ab227e) (q (ReplayFast.packedGroup 6 0x475e1569116a3a722bc0b18181215237bc8d38df31c6637fc3388e0f239b0324063911d8c721a7245fc5dd09d122be0d481a72152063c0638059117e474c6fd8e0901b20ac488188af239a02dc3ae88490f2e2d0606380c10dfe42bc109911d1be522be85481a723a637ec15880d9117e1afc359820f069a058c0c080590e0a1c041eb8df7079222bc5a050cf80b244c440e879b0426003c00290cea3a722fc0d4818f018e030402c86ff23ae0ac406c91d3226220743cd90af0426447474c513180b21d2c3b99130a3a7475c15888bf031e0324063805923a620e43af8799042608640068621016e1a748ecc4c92139474e45f91d2a247448c10c51d7917e069c0c780c100b21bf437f919b01b24546030874310b21dac8a851d58dfa1bfc5cc8399169d474e3b891c6a3a320e43ea51c7831e030402c86fd0dfe454609d80f3030522fe8e381630302069c85480590e0a1c0437f8dfb01b20ac48a883d723860f245a088bf0746235a5a0d0a9034e37ec1e481a91c12440c0c780c70dfe429c13a87271be6095c5a08bd0a39f1a6470750d5a1aa1d628a8d0a90352382488181a71bf60ac406c818f00b2031c8e680b70eb221643a1919922a236f28e6c07d00f237cc8e5d1b51b25440e37e84c52205471e0d380c70182016437e86ff0652466c06c80610e8621643ac91c705563a248e4c273004a060a8e3c1a701b206a4766818f00b21bf48268ec100fe471626280b6a3873a8c1948df6a38303e40cc807d06da0ca40b89197237f449c3bd51bd93962f2a3d3c81d0f4d43a637f8e411d0a021487451bba37638d28d2c1d7234946ee1b68e9e8fcf21243f351b9856e397a8dbc0fd22ed46d604086ff050e09ba8d9c4bd21de3a048d8c2bd0d3146be8a980b6a35b216c8d5c75b016d409e05b84e9204e1d628d4ce8506da3a8a8d3c0851745469637f8085050609c28d1d14b0381468602c80d1011a018c8cfd1330ea5465e07c813aa3130db412d51618b4e349a884c2bb0781441e03e825a958b2b1405b50db87320f2a855c2b704e52e8e37f8ba2a12712b477d507790c6411642e87c8a053016406c8193038204ec89387889a7b20e43d24c4f8102039c14890da9747077415f82728e6b207439a4b41a15203240d486991c121c547074ac590721d7a548c6ff22112a3e36886f0901f21744074a8788c613fa44cd1270f45213e428884e8ffb1d8405b47c79c3e42a46fd468b90ba1ff210fc2ef0629060637e86ff03021f1c5a088990d1642a410f8ea31bf6016c06f8193151e031c06481a91d9a2a1c7448273212600a47338493054a3b0403f84c5015d2a1e54386991da92a1e2648a86951f22648554a87854601f4557495784e63a2210fd0a90e0a1c044ab8a8711321c1435f86b3069a087c849822d06a20a5c547495791321c1435f86b3078e2a3c4e5834d043e424c4ab49cb878e1bfc4e5468b96821bfc70f868b15220f1c4e5cb69139640a23cfc79f208a0b3a548c7010e0a1f1c5a08e1f0d162a1e1eb88d18dfe2a1a345c68b018e1f1c70d8b411c3e0a9c0c086bf0d660c8c10f8e15069a0d4446882c31c6a0f246278715227e38ba547c6ff151e2b141cc8a9091a3017470b8dc303a64584857468b96821f1c0c088d10d163852468ce1f11321bfc84988d117462a3c562839906a22a425d1c70512ad234670f870512ae2342543cb691795234637f8a87151d1a2e3e38b410e0a1c0410783d70d152266382808501020a6c44c468b9682385402e87c71c36387c15381810dfe06541e480df1796234462782cf214e0e8c3d684bd10921e5c10c86990d1638d25a0c7c7220e462470d4957845a0a5a3e3c1810f8e45ac4e447c792ae1f1c70f8b41073235323e3c9570d7e1acc8548233069a1f1c5b482e1150f2b141d18a8696d32da41cb83a3189d2da65da839916d11f1e35d86ab047a092c30c90a90d7e1acc119834d1c8a3b445a087c70c122e8a3e3c957059a0bd43e3837296832d0462547c7879641dc3e34b4185c22b024e5c39b16a906060c089569367420c18949578dfe301a4a3c2610f4621243cb83a5a1620be6310869284ab1b6c2d6871a83030e948ca82752142060417c87c710c21ed437e90f722d643140c781a7035e37a470b8dc31c5e09548cf8d5f1396255c4d9834f0b6a251c88b8908874b06041d282f90f8e21843ed8b411d4608f472283cb1a792d060c083a51c3e42a46fd82750e4e3a2412a82f90f8e21843da82772332374407a919712130bbc1894181874a09d4191890916821c9c74482550301467611682331c8a09dc751418186462d0413a87271d1201f48548dfb030209dc75182491ae642d40c781a91d9a445c626c4c5188338cc7604bb39d82131c76a472781061bfc3934181810609d437f8e45047a3a8c0c08da904f23a240eb827096831bfc8ca8ad5834e0f12484c2f506460e9417c87c710c21ed413a86ff1c3e42841de8e1722d60d6c1e88e1b04ee0c4c4a343a5a3460e92393c27104de0094063906e874b0be43e3886110961ed45a083a507322b521d2c727072a09d437f8909233a42a470b83a515db072c1384ad58d561aec56a835106ae0d3c6278c4d15da1b4437883130c7e07a430c8c4095ab1aac35d8bb516d22b541b18313176607a40f686d10de22e8c31f861896831c9c1ca82f71681) (ReplayFast.packedGroup 6 0x151c06c80c9018e01640348445152243a415590b11b8f18842204a9181b2371a3d8c755035e03640c7805903921ec43b588590e861ea4030802d005e00d46e38eb30bba2a426e3c2a505ad2a4605d80c11b4e3a9c8f98eac8f63063c06c81c1039238e43aa81af115e02ec06080591c5601ec07c81891b8e04f43d687b11522212440e8eb31b6e394c3a38761054a013404c806100d202dc01a84e121263b82715ce2f0bb638aa71cc6ff0eaa0364457818f018e030402c83a10e861d1c42c88490ed61e243d681c90382371c70d82a5059e09d413b826f1c2d371e0d7818f01f2061c0c4813d15223acc6db8ddf054a0b3c13a909e95231bf42d385ad22d626e23aad1170e5f0c8c54843a180b2471a192cbd301b222bc0c78059064a0e848e9872f1c3e3a8c07c919720521dac0c4885909fa36a43a18063189e00cc722472f831e0c941d080d90562433a1d0c325027222bc0d88bd301b2063c06380591c2a399c07c91970eaa40a43b78d9f030e21246e387d3213e1cbc72f82ad06570db41d54325827222bc0d885a517a603640638059214a3854733832b064a1d546cf83a1030e371c84f872f226a22bc70a8e671cbe0db415682751b8e01ec0c780590e0a1c0437f8e6307ae0a5c18f8add062a1ef43f188690dfe2f4485390ef0e2d1cbe13a8059236a0a2c7318e39054e00cc39782cea2e344cc3d643a18eaa367c4578e1517a603640c780c70182016437f81c11cee1e2c1d0836d1072397c3d7826f236a09d41678e628eab22bc70a807b17a603640c780c70182016437f8189038239dc3c5836d1072397c3aa826f04ea00bc046513580f6063c06480c7236a313c72f8e39055a0db40e78e77030e371c84f827504b61a643d08e8110b643bc8d54e7781f201ec73b8170a14b22bc1948e1f00f6255c06c8139031e02ec060805909fa45c476291e5005a00bc01980351b52391475f80970132313c13a84ab23863b0415284bf214d2f4e06c8139115e063c05d80c100b21bfc1e3913506460ef45e983291c3e01ec27e895722e23b148f2802d005e00cc01a8da91c8a3afc04c8c4f0956470c76082a5097e429403451e5915e387c07c8139036203640c780590e061bf438080630e8621643b5813d0a8e17b42e5517189fa22bc70f80f900f604e40d880d9031e032406080590dfa4794031874310b21c943b58015027a0f642a384930b963b042eb9170a3cb02ec060802d005e00d46d491f31d7d45c64578e1f00f603640c7805900c61d0c3a3885910921c943c4801503860f6c8fa8ebe92af031c06086ff0396074c4ab44fd888a45c476284fd1d7e3b262278ec8a2e3115476444fd915e387c07c807b01b2063c06480bb00b2479409e876b10b21d3c3c291f50386175c27e8495095a45c46d451f5817603040c381891ba236a402591f3895a02628f2c0c90a8e475e1ef843aa39303648d9c05900d139de37e877b0ef2212442d876f0f0e04f4735c1c30a8e175c2e54bd3878e1bfc89a8323077a399c1cb839b115e385405d80c10e061c0437f8a15030e06240de8dc71b3e2fec02580991cee17b425684f31cd6113c5e9513581b222bc0c78059222e385403d91970ed61dc442c88390e861d7c89a80b7236638e48e3c03300c146ce06c80bb01820164030802d005e367c62780971cc60a2c8c05151805e471a89ad0991cf606bc73383c92366398a88bc0d9115e063c8e991171c36454470991a5226a385a8a8c0d9115e063c06480c700b2073486791310566207471a879b2391445e0c791d3222e036402c91970ed621643a191511b4e00bc03051d381b20a94867515180b2063c8cb877110721e643b588590e86036406480c722a2433c03082b3000a00cc8cd91c9842e188434e51c7831202328cdce9f234a396a8a8c18f01b244d615590cea22f01640c79117232e1dac42c87430ee220e43cc80d9031e03240638059219e018415282ab0566001401990e9042e46d4310869d1d3d445e06c88af031e031c86782a50556386c8da8e16915f031c06086fd0dfe06a44579117239239ea88bc0c9018e469c8e3913523ca445a89ac07d00fe45ca88bd1a7222e474c0d3818f00b2454474480d923ae02dc3ae919b1092000c89a51d7a34e032406382b50d323a7a8cdc0d923ad454606c911723a6069c0c7805922a2000c8cd813b055a44a28a8c0d9222e474c0c780c100b21bf437f9150a3e3016488a51ef855a0a8c75151d780b243528e3d1a7222e474c0d481a7031e01647668e9901b201f415691d7016e1d74424876f238d475e0d486fd23d5445e8e988af0352069c0c786fd23ae39ec76691a71d3201f4156822d1ca6445c8f5d1eb23db413477751eb8192031c263911d1e2147a63388eeea3af22bc06380c10dfa1bfc8eb91c9a3d2472472f51e9915e47a484c81a71cce03640c7805900fa0ab488a51e9806246646e351e780b200d42288062a1331bf484c51d78192031c8eb91e589921a6484e51e3856a3a7a8edc3c905ad475e8ed91d7045a1cae37e872aa3af069c8ed8c41234e475c8b951e1a09a3b028ebc07d23a6063c8eb51dba34e474c0b18181034e063c03f91db0ce23a2415a822d23bb445c71e51db8646476c8ee863923bf08b472d51dd8192031c114869d03aa396a8edc07f234e474c0d3818f0192031c88e8ed51d3e)))) (q (q (ReplayFast.packedGroup 6 0x61c0c48eef1bbe36dc338909f04ea097a8fbd1f5055a0db42bc909b0e2a0eb438187010dfe06f42f38bfaa3eb1bf4766904d0af23b028f9d1730af23a62852ce89055e3b52735d0a51cd6473a880c1c12202465a8f2c715075d1cae4578247234e370c12d825f039e396c338872aa3c702dc8eac75910b21d0c0324dcb830e372a3aacdf31b2637ac84f81cf0ea9473e02c813ca397091c8d388af238f06048c68e34a33b19c42435151915e091c8d38e17031e01648a8516b848e469c4578e17031e01646d18189226a3a648a8c1ad1be6465c73b8397038144d637e87150af2297a88bc2ad23c5443e2ee90269883091c06480c71882443c751911d0011443e62080c9018e443c8a186991d75443e12391a718823a1415688af1c360db46e1818f0192031c02c86fd016e1d6c42d87790f421fac8268ea908fe447475d86712207097c33f848288ff0ab41b68011002605dc23f8260a1d31bf48f650bd8cd245ca620c7010e0a091c06480c70d3200241eb91a7115e1bf437f8c41217a314c61a8bcd1896095c74f8e171d121c540b7816b07463a640d690291be542f68d383c9233a3a22620c247234e032406386990012424c380870507ae22bc0c780591882370c37f90a718a62f34625868723763b52620c3c91daa42f42638c40a17b22bc12391a71b86063c02c80aea14b3b340d68dfaa13b1d6405b4a8b87920db45455093a3de0a9c74442478192031c34c82469de702dc1e48ef292af18b475b468586da2fb2123c24703561a1446bc8d705660ad473348d79d020ac476a468581b2091c0d58685115e063c06380c100b21bfc46b8e811c6a3b54788909d00f602dc3ac88590e86255c74f827303ae0e8472d4957915e38d403d818f00b2427405b875b10b61e843bc80bb0dfa0db40e9825b04ea379c85e817491af036412381ab0d0a22bc37e88d71cf63b3471789571d320db48499099898e47b2849c9571d32074c4578e2f00f6063c02c86fd016e1d6c42d87a104c2366e33891ec92af22bc717807b031e032406380c100b21bf437f82730052072c0eb84931ca63bbc01984c72149235e06c824703561c1437e87011b360f5c84988d72132255c7338e6f1cc61c548814e2b879230e24abce2b0e021c140d583d7018e030437e86ff039607344ab827321d21c547469103879215e461c4e2b8992063c02c807b016e1d7442487970eb221643d487010e0a06ac1eb8213064638ac06380c10dfe3a24751826f217709d41694e2b8e2a38ac1e490bb0e5d38ae03d84c90dfa30e471590bb8af23aa246bc7010e0a091c0d583d7099222bc0c78e151c3e386c38a83c911ae38aa849c2470356366c26488af031e01f48498e151c3e386c1e48e2a9b37132406c88af0dfa366c0c08e15217641348c650bb915e063c06480c70182016437f8273236a00a40e58d9700f200bc852c0b710873b843ac862110b21d0c4214d9b899203640c7805900f602dc84990990ebe20e440d875910b21d0c3a782470356031c06086ff214a1c546cd85791d1a09bc8da827522a236b2852c07b018e030437f8e8904de46d413a91511b51366e06c818f0b76176c74a80c70dfa46d48d28a5f03120e846cd50998192031c06086fd0dfe11c4249802904e645ca849c4c901b2063c02c807b016e1d6c42d87eb0f42091c0d586fd209a01ec2648e0d1cce255c76085790eaf19c43ab4e0d8dfe1c541b6866b18112d063388bf0848f1a1412388af031e031c06080590dfe37a46f78e0900f62d048818e0d1be609cc0148bd31c1e0acc8498ee101b603448e58df6a127032435986bd0c42156c2214ee1a1760852706c2470192031c8e782471bde0aac3428e0922062d044578de900f6063c02c8e331bfe15e433880d9016e1d6c42d87a10fd61d5e12e867f09091a1612381ad1bde06bc6fd86bf0d660d3406480c70d0a272c39791cf079237dc5a088af1bd201ec15880d9031e01643ab879b103a1d8405b847d1c6637fa3abc2b1042a18941258e0c8d0b091c0d68def168222bc6f4807b035e37ec15880d90d7e1acc1a6818f0192031c02c86fd0eae085431086850d3a37dc707904d1bfe131c05b87590eb6216442d874f0f423b846f9836d0ce20982342c8af1bd201ec6fd818f0e0a1c0416683d711a22f4c70786851c552d0606380c10dfe072c0e982731be51d5e02c8247035a06bc6fd88af1bd237bc06c8b4105621e4c42c87a90eae0b5c8e14757835a091c06c88af1bd201ec6f781af1bf60ac40c780590f3620743b080b70f2e21243e987a30eae03240638ee11be6074c1b683ad04c21a1c8e74ee1915e06b46f4807b01b2031c06086ff04de46d413a91511b252d0603d82b1031e032406380c10dfa1bfc5a0879b0f2e207442487610fa602dc1d5836d1be609cc01484931bfe131c8e74e398ce23a22715c2b300b2036c8764bd38192031c34c4a918d020282421c43d088a01923d8c85d10861a9a3aac27504b51cbe37e86ff23aa0e5c1cd8bf4864b1bf437f8b6318720e8c5e24247864a1ec439787b117a60c943aa81af1cf64264123910f115e385406c818f0192031c02c919720521dc40c488391b3e1d7c8da80b71cbe0abc34c8e808f630c9406480c70d3202823aac0d900b21d5471c87b10f121e2c42488390e8e1dbc3cb87af00c2063c02c8003027a) (ReplayFast.packedGroup 6 0xcc421511f8af23ba406e88af1dea47640ce807b0022016437f90c5222f3a3415780b70eba21243cb90fd23ea0f141919101067a39ba880c059215d43f62bc90d59c1a3bd2862c0c5115e15e477a91d9033a01ec02c86ff174609cc73781d70566392405b803321a922be37e904d115d251e89987a2915f4314457807b00b23bbc87e84d122020a8415e82c705920b0c7598e7b1d9a3a6406d81d30336445c23e8946a22f1344881c0591cd544068c790fda18a3bbc03d80591df6037425f918501960a8416382c9058639ec7668e9903a6066c735425f80b21bfc5d182731cf6075c158825f1ca543168c28579033a22bc03d86fd209a0b0c16382bd0542032c02c8e8d1d5239bc06d81d30dfe1a4c3108ee10b6a302a74ac7f309cd39ae17c8ee09b3709e45454bd98e0a1bfc042826f04e603340eb8d9a915f05b40b5816f1cd622bc74a82c917b23b3274ace0900221bfc5ec8e951d9922be45790c5059247d2862d0c3115e15e4735816f02d6004437f87551d820b2474ac3c507820c8c1e390289cd705b474a8bd91cd63b325ecc07b0dfe0db474c808517460b0c5ec82731cf63bbc0e582b1218a463c77d50c580b2037425f917f1dc13a5645791f5059215e474a90c389ae1a6274acec11cd70b248624de785921a62457c57902da01ec37f836d23e602145d182c304e6072c5ec918f115d366e074829e97b31bfc04282c304e600a437e84d7092522be02c8ee91cde136c06e84c105621a7427ec6211dc111d6268847385861a6212fc0b700664752123ce991b463a442bc90c31d19004606c82470192031c37e8011209a44748e541b18e2a19a468b401184be22bc12391a71b86063c06480c700b21bf400881af035a313c5e981b1209a11cc23a877910b61d6c73580b688eb05cc0ba80f906da37ea239c0c70192091c0d78c4f115e469c6e1818f00b2377c23980b683632f4c00881ad035e097c4578247234e370c0c780590dfa1bfc0d884fd209a39dc5d980f906da2fd45f881770d0e1dec84d8849031212fc23a872d1b763c045ec90fd23bd13f60d88bd3018e03241238011035e313c0d6825f115e469c6e1818f0176016437e80b70eb21d6c42c885b0e861de43d087eb1bce41346cd80f902ee0db476084fd233a372e00380629b3737ec6ff8c4188fe46720d8cbd3018e03241238011035e313c0d691a71bbe366a008c2470022031c0648c4f21ce3102008cbd3048e31048f5825f115e469c6e1818f00b202dc873875b10b61fac3d087791b86063c37e81b11b9605d40b980111d2a0db476a904d233a3b0274ac75f1072206c7448e991d3e1c542dd85db1d29372e0c780bb01821bf46e58de7220241340c381891d8237446d486710096121424a8098a2031bf437f836d17ea2fc482690e18e2a47a26f3ced51bce0db413a8177001e096a6e5c6fd1d12372c74c8e9f0e2a056c4dc47638ec602da852c36d213f19c423f91028eab38242bc8dfe8e573c442bc909a84bf091c0c780c9018e1bf439581af035a097c62787551bae413488e8e6b97660db47358e779c1e131c6ff4e6b80b239da6ebd1a7223a377a627cc4f055a0abc88e8ed4989f469c744911d222d1d5612f872b035a22bc12391a71b86063c06480c700b21bf405b875b10b61de43d0904d223a11cc3aa8171001e03e4130911f1c1d1d56395825f08e61d74424876f0eb221643c281af0b4a063c37e816f06da39aa239c75d10921dbc3ac88590f0a06bc12391a722a23a2212fc72b035a1d545e98247234e377c05a816902d631044578dc3031e032405d8059030e062412f84c71c6637fc6eb8dad189e427c72482750066073c12d87a310921cb43a3876f002a018c8e783d9088a151c21d425f831202d40b4816b0dfe426c6f38dbb097e11f4239827505223c045f0825f1cb643f43d188490e59377e8b984c71d3d1d5639581af048e469c8e687551b7b445c85247558e5606bc0d691cd115e091c8d38dc3031e016405b87590eb61d7442c885b10921d0c3c287a10ede366c0b4816b035a06bc62088af048e469c6e1818f00b21bf40c381890eaa473c8cb85470646172c2eb81c91b7a19ac4578247234e370c02c82611396001427e80629b7b0c8c76a909b0cde272a3aacdbd1b26313c3aa4d9b915e091c8d38dc3031e016405b875d10921dbc3ac88590f0a310474491731be63a7c8b58c4f23b91cae4578247234e370c0c780590dfe47cc8f58d9b036247340b382af016e1d643ae885910921e143b7872b1bbe44047044ddf8e56091c8d391f3115e366c0d891cd02ce0abc8f58dc3031e1bf42bc904d21c237fa395c8af048e469c6e191eb031e01648f98d9b036247340b382af016e1d6c42d87a10dfa05ac6ef816b115e091c8d38dc3188247ac0c7805923e6366c0d891cd02ce0abc05b875b10b61e8437e8579209a061c0c48dd71b5a313c84f82750e5547368e682469b37091c8f591a723e622bc6e1818f00b21bf40d591f506da0ab405b91f70eb6216c3bc87a117a605c4007825b04c209d48fc8d9b1e2147e64578247234e370c0c78059016e1d7c41c87d5188202ec063857921361c541d683c705d147ae06480c70dfa1a648ec91eaa3ef091c8d391f3035647d4156836d115e370c0c780590dfa02dc3ad875f10b620e43d087d517a647dc7888ddfa09a)) (q (ReplayFast.packedGroup 6 0x1c542dd84e3090232748b988af096d3c167778e99090222bc24d8db68363016400484db097a01ec0cd88d7016e462c3af883910361bf482681b104be1154222875d10921e5c1ec80131e0a151c21f862104293c160cd84bd0b7e3c128c5c75b10b61e843bc819b00f6426c8cd847f231506c637e8e7b1cde06c4740425f8dfa41343ad885b0fd600248c0918b1766066c25e80cb018a002403d825ea3171d6c42d87eb097a02fc062800900f6426c2408495092e126c7738dbb009e026212fc25f1dde467474c45bf8e2a16fa8c0c75910b21d0c6e54bb38e2a346a548ce5f115e367a342c4df0e021c0c2f480090dfa1bfc788919b077f1774342400981b200220b4c4cf019900260b48a9123020efc162918b00110efe8c08a91234e48441df86fd1d4641348e69093176648628c0ca9121ce484454882b90d32004437e81690ba212441df8bb324392a468c0921b24422a42911c78503914886879921ba3021a041df86fd2436487e8268bb2a30348441df8ed51bce460287bced50592004487b518182d20efc90886fd002217542e891b10bae151c03d8e671d46413489f8473230206447608dfb1d12486423e80f903a6473c3b5877110b220e43c287a5038605ac130521d989e486290dc8d7243305a437e8011242217542a383bf00f6016490bd13f1bf603e40cc9215816e449409e52138dfa124e0438492a42313640b4520f8ce2301a5f2c7030112126c25b86ff17bf2f845f2868317bd0efe06c83bea41b0ca43388b54a4170ae406652099b6222bc748509f8ef21e843f5909e877f1bf482683bea40f130c902d1cd213542ee33c825a8923021c37e849307c2124415c90d5019a039c81643bf877e0db40cd816900f6004402c86fd217612f42ea85d10a8e175c902913f1bfe03e409e876b0ede216442487850ef605c490381c903120f246d68ea901020ae48f452079bfe0ab48da8e6ea40b0efc85d836d0dfe11f460351fd87922f2a034c0692296072285dc3bf055a066c0b4807b0022016437e80b70eb61d7442d88490ef21e843f5876f23fa427c89f84d9217637fa8fec3bf055a01ec0cd8059016e1d74424876f02d2136490191cd23f9480e37e801109b217542a3805923d6480607c813ca3ff0ae434c51fd8dfa05a400884d90baa151c1df82ad00f6066c02c80b70eba21243b7911703a63b6488191eaa3f3458c70151f780b213f28f5d13f1c1d3b660cd807b1db1372e02c8dcaa13f0db4156819b00f6427a8eec4cf09ba3c021dfc6fd209a066c0b48011239647741df84c71bbe44fc0428ba31cee43bc19491d323d63aa21dfd1dd056a066c0b4807b0022016437e80b70eba21243b783bf234e44fc26c90bb1be50efe8ee816923aa47dc0b4819b056a01ec02c80b70eba21243b783bf222f004402c86fd227e13646f790bb8baa03e42a3813c877f021415a8059016e1d74424876f0eb221643d4839500221bf437f91f9019617542a3913f23f60efc85d8270877f1d7442487970eb221643a180590052072c0eb82150426188419483bf1bd6111488b51fb80b2470c0a08df6a3f3004438186fd0e0213642e88bd90bd947de0428169002247ae15b91e98e061bf438084d90ba2033407785eca3ab0ad403d819b00221bf472f913f09b247546f951df899e17528eec16923960e5400886bf0d661bfc74f8ef5010a2e8c74091dd08fa44fc1a68e0f139603e41948b5502d640a28eece9f010a2e8c740839511ae066c03d80110dfa44fc26c8e0f23ab175407c83290a8e43728cdc75910b21d0c1d0919aa39713748e591cd858e1a628e5c01109ba066c87a916b227e11cc72f8df3236b0ca4867516b854e0ac4731511f8dfa13742ea8547033601ec89f84731cbe3b646f950f589ba46c276cc0f9065243720b4c6fd209a03640b448af856e46d20b4ced91dde05a476688af014243ce00890f4a14b0aec8794169915e3b6478884c700f601640cd82b5016e1d6c42d87790f421fac0b491a7214a3a620b4c8af1db23c44263807b0336016415a80b70eb6216c3d08e7b02d23a64338836d03a609820b4ced9115e3c44263807b0336016415a80b702d23acc23bc085056a1bfc057827504e2075c1408e5282d302143ad885b0e521d6442c874f1db201ec02c86ff056e46d413782731b6e09d40e5802f218a023423b81690029445e0198064a1ab021c26580ef01993b6637e904d1db13b560b38ed4a18b00bc0484ed98af243148e585791db23a3445790d4a1fb175c2de4ed9915e476403d819d218a0a8402c8579056e3aa406d80b70eb221643a18ef505823b0438a90fd2202188480e8ed9006a01942278eeca20302dc3b0881d10761a42862c8af0af23bd48628e8d055e47640ce807b00b2440406c80b6a20322bc2bc8ef5218a3a34157819d0022016437f875d10921dbc3cb90d51d820f14191910122d639ba862c8af0af23bd48ec819d00f6445c8628842a22f036c0688ea9236a36b287ec8af0af2445c88f8e8d21fa472e8ca8ec0a23f476403d819d1dd2037402c82a1016e1d8440e883b1dea0b0415b8ec11d521c543478679015d445e2bc8ee901ba22bc77a91d9033a01ec00880590dfe447c4219116a2d70d248cb8754a2a33ba438187010dfe17a42ee8bfa9087016437f8085174609cc73780290396075c1598e49016e) (q (ReplayFast.packedGroup 6 0x13645c986fd0012313c248904d11ae032c062807b00b21bfc7828ed51d82344c057867104ea09bc7444f058012313c26c80cb018a1bfc782827304de072c13a90291d0242666eb8e7aa05301ec02c80b70eba21243cb8009214e084c191872e9e0b313c00481630dfa1bfc3428dd71cef46ec5f94dd78dfa2eca248c167189e002403d80590dfa3a8c75d849103360ad40428ba3016e398c3ae88490ede39dc6eb8e9d80221bf42ea85570a8e47ea73bc16700121bf426c8dd797663aca627d187189e36b626d91cc989f004437e84db189e34460cd81991ced313e62784db00f634447338473054a23ac7444d11989e0a9c00486fd0dfe426426d86930d320b0c17c862d08ae3a72627c16700f63a8c0cd84db08e647347428e6322d623ae0e9910285f301ec72f82f92431126676086711a25124637e86ff23522fca0bac6fd1a36344c3418d1082cf002400886fd02ea469c15c8167097a12646eb869923b2313c76a84c7092203bc06688f30d0e23aa627d1d90012004437e86ff1e0a1a12248c6fd1df63ba424885d0893312f426184bf2409059e0c8849902ea0ae48d3800900f6004402c86fd0dfe313c1e083c5078e0c8c1a490bd0d32059c81482af016e1d74424876f214a03bc86a80cd010223ac338888d031236b2814c0111d2237cc07780f9019a40a404081891b4542f603d8059224644d415780b70eba21243b784cd214b01648cb8e02989f12640ba82b9234e002403d801100b244ec34c8c4f016e1d74424876f217a4294873918aa17b3b1476a80ef21aa42f406650e78dfa1bfc873518b8dfa3a7c7448e910e2a03bc47980cca277136426d9123226a16ec3428bf58dfa1bfc1b6871517e944d626d84cd1e01448e2668e90a1cf0db45fa88c30e2a03340778f00a1c313742688efa8933064424c4e77972644ec6fd44998932439c0ba44999cee05d415c800900f6004402c86fd189e02dc3ae88490ede12648e690a51daa3b3482691e9217b38e476050a58572469c00480110dfa1bfc34285d516823c161b688c323d12d062a380590aae48046f946858dfa1bfc74c8f11209a0db45a08eee893301ec02c8e7702ea0ae462780b70eb6216c3f591a700121bf485284990ebe20e440d85a500123c1434250a59cee47fc0ba48dd8936237273bc17521ce39dc26c8b929cef05d48d384db1b7a002403d80590dfa02dc3ad885b0fd639dc24cce891daa413476086710932121273bc175234e136c6de807b00b202dc00486fd0dfe462c68b8e7721330db45f94e7789b23a6268bd1a70dfa1bfc38a8bf51a2e0db485e4b9383360674766417580221bfc85281748eaf448c05b41b1855642ba0bac6fd02ea06c425e91b1243d06c60d881751d8a01ec00880590dfa1d5c76684cf23d91d5e0d881751d8a03bc733800900f6004402c86fd033a2e4c8d888d71daa02dc3ad885b0f421fac8268ec11c72033415b8e8903a61d5a71cc6fd010a38e44754b93836205d42ddc4cd1d8905d600480110dfa1afc359819b02ea12f42dd85d12362175c826913f069a39dc397909921de0ca45cc86871725426690188438ed6216491145bb8dfa16ec8ec90991e2116ee25e91b082eb05d426c819b00f6016400880092362235c05b875910b21e1437e85d10bae1afc359913f069a1cbc0e441758362002400886fd0dfe485c8d881751cf639cc740871501de2fd447980cd06da46e20bac19b00f601640d892172362235c05b875f1072206c3ad885b0fd61d6442c874300121bf437f904d02ea16ec1b68bf121c22fd22ddc6fd209a066c03d8011226a16ec8b982b7108544d677d8e991b9703bc27e45bb8336002400886fd0e2a23cc2dd85d7226a033415b8e911b9611142814dcb8bae002403d8dcb09021254280513581de482423fc189226905d60cd807b00b202dc3ad885b0fd61e843bc80090dfa1bfc780919b213603bc1b681d308fe1204461817504b612540458275013a36ea90bc19b0362002403d80590dfa1bfc26d88d7016e1d6442c8743099a3bec780871517ea0db474891a507423932908c66f17e147b62ea91b10a8e235c90b425f90b61faa0d8c1b109be004438186fd0e02097c64ec5ed0ba113f604282b70199097e26c81b1801201ec02c86fd0362460464e8ecd1cce06748268ec12362235c76a80b70eb21d6c42c885b0e861fac12f83d90026372c22284fca3031bf426084bf23d932760cd81b1001201ec02c91b111ae02dc3af88391036327473d8e811e0b1c542ee85ba993b1bf4826807b0336016405b875b10b61fac00486ff1e0a11548c08c9d06da2fd49088f0a993b1d7c41c881b0eb6216c3f5819b001201ec64e919aa303111403d819b00b20f6400984fd89fa10f2782c6fd209a1d6c42d87eb001201ec37f91811e0a0db45fa8685242346749084f058dfa41343ad885b0fd6002403d919b17663c1290cc059016e1d6442c874300ca001477041b1801201ec02c86fd018a032c25e81b11d9a067482684db1d82235c76a80b70eb21d6c42c885b0e9e1e843f5825f000e004c90c87571d11486637f88af04de36a413a849b0121097e8ce84811d12126c4578da8836312f4004807b00b21bf437f819b09b6235c05b875b0ebe216c41c87eb1036413412f918b036232741b6919d17ea484638a8eee993b137c38186fd1e0a) (ReplayFast.packedGroup 6 0x13347744185800e31046888491019603145d180110dfa1bfc46b8d172152061401280f304e641343b584cd1681345e2668e269a23032c06280070302004437e86ff099e477426a8e271dd20614338802504e63a42620c233000e13642488ba311ae037406580c500221bf437f8d112152061401280f304e641343b5c4bd000e060402c876b00fa02dc3ae88490ede345c3388e6f188237fa68bc0591c1e3104740476b897a032c06280590ed6397c6f9807f065202dc892916c9a23037425e80cb018a001c0c080590dfa1bfc71a904d231a38948d288af04de01fc7098d9704ea02dc019849b22a60242627c6711be53106194813a97b3004485a4bb38562397a5d1c2bd23092d06003801101ba44da4b0c4d123611cbe00380110dfa1bfc70f8e8901061cba3b5c00700221bf437f8e251d1a1cbe8a481848923067c0d18e09215238ba0b3c2c923050276125863c800f0364003400989b60332003c167001202840048007097a379a004c00702ce002438286fd0e021bfc04e849105f21cbc1b683d709311cbe00384910dfa487a248c00709220b1c25e86988923124404e8007016602d425e801100b21bf43978c4d1cce3b342ea85570a8e37ec07c91cf0ed61dc442c88390e861e6403090b1006a18845ec47eb864a1d8689f834c8e5f1bfc37e8009013a0db4627872f064a0d844b0472f86da1bfc00486fd06a212661e48bc48923027400384bd0922002400886fd0d7e1acc37f8ec5239a0db4739904d1dd213148fc916306520d345a743258e5e0c9204ec00702ce002400887050dfa1afc3598701013a476417c8499098e377c0428ba321d20f5c826913f069a3b042ddc3c90649126638286fd0e023b541eb83c9064a0d544b742f9a2863aea04ec00700263a248b984c523963a62009c4bd08e5001e0b380070142001c16484910026463c6d68e728027126400982a30022001c37f82c9078a0c8c248807b00b242bc3cd881d0ec202dc0ce90e10d31004e24c8491000e0b248c880110dfe0f1419183c1078e01647488085174642841398e7304ea072c15290fa800f12642488167001201ec02c86fd0322001c8d39093016e1d6c42d87a10fd60be42dd8b411d8a3b548268ec11c7219c48ce84850026125412e827504f236a4074809c96830db437f86fd17e516ee17c8491032201ec02c849902ce001c8d39093016e1d7c41c881b0eba21243b7800900221bf474f8e89227616ec2ea8bb30d0916ee74f80090a8e2d042df868485f312440c8807b00b212640b38007234e424c05b875b10b61e843bc85bb18820be47624c41858e1244004807b0dfa1bfc1b688c302ee003c07b825b04ea09e413b918f1bb236c472691cd00a202fc04b45bba34e3a4417cc4d12399001e2488191001201ec02c86fd05f2235c05b87590eb61d7442c885b10921d0c3bc87eb0f2e001c2dd8ec51cce3b548268ec12162467431083db17b3407475f45bb832201ec004836d02ee027e001806580b20182003c491032201ec02c82f911ae02dc3ac88590e86059c00480110dfa001c76285bb1cce3a248268bd91d8202f404f901d1d7e00d47648064813f02dc3ad885b0fd61aec35986210c7a3b842318d16800f064403d805905f2235c05b875d10921dbc00480071d02445c84c40078922064403d805905f2235c05b875910b21ea424c80090dfa34446de8085188218840038d1b0dfa1bfc341809f17e1001e24c807b00b202dc3ac88590e86426c003901d00ca3b9c2278f0a9b7b0be424c816700121c1437e87011d3e4754342871507ae38aa688ce911e02310431081749883021405b875910b21ea437f87571dc20c8c0e5872f04e209d416748eb839609c413a80ae85f306440b3807b09b60be48f78c411a2223ac7334d1180f6016405b875b10b61e843bc84db0932002437e86ff06da230c0bb800f04b609d413c827722063442620c491032201ec0b382f923de136c4758e7285f3136c17c84731d110be6620819109b61264153847322e6397c17c844500f6016405b875b10b61fac26d80090d321a4c05e91f71a2f13fc00990b89a23455c6cf4c418932124437f8e731d223b141588085058609cc137819b039609d4814449982ce126405084990922059c8c88eac893312440b38ead001201ec02c8ea30336313c75d82b5016e1d6c3ae885b10921de43d087eb0ede126468891a718823a12688c4cd1d463aec0cd80091cc63a746eb8eb2989f12440b38ead09a2002437e86ff093211cc74291a92421124624884bd098612fc84d92071bce130c25f909b230212f400480110dfa1afc35986ff0d320b0c8b9904d227e3b04737834d1bfe2bb61b68329169d126637e91408923059c62780a1189e002403d801100b21bf437f8d170922469c6de8499033602dc3ae88490ede2bb46eb8bf30d0a0db45a085d495db313c24891a7001212640b186fd0dfe39da248cd1700221bf46888c4f11ae1244004807b00b21bfc7828ed51cce12640ba80850c4202bc770827515d93c1662788d700f6016405b875910b21ea424880090dfa1bfc68d8bf3013f0e6416b400780f6016405b875b10b61fac004802d000e00140178481205236ec24a8275013d345e62780091e0a469c68b84998dfa3b54744904d0931345e8d38c4f0012058c37e86ff09b21a1468b8e769e0b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a441e485790bba30c20c2c7010e0a035c1eb87030dfa12dc09787030dfa1c0437f85e9030a0db44568579141a2fb40de8bc4830b1c0438185e91d0a368c74c8e9109360f242ee8c1682eb001c6b5836d0e061bf4380872f025f137464e40d78dfe05d406080c7017603240c780d71c3e389470a807f00ba0ac409791c71c6a4694457826f098e384c6cb8275007206140698490830b001c6af8495093e126c7118e2708d613fa097c0c92361035e11f80d7000e09246bc40d7918a235c0ba80c701821afc35d86b30dfe11fc1a68185234a22bc139802901ae1a1403d80070dfa359c6ad8d8d1ac6354c02e8329098e00e40c480d313fa455423c89f881af1bfc0ba80c7018206141398029004a006c13782750e0622bc8d282530d7e1acc23f834d118a01ec0c780c90d561aec38086bd01ae12dc126863d0c3210f423086fb0a7a1cac459812f0eaa0ca47398be5152104be1d18a7b22f6057c097472b9e0236ec78a849b2095061623f88c50d7e1acc1a6824903091a16126863d203511fe4628175018e030437f81ad11ba296c23286850036010c139847e8d0b032405d86bb0d6601d40a4824d0c7a110223fc6fd0dfe11fc1b6872b0d0a2fd46df472b8dfe15e43958db70ce206245084aed8ce21caa23fce9f1b4611fc74c4a5b800e36348108d8517ea35ac457847f1aa523760ba81ad118a092446e43bf8af22fd41df48dd8e021c0c2f480070dfa36348108d851afa1c542ee8d08918b2f4c0ba476b82d61daa460c05d06521d5a3aac6ff1c061d546c948ad8dfe36dc77d87558312126c504472f8e021c0c2f480070dfa1bfc8108d851b6235f211fc0070ee106160038d6b06da1d520bac175000e06120bac72f047e021415b8007118235cc76a91e9115a47d40ba48c180f61cbc37f823f010a0adc1378275115e46940cd88b704922302459c8b31762230e3418bb8915b1aec35988ac9183001c06b8d78916f03bc85b40d7800e36342638d6700ba035a459c6fd17222eac23c8b7a8ed71bfc50189f1073227ca39cc0ef02d11cbe11f84db056e1a6206bc0071ace35f46b18d53056200e424d80d7092346bc048423f847e12448e3819b03322e4c89f8dfa89231cbc70f90f509211cbe87a8b92847f001c3b5872f238e08fc3b886bf0d660d3439c86fd0dfe0db44598e6f1bfe3bd402e81d301f20ca45ad8b550e2a1a0c777821b09b217543cd8547103a1dcc0a148b38d7e1acc1a6836d04921d523b8c2491ae51d5600386ff1ace356c9068d8c847f1cbc8e386bf0d661dac1a68739000e1bf46b58e891cbe37cc74f805d01f20ca43aa84d90baa151c0a1877110721e6411f8e3d039a084a456c24d0c791d5637e8e9923e61c545cc472f8eaa1cbc712475592c21dac38186fd0e0222cc26d8c9d12c20af435f86b3069a1c0c37e88b701d6033404084b70eaa3b048fa8ec511ba36a23aac6fd0dfe0db445688c3118e23043aa8479065239ba45bc6bf0d660d3400386fd0dfe359c6ad8d7320422bb2459c961057a1afc359834d000e1c0c37e8d6b1d123a3472f8df301d60ca426d80cd010222dc45a84b708f222ca3b5cbb31746471c6de913f188203ac39c86fd118a3b048fa8ed51c7219c4066876b14b606246d44bf19d9a1c0c37e87010bd23b142ee8d02918b44fc8e38dc31bae231470690e8918b0db489f80eb0dfa1bfc2638671118a2fc44638579213e033442d875b016e034c3b58db69baf0db489f80eb0dfa1bfc39588c3019a1dac6dfca0d031236ea1dfcf110e061c041df42df85be03321dfc5e9077e3c026decbb31746370c89f84cd1b7a3b047778ef506da1c548a84dbd8e021c0c2f484bd0e7236f47668e7b1e223bec02e80e1235a427a6dec6fd0af244ec1df8ed50bba19c468143bf8dfa1bfc1df4db18bba2fb2620c0070dfa1bfc6b98d791b1a0db43388bf1227e40825ecc00701c235f25d9c007049235aa3b5c0eb05b6453239cc739055a0aac733473997663a220c2c2491abd004612d800f03a605dc73785791cf5001e37f8011030a1ce400382c5078a0d245ec9174800f310400381850142061416490c2800f2f646208739014602c40c280070022016437f8e151c361dac04290a1058209cc13a83c1078a072c882476b830a461c3b547399c66061439c80110dfe42b239cc0d900221ce485a86ff030a004415083c1000e385415283d11c351ce65ec8c41030a0e540038e1b1c4a385439c84c721ed1ce60038e2500fe061400880590dfe02dc87f875d0ed6385c42482c90f2e1ce41e24c41a1e60612475c4dd23990616003818517b2387a0c2c6fd209a31046d88c41030a004446b90b5000e004471a876b1c36389470a807f098e23ac0cf8491227e37a2475c0db010a001c02c86ff016e1d643ae885910921d0c3cb8dbd1bd20ca447582129b7b036c0038dbd01fa44446df4dbd810a001c02c83a100c2384c016803503ae00ac1ef8e229b63469c5ec876a83830f240e04c4f989e383a68bcea91d0a19c475d4c4189b6004485a8c409a230ca40a14c41800e389400384730e5f385c3378180830b001c0c086fd1746061476a872f0ce24782397c1850e5e0adc74441858dfa41345d18185002242d400886ff0ed6021415b826f16830b8c066476b800e471a0c2c00703021bf46208185234e44d48918671209a) (ReplayFast.packedGroup 6 0x1ec38286bf0d661c0437f83d700220304063812f1cde3aa477a805d0792037c0e38eef035a0d346ff88d106522d245b7836d0d0e0efc746412f8022031c06087010e0a035c1eb80130dfe04bc0d6817504de09d435f86b3069a0c948b5819b00f606141e480df11a211f43348e8100ba429a0c2c6bf0d660d3437f8e6323862d5c3b5832482eb1afc359834d0e021c141eb916b02ea0c940cd807b0792037c468847d189e016c05b875f10721f54334819b1d023a7c194832a82eb1bfc68b91a9237904be380870501ae0f5c009800702ea09c40978d6e82eb1c0438280d707ae004c0c2817506da08fc1e4812e847f1bf437f8bc515da2f2a097cebb025e3aca008c7010e0a035c1eb801322d6066c03d86fd002239bc754805d0792037c11f81c71dde0b2c2e882f90f1620e43d791da859712f423541c79dea066c03d86fd0dfe476438a80b718722f443ac816b10b21e140e385db1dd908fe75483c90e021c141eb86ff1d1a0db45e6401181ae004c008823f04e245ac0cd807b0dfa0f2406f82cb1d0243bc26c85d105f21e2c41c875f016e016c89f8dee8597037c1e4819b00f61bf402e82cb098e02dc3ac88590f0a11ac17c85d088d7017404286ff01960efe1378275214d0b2e02e80df0792066c03d86fd059617442ea854705f21e24424876f23d603e468842f98bae0722165c05d010a1bfc06591dd04de09d485142718e021c1406b83d7002609c41658e81025e39ea165c7010e0a0f5c16580df0e021c141eb812f098e01740cd807b08ed0b2e06f805d22d6066c03d8f1123b215e405b85bb0eba0c8c42487970486084c0e68e5a84e3001c37e8d8d204236141e48715187108fe380870507ae45ac0cd80070dfa35bc73182f91d7601740978eb3047e13642ea854704e244fc6fb91c301f2434c0a14271810a1bfc0e581cd04e20a2c720425b80ba085211fc6fd1b4e034c0ac80cb0baa151c76c913f1bed056604287050dfe43ac137412f8dfa1afc35985790e2a0c941a6815d13710046380870501ae0f5c00982cb025e004411f81590102039426c80cc82b3035c00987010e0a0f5c09786ff0536096c24c80110e021c1406b83d722d61bf41df84cf0ba217542eb8158877f1c0438180110dfa136464e425b8e0a0a6c6d183c90312274c33c8a26847f001c37f8d8d1ad619c41b691fc8023035c00987010e0a0f5c097818506da096c008823e84b7096c0ba916b08d60efc73d412f8d7e1acc37f8d1723523aec6048bcb0e2a272c3b08eb2802704bc37f82c3010a09bc13a80d722d6066c03d86851cde3aa402e83c901be004c853468581ae04bc16191790e0a021416186ff04de09cc0eb829f04ea45ac0cd807b000e004c34284dd019a03943558d6e8d0b1c0438283d722d6066c03d86850d56039400446ab800e359c06f805d0792429a342c0070e061bf438086ff1ade3acc0728579019a13442f48ead0bba30c45f683991a1104be5e9812e8933366c6cf423f9cf615e435541858e021c1406b83d71cbe004411f412f81ae04bc746836d1cde074c754916b033601ec38286fd0e021bfc1eb83c901be2f2c0c284dd0ba2175c0e4878b10721e9485d41858dfa1bfc5e28bd10e061c0477785ab0bce2f1a097c12f09a2035c8b5819b00f61c1437e87010dfe0f5c0c28e5f1cc60db41e480df117a2f2c5e2847d0af202dc73d87590ba221642eb9222830b1c0438280d707ae04bc8b5819b00f60174008849906da074c0c2868500ba134437f83c901be2f2c23e8e6a830b035c097805d002245ac380870507ae134437e85d50ba2175c0ac849906da03a404080071ade3ac402186850e56061439781b9238237dc0ae8075048613cc14b809a8e5f134437f8bcb08f22efc25684f31d4e1a4c5de844d12ad1cae35f86b30dfe11f45e5913f069a272a0c2c0071ade074c1b6805d033601ec0c244998dfa13442e885d70e021c141eb916b0dfe3a141e480df0d0a12645e5847d223d1a1635f86b30fd512660cd807b0d7e1acc0b581c70f1620e43af80b708fa1d845b441598a8e0174382829b0d0a1cac397836d09321c0c37f83c901be2a2c5e58a0504f2456c23c847d22f6011c5df8ed90972364c0ac90188e5f001c37f8d9b1aa51cae1b680070dfe35bc6d3818913a209f41218e408d0b066c03d86fd1d0a368c0c480d50792071c5138a1f0f1611f456242478ebe02da008c05d0e021c1406b83d722d6066c03d86ff02ea096c123836d0d0a1aac2bc83c901be2f2c23e80b70eb6216c3bc87a1002209dc1218e528d571c0438283d709311a1602186ab0dfa1afc35d86b30dfe3acc2bc8325069a057480c8243049e3a9c30e8e411d6e182c5f742478086022407687010e0a0f5c26f86bf0d663a1412385bb069a057485f425b8e0a1bfc14d825b06da1a1424c85791b3636da24cc6fd0dfe1262342c6fd0dfe369c75981890af2283212dc6fd1d0a368c74c8189079215e450f4175800e1bf437f8d6b1ade40841b68498825f05d472f836d01ae398c38287030dfa1c0437f83d707922f142bc812f1cf5061612d80b682eb035c0ba916b0e0a1c0c37e870107ae0614097846b81ca01740cd807b047e0db40e9846b04b71d6c42d87a104b611fe13a914c88d711ac7568efb01be4712235c4bf01c202da11fc7010e0617a437e8e851d32)) (q (ReplayFast.packedGroup 6 0x251c03147f18546073c8b3825c87cb0f941f186c68fd7019486686aa8fd30b241e147e58f7e1ed23c7c78f0f4502de02e80b680d3016403443a585460e923f1c05d1dc11d5e02e87568fc340dc2ad47d980fa46223ebc4c1117d1f5615391da8f9f01fc8ce45bf899216fa3e4c07923411f1e3649032847f064c11f47c38326473a3dec19323a51e8603c90c480cf0164033406380b2018a0b8c07b02e1084e02e8212812301e4048425d80fa09720b9c07b02e505de03d8176811b01e4046448380fe120a10bc05d042d086e02e821a8433017410c414380b6050a09ec05b027904fe02d813e8283016c0a0413b80b604ea240c07f0901121603f8484811f01e4047426180fa0982243c07f090d0bde36482f68f3f2144422479b90a21f0a3bfc85d0efd1c9642487248f1f21243c7476990921da23cbc85921391ace42c86b28f27216441947918fc61f823c6c7e30f9d1e2e3f187bc8f071f8c3c14781904a208a3bec82510251de641288068eef20944004771904a1e023b7c83f10551dae41f87e88e4f218439347618fb220f23afc7d9105d1d763ec881e8eb71f6440547598fb21fe23aac81d10751d1e40e882c8e6b20743c847319072206a397c83910111cb641c878a8df7216c37d472b90b61f92394c85b0f191a9e42386a68e4f210435340158e620052392c72d00291bee39480148d671c9400a406181b2016403041b180ba06c2355c0f900b6435a195c19106551a7636f90908d0b0214830461f810a417230ec08520bd186e04290528c3303b4809448d810e123204dc081013517a6365861886431b3c190448f810e123a139c08504e509ae042826a84db0214136426f810a09ba2ddc08520210e0e37f83828b2b1b2437d453f8d9a14fa2c7c6fd0b1d164637e85908b271bf42c9458d8dfa163204cc0810131025e04080968a8b1b2c30f45438d96186a2a0c6cb0c3914f6366854489331b342a044918d9a14f223fc6cd0a850e2637f8388870b1bfc1c243818dfe0e0223dc083200105fe041817e82fb020c0be41838106060a23bc6fd0b29071e04281c688eb056c8db446b87ce40d2003c0071b010efe0038d88874b1e7c12e4061a3460182195c07b01ee061c0b840698bbe115403443258e8e21243d682d685f309ec13842f78dc21bea138c2a701be09c216ad12d0f410b2e0cd805d0652465a138c3c905a9085603d8177030209820c2c5d10ba6146c2c941819a7a1df20acc81d0fad04be3ec87f081af21643bb40b7a15e095c823401380f2035413f8039011900460088013016e001c6bc82391cde090c72481cd1d8245ac8548dff00b60ca4109879310b21ea435f86b3069a3aa40b181810e0a1c0437f83d701be0f245a482cf04ae09d43938e8c816f02dc11c824f048642a409780b700fe058c06b87c71cce3a8c7688e4503260a9406f81cd02b241bc06380c903523b346268ee10c42189434e8ed482b30734152807f02c6060401380f301fe374401e81591dc2085423d82f682b301fc31086251daa136c80d81851d89035e380870507ae42a409786bf0d660d3405b807f02c606048b5832508fa11e413890b5018e02ec0cf916b215204bc06b91990596037c1e4847f214d035e06b815905f20f248ad90a685f3369c7208e8504fa00e424842f7802a1cd43cd42cb825e398c6e78e4123860734869823e84e342a46fb8deb032a037c1e490a704ea09dc3938df2816f001c38287011ae635bc15383d700fe42a40038d6f01be356c02d819f079246646ab80f5216a06a46c284c5016e1d643ae885910921e143b781c9027604f419185a7064908fe07a813a802708cc00941c78dfe42aa009c0070ee2004485486bf0d660d341248012825f016c02e8dee8027058c0c090a90106001c37e86ff1ace35e46ad805d056201fc0ca83290026363426386711ad61c9c8d288af056e09cc13a8d631aa600940698039092241bc23c81a917321c546c2401380fe017400386ff057a25846be8bd9097e02dc3ae88490f2e004c10d81cb03a609cc6b54013857a45fa008c0070022004c11c8d5e8027004400381c7002208e4138836d047e00448d3812f059608b40038d6f0e0a1bf437f8d63052e004a168c34302a10b2e00388eb204104be0038d79025e3632138c011234e001c11c8d6a847f08cc00841c7847235ca0a2c145021d035e06f91468023004470a805d1c4a01fc06b8e1f22d6386c382870107ae065406f81c7047e38d42638ef2847f387c70a81810d7e1acc11f847d0b760d345e9913e847f01fc06f819500ba3bca0e3c0d70022387c70a916b1c36037c712807f032a017471782d11de506160e680e3097e0a9402e8e6a82eb012480c40118022035c7608175030a001c1278d72830b3b5473386bb0d6618f4768866922b905d67518e67054a001c6b98175048639140e684dd0322017437e86990d26031c31085d5227e08542a38dfb0f3603e440e8773027905d60c8807b1d9a13140ba847509a23a8c06f805d054a02dc3ae88490f2e3a24152805d074905d60c8807b1d46037c02e82a51d9a131405b875f1072206c3ae88490f2e15e434087010e0a0f5c38186fd0dfe3b142f48bf10bba30c45f68d090b721b6c38c886310ba1f2433783711fee0bdc109412f800e1bfc6b5836d241d004e13b8a8c8023004c06b916b0336) (q (ReplayFast.packedGroup 6 0x410240ec81d08dd3b26374855a91e71a7c35088f29d8b1b443774ebb8bee3aea760c30102460c82202c405082a00aa75fc081010a082414e4bb39766018a75dc6530c2d3ab606280b9010e020475648bb89e617b2353c6a70eee14ba43bc84d0f6e087a437c87711760d844374eb7862a3ac63c588570de521de43b836110e13aa62ce8da89163131c880487786c221b400f8361002e0d6c09688b104ae21da751c84d0f6e2422458c8b1031222c40408085030e3d0274ec63f0bd123e628585309107021c0418599110523ce29888d9862a232e3c5880291230204042829a910714542c9487f8102021414e436586ca224443f801f0182054406183bb11060d9c44a488d87262232448c8cb11220d96060801f02a221fc1b2890e91770e44040808511b121fe43f889a9163020404280831eae062c7b84891912222ec1cc88b090ff21fc04280810e220a7411e829a9137241433c889a91b30b8414d48b591f219d4482488d83fa0a72441c15b1105221e74c8e9c90ff030400f81571d46232c0618ea910fe22341e288868e7f1b5c39f48878182007c0ab8ea3116a23cc441c0811d32221a43fc0c1003e055c7548da91196030c04080831d620eec441887f116205ac45d83991d39220e4418891872e2362441c139110605ac443c08101063a72441c6d705ea221c441850b072e0ccc3e090450f623fdc33688909d67419c4324eb18182007c1b081508e7f0ccc379873f10ad23661d188d89d5b140c25b4ea9803e03040ad81509d4f16ac2be4ea3810e020c74fc51b0b2523ce1d188f28fcb1b5c17a83150fca0cca74ecf7303163d6274cc18703123d120f2d0cd0275078e0f181e50d8d3a5603e82a30ff93a462e980bb0a011ace02e81cd0d652da61ef8b689d1b03e47154e89891e124c2cd8e029d0b01fc26287969d030ac40d191449cf717642de4e77834e0dfc0be4e738db21c62737c4db088139ae26684fe84d70adc14181d704d50dbe1b787b0808f011c03a4c838c8e320a733c67d1a81398e322864118fd397e69f867d158d217e42f884a9cb714742aa83eb0d8d394e7fa8250866b126c24b8f46865f0cbc35083349c9b19c43f84e4980a204ca722c639045139063388482907b00fc41e4e3d8ce21a3a71cc0850582033271ac0db00c91d9e227852d0ece018a719c0f501f23cea717c2bb07851d9e3b3811a9c57016c90a4171833205c48df813c9c4f17f4712c6e70d8d0b5615182cf05aa441a711c2a3039e09dc12e4e1f834a04140ab4e1b89b211026efc4d31bbd385e0c99129028138560d3837f05820eea709c37f0c39383e1d88303070138362da86870e2d1ffe284855d04aa14c43ff88649c1316742484e038a36163a09bc0ff02f904c609b8019026137fe1f8852e9bf712446fbc6c10c2d37ce28a87c49bdf0b041e14deb8a2a12426f4c0e90a01377e1f3843c8853197c2ca441f883e0074214409b81d2026a6ecc5990a2a14fa2c1c5b30b05375e284868b0a5d374628a847e9b9f0e641ba4dc384120c826dfc41708fd36f62088dbb8a2612626dbc4110a7936c6176839b066536a6289853e9b4f105c2a04da38f96367e3dc821e9b3715848474d97872a0e0a6c9c5f90c2d3636374814b0ab5362620886169b0b17ec0154d8180e611ba6bec2c1078135e62fd85f9005535ce28a858c9adf1b2c3894d6b871e1c4a6b3c1170319358e17783769abf075c1364d5b909e1bca6abc50b0b012b56160837f15a9354e03f84c70f2d34f638884b29a2f166c2c94d11809e0262684c18b01190eae15383c90755340e01a80db08a2018a64ec0d5093e00ec0484c4f80860262626c2bd09a21a5a620c5c70a3616322f5c1a5020a05f22c4c58908f517962f587090bc923ae04688eb038501861e4819500c130c60a98c1786aa055a604c19f065204ea5fac51b0b2e17042c64bf187be155c459480b8ea2343c40547f184ee1fc25f6c03300c52f9631986370d8d2f6630086c697970fac1f486c69767432c12d4bab899a10f252dc32914b52e8e28984909727188480d4899913209825c8c1cd0742432c1094b7b89b2110a5b4c45f08792bb60d580cc958b018c8cf808e95231d642744a8d82b604b2545c2bd05d120be15581d300fa01748a287fd22de1e9c4174a5b80ba08fc3b990c103610b2e3d191270595289e068802f00c928462ba8176941b168438949fd86da066c0b849d387860c0c82143b5876a03324e8c2bb035e1ce2468c1af11a11e3e0e7825d0f1e07ca4e5c1c30e5a00524b0c5130f89059e0d5816692af0c8c0d849478386023c475c7510f0d23761f28424903f137440f48d7854a189434648d1859240c2462d0d1043122fe22a85df236622f68a581c29167136421d48af85de0dc2456c5a10a7d2186266843a90bb177c0e1485ba07a005242cc82504b5214605e80bb07810f4e1e98712909300a4211484788b246ca422c4552365210615286252092096a41fc7971d2920f6296811a90770d841e147e9835e1fa241cc13d237e05ca419c3df088520be109826106460dac1dd482da19606c2415d13300c5173e26d85ce904b151c310844290471b3c3648368903f0b2434d481d899a110a40dc2c90011204e1ef845f0849202e046800504b920261b583c70775201e1ef842290030f7c21243a580fa09dc0e783a48ff3) (ReplayFast.packedGroup 6 0x17a420d8d848ef31de436d85090b5a1532910c0f521fd26ce4d98ffc996f1b4c9104ca985da0c4a551c6770cf22a8a54fc5610ad633a253fc6790cee29fa54eca9d153d2ae61c5830307620e0a54fcab90cfa19ec54f4ab9957219fc6544ac3958619fc65b4a9d8cee19d433c8a9c961319f45594a81950219fc584522d8ad648ae08b91e8a4530b3414b52278ad647a647991e8a44b4894690867b1941489633b8675193d488e291817b0b1d488632086f0a0fb41f4299521f8dfe0c0c713521d87ce134c2474e738d0639ca90dc63f215d485e100829693a705fc4e94a518ac229424d9c2ed136548562d084a50996124428b8515092535ae37f8d6aa42302fc249520f843e0c541768b52a41b06f44dd51bd872246f28e7d1cf212d48263238afca40f191c51952058926132c25d414582420512901c9bb0ade2612900c0c9078547fe34f871a924f06f44934ce58b5a33928fec7cb1ab71b446ad51fb81fe04b2675c56f0ace33aa8dbd1b71a9547e633a8d40a3ef0e5419851f585da0c5a27ac4f5019947ce28e802aa3df1b741cd871887df0fbc24950a38bea1b4c8515083843e420c54751ada35a21928f6c56b0ada31e275dd0710e3120fe2078eba837706ec41f51eb820a05fa8f4c6f31fc321343db868b1fc147961f88540a3c30fc429951dd8cbe46828ccc2e12331476e124829ea3b31a0c69451d58d0633628e9c1171259473e3418b3a98c315942b78c60a39b00ac18591cb8a3e1b1a8e3c1171231471632390aea387038c41f4d9b8a12366a8e0c675165546fe42f86f28ce717d4341867297ff0e645ff505987ee41628dec2e1053d46ee27985e29b37045c6cd51b98caa17a28dbc6751a7d366e36a8d9aa14f429c7fe51b1883646be1058540a35b213c54751a994f2045c66f51a78f7241b270bc05b1c2d469608b8920a34708042a051a1840215128cec5690ad632028cdc2010bd14666100829ea32f01cc0b05191a2ea29da8c7c6610a8946368bd8c4aa317077415f8272a31319d46785187817a02ec139802502f9461607f8134a30306f46284c738ad215ac2ae8c72a2ff15944cc517b8cea310a8bcc2e3053d45d633a8a6ea2e719d469151678bbe459a8b6c67519a945ae59d868316893f8683e85309f1f177c7c785db1fc1459e2ee8f02a2c715a42b58afe9f1f14b42ed8f8ea2bf15ac4a5515d966a456e33a8b3e8907131c24148eb81a623aa45fc0dd117d01a606e8068a2af135c744494781a6251a8aac0e305ad3a0602e8e80a2a703640e14e91899e3a4273dc4c11cf5153e36a854ea17f00e485f50eb80ba43aa80cc19d20313b563668ed4990719046414e6b81de39aa0b8c0f902e1342601b8d088b0714342c147d9855a1f628a8c0e10fad1f5606f87d48f9f131c3e745bf834616fa3e4c02f0f91445e25f91168c3706a430d50e9806e43a2722c2c71c8945361cd9072a29703a404c423f80b608fa3d0c0d10f410de616083789d7f0e4c75f4589835216222ddc2bf0b75452603d807d1ac5451e328859480c300c4030514384ee09c234bc4d705861a5a8a0c4dd227f06bc2e84f5983a63d6289dc051026944de89b8d390cf632d289bc6770cea32aa2a7c5610a12153a731c91d123615b44954afb8b3a14fa518cafb18ca045c5184c7d9902398c63e5135a1a20502896c1cd0562084a627c0e5189d44a628a858e826f06a409b51258d8e0f94891c5ff0055425636890950e2d447e1ef8860a22f0f6c24b84809c6b18b43f7461f83ba187a1fec0410892182c1fe4695806238d2349c69301961a52888d1bf02ed44162f886412147428c37851038b4211fa297c50b0a5d41fe83f8716928f00dc4a351018f2a096a39dc73b0de9186e2c5817e86f30de430d50ff8326037c71550fba20e1e9c74a50f78646385287ac5470f8543ce0c581871eb543be0cf909ea1d3062c87450eb80fa074c37d50e981a6023a873c6e90699251e0c58946a1c3185c86bc6c108fd434e2d0851308fd431619487bca1871d0c03250bf84fe024285ec1cd0425027e06d82a50f2e38ac3a1809ea1771b042a050b983a61f8a85ac625206142c6155915ea15f217c54750ada2de096a855c193039142a636b911b20d93ac6758821e917b22f41d050a7909a42963db906ca1471c9c42550a18bee17a284fc2b1236942763db8318a13716846d4509983263ce26dfc5130b4236fa849c6d10e2d423e19482b11c2d41be0e69040a0c30e648434e8d83323a3282fc7b7062521de43b86f4a0bb45c41695053843643440a1504b873641cc823c3cb0f2221a21d5c1950755410615287e2a06f1b0436281e6a06b0c0c819c38f070540c60e682b304b520ae41587f48087010c0728074a053007401180291ff61262810d03908791fbe26d843c8907120c34687550fdd40662bc8176a027068c15a91e4a023066407c8142a003016c0d087fc9ee3162c8274f598556086a78ac2b9050e07741364f118212154c0ab4f0b833e050a782c59b0912310241cc19901f2061c41c4f01883a01442a04efb8cee2df277ad00b0bc53bce65a867f158132c633b8cb09ddf19dc6484eed8cee2652774c677147d3b8677087cc9c1f0e2c70746058f6a1e2c39388570c0a1bba773c9451246045c4cf4ee18efa15f276cc6ff07161c4a76ac5131da31ba43634ecd8e42)))) (q (q (ReplayFast.packedGroup 6 0x3b40b4c1af02d14c9604282bf01994c8e22e8bf0a64303dc0c88172958b113c24f8ac4a63f176c0cb9152a63b041430d476780621d9a98dc1990279123607484cb0952026400e848ca2531664894531981b6018a98bc74900c51e3e303878ea14b42944315315a0e2087a989c11720d94c461778372a61f41141b8530d8b421242985c2ef0e4d4c262cc8712a60f026414f51999bae21328aac391233144861549154a17f035485f4e6b88c639aa684c0d31a11423e02e908e916301fc458425980b6448205bc259016d22f606c88bca28f1b7c8a3530583264b02981c7990e920194002825a9d1b01ec74642e585ca0b7406653018b3a17b297fc20121414bf60228074a5f7185c91f8404a5f3045c10f52f787261c4a210c0530841499618383050bee10b42029265156d4bd66a586771971217e42f8ec4a5e73c7c7d88fa9213e3e5a978c081010e12e2977c083010e164a976cddf175612ca975c14d1f4a156a974c22d0699472e55b91caa5cf105c30b52e58bee4b8e373822324ad4b862fc840b0c2d4b7e119834ca5bb43c43a252db8b4a179a96cc399129d2dc60d783c0961f2dc458752d78a2a146441452498bf607ec2f44ce7a492339c6834bbb97763152405c80b23551476374851ca193432408d52d58b82179a969c51708fd4b46350871aa59f09dc45752cd8106021482152cb835e0e0a963c6fd258d4b261cc8372a58f2adc76852c5899e174a768c51b1da116464d6843a830b06142c852c3827a002c3cb52c181ea04f2909c2c104e52e06909801096e32e042b78b70a52b02ec94a4577a08a1ec42bb83729f830f247d64fa589b210f26d8cf371f9e3e943de8fc0981b1b746d84bbb981a0e5c5dd52bf891612ca910c51f021d2dde07c90fe96e701fc263922096e32dc45b9856b16ed4ab63738ab70d8d2f3e9568bcea57b0ae431e52bb87be4082938c3df060149be938926ea56f042436351cb8dd2472a180c2ff060200aa55bc305256d2a6654c8ab70ad22aaa95cc0c908794ade183802a930725fc2b58982a00f1b44803507f8da241fa04fc05d013d2f3e5e783a316d9339e2d68ce6a56b3b0419082ff00554ace374851f060e1b1a5a6c39907362d32587cb0f170d2d668f78b590e314ac61cc8370a55f0e5c4b452ad87362d661cc8b58987b30dc2d58c3ca557040408186c6a5530bbc1768b50a35b46b484943b587660ed24c5c98b13454a9e2b68998a54b0c4429949ad8dca18f24c5c98b0abe26b2951c6d125431b5467e529f8da21b5c5dc529d8c822cea94dc0bd01760f0a94cc3df087d190e3218d4698bf0e6c1e543f987f2317a94bcac703da2d0a848c6df0e3e424294ac0bf0ba9317e1fb8c5ea52713dc27780cca52315944d4528f8aca32fa581c67b16054a3637286c7224717f489146058dae1812945c5b31b2d4a26203847e9b2f2134425880f2006365c2be51bf8da246fa6adc2551ab62192943c80d20e92b0633e8675158143ee15190fa8d4f038c15480ae8c0b0bb439386a70c0a212c189860b0ddd420636b9080934f15844d350e7a1ce1ed2942c3f907ee3172941c2470e6216e28ecd1d91a65493634480ae9577493433c867515754a068a69071195113d627684f4a4ff198c17b527d9796110a93dc55b09b21742099c04b026549e605f85d2a00f401c37951e18a160c842a0811123c1499e32e82f6a2c70324280451d8a3a1b1a873c80d0af937be8218def0705135626a848e9503075c933473d8dae1cf429745058a0a1bca53fca7f15013a9e0a590e69c4b1b2c2fb8e249567142c7534a9b95362aca677c2050a8932f6204854098f715ac2b6898298e7337433c8aa8961f2e7c2b48b7695ff0bb436b833095eb2bd457f8b310ad22c5a57acb0f22c615bc57a4b0f95f215b45874b81970215b45b94c6d9386262c2b489a298c331b46398c6124f109a6185838083cf079c13480cc98db32f46368c7a997b32f4668856718c531b62b0856d18d931ee63d855f19dd49e6661856318d12ebe36886d70da62eba93bc5fb03f2150257bc56515ed49d64a18565127d49ce1c18385010a0c2a938c5650ade2602937c9830ace269a936c5db0bbe3f627ebcfd70bba3f6a185c309061600aa935c6d70daa2d82902d205097149a60748502a4cf0adc1365265840a150a931c3e1091d3bce6a6867915912a8677986770cf22a82561cd4b0cf22b1a551caa31585498633c8a888cab1b9c11185f70caa18f292fc6b70b29411e8238718a4bb17ec2fb9020a4b716cc8494a9b8cf219dc54d52598c7e37ea92bc63d09b610ea84ac5ad0aca425292ac6791569494e3768a7724a348b46a54deb8b3237aa811c3e12045493e69c86471909493669c867d15812ace650867f156531be2b2856f18dd491637f924499cb16ac672524b8dce17fc36352498b6616ac6775247a0860e0c160826c89c7138c2f0524586063b52674c5b319d1490e2b38ce8a483166428a84911bb20f840298422a47f17ec0fc85e899671b443698cb2a47b1b94363523b86060edc1c051258dce449291cc5990a2a48de02a805108fd365e84381631b2d48d62828ec4a4670c0c1c4523180aa1092840c2ed0f6242025cdc56b1735274e0bf89d30709236646c85348e2f16b438b47418c8a159c3a086f2965b15ac596522f8bea1a0c3134d858a8a) (q (ReplayFast.packedGroup 6 0x136476781af1c71023e22784551db500fe02b81e7011e28c436586c9007e113c77186650c6218b4122824b0c4239a47728e471d4a40c48658694807f015c0f3808f14621b3401f88bd1dc500fe0f38057007e019c3a190f9011e1b2c36486cd0cca18c431682450496188432d88bd1cd1196e366865b04b6073472388bd8a5a319a32dc2b3054a3ae22e6c1cd09370a9412d408f807e126c36686cb083e12b4088870d02c2129424a87070d5e133488f8bf126fa179c2c6850323d6033c9a980650e8a1d243a8872d011e4c7c6da449b8d9a1b2c20f849502221c3438386c90d9e4dec02781610bda2fc457a88bf093611546d78ef9032e251a24dcc63022e28ba0f3c05703ce126c6ba852d1ac21b2c3648a311b0e1994310803f0e1e1b341aa823b049635946b6805d054a073412d87950ea24e242238d7b0b9a354414f827f217e0fd455345cd899a1c3438380e90a0613fc2548d7700fe0f6c37d80f501ee35646ae93851c3d126e0f38d6100ae1b2c3648a311b0e199431086cd083e125411d824b1aca35b415281cd04b61e543a890bf1aa2013c40941e7946209146c3403f94621b2c366802d006200fc6c388131ae9015e039811102c20d5402b81e7048a126c2318a310cb62c8438687070bda117c2e693951c8e3b7c45f819711792c8638687070bda04440b086cd0a5a1734562449b80e6015c0f3865b06aa04440b0870d0e0e117c23185ed0936173638686af0aae173470f93370b25126e38687070bda1b3424d8ac5999e22fe2ed85df1df1126e38687070bda044436781171f1e2cba0f3c07302220d540b08a310e1a1b2c38386cd0d5e079c0c38e31034a387c8f5842f0aae10ac2f3858d1bd211bc02784278956109a0f3c445146201cc6c3803100ce1d24396811102c238442ab81e686cb12b468841e79462361c088835502c21b3470f8b21148a38c42b5819122a5015e03984451462079c018806700ae1d143a883651b723bc406c90e903162b1424d8d951df90d962228a3100e604441aa81e70062019c3a2875100ae1c340b086af048a092c1b29353034a387c8f585570b190d9636683650a5a292a1b2c8bf06ca117c6d5436580260d9245fc45f1c8d0d9622f8ea483cf1c3c6c38d51048a092c0c58d61053e35b413f89d480af01cc088835502c21114518803100ce1d143a48751218e1cb402b93531a1203dc41e81e706ca36540c888bf1df90d9632d8557266d079e018844500ce1d1486380f7107a1d243968e1108be386202bc11106ca069470f931d0bd60414217842b00ae36e40c58e1080af1ab4358845f04760914125805708c603c40f3802a9c334c7c76f4e11a63e3c326cac45d272534267188d95048a092c6848e1104fe38629cacd8708be35d2590c6c90d9e2c829c9c4631dc54e463868707271f17142f3538d8e1a1c1c0d785e6998747ac6f74b2196421b243668cc3022e295a54cc6cf0d921b3457a86cb153207b48ceccd7233a349263ac56d271929b663a919d18c928c65368a30a71b15bc665538b809220029bdc6cb0d9a2002518d37b0d961b3451893892413191c66a4a318d961b34367856d14621b3c904811714654e263668c66a70f1b243668cde9deb170c77a53838d964de64e28641138d2cce2b589c094db4de421986c92706351c36586cf27024e1c599811714d94e1e9c086cf253a045c5395383a7064dea59bc6cb0d921b343678b36a70719049c093830d9629ba9c2c5570bcd4e0e36586cf022e2cd29c0c6cb0d9a4dfe66a864119b14df60a48160966f335c59b811714e10d96358870f06c94dee3648a790d921b343678cdf022e2d0a1b2d2cd06c94de69bc86cf163e045c52a53798d9a33024ccc70d0e0e13e42f6491f8d9a1b3c49f891f022e2662876c0e321d948a6373834c8b0f0e5c7fb83cb04a648a21f6c3ed0b0e124a9bbc1370b194dd613383869093006c424537381b60e829b8c1111b514dbe2d084170921472e8e5802aa6db09440398368a59706a496542f185e20c529b5c2a3048d45c68b883a0828b1454181817b02894c2636686fd26114da62d59092811b062c01b80d3011a19fc874496586da19c44b2536797020f8400853658a2636a4248805315194d8e2898d8c8e7b15ac39e53619d5216749afc0530921419682b850920c94d761d182f506e1412613f80d520914d6e158821881a303440315359858609ca9abc4cd08814d562d0853ca6a7061c0c58d94a6a33d340c48f74a69f1cb43d7534d804a04b29a5c02308454d2607c813ca68f15d40bf5171a2e20b3a265c4cb09fd3e560ca8f94a68b077c979534388ba447a546c0fd1519498e2659262a677006499d534185ea0dca99fc1a902f94cf639b87d4a1db0aa487642d5839e09dc16a50eb855643aa1d2cf431e7a0e947a0533b804e108a99cc029004e0c341f248438326210c09d526d894a13fa42ec0e110b93f5e9368fd6a66f134c1f38442a3731894818879d0ebe19222f0c4c909861782880c5f7237143ae87591008f1f19b43c753358356055282ec0db20ba018a999c4bf09cd4cc638f82f6a65f08840664d5b8aca356a1c6c38d06414cb60888afa903316e40b990f110314cae2d084ba9bd312a46f453298e3e16528ccc561233241ea759c6dd1d6641ca00ac3db008200528f1c05923c50ff624b83fca64f) (ReplayFast.packedGroup 6 0x20dc79c805b033e4edc79f82bf1e823a543aa868d0d2219c438a8f491e9e40ac82653b7833e016c1949053228a43748b7800f0435414e005800d20a520de21b8836a76b01f40e99040a0574ecc2a385570b823ce4310858b1e764ed47a182a1017a4edc8158f4aa76b0a8415c82bb1e7e3d140e9832927694ede0718e8ca76b086c8689010a7673d4c05e84c30992131c7a58f4f1e9210cc82685c120554ec60c9819506933ce41a48f44a75f0a8c98e52b7820e4ada9d6c1cf0556096a9d5c54724f94ea61e887e8a74f151c7a681610bbe155c7a784c1032e16f2404c2a304ee45c44049106a74b116406d837aa747155c7a7510f8982443a9d0c445019e3d2c076939fa3663c5a9cec4c31e95345e68b85d4a3170dfc8c5539b845a3cf28c3c4d9035e38e41bf9186a733151c15980ed099a368c9cc862526f5368e3ca87991a1e1ca481e8141027a0ca400180f91c663d140418243034e38e479e80cd1e820aec6d18f42a73340c49cbc2431e794e56007825aa5871fd43f9912725854e4e07580cca71305749c450cba19608626e5c2a505563d0c6e58f40a7130d0c79f8f1702960c8c05384bd1e9a36446c7834706760cfc7a293931e9611548d9927d0e8618849c4539382960c8c05384bd1b22363c0ae8f1706860d1c19d8f3f24fa2f2c310886108ba118c7a38f5123ce1d0c9c4d0f926b54e161f39014a6fb36446c783a100ca3cf401681d5006a00ac1f28f46a6f7093c7a8535180664cca99fc00f04254cce06e8062a64f09247a1531f81c613a298ec27705a54bfe05f82c105060ba285cc07d21714bf67a0929d9c2a3cea861c2190eae43e400090c2a4c71294931510d899e379a30ec58b2099028e051862521621e743b0861d0ce23d2494e904c8c3b189443682a511ae130c2648f4b1e9e06bc97e800503a63d0416093271e2e187403182190e960c8c39b910d07854bf631282a51082096c3ce875f233d187687c837b8e8646ca137c62506f201f403d800d1e823cec420837f058209d41374379854a01743f1906f015e072c0e98f3d04ea3d041bc8e130c3a0dec92350d78c4a2ecc86b529d8322065c94e52d989a6189471c8f4103a642c442090f904ee1d0c79e921d094a3d1c68182431e2d4abe0d1819b253b3d3c2c58f3aa4e7064479d4bb3800200345d951eb80fe12fc90c51d3892a48728dad1b51e7146be27485d91e99467e33e8648a2a706440cb8f3b1e9e44162ab8e1e906f0ad4261843b087a151c2ab86211e9e3d3438a81a30d2239ec3988836a1fb151c2ab8f4f0a06132438a81a321f9368e0e7827703e2441c63dcda3262131b622f8e34988f31b44c1c98318f615bc4ce4c01923a24842b5892a97ff2ffc6224ba99752311c1cb8c0096a72d4c5b383a317912d4e1cd839916a52f1e2a8855503bd256e4a892af12f525464a8895a97772f3c5dd4b6596ca0e8c5e3505f871e417a879cd6d079235c2575c56b15d615ac08b8a209f1330a4515811715e12d465a889a48947053c7644497892e3e2424f8f4a892f128c24b8f489057037441590e890d740f400a480b81be1fc203bc077055e19c4263886b1015109e025813487c3013c36586cd07c2109a874c4972665435e1599218a157037422a882b09d14246254921ca0d3013c9bd4e3d855e38f282fc387034e0e022c2c1a90b0a42ca4a8d2d912a12d468e9894c8ba30e641cd8b50830b17440c280cc9f1f042c0be4c2f81da4bf25f5cbeb171e0e5c6174f61831223aa60bc513247921b643688b491ff305c0b0486d913618fc43682010a8a103c470486d91b621b431f864525fe23fa7abc20322012386470867712093be628485610a613bd6043808501060e141c487110d8a164a463cffd20d23fda045c2570115223604080851119022e0438081010a020c0458f611eae11e40b588c69dbf43cc9a84e198b42105c9784db788222e8a487c59d1b6d21d60438081096d21b6436890e830b1bf406280c1010e020c0c2487381020214385829c90db0d8c1b38e1910e621b40de88749c330314011863f121e4cc421d909108853846042808306060e1a6f4c0c301720ba26dacf3d0c163d1a68bc5d30b2e164a688c1890385342638482f698c70214041838f07092fc66ef8bab096d2c862d0841721ae369a553c0270a42345c99f858c84d30e3c518826704d128c6015817b24e528be20e91ae81330a74073809885e717ec0fd8da683fb0e4c0fe829682270bcc0898314928f1c3438385ec923f467c3d040578896015a45ec6b10e1e21be966886e8d2b4a7459a465b904e417c351860e8c33037406d8eaa8997482c31e4217839a085a0f3c6d7223632a2036c4a901d2132a01fc03f03ce01b22f8c6a90d5e17240a7855a83cf28c401f891f03ce1b3408b89a083cf1b3436786cb1dce1b2448e892b1cc6244c296852b086624942f886d30de244144268311104e183a037c70d0e0e3bd4066406d8d9e252202bcee300aa4dea01fc03f00ae01b49bd803f00da01bc02b8a310e1a1c1c32d824f049208e4121815d1dc63ad473e8e551c16111c15280df039a4c1477e876d0ee6449c30c84cd09fe1d4486087890bae179c24a90bf04b642ac6dc8621012e079c70d465b807e28c432d824f1dc5196e02b86cd1179079e03786a90e1e1abc127824902ba3ad414b855b0792))) (q (ReplayFast.packedGroup 6 0xdec78b85dd098203840528f3f00ba063c1fe8f39035606947a28f3b056201ec123872d0fcd0ff60238f4b098202ac22280e1014a3cfc06485b9034e3d14158832907fa18842208ddf0a8e3d2403f8e168b730dec78b80a51e7e16e415293268b733cec0238f4b0982038440d437b8156011c7a584551e9902ae0238f4b01c202ac2608f4f06f64f3c78b437b9e9a029479f80471e9602ac2608f4f035e3d140d68f39065206a471980e10bbe08462dc88428157011c7a580e1031e02ac7a281ab034e06bc79c8e331e9e3d342a5813d0eea1d643eb40ab808e3d2c070821106f63c5c05580a51e7e01740c782b1048e1cb41fe8f39035a3d3c2ee87e78b720722325c01d00e916e61e4932687fb029479f80471e960384055818f05622302055c0471e9603840528f3f00f602ac79d81a5034e06a479c8f451e9e16c49db437b808e3d2c07093cf1e9e46cc3a6875922a1084631080471e96029479f82111e2e192c23384611ea23d1c7a686250bbe3d4c1bd80471e96029479f805d031e0ff499b85470fce091c3cb87310fe6139424a904f0aea17242dc8f4e8fcf0f9c0528f3f05623d140d381af22ad0ff60238f4b014a3cfc02e818f018e3d2424b83db09ca1fd43f987e70f2e0ff415582a51e7a3d047a181d7050609b2325c0471e96029479f80c9017610f42208ddf003a0f7c1f485471e9212d403a807f066a052479c908f1e8a069c0d78f3b08ee3d3c2bc8c588423192c0528f3f056208447a2840125b1192e31080c91e9a2e4c7a38b691ea2235c000864a972700d4325437b80fa01fc7a082418d2e3d22023c0471e8609041248f16808f090478b8465189a02ec0528f3f054a0dec7a882411e2e031c0ba8075008e36d400d801d005a3cf40e68b9304b61e5439481f304ea09dc1368f40989b029479f82411e2e090c79e81cd01be0a9402e818f019202ec0ae8f4d1e7231343d687d51e8a069c0d78f3b1e9e01ec2a591451b46131412d8f490c42377a626c0a51e7e0a94064912722de084c12d83290c423d140d384411e7638cc2a3931a86f709041278f168483029479f805d031e0dec7a88c4d1e8a06ac0d381af1e723cec7198f4f01b201ec2318e89048240f43e185470496447c7a18f47054a00d488a424186f63d446268f45035e3d3c0d380d908c63a2479d807b014a3cfc02e818f0e920e8479e8241048d3a2626484c51ea63a247a44241814a3cfc1528240989b0dec7a88c4d27753a261f38e34989b313479c80d9035a3d3c0c783c91d1207242ed8f4c9d13313479c80d9034a3cec03d81ad1e9e029479f82b100ba063c3c2872d0f2e4c0c31091f0989b029479f832905620dec7a880d9218a2e4479e824184823d0a1bdc0d906f5100686691b286f710047a4807f06f63d3446bc0a51e7e4f3c7a7845923661d0c89991131d023d140d581a71e723cec2a58e33263510060528f3f279e0dec0c788d7088a11747a391b3006a1d0c3a2874b01ae1cac3a384a71ea6192c15582a51e823d0c2008c4c8c97029479f805d031e445403d8f3b034a069c9e344a78566435a200c4330c4211747a38f4d088a4874826849509e6129c41f8e8903ae36d43258a9f08013a262ba818f018e09cc136836b02f23cec2c781770d8a03e481981ab1e71235e1f380a51e7e4f3c06480c71b22363c6ef846b207e18849318f47006a1144031874321f242c47a0904d1d12146c0bc81e304e50dee06480bb014e4f3c7a784c51e920dec222845124da3d1a1bdc0a711ae0dea9e7c0a51e7e063c0d681af1e724f3684f8f44a78f46d47a248d7a1f2035c88980b5014a3cfc9e386212162096c10c8f410396003c9e68f3906523d140d788d71e9d4f360c780c9018e06940d68f3b1e9e13147a483e704e62846249836b14214f1e88980a7014a3cfc0c793c71e8a47c47a781ad213e3ce29e3c1ab034e06bc79c8e331e9e1f0c2628547266e3d228f8c0a7016a029479f818f019216942628f4907ce4cdc8da81a51d1108c622b93cc814b08e48f8823122264f3c0c781ab034e3ce471980a5027a3d4c9e38e4484631d0c11893caa7af0aa416b4231a7ae3d4411b82311e864dcc79e53d7a782036c9ead1b327a711647a653cf845a4f3a9e8d01d1e8d4f3e79e93c104723c5c019832301b601943a1911323e24b660d581a725b23ce29e6c4c123c54f2611d8f3e814b02949e453cb84723c5a9e4c23923e14f061198f42814b08e40d78f4f0992069c79d8f1701b2029440d52d98d563cea8f8cf1701b23d141198f430faa1eb4116913307423cf2820d3c123e1029678b80a5056a0aa47a28f430356069c0d78f391c663d3c1158f3d006601943a1911311af16c43e1481b9d1a16c62a58f4c814721b40668e3905420b1415d8f411e7e3d0c03e81d31036096c06d90410f3a028c3b0845711ae3d2c33892d91e91037615984bd09b2133426986911e9e3d2c7a4845701ba47ac2d884e8a78f18e42a38029278b136c22153c38356055a9e0c03327354efe2338f50a77b3cf46da91b8a777092c7a148c5918a05029dcc44508a210f41ef8f46903721b4312881b1ea540ae15f8f4100fa0ae47a182c71ea6016c15080cb018e038c261876323561d84878868d0d2219c438a8f491e9e17542ba858b1e7638cc1b68176906f3d4c26180e30c420a8406585470866) (q (ReplayFast.packedGroup 6 0x4bc0848f4305723cfc02e826d020a3cec03d85dd02aa235c8d580e11e960aec7a282b71e820db408383890196009c221843d20a2118c7a78f510e2a18946024155820a3cec09781091e860aec7a282b71e820db415c8f3f03a609b406585dd01e6009c68790f104c205dc338857509263d22084c1091e7e055478b8059020a3cec09780df04da032c03d85dd004e088446b843d228a1114117d133236505560828f3b025e042479f82c51e8a0afc7a0836d1e8a0f2406f82d5045e3cf2084c0df04da04bc06581051e7601ec01381551e9e13240848f17094e188431293bf0879129e06f906f272d042613681051e7601ec2ee812f0196042408380271b22363c10a84452076121e9e98f50842b48648f184a70c4200d47a88b691e8d055606f85dd004e00640128047042a130c26388d71e963d24310855710c24c8c9c284e1088a3d1c78b8f511a064ef43a1874b21f21cdc3a3821905a6192419182750c0605541ae820c842b017406f826d025e041479d807b0212041c2ee80270ffa1cdc10a87d51e89085606f80cb017a09bc7a8824f042909b60829272842b3c5c0238d911b1e028c2ab8f510c5e110a097c2151e92121c7a988c1020a3cec0c8807b0bba007c023812f019a033c3f38f3f00ba1d8c3ac82151e92121c7a98107004e09b43108625266e10f47a89051088a118c7a791511e9509b63f38f3f00ba041479d807b0bba007c023812f019a033c12390df042a3d241368f4501e6009c3ab832314220f1210ac4871ea6131c00f8047025e0334067826d1e8a1f9c79f805d020a3cec03d81070bba03cc10a814d20a20f147a7836b033a439480c4215890e3d4c2638471003e011c09780cd019e09b47a287e71e7e041479d81090bba03cc01384430c42085468b8f4e890f04bc34d84779b1e3644083810917c9085602e807b033a1d5c123832321be0f141b59018825f1f9c79f85bf189a3d040e984bd04da3d1402e81051e7601ec08481390bba03cc02384d909a6136c7a784771e923d4c0ce85791aa619c43fe87630fc61d0c10a882f218204bc31281b1090e3d441ad865f16461f9468a45bf81c216fa626c26d1e8a313419f9152989b134c0828f3b00f6177425e87e71e7e017412390df01e600947a4827306d6406426c8f4e890f12f40138019090e12141ed84951e8e108c2228461273d09b613684db04da04240838d911b1e2f9434d826c9823455c9e24b938aae4f12136c01f008e09b4421c0cf01c203342dfc4cd1e9509b67a981051e76066c3f38f3f00ba01ec2ee884311ae091c398826d0a8e041479d819b004e007c02385571e9e3d3438a85bf1cf615d42bc8f4b1e922eac27a904e84db041479d807b0bba066c3f38f3f00ba235c3b1812f004e2e4c7a7826d0c4a3d4499b843f09c23d2422f8f4b0af2445c7a34b93804e2dea46bc107020a13242638f4f1e92414499b48438c423d4c136c1051e76066c1ca87e71e7e017408385dd004a09b47a081d306da210c13086711e9242e4460c107020a009c00f8047097a1324261848f1e9e3d2c27a905110c1210e03d85dd01e61e9468790df235605dc2638575103741347a4426d84e640cc13647e78686042408380251b22363c11487d78c6a18ec3634699803e03b485b45dd8bba1a647a982a927811e767a790191e911a6626d85dd054244722eec2a11e7e0acc7a986991e7e0acc26d8f528b730acc7a9804709a2372a2c8c1a322a60cfc7a24551888a17642608759263d150e01a85d9098242aa272c197221d037631282b304b61e743ac876101b913862318860849b17fc3108681005200940238d911b1e03842708f3902ae3c4421c86e50866078c0ed81df0b223d0479e8f3f049a3c5c27293ac89c31884270821d1e7d13860c980e10396008402382b309c201f403f8f411e920adc0eb84d31e7a4e4c78b825b09cb43e43a183a089c30acc26180e103961f8a25ac4c3098e3d2c86a8f48892f03cc0be8e32856b130c15a914487fb45447a7437b888a177c07091d309d5084607084df1e92125c25f84e4834b136c02382bd272621b41268f50814b0af48c1406ba6f601ac1f383df1e8e029425a84971e96112462e40a580d600740768075014a057479c40a580d60f7c7a380471e9a113481484d9004603b406682a1003a01d431f83eb048609241b083671b6a150c7a18c11190231941e48f450ac244347a981930472090c79f8f3d1b4642d2035c4d9008e3e9421d85470aae3d3479c806b1e7e18e43188f531ea221b40d280a51e9603b499740a5898602920d2c04705420aa410840a58326016c07085df08a64b0c274406b9f4a02947a5806b06f63d443168f53056606921bdc06b014a3d2c26c804710da069415082a504234e4c7a141a59f4a188426c843b0a8e155c79c819301563d1407090b91d1a3d048c38f3a80d702947a584d90876155c79c81930aa2151c7d28621008e36446c780b5098612fc7a98f4917ca021c0558f4511a20b244628323078a01ac18540ab865244d49ad40a589b210ec2ab8f390326151c7d28621008e03b40528f531c6a44347a88f4510da0ca4066814105861dcc7a090c11eb1029679c81932731011e0c780a51e7e011c7a580e101560dec78b81a51e9e06b40d781a91e723d1479d8e3305620ca403d825909c208420d2c0471e96) (ReplayFast.packedGroup 6 0x9bc03d8f531e7618dc319906a8423188415d822105823d0c79f8f4101be4ed2084c1091e2e04fc0828f3904220fb67a28329043708e479f421182123c5c25e8143004e007c0238211019a0b249d98f53202a4e72108c07101da01ac7a584c11e9d042608480a7016612f40a18621020a3ce42ee80f3004e46cc222843b0a8e04f481e93031e7e18c4243410980be12f409f8323020a3ce43a190f902123d2c25f84c309823d247a98f4f07da3cfc194821b1e8a4ea40784109804e12f407980b3020a3ce43a19113027a151c21d813f008e3d342a58f4f04223d0c08484f90ba504263a587370e8643e405384bd028604fc00f8047019a086c79f8639058a4c947a98f451e824f5c1cb81088437050c310813f020a3ce4023832921623d1471c8f408423041479c801f008e10020a1c1051e7203cc0138143088610f42a382111e96119478b821b0166029c09e90cd094d086e0138143087a08447a584651e2e11747a38035020a111422185471e7203cc10d8f4f034204f481e874900cd086e1088f4b028604fc0828f39003e011c10d8f43080327440778f4524160ca479f421b804e050c21e82111e96119478b81051e72037c0c9821a8423041479c819304210ebe01a80e11056139c7a484951ee108460138143088604141088f1701c210f422285471e7203cc12cc40102790846013814308863d3421e84450a8e041479c80f308c23d1c0c985df027a1dd43ac82108437009c0a1843d088a110c2a381051e721774079813d1c5640f400093168287041479c85dd01e612f426c84d3099a3d3c7a48f4b034201fc0708e2b020a3ce426c85b11e9d04fe0828f390bba03cc09f84bd09b2134c2668f4f1e923d2c0d0807f01c216c486e413f820a3ce42ee8027008e096421d843d0a8e188410d8f4b027e3c5c34c81930442231479f413f82863d0c06f802704b210f4310843b0bba3d3409f903d0e924c0c79f8631108e3d420a1c21b1e96009c12c843d0876007c023814301de22dc05293b28437009c12c843d0c4210ec2ee80e109263d3c7a6806b1e2e138409f84551e861dcc81e83af21821d2479f8063000a086a270c02704b210ec7a6813f207a11543a48578892703840138259087a188421d851f0a8e041479c85dd01e636446c781a10982437403d90531e763cfc08587d684b3111412c903d0e92138478b84931e7e0ebc7a1857981be46ca253c46308ba3d448f38f4687db041401284c309823d4c7a78e45060e18741f6810e875f011c0a182b9096a0eba249c4e11e2e096481e87490ee6430422285dd094e124c7a180a70285138612c87750eb2111423284611e963d1c7a685df04230dec1084493888a17742498062894f4c64249c005042509660828f390326096209fc1051e7203cc2a3813e84b3041479c80f3027506965d987568287041479c805b0bba03cc01381a5057a0ae415d82b71ea63cfc7a28f41033e01f40a1914501c23d2c12c84631ea218947ac90c10ee6302212cc43b087a151c3108f0b21a23d620d2c1051e7217740798027003e011c6c88d8f019a22dc9c980cf1e963c5c0c9813b04b240f403d80010e923cec031810b021a111422b903b1ea104260848f43034a11de1198f3e875f44747a941a5820a3ce40cf807d00b6177419481a5097a136426d82471e9e3d4c8e89012834b041479c832903a604247a1819f00fa016c2ee80f3004e050c3d187d3228a09841d786871ea606940aad0cf1e2d04260828f39033e016c079802702123cfc194815502861f4c1d54155897a136426d8e951e9e11dc7a9410982123cec086810b020a3ce40cf805b004a36446c787d702aa032c25e84d909b608a474a8f4f1ea60c8c23bc159202505566c78d9102123cec085810d0fae05547a4807d004e009422184770a8e131c2498f53064639120aac1091e760434085807d004e00946c88d8f09a6055479f87d7088611dc2a38493064639147a984c90c3a3d3a249c1051e7203cc785877302b20eaa0aac4d302123cec0828f39033e01f402d85dd01e6009c19481430fa645141d7861d03623d3c3cc85b7207a3c2a0a1d12722de050c4128f588213041479c819f01e604240bb8575103603cc0828f39033e04240bb85dd00fa15d413681551e7e0ca40e980270926110c2a390dd202211f444c44938c423d643cc91d1075509b626c84d31e9e15e47a4415580fa17740828f39033e016c0b18155048e40f474a8755004e00941368f5308ee18848268f490ce21a3223bc1051e72067c02d85dd228a44cc013843d088a08e41168f1717da3cf2136c2c70c7204ba0aac105004e009425e81551c8a18e41839221088505567a984c7103504260828f39033e01f402d85dd004e1dec86f9133224e091c25e81091e7e05541638f5309863d2c136843d203a406c2318f471e2e340c7a8426d858e3d4c2618f4b097a009c9d9901508763c5c22291b282ab12f40828f3901e6009c00f8025008e033409786391ea6130c7a593a10d3210ec87a8f16825f08a422183230a8e4042084c77b22de074c083c329042504162ee80f3004e041479d807b025e09b40838f53057a0b2416182c71e863d147a08f3f01be0db402e810917263d3c6088f49203213148724109820e11dc7a94107825e04247a182b705723d0479f81550f2a041c31090b0820f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae44368105008e22dc26c84351e963d3c1a4802d20720894126434980d63c5c15c886d008e22dc7a5845701c24ccc3a68759235d0d1623b821b1ea601ac02380dd09fa3d041e290b121f21d0c0358f17277201ac9cf40dd856621b40358f17008e032c1a288b709b2134c7a58f4f1e92115c8f580dd033a068c0e98f3b1e8a3d041bf826b039a3cf21a2c06b0789086e436804700130af400440b7a7463ce2056c02b07be0f9c7a38f49089243a2035d3270486093c7a880ad1ea621b40358f4b01da011c26680cd1e7a086c1278f510542037c31281cd04b621048b782770f5a3d043ea82c11e8902b61278f5110da01ac7a580ed008e133406680df059a041416382c305923cfc7a08f450792090c79e83a505aa02dc19183291e7205740a8406b8436093c7a88105008e01ac79c80ad0f661d647a6845322a23d3c2ab815d02a502b608287d51e8a05748bb406b868a3d340568193054a01741278f5101be21b4229910f1e9e01ac0388349098612fc7a98f4911a20dec7a2933d0fed0d26152805d204d02b60c982a500ba037c1278f5100fe02b40068f4907ce134c7a68453263e1fd4961916f10b10d162ef8f4c866b3d0c06f84db09a63d4c7a4833503aa077479e8e4d1e810cd62698f4909b23d3c26d8f5301be041411483352796079622b81e4866b06840d1834883cb016403f82a9097a470c8f18335005a0f7c81c412f84663d3422a84d900b2011c6c88d8f1e8607942218557178e3ce42bc87432266444c1a2812f1e76020c24380cc868b038416282bf058e3d147a08f53033e01f415a41e587be3d1c01a83e71e923d3422a882a82b34ec41918f4301be0414023833d1e8a0d2c0ac8343068a0ce479c937d092e07921a5cf451e82020c79d923306da0d544384159a7620c8c06f810506d60c0c1d587d302b244cc898937d06963ce2243c4871e8608b479e874b0e6e1d0c8b284931e8a139c79c834309c1139e3a1916509263d141168f3d0e961cdc88980bf1b22363c0cf84e106460d1419c93ab028113867fa91431e81124e05e822d1e7a033c023833d04523fd40e588091e81121e9cd8033019e018a117c0df045d0ebe7a3803508aa137c02f882b1e920ebc2378dde875f1d343ac87432226115408284d31bbe4cdc5b485471e8e15447a785571e720ebc09e861b1c650ebe0598199075e3cea1bccf39033e46d217cc44f1e8e13345b442419ea24f247a883ed1e86037c023805d054a093c1228f171e7a07345c883a106461d0c3a5916521f21cdc12d82f90faa18847a2881f10123d3c7a0837904810be616482c31e8a0be47a0440187be31b21f6c24b1ea10f1606c8f16877739dc79d437d90523cea0a1c047264a3d043a587370e861e4c02c886d019a482c16382c51e863d4c7a280df098e354c9eb839f1c79029e2318f5110da11747a38f1700b2011c79f85b9014e3d240a18f53014a3d0c681874306fa3d1406f8059020a011c0ca8379236a3d3c2ab8c3086fb011c2318f5110da02947a180df059213d480583791e9e207c2198e9086f3065c7424143814e3d2403f8f3f0b723c5c22e8f4708c63d444368445099a011c2638143019a033c10a8211832a065c0c981911e8a3d3c79c8f3b067e44120a1cf511e7e1894263807f1e2e00d402380bd01463d141bc8f41056e3d0c06f8d03042a1d0c0cf90f91e7208641919152814f3cfc2dc8f1708ba3d1c01a84631ea211140538f530c4a050c1088f43056e3d041bcd0b121f21d0c03342119ea23cfc3128f1701be340c3a587370e8e467c169414388c63d4443680470285029e1f384631ea221b402381431e2e118c7a8845d1e8e011c43680a51e86340c3a190f92266037c16482c31e8a3d0403e90b1036218841948f3917263d3c7408f17014e11747a38035088a018c3a4872d0166118c7a8886d1e9a011c2648f53014a3d0c10882c91e8a09be2ed83c90391084602384631ea221b42628f49028713d490e40a581de0292086d09f1e7d0426085804702120af439c410b820a008400b802310da3d4431684632041042678b8f4302163cfc78b8109097a4472085c109014e02cc05a80470f7a43141918f450fd20f141e3836b021638cc79d810d0bae072440f813f8e5a1884981410d816612f42e991410a8e15d488887c2821736446c7837d103e16245f24109858e0b2479f90c51e8904160828f3900b617746c88d8f027e050c310810904223cfc31c8f5302163cec03d8199021a1ff439b875504de3d141198f4327ae0e6c348426f820a3ce402d81091b1e36440a182111e7e042c79d81990bba01ec08691ab21e2088431d8635027e0c8c07980270032007c0128047078a0dac18591cd0fae148c0bb826d209a17543ce410d8286084479f8221003e011c421410b821604343eb4211820a3ce40c98027003e00640828f39027e0ca47a285dd0286188408482111e2e09bc191804706f23d0c1e883bb061622dc7a580e121723d0470a8f3b021e01ec28f87e3243207342228f3d25fe10ea1bcc5dd01be04240a1862121723d040828f39027e0ca47a2832306f20fb403d83c725390fb606f837905ae003485687ac84df0aec1608f431e82037c85c4211827e041479c83ed0436011c0a18109020a3ce40c982110d323d2c07086211b22363c1248243049e3d0c79e8f5120de) (ReplayFast.packedGroup 6 0xa940358f17020a011c0ab832302861d0c87c821304320014310933710663d241268f46828702dc0858f4b00d63c5c00480df028646cc7a3844523ad02de0858f4b00d63c5c00480ad1e7e037c02380b71e8a38e47a0819d0c4242c487c82158e8607964228f4c833b02dc7a2817702163d2c043806b1e2e002406f8047033a3ce40cc81a11e763d3c04188d11e9a3d4c22a80a323663d445b483ae833b042c7a58087001201ac78b85571e9a3d3c22a85d9045e1fd498f40b782ee067c0d180b682ef042c7a58087001202b479f82a500d63c5c06f8105008e07947a0808502ee3d1c01a844b0286478c5d987430e9601fc006862121f2205c39b8f49266e084c26983231c7203347a282c306523d4c79c912102a20e6c9d3417783ca3d04042810b1e96021c00480ad1e7e0a940358f1701be016402383df02ee451403f8f4909a638e40668f4505863d4c0ce8621106e2ecc222846a833b01fc7a484d3015a3cfc5b488fd0c4a3d420bbc1e51e8202140858f4b0012011c0ce8177087a38e4066843b1e8a0b0c41b4177833a45bc2698f4900fe05dc21f8621044105de0358f1700b2002406f8087015a3cfc15284d31e9201fc8d590f109b23d3c74287a905ae0f1c06581e51e82011c2a382151e8a0f0c6be832306d60dfc1098f3b001e09b40bb4215801202b479f82a501be01ac78b8059010e134c7a4807f0ec61d7426c8f4f02163d2c26d8f530e2a39ec7a641e582163d2c0438009015a3cfc152806b1e2e037c02c804700fa074c85c8e95228a18843d387552266050c7a383df033a377c3f7843d1e923d4c065867121da098434783c7073220bc7a2419d80d63c5c0048445045d050e01a844b2665042e0438009015a3cfc152806b1e2e037c02c8047099a042c120886d019a0b0c7a0807d0286451485c91330c42340c9e8414382161334023824110da033416481e4821701ac78b800901be086c310901d1e8e00d408587ed22660192085c143099a086c310843d07b24d5c0858f491ea6011c10a81e51c723d0408287cf0aea089c7a7819d02fe3cea113c5572131086e0858f491ea613340238143042a079471c8f410ce202b479f81d3010e0024152810521621e54687825f04c20dac27f8495090a15d40b6837c842b042c7a4807f044200240568f3f054a037c0858f4900fe01ac78b80871ea6133410a821b1ea2188417c8f4c8443021c00480ad1e7e0a940358f1701be01643f180052229086e0858f4900fe3d4c2668087001202b479f82a500d63c5c06f8059008e18940518f4503ca22c46a9875707361ea49eb41e5832a3d120a1c10b1e9201fc7a984cd010e00240568f3f054a01ac78b80df008e1114231822f042a3d443d688350c4a028c9eb8691073e3d12085cf53010e00240568f3f054a01ac78b80df02163d140a193371bbe11142318f5106f2435c2ab81a31e9d050e05680091ea6042c7a284cd010e3cfc152806b1e2e037c3108143088a2ecc10a92af2099050e7a9810b1e8a11ac043800901be02b479f82a50a8e4edc79c84cd00d63c5c981873121f9042e266808700d63c5c00480ad1e7e011c71c80a31e823d442318ddf0c420ae48588f4721f200d43a19319089e3d32043c009015a3cfc152806b1e2e037c02384bd02860de47a28e391e82021c7a5810b04363d4c80e84c71e8e3d2401a8ddf00ca118c3a18f5121f21894858408783ca3d3c00480ad1e7e0a9406f806b1e2e050c1bc8f45098612fc7a98f49010e234210dc04702163d4c2638f49225612f400480ad1e7e0a9406f806b1e2e050c1bc8f451c723d0431093b3216211ac87c8743094d042e0f28f4f001202b479f82a501be01ac78b814306f23d1408588d083cb00240568f3f054a037c0358f1702860de47a28047098213242628f4b1ea63d24164912a828701ac78b8009015a3cfc08280471b22363c0a1815102a60c8c2a985571e9a3d3c26084c9098a3d2c7a98f490482042c1f3912b08b20b0c7a081b121f21d0c98c8d03005a3d1c55b91252039050e059806b1e2e002406f8105008e4e240ab85571e9a3d3c26084c91e963d4c120810b08b2059c1178f450f1209ba056c23b015a079400483451e960afc7a080df00d63c5c7a884570696088479e8ddf028502b60f282c71ea600241a28f4b09860afc7a0807d058a3d1415080c301be01ac78b8105008e11141a58f3d03aa086c7a880ad1e9e04bc3108433044e055c79c819f205502b60358f1700b204140d182310f2e00b43f980ac843701ac78b8631043604bc7a7434b8066018c3a58737275d0d160f282bf1e820b1c7a9800901be01ac78b823b1ea208b479e87f1275e19c43d68f492266498c6818f4682870754004806b1e2e079415080cb018604147a481431a063d1c02a833587be00aa0f2c1e51e96011c26680cd004621b47a8863108c62eaa0f2c009059a011c11d8f5110da033419a806b1e2e3d4400480df020a011c31c84d909a610e47a98f4f1e92088c10e8157068a07921a4c591068b068479c400980123d0a15cc46924d9002600483ec849b112c415421b88be3d1c7a6806b0a863c5a06ec1cd00664ccc0f987350e95002623b80dd10da011c31280091ea5037610d8f5300d63c5c023824d1e7e037427e8f41078a42c487c874327a909361a2821b1ea621b4023920b097a)) (q (ReplayFast.packedGroup 6 0x438a1b6c5c117ea498c2f2434b8bee48f21a4c2c504510d1e0e990ea868b014c403434185ea1ec219dc68b254a1ec2192ceb310c61edc822821f10724b2217cc961177d0b56751907a85a330a41ac896c859715bc83d42b98cd64c3a137c39904a909b69428c6707ea3242135c1430c02418c00d812c84c31b2c8d892c6849b103c2a24241a10e218c822880f2119060e0be818303521632002c4c7000908c65e5843a845f0c7c72442278e423b62110c0df07920db416a421b81ee1d9a10cc1d305961f6210bc10323e508569bb8e9e842735e4104854084230e4c10492b483cb012c8a541d5969a2d820d8cce71a69000e00181b10c8e191469b41b18c8634fa0d2d2fb247e35e42028cee833b0e4c18083208303106488141778e1212ea0acc70b0e224e3a0abc6d11a3505561c98dc28287009c00e812c827f13cc816412f993619ec685410d939a04344d3899c821b15ac8bf410b931a26442b589968213144c9b74105822e422429a40cf8d9e4bda05bc6ff232a0f02059c40d26a902c635a8d88815b143494540a9a0e241ca053c3330a9641ca051d35d232609740c08172813f0fc48cc4083835e174a035c20702560c82023c201220100b62559022801b03fc0bf400992a2256c1cd83a312b900161ed8e40800731f46418c888003000479f82330005000600082b11e8a0acc7a980090b723d2c1528f4300d63c5c06780051e7a0e843a6875904963d4422b800d27520ff2006c00101063ce40358f170012033c0028f3d07421d0c87c911305623d1405880bf1b22363c1918341066e050410b85470c4249f2002c001054a08f47a140039e8600041538f4505463d041548f53054a3cfc19e900c80030004035809f001203c40068f4901063ce478b80051e7e000c3a1911321f2029c2358ddf0a8e18849ca87c2801b020c79c806b098e13140164003800a3cfc0418f3900d63c5c04f800901e2033c032800d094e000c7a3901d223e18842a39303207a1f0a002d39b00d63c5c04f8f430146002406780bd008e0e843a1874b22ca1cdc0548f41228600147a240a98e961cdc04f8f4301460024067900d1ea64f5c3ea83c725363d1204fc0a3000202cc0418f390012033c05e806b1e2e011c07784b51e963d4c260809f1e9e3cfc9d493cc8147000419180a31e7e02cc0418f390012033c035815481470c8c05980831e720024067806b1e2e08b479e809f1e9603bc043913102b238cc39b8009013e3d2c0778f430faa462c7a2409f80d63c5c26084c31e9e3d4c31c812e805b3d4c0848f4e80170bf41c6400181063ce40c98000800b073c40440018016000479f80050012033c03590411e2d0016082807d00f60eec7a040018012033c0168f43013e0f1c1928009019e01ac78b806504220004002409f8016028c1088005805a3d0c0418f390012033c05f806b1e2e01643cb9145222a027c3a1916f000a151c8d9825b088a371a051c0831e720024067806b1e2e01f403d80a91e823cec87b90ce805b002c0418f390012033c0358f170326433c19183d1005a01f403d92fc805b020c79c8009032603bc7a580cf00d63c5c02c87970429002e0418f390012033c0358f171e8a067c08693c10012033c0358f1700b2020c79c8f45033e002c8a2916f224e1e5c3a180bf001a3d1c0168f3f06521d5c0838621001e3c2c2a38832805b020c79c8f45033e01ac78b80590012033c00587970e8600347a380a3005a00cc79e81d5001202e408283348147020c79c8f45033e01ac78b80590012033c0059114801b01ac78b80350145002e7a280831e720004006800b1e7a028c3a190f9020e08b479f40a38012033c03580651e2d002e7a2806b1e2e01ec79d807f1e92002c0418f39033e00240678105008e0f241d087430e9205f430d87d122261cb41b58f4f0f8607242d683ac810f04ec86683a08107028c87c8009010e020c6c88d8f015a0c8c37480b71e7e0b9c17181b102163d04181813f05663d4c34285530d8d04fe05b8f3f015a0c8c0048087019e01ac78b8b91047a3cf2085c0b71e7e028c87c80ad064606c47a08009010e09ac79e912d10a23d1205bc343015b021c23b8047020a054405188170012021c0778f4b0106151c06780bd00d63c5c2ab8f4d1e9e065c73d8361047a0f0c0348f3d1e8a0e741cd8b9081471d0c004808701de3d2c067806b03ca3c5a043cf4d1e86021c79f82a500d63c5c00480cf015a115422c8f4b1ea2028c09f82f8815b01ac78b8f43045e1e24051c0830aae3d3c7a68f430012033c0cb85db03920f1c1e48f45067e4a6a043c105008e0b447a18083001202f40358f17008e36446c7814b0aa615642ab8f4d03be3d3c1148e450c4218c47a98f5109920aa49d287930d221c5441d8f4481070414023815702a64e241918009019e02fc0358f171b22363c0418f4b01de3d0c1a1833f068e0cec79f8f4524fa0a940ca86212185020e7a68105008e055c0a993890646002406780bf00d63c5c6c88d8f08aa020c7a18233067e0d1c19d8f3f1e8a49f415881950c420692041c06b09be002416680f0801305dc00484d906923d3a004c06b1e2e00240568f3f02ee02dc79c819f1e8a021c02381991e76020c0d08f4f11a23d4c0518f511c723d0415280df02861d2c39b931d048a3cf205bc0b702163d2c00480ad1e7e) (q (ReplayFast.packedGroup 6 0x3ea23facf751f0608867bb8f7d04423dfa3f9c5131c111fbe3e1876d0ea212843d047e781be1f9a3f6d08911f11f9e1b9837102da073c4e547e38e221c2c2f3475d95ba464c56644298f7210a22f5c1df1d4d171e83090770e81162e96892c888533e2410f8af08123034c04843e781b243ba130c397268102ae0cf80aa82fb0e641cb8a0281e3285c2b48a20815302a41ab817d0bd617042d2838f015203c4214839307220d5408587ed0f9e25ac13081bd17b509863f387970fc505f60be85eb0b8203c41c9839108ee1d720bec5eb0b8e17042d2838f015203c428d871125de0e4c1c887ef06b2052c0be8e9f07ce162c361848f04c21d768ae875d0cea29dc66e92511a59162e6ef814b06b21ba428d87050f6638941ca875d0a8619d464291c51a9505f62e485c70b821ba428d870f0e0a162c7c7817d0b222f2c00c8fa50bee1ecc46e88510a0634f489b47ef88521fbc4ca47ed941228644f08a4314820bbc3f647ef8fde1fc602384a48fdf1c441c786370bd6171c21e410587ee04123f6c6d10f2e3adc5ea811714111f9e56f879716191f8e6538a43245a32523f0d1fd0e811ece38787050fae0d322f5c0a90a360e3c3888e030bd63b223abc675180d164e32f919a89ab245c08b895e815310a41c783910e221c2c0548bcd09aa28240de92d517b5135638587110b261352372cbe71426045c57144d597ee06f450940a98dca13541c783910e2203c421483930eae314c3d983a3182a2b9450c87e1022e1694054821e8f67135423b838f0e2213540238f050c6e10f23abc38f0e221b943ab85470aea13541cb87e10b4a0c942e087b31a650c961cb82f5064a45323d9c711071e135437283970eae1f842d2854704ea1f8c8a6886310ca1edc3cd87b28fc706f453d47e18a36380c2c681630bd6395c2ad902f03d20f9c269903f0a82117c2f447d3837a27823abc38f072610a43ab81bd13d51d5e388870b1616164c59746e587222dac1c784290dca06f44ff46e58e221c2c37292d516f11b96388870b173a164e31b8bf50b82178c279875689ab03c42148393071e0e44388870b04ea13542a1d1f91a9913568c6851b09aa1694701858d02c617ac2ad86e50dc20f9c269843d0a861f4c33a8593167d1f4e3ae91bb1955164e33a85930f6a212c6548609151e352a2c9cc030b26301a2a1cb85174a27fc5ab8ad7175a2edc08b854289ab151c26a886310ca1edc3cd915d042a1ece1768c0d2096416c18a87a9a60a037c1528793a2721dca2c9c7410f2513568a68215974a19d45d840f18a361c441c7870b0b2625840788da905ee085432c8dde895719d44e440f181e20d5426a84a59392098e33a89c481e3164c7828711071e18dc4b0851b25de0e4c1c8870b06d236a43d4849125aa4d9410a815f03ee12ac25287e10b921ecc078829904c603323e8c0950259164e38885931bb2044438592d50fa20bdc26a8429071e0e443e787d317ba19d45f047d388521f4c1c887e3183228ec0de8c9e8fc7087c3c58857085219d465b8433195d1f4e1c9915b160d164e26a838f0e22490428d82150b264cec23f47d189aa0e3c388851b0922376410a845f24811f3e5208c21037a329226ac51b0e220e3c6db8deb0816105c26a8da88f670b6c17181848f53146c97787358d1e36a226ac4d50429124e24989be885310a439a8dd88f3b27044bb81bd12511e66698918114f11cd628d838f0e22085439a8429092a36dc248840b09ab13543abc51b1c0617ac3f044298e6a10a43ab4337866e0ef2214c70b0dc210a23abc677071e1e64603879d0cee12541c887110e161d5c53c8c51037a4b546984757872233742b587570b4a170461d8a671a66045c3d3d31520c11e763ce87a70cee33749158a768f4f19dc6a547a387e204123cec6770f330e4c59f4797873246fa3c9d19315ad1dee5378b3519aa48ac69f477996a62ea23aeca6f188606f469147578a361c4490e858c8e6b1c2c38892d50e691d061cc93108e6b19ec6918a6f072206f46214731a40e29ba38bd34106e2138486890b08e2b1a3c57d45938306164a2a6c50d0b661532271c5ad09c51a9e8c48cf88d331b5c3688b8e8d23339c68e468f8242049c01544e78322139a342c59d0bcd0ac62af8778820f0ac4083414183260502321c6db0e2d18ee3668c168c6f122c553463588ae4d42035c39300d518ce2d092888c3b4e049c340d1805e034230dc187264117762cc8d728bb3144c9b045d589b61bf48268de700210d9607483648b7f167429e45b989861a9a2dbc6d50e8116c62cd92be8b231bf4768437b86f6262a2c4c59f117515662fc925c8aa70c14925455187be4b4a25bc46b223e12da2a1c641210513e6028907889cf034c68844e183324d22268c15f185d12f6893916f267e302225ac05b033e1ff21eac1a71c710f3e1e783d50e250b0e1618d5e894f167c279840f0965125e1ef910a8927249c4ba44878f360cc2242c83308dd069633081a48807100c2484477881e11a633091a0886b198412643fd84020fb66d386c126dd0f1641f804714fd0f0e365900e8777196417b43af872e061c9a043ad87220b8490b43ab9a3605ac53d43a59a3a05ac53e439f9a8e1a0c6a5439d8b36122c20484b8871b1344281437d9856045c516437b86f6159c953437b92fe15844c0437980fa) (ReplayFast.packedGroup 6 0xe475481110e0a1c441c9817d050a0a3c3f985d9043e1ed46018295058e30dc18bcc5502d64c445e7830d9daa0f7c55b42c780723aa4088871107220e3c1c980a902fa0a141478295043e1ed460182ad058e258462182d18cf6307a163cc130c8e25c4619835502d61de498842ad8c7e0a3c8cd42958c7e0e4451582952336288a14ac6470cf6285c4b08a18851f0a3c01c87f30e161c4480e85ec8527055c842428f872217dc8c6428587260e44577417d8fe6144c370933126ca117c1ef855b1f4a19448c640398fc602a41c9838f0722169401c817d12dd078e93f8c0e82fb25b448c817d12b9071693f8bbc82fb142c0e240398722314c1c880a9186a05f42d2839103c61a942858a1b02d60a142bf839100720d64614817d0b4a0a241bb878d10d2424c3348c24851319bc612428587260e44573803906b230a40be85a5102a1df43c688671ac6424c3358c2483c705f41c9803906b216941c881e318522b9c50d86d105de05ac2be8811102a1e7c3c68d630cda30920f1c17d07260e442d28a29038b2bbc0b581e2807302a41c785a507260e440e28367007108860b5850b21ce087a10cc16b0a16066a01cc38f07260e4413a817d145208645b1803916bd08661d18219185205d461142198dba0e8c01c8ae90e36045c85241e38afa045c6cf88108073142c0b5857d102220543dc87830f1a464c3ae8d6326222db417781171ace0ab436883170f3e00e43c741c596de28b45e88af3187230ac1be850b02d615f48d3881083373b849a0419996924c4c56e417d871e0e445e6417582d609020b8c201226d04de1688af1186e3e243f6410187260e3c37240158e221c2c00a85ec81a72b2c4f88117169501de56d8a03022e2e2201bc0550c2a204a00ac10106aa0e3c054810102b242cc00a803705263d6c1478fa70072175c1c88275077a3ec40ca88eb01a63b7c0ad815f04664bca01bc10106aa0e3c0548159216600547d685d707220ef47d88fc104ea0a9c0ca8036802b1c4438580150bcd017e0fb81ff005500de06f82cf269e072200ac5d7020200dc00a81370a8e064406c817100be3d542708773224e40f486087890e92072403b8f65051e0e847ae4077871e0e449b983c91eba3d9c144822d077a3d8c4ab8f5e80bf040400a805f006e175c2e285c3026e05c40b0805900ee02a42a38393071e0e4413a8081091a0a3414a8293084e0d9407480f3019a0a840be817522d2016403d8f9f1faa3f147de8fd309c20f6c0e7803310b505f603d8fc31f763f347e58f9d039e21ac270417581b206441e481c922e21e247cc912709c105c61c783910296056c1de80011f060a3414a8293044104de02f81110aae058200ac0370202175c2a3801502ea04dc81e84e102e105d62eb8101006e005407b807b0152151c1c783910f121e1c3c2912721e213840c38175029605741de8f191e4e0a344fe8f2282eb3c747aa848d052a0d947d18f991f420f6c01e86b304723e6a09bc5d7020200dc00a813702e306440c381c301be05d40ae8f5505263e7209bc7a5022200dc2e281010bae151c1c78391033204dc0cd829306aa0ef40c381710386071406f817d1f91066e0b1838f072209d476f81c301be3d941428f630fb244247b34137833204440b185d7026e3b7c0e180df1eca0a141478f63039e3d7209bc111027205840cc85d7051a0a541498239030e04dc10c8fba826f073c0e68fbe802b02a42a3813709c2449c81e8789002a066c0af8f19051a0a5479181cf1e41066e000828d052a3df40e78f76802b066c09b819901f2016c03d801502be078c10cc0df0385005678c848d052a0d947978f21002a3caa0f1c07b02c63b7c246829506ca3e2c7bb80151f0d066e0ba815f00020a4c7bf41759e320a4c79240378202175c2a382750312064427388eb0f1200dc017912709c204de09b815b02be3c7209bcf6f02ba3c6a03bc10101520e4c1c783910e2209d49b287f3202e1c2c3428ea90bb2175c0af83650e1e1c1409b81210a26151c2aa901d07be05d45f2928d092e02144368fc71fd23dac7f881890322034c03b417582420cdc0cd868f03be078c0ba419b80420214186833902eb05d47aa8f671ec608647af4175833605d478e802f1ec105d627091270f12139a09bc365026e04842898f971eb6064c0698555203a0f7c0ba8337058e0084186833925e50b1e3878705268a1a3a0bac5130e1e1c1424b8fb710da4a32080c0a90a8e0e4c388870b04ea0b1c2ec8ea90fe604b407980fd01fe04047cb85ed202e05d41b28fb51e3e1fbc7ad4101858e0e4c49480a90201125e315863a8337066c0cc8f9e82033aa42ec812d020203f4079801f0fe6144c2a387110e1e1c1438585e70bda171480b817506ca155480e92ab17ca17dc24b9293054201ec0c481911eaa3da47b68f19098e036471542c78fc6155c16343c19336045c4a042c7871e02a43f185c521660e4c09889290a8e0e44388870b058e0ef41e082bb06460a8416485ed1dbe12343fb8f751ede3dfc7c98f8b00f6064407c80df098e4372163c7e30b8a170c49487110e160b1c2f644d589aa24d2163c38f015242cc1c981310a8e3b7c040848d051a0a5414980e9019a0a843fa82c70fee3dd47c18f931f1625947be47f7830e3e5c7da8fad16e63ee23fac7f5030e3e5c7d88fab14b6)))) (q (q (ReplayFast.packedGroup 6 0x1edc088805b02724c1441c81610eda431c3948073107a2bd4654803d039e07cc37d811b0c0e144419d40a3872e0bd436b80a280730e5c17a86d70a8e09d401c80a38f821f7419883330f520f2a01cc397208a4d0400a81110e22151c0518da90dae176c0c38a490a5600e2051c39705ea3ff439f884d10ae065c07a9305208a1e448938ff726820f2c3c4807d0546061c41c80df21fe16a40e1407785460b4a01cd04506823fdc3368a64802b02a42a38393071e0e4413a85d7002a00e411080d300ee04641cb80f902223aa415086d7043205641d087b7208a32a47fb9341039e03dc0c8818703360c9440c8a47016a14ac296833b0cda028a0cdc397074241149a080f70f6e32a401e82f503361c4438585e7023616943b28eb322264c120cdc3a10f6e32a48228ff70dae1c44385850b0a5a0cec33685e70b4a202c82541598e161c440888ea905420e5c1de828d14be0a3c527850b0a5a056485983ab03363ebc2d2845d0bc50a36385871102223aa410c86d7072e0ef41468117062e1f043ee884d02b205ac57f83cb0de242cc72b820f059a18fc2f6888703d24db41b28c6b089a3eba10cc3970e221c2c15789ef1652086458c42af8dae0e5c1d090451fee4d040c389e313ca142c1b7866d167d0a860888ea9072e1c2c388854705422c9c4f68b1704334b6c10c42a18542338c08b8a7c85430e5c17a85d70bce16948a6904b1d66218c06f8193260a411489393410f120cdc0e140f980ee00e408c839705ea1c2c388838f0442034c0548547072603e415083150f6a1edc80187bf18061f747fb934122920e9436e8b59229a303486d84c9055e2dda150cb47164e27b40b591930f1a21a496d914c81f301dc01c8119072e02a438587110a8e0e4c13a816506720bc45a283a1208a4d04436839705ea151c2f385ed0b4a1714805904b1d660a8407c43dd8f2613821d0c7110e16218c24143398dae0e5c378884d1096179c82290030b4a4d0483089ef02d62ca2178c2750a8e00e403b811902ca0bc436b83970e161c441c983390c8e0e841ee8483a5b641821eecb39008e2cf21d0c2f510c62194822879b06621c5c199433984ea151c01c8077023205941c98afc85e30e4c3228afc82cb0e5c17a87e5062a1ed43db87bf18061f7457f934107960a9407cc19101f2037c3c9813c8233046401c80770fc616941c9838f18162b8c852914c82330e3c1c981111d521b9203bc0390726088405480d300ee0e3c5ab40778e161c4403b83990fc616940b281190f4e28045cb816b05e21d0208cc39902ca175c0888ea90231059656889d902ea2b6208cc119022e2e1c0c385c682330bbc1cc89f910fa21ec50089f70da2418428581150232218c43288690f3e1edc822880f0f220c4c2bd90db07ba1f9a069c22101520e4c1c787110e16034c0b28b5b00ef01dc19c85e680ef044475480768673169456d8a03173205ac10f87b5101a300c2bf8d630cde2ed20b2c0d3007202a41c9816506ce25341cb83a1043e1ed4601833926810e860888ea916a10a3617a87b7208a0c549a0811102d63aa418b416581a60e3c60540d38e221c2c96d93310e221c2c06987f30bce170c32c8b6881a70e3c01c86ed002a175c05485470726034c1cd914d2096218c06f87b7208a059417a91931d6606442708775224e1d6c3c485710386086497c8b2482cb453443187b706ce1354836893481a7088401c838f01a60e641b3894e81a70e3c110803901520e4c069816506ce04c2069c0d3051a2b444ec8acf02d6142c2be88150efa1e34433858a851b0bbc14689f716fe05ac96482f18f9a1e343be886923fe15f2146c11706ce24520b2c38f04420e441de803901520e4c388870b04ea3e142e290b31ee60e845a788ab159627c45a581650a16120c3da87db05e20f2c0dc8e990bda12341468f811ef62d5423e90fa8907400c406871d0af619a45aa43a1807208840548393074227e44ec821f0f6a1eec3db9003101a1ddc3ee871d0e36436c36c89f70552142c2bd85330cd20f6c24e848287430e3c1108391077a02a47c285c521663dcc0b5836712a50df62e284a2867324b40b589b88533020414c433782d6331c08b8b26862f332408b8b28851f293c2b68a34848319dc585422186aa0a3c01c80a907261c443858357062e090419b85e70b4a24b44dc89a50442253219bc39316a109061c980a900720a3c1ab8317066e27343f185a5073224a41e0818704810cde1478039072602a41ab83170e221c2c96d8399066e1e9c4d1892b136e05ac2858ee10e810c5e37485130bb23aa4088812d01fa156c2d2831706721e9c4e6433987320cde4a5891302ea250218bc5d91d5204b418380fd168a1ba43f98ea90222144c388870b043e1ed4601892d137205ac98883950bda1ecc80e42f9803e04b2163cc070cee2f8a147c355051d0ab6013801d02690a566bc830c851f0e3c4b34285812a40b20bec4f3226d00e63828391071e00e4142828f055a1c2c3888393015205f475481110fe6176413a8295062a1ed43c58c0310ae0b1c17c8a2b186e235418b42f9862a1e2c42b87b5101a2a3c5168c3902d6179c2d2857d0d3e4212163cbd1151e2a52156c2eb05da0bbc76a8b48852b0e44388838f072600e40be8275052a2a541568bc90c8e19ec17c8bbc852b21b41c8838f0152) (ReplayFast.packedGroup 6 0xe4438587050e1e1c441c7839300b600e461b810118462f1450f80f924ce303c2b487a323b9028e01c839118a21c2c382870f0e220e441c7839300b6028c0808c26814700541c880f9071e1c2c0518569026e1b842ca81c502ca198c078416582d64be42ed92870f6904de2938039002a02a41c9839104ea2a54515816b033641d42148810814703e401c80a907260e3c1c882750a4e1c44051816506b204dc54a416582ca200c3c591c7043e25720b2d1c711f1028e29380a30fda05947c440a3940a028c0cc88cb11f1059608b8367123103e61c9839101f205941b3893682cb0e4c00a8165037a2cba080c2f703a20d643708ba302024ce40e741d19b522e8c0808143039f117c7d24165872627aa080c6e10a26040207cc39300722d0a02dc393007203e40b2805b07222bc400a81bd1661066e61e8c5482cb0e4401c80f902ca31420c6d06d03c209820b2c165002a00e405480f900b60e3c0c681bd17f1063610f87b5180605d40b581bd1a0d05d63a081bd1a69059600a803901f2016c3888111022e06f40accda919a104069b2855a80b700e402d892b01f31c2c1dd405b80720d9c53c403981f2056402d8101007207442b7816510ed0466289811882cb19143238165072231220b2c391008e310a08cc491037e4d8a07cc05b02020bbc01c80150152087c3da880d180603e40de81192106421434f815702d6358c2c0866f1a5d04660ac80f9037a0054388863f10da191432381190ada059468f8ccd137a49240ba4165808e348a08cc0a90072016c08080f9037a087c3da8c03002a3ac40ab816b039d03e602d80390202056400a811901f2420c535411980b600e4080821f0f16215c0ac84450ade0b2c37a908b023229d20acc05b020200e42a387110e1e1c1413a81d102b205940c681bd0336074e6db811a8337144c44289f503a6246a0c6c15903a206f401c805b03a2489c525415983a2016c01c839102b2489c6098c2700b600e4080821f0f6a300c054839105de1c443878705174636a44b0818d03e60b445118c33119e05ac4b88373072a066a0c6c21f0f761dc43da880d05de0e4436b8eb705a2288c6198c1902d606342ed84a10afd07ce5b3867b16b9074e9b1817509220f7c2a98fa482b302a41c881d100b6040401c871102b236dc6094159a44e087c3da8c03101a0bbc6118a1b02d605620e8c015072230ec02d80390202087c3da8c03002a02a453381cf02d634120e7c7411a65070e85f912f229d04061c7801517ee070c1c781010072016c0e7856b17cd073e1c791e9037a282a0e1c101071e016c01c8391244e2f020dfc3df1f4904061c8838f02022f320bac5131b521a3c1ef849082030e3c02d80390e221c3c38281bd020215bc50389611b6e282433d8a0e8203220428989171b5204840938491020221343db831505d60bb494689f10dd24d8c18683e51f4a35e408dc961226d040683d8a1480b700541c9838f0722016c0808ae1037a2b72080c393002a2cbc02d80a907260e4408081bd15d1040602d8393072200e40b581bd02360404573856b11f21fec83a410187220e4c02d8101023606f444f87110e1e1c142898da9092205d41ca819b159a0e8c579419b824e144c374830d07be1b0c2f5868e82eb0e441c9805b02ea2bca08dc1bd0b562bca080c05b002a0e4c1c88943037a24da069c56b11f1016e00a83930e22279c02d856f0ad6277c4f189611b6e066a02dc393002a279c1c789db072227742a3827500b627641cb82f51ffa1cfc4268857037e41143c88ff726820f2c15183dc80b70e4c1aa89128073016c08d80a9072600e408080d307822792080c3930236016c01c893c81a70e4c00a811b0072250c06986ed0722457c49b8101129900e61aa811b00720e4c4ec8391002a2b340de8ad2833727a433d89e082e7005c9a5415986ee0a242bf85ab1855046e08d80390722056408b89f306aa24620acc05b0722309c08dc11b022200e43888da9022e2e1408d81110e2236a408b8355134104e632990a0823b3bbc66e411b823604443888da9007204742b589f706aa247208ec01502221c446d4803913f629241aa91a48237034c1778015015209d408d811d111e29ac1cc86d10f2e41ec80385b505aa1f840c8884d10ae41142bb879106e2074433390db0546037c1bc411d81a602a400a811b020229ea08dc2ef1112222c52c8a5f07321e5c83d85af0fc206dc0df884d10ae03dc0b990450f22437c1b8936b21b504660238730820316ac3cb40f98c8e1914530804714c5034e08887111b52040201cc711022236a41c7839300721b92051c111140a2b7408b8da9178100e600a8391007204441c98711014636a45758c26814702a41c880390dae0e4c05180d3143e277428589b321021bcc0f486070bde2134511868b1bfe1502069c11715dd028e1c88039184e016e388937080730bd436b854704ea0e5c01c805b1ffa1cfc426884b10ae03d49829045101e1efc3c8876d0ee63fdc9a083310796343c863873700fa061c41c82ab03a6037c87f825d08fa15ec285931d1366047202dc111002a151c1c9871104ea36a417a86d7072e028c8229341032203dc7fb87b70dda061c600805b06661e6c3ef83cb01be0a8c16987ad0f561ebc3b490f10e5a20f430d81c30e7a278c08d803d1951016e0c380f700fa)) (q (ReplayFast.packedGroup 6 0x1234691471d8c8e109a346c6750d191b962b68cd48cdf02fc174451d805635e428e433d867a09422fec41704c3098426bccb11a89123e28f865283f310442ce9258813f135c04f85fd0822123c0fc84110ee117f60fc809f09ae18fc1a785d50e3a4b84972449795c62d1424b8aee8bab2bf43228b3a891f080c37242618c8a09821b7c469154109863ba8c8483f30dbc187809f09ae21b431f826103f2104410289cf1392271c4d58683091e270470485450a2e0aae28c873c840b10440398d93103907e6187836f04c20dbc94c82ab0c8a322c642868318e2027c26b886d0dca08140fc8ffb091e382463c42ab86de027c26b8d450556105c65842ab86de135c37282010d3d098604f84d70c7e1ba428982ab082236f42a286171c121b0c13085fd0cde4ba2155c09f09ae18fc15589c70c8a2622155d2e105550dbe04f84d70c7e17dc38e85d525c24b8a04fc34f09ae1da404f836f1676191457e8b3f0ee21df620782408ee32cfc23486548e2b2cfc32ac679150518ae08f8d7886df18fc2fb836f0bab195431f82230baa21b493283550e290dbe31592e285ab19fc65d409f85aa1da426b836f013e33643228c670efa047204fc09f19fa366c53d409f8ee2027c31f84d70efa1914550820106aa1db23bed337094d027e3228c71013e32123bac67718b9027e26b863f0cf2027c54b477199ee135c31f869f013f080404f854486df0b543b4836f199e338466e91d50ee10dbe16a84d70c7e1dd41b783550c8a1d94100876c8eeb35246a6864519163bcc33b847719750dbe3b48fff2546135c31f8cf71a5216b434f82010a8a0fc483242d58ed2135c36585f70446195402385d509b60d541b789ab139e24c4181835112ce25dc0e282d48ee3123c660476989ae1dc410087688ee748745fa477189ae0d5438e863f138e19143b6c9c9131219dc12689948ed30d543b2c9c90cf224c230dc61b16151d764ca867713911d6e59989a088f32c2c59f847916491d3e9168a728e7f321433c8a968e3b1b2c2fb8655086e1754959871c8e7b08140fc802a8e3b21b431f9101247e08140154717a09a129a38ac5f70dce1b2c31e843106dd1b9631f85448d6717e42fd84bc8d3f351433c8abe86df1b9c5e98de706de48a21e9c5f71d390f361e683d2859715bc1654699897a0842337cba30b32156c0d7927a8ccf294452446538dd24baa315c3df0c2d186e33b8b3e8557144c15545fd81fa04b402885fc84c318fc970886d0c2e1b042fd82608bfb21b431f85450bd210746bc45eb882e37dc9b745e38812185a2e3c86d0c7e170e2a284091b0917062fc810085ab41ec42b8791109a41141cc82d5259e436a24ec49d135116f633b89928b6b26ec2b5899e8b2f165c389415982b234022d7cc6f18ed16ae05d92788b531b3436387030a7d162e36686fd0a2a1b1a2c0c86d0c7e18f436085ff0bfa1174130457f8a2200aa237c41308de011429e457d9bae218a2bbc3f120ad15c62c6870d0d8d15a69478cca8aab0edc1dc80cc897b04ac25e45258b42148c29f8491080e1a3a291c5a10a2e3fec34784190a7914469af853e89f315b449c44298c8e10a2118c4cd0461139e33a8cdc89af0d5425240b7816e2e0226ac9c10aca26aa262c67519f112f6091802a89433fec38a449d8ac2267a24bc399200d123e2d6856520fd12365378cd5245a2cd2241c5c101e111f62cf85ec88f7061c77c44298cea321a213c3a518fd0fe6283932c87bb144c94643c19ff614fa1d5c18100550b9e16d8b4085bf0b9c16f43a58cea32121d0c33f2669039e07382e886ff0444005437998d20fe464043778102109c0158ffb06e7101c986408781b6021a1b8c37f21650dbe95b815286b3082414f433386660c821a0c3210d8a2bea19cc5991ba10cde87c874326310cce362847e8663158482b43258a2a11ea18bc4170b424382186c65d082216543848dfa85ef1b34955853909f10bc69278d4a85a31c1c38685e2859734c48f68cce855f005414f42ab9f4a3632150cd2519e6335c3ff8d42851f0e3c1c0428d8daa1a62144c51d23950986347849884bb148c290802a84433ba453b4219898613a20f9c5390a49078e2b389aa83c33ffc6988cfb0aba337a0e9c32904e20a9c25e87ac83a3186c96e80648323064c0c88f94839f476469641c58ac226820cdc4d7091d0666291810e831b067c1949135020d05d62a584e082cb02ec064850282b333a469341378d9a2832082cffd200a47ba080cfa5205d03e62e48e0281e3146c2ad40a99252045c4a440a3877a0c2c6f7406580620364032409181de140a02dc39f1a9d00ee704853d1b0200e628c812c802b00ec01c8a79002a00e4054803b014603e402d838f01222fe4388810119a203c4088815881e3341c0b5818d173e03c44e141019a0e05ac97c87b5180605d2078c1d3023100ee051803b037a0d9c4944091837a028a01dc0a9002a0e3c1c9805b014603e413a803b06ce26ba01dc70b0e0a1c3c388810100760d9c4b1403b80760d9c490403b80760d9c4ce403b82d6151c285811725f206cc3da87bb101a300c3b887771aae15f43a08d670a66131424f803b012216f440b874e814700541c88c3b01520e4407c805b00720e4c1c787110e1e1c1438580a3186e287c5e28101184603c461981e30ad20412078c0a30152) (q (ReplayFast.packedGroup 6 0x80432e8ebf0d9a167437583330816107430882110602162c0f986c7049e001a199c3931d82084c09583328cbb3afc97092490a8a107434c4637924648344b845c5887e0fa61f48490891b198424645c18bee170210cc0e30431153636d854c80af111402b4371834e0dc21f1c5c50bc902c632e80b083e70f8c0f946338b3618da2f1c5f90bc50a7628b8632838f1c1414f81c70539029e36d80a68fa30a9482442119d7e084202bc45700ad1f3677a8a3084273afc109426998c609a23e0c7930f671bb41b447af810a007c06080c31106274a333c6670ad61594522479386ba1e4a3d5c09322f11ea600e809500a648123b6c0ff01fa1db23d2c09504e70a7c14e82db04e51e4e3f887928f3f10342d084f31c1212cc28a904c8f273d5c55d44218d8e0f9429c842085971bb4165477d8ada26823b6d02f0b8a37ba372ccd50dca2cd234fd291137505f61008aa0807705f401d45f38e160a5a2eac677183d14ce0948ea8891b13cc3c9417d86ba05f2237cd410c8235221e2cd391a6e3504130c683020907e68b58b3e82fb098401d84a50c7e080c222876c807705f401d894882fb00ec0fc82610d2a2cfc0be863f0efa36020fcc26103f200ec1e241f9a2ba00ee24682610a6618fc0be859d08de07e401d840d226d14ce29982610baa129423b87648bab1d74299c48d04c217cc0be863f1b021a7c2ea853314ee1e7c2078ee88bab18fc130817d1b0217cc66c864119aa103c08e453385da0fc41308117262623643da87bb20061efc3bb85330a161e94207877b231a175432087a78cea35122eacd370baa150a3d2d21d0c8e2fd464d86771a251a7e31f826102fa360404f85f3176217ac2078efa8be709842f9883f0e7918162b08a528be7027c130869f149627fc53b8a6f0be618142198a548c0b158428486048f3710cc0e2469f84c210cc34f878f0cea33746cd8cf88ef71c842c4469f8dda1a7c3bd41c5838a26aa3c9c40f1b011cf60238aa0891b09840be848d0e7a1e4c4b0883f266e20823c9c48d04c21cf4208836f04c11cf624682610c7e1cf43c98ff904991e4e30d873d891a098439e84770f251cf639e811d0ad61e6a39ec09f0e7a429c08e87a3822e088239ecb7d0cee2ec2246d15d02fa0984246913712c210343d1809f0d3e1cf23d1c2610c7e360426a479f94e619045374793813e1e8a2f5c09f174a19045d6417d8f261e7c31f85eb0f2609843cf863f049a13cc0be809f1ff21e8e3d18cdd24a634b23d1c7a30cf227523d1cc7324aa19e408b856b214e2a223cfc17d15411cc63988b848f2705f455d473d8e7a1e4a3cdcca30cee34b23c9cb35174a429c89b811101651a7e04f869e8e7b348c2b28cf0891b1cf4246867519ba15ac696478f99aa1584678474f965e15ac58a4731a45a27fa1e9c6d50dae2e2a0bec17d0e9e098427983d3081a258431f87310f8a145c40e473180e611ca1e9c26108ee1cf41e987310c8212323c1c41108d11dc628b8e088e9f05f41309137203a11a2323c11d0ac2160664c867719f108761c78dee82fb05f41308647043a11ce20685a10f8a02cc6f985170a321f44902421d89da21b405987c50242145c02f86b710da1a3c10e903708e616020bec04704c205f41308433008e3ffc39ec09f0dda45743bd869f8c1219d44d98bb08c8f011c89b46458c1646e2201c53f08061a3a0accce502b10f4e1e98641165615ac58845fd803607dc9834207840e04940054569953e15a22eac39b23de1a0c3128aff167d171e66d856b1a550f4e5968b1284c309841e9835d13110f4e1e982610c8a0d744e3426187a618fc13085c7084e175410085fd0a89175639f85c787a619143238d3704c218fc34f82010a8a105c26b426187a618fc3a78783084e17546338201233615141f88a3307a61cf417684270ee215844c482610b8e31c43c4c1470b811e0e3a783d3013e18fc32386451a6e2cec5d68cd904020bb42b6854507e229cc3b8c11711b11d3e39f869f8c8a0f4c34f473d813e2dd2398ccd90e9e34a21e9c789008e109c1e986470f061e243b88567008e09d404f929f1a722e9447b88f519e2271475487f306ba1cf46a081110e620db459a8c43073641b468587b50f6e06cc0dc90030fba47bc706924d07951dc63c480470f12191c04f8d390e7a310c5d288f511ee09d43b88d408f132a8431f83d3157617dc97347838f06011c31f878307a617dc9738aa08f0f15bc4e0478588160bfc25e47838c8e348c3c18c43037a29ba3c1c6470e790f7636683dc8e6b010c12844298a2616841b9873487a710a40238c7307a615b439f43d387a607a4214809f1ff226cc9308bb087a70f4c214471d8a5e2c92214c429013e1bb421382f10c8e1c746a08ba511ee23d455d82750e7a310c3b8c39b020a1dc48df473d86c2271238ec6470ace15b465f46e5a45629ba214c6e508521c7439e8abb04ea027c37682f1174a23dc47a8ffd1096400c1ad8c43020a45343b8c6890ee11dd63238d408ee33ff442b8791020a132462f8197155d1cf639e871d13891da61f98caa8e7b1cf4214c4291a811cf639e86e58e3a1b94213473d957609d42a3871d06c21cf483d884d1096215c3db90030f7e1e44621914d020a132462f819701be0aa416987ad224e1da445188a1015d1da683692c118191cf604f8ba4891b) (ReplayFast.packedGroup 6 0x32f20cec2091d7e0c840ce86c32361069609c800b007645ec08481a480172a8409c800706821b5c01d80150baa1bc44268857208a1a2c3c8913706fe14cc75f82090ee6161c33b811d19362f8c17e8207001618ac8f0437f8dae00ec378884d0f6e04e41a083f90dae00ec378884d0f6e0dfc75443f98cee0fe4120437f822241b41204341868217521bdc6750f1d0b660948261882e4d5209cc261000e0b6409c837b06fe0c0458a8561163d0dfe120837b82720b6436b803b0de221343db800703ce07a41bf83ed06f612341ac93130ada28ca1bdc1e703d20dea1bfc6d700761bc442687b706fe19dc1fcc11d262628fa1bfc03b05b204e41bf86d70de221343db906d0222243c33b83c58b02159c62e437f8dae1bc442687b720da04440f381e906fe199c33b9313191e1594646437f8cee0dfc20890bb09310dfe1bf856f0ace325a1bfcc570aca316a1bdc3ed0dda10d463043599982159c633424d81ee0d1a09cc1390caa0b6409c824d008e00ec1ac8b1482730b6412681390076079c0f4837b18e64404915837e86f70dec915804706ff1b5c378884b100a214c3b78a550a9e29ca1bdc04707890d6636b86f110962014429876f163e153c59d424d85b2001c12683010481093616c86d700761bc442687b703ce41b40f4811116420d6412685f52202135a1acc6d7027200ec378884d0f6e41b408882d903ce07a459083418cee28fc0de8ca285b300ec16c834106b219d458e856116210d6636b86f1109a1edc33a916d262618121a0c2d90cea1b9216cc2d90cea457436b803b0de221343db906d022244dc67880b30ace109a16ccabb0cea0b6409c915d0b3a1b5c01d86f110961efc42687b705da079c836824d03d2044457d853d226e22d4336841906ca231c5fe406b871e4b34035868e85b304e48b981bd22e9093683683f9210104e6130917b00760b6409c804706fd04e636b86f110962014429876f109a1edc126813915dd0c2670c82f30a464dba16cc2d906fd0c0670c841726de49dc29142d9a2f608041f685d484c70e3c035426186ba001a126ca1d1436153c51241e590a61dac22d41a595de1b5c378884d0f6e28a409cd313184d042e3a5873705b101ae18482672086417c0064007939225643b286d7000e00ec09c839300d6098c104810b12ee1bc44268857208a1e442c381e5034a08463be8988834b06944b341e5800e1bb41bd867708ee2652085c2090dda260c33b8435021501ae09c83930dae00ec108826304123afc180865d068201ac095840b0d32092c3788359052e213442581e504a6099c82290030bca00242d2871b12f63fdc4b4421182720e4c36786ed049a082475f83010cba01ac205841d04221a6429d879304961c8c34985fd0e26028405f9366849b001c12682610cea480a130c9610b79093633a869e834b082475f839305fa002c33081a50eda466a09cc007007609341308139127a19dc33a84f9127611dc4a241398dae1bc442687b705da079c83681e90cea3b9c09c9313134104e63768e63123a04e429590a3124909862bb8677127611cc49c8567127e042413045778dae00ec2ce82ed210a0444754853d0cea15dc48784170cee263c2b3897c8aef26a42b38677130a11cc4c9424d8dda1b5c003803b0de221343db824d180226849898576849b09342d08eec8b7b19d42de45778ad6250a1b2cffb0d8a1bac133820f23ee0a3a126c24d128649d42b785131272124420882618cea2512126c6d70de221343db906d022214f46d4926f0cea104434f420383f615020fec11120da47020f9c4090b6105562fb863a800f001c4ac40cf96ae2eb45dc83991ce5001e4e486d7007615dc3c986ef1096215c8018791000e033c33c82611de5033e1bf800783e609342bb879300761b5c377884d0d16001c4bb80cf2336407c36183f102aa044429a89a0819f1b2c33080cf0d821aec36185f90b82055486c80c92075033e1018541078a223400a83f10a6a04440aa824b06b2013c9384007849a15dc44681f3002a00ec36b86ef10ae1e444259003109a411410186ed060201ac32e841d08164ad434c853b0496093c00380cf06b207f4391836504ce17942d285d50b0e453460545778eca00ec36b86ef109a1edc2bb80a920da2522054c0a9134115de01d86d7049a1bbc4bb81f3008e212c801884d0f6e07e433b906d022236fc4ca4261a29a04141308c5f0d0e1a240cb88fd11f62aba1e2cce104c233620fcc1f923de2d121bfc679152509363d98793078a45ea0f9c9c903e61e4c1bf824d16ea2e344aa85f5118616da0f9c37f03e62e345c289ff1b3624ca1bfc37f0ec9153e28486d70a9d0dfe3d987d90aee1f047fe88570f220e4c101884d208a161c34589ab1df20dfc4b347d98fb21eca2bbc1f3134109363d985771df608543308203049915de2bb86770cea19e44c789a908ee24ba2bbcffd109a1a2c0f987b31342129433085768fb31f043c983c58cea0f122bbc577203d1f065b586ed0f821e4c1b447c1985a07cc935803b0dde212c40288530ede25b44b985090a9f17d48518629064e153a375cffb0d67099c81b43338a0e14fa0f9c1f30f650c066d38e19066507ce0f983010406226c5508da706671acc5904301957607ce3768369094a1f0437681f30f3901ae1c98ec104261504361806a83e7))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa204cc50d26150226110810f0eb6088408786ed069e1b943a08aa1011200ec00a86f1109a069408e856b09ae186c429876f0d161edc39186cb039e02642d185c11ade1aec2a040998296005437486fd01e235bc2c2846907e2105422f907d013217a408880850d8606646bc41cf89ae0c0c6b585a30b2217bc0e78626821f0d3c01d8769058e08845508769042211a455086e51c220c0c37f803b069e08843b4821102621dcc00a86e90d96105404c8267139e101414486d1151e147c0a685ef10a6043c3b7820f0c52135a3b4c3550dc9170601d86d30de2213434587b7069e186c1f887a320f908861a7803b023a186c38c8220858f186c05482c72106273a14ac41d05290d069b1814b1f4a17041a046538a2636a428886528ebb3aa42ec85130ca7050c329812c8e830d4437247318cee353238ec71d16291c6608b88f31fc21bba372c00706c21d7234cc6990ade2bda0f1c1e313111b5e48f8a268d371c4414f46999636159c57c469183520332337c67f159119b662e856f1945197664d867f1561120e39084828a5f15b4297447d8176458a1f2c3e503b50cce72f8597066615ac66a4371a52611f2087c34d06e2043a31dd05f02fd076e0ed8bd88c57402c2f646059a4a29c40de8c448bfb29a4526855d14ad179602782728bbb136424245d1817201d2210c37d20150fce208918e86f30fcc1bc408b920e2254466889d11c6022c478431b8636108210bc02b042e03f42ad43efa40a012c8ac8097096602fc1f7435986b215842b68c7086b745642594333866619f42b58aa8869f0d3c1ad4397872e17445b2435f9bbe17747d28e5b1c35003682185d500190d76206932a86b70d7c1ad800706ba27322eac381034e410a2e3c1c5139913e627c892a8b7b157c52645979a460cce33e8ab484db09b41994587819648022bbcce123aa33721cbcbfb187e0e5c5d0454f817a02fc34d41d583aa2faa243c6dd0e32121c43241d583aa0e8c5a68bc287eb29b463a919c8133026414b43f387ea0fcc66b4535a6fe337a1f9c3f307ee32b21fac3f507ee324a12bc89d04ae23321bfc37f126111be2378d4e8a671d6c4e6452ba6f2273227cc9c3037a25e2178c67105e1123e4ca867b1389120e37e859688e71b0c3c2854088b7032c33740eb81d60a7a229c0c701760ba2213d1611a19103e21880cc87f319f45d243e380b63fba1d7ccb90cf634fa1c9c67d1a7d06c667381b10d22169c67f437f8cfa27121b6c1af0ab50d965d786f08683102c2a043338ed23352198c027091d0c86190855a85070cc41418459089a114c794433185060cc422784471e650cc679684551fc50c8606490d885fb17042a0428385060bf4224844b1e6d0bf679884511fd90b66818825b054a3f42165c5a109710a0e7f38fdf08ae3caa10ec053084908561418a80812313340484213899e179a104c4d923ad081e116925683fb07343e8849a834b47b40d241f98dd2052c24141a58596319a0cecd79156e3b5209cd2950bc904969178c1a823f159c4d440cf9c4e448c95640898da61b442e3400b8e82061c10f400780162ec4003835d00164984005811f03f2069409c803b011227fc5c28ad7024a2dd2044cefb107e103c2798baf027e0f8c3788089109a212c4ff8b8515ae2dac3bf9003022e359c84280cf02c60bac10e41258ada48aa08fc1fd03f206940058007007649841c98efb033a0a3408f81250de2084c42683f10d162e141988b8c83fb002c0fc89ff170a2e346cd8ad6824338645908da70242049c6bc4139801600ec003813903fa069493082d90dda0e4c0ce8111023e049410983f1081e2c3c37a884d0d1614d45c241fd80162e740058ad700161cc40fcc00b034a498400383090271069600582148273002c77d411597362e0a005c00706ba04e408a800b0dae00ec59f82ed034a079c378908503d221340888b210f6e31cc9898a76834b0454550413995760456003835d022a002c36b800700762cfc176813906120694842413980162cfc17681150dae00ec8428139034b29dc08b8cdc82732cfc69c803b03ce168417686d7210a0444378884d0c0e0ccc3d84115800e0d7436b803b0de221343db800b167e04e40d286d7022a00ec378884d0f6e002c59f906d0222167457d853d226e107453b803b03ce07a436b86f1109a1edc83682ed10961efc822890506ca0ebc603413982724c4c08e41a5801604e469681bd022904e60058a76822b312c005c007027206940fc81fd001604241ae803b18e61b5c378884d0f6e04549898654822b151c08a89ea83fb2aec0fcc00706ba00ec09c81a503fa002c08486d70de2212c80182090a8e045402381f8822b1b5c37888570f22212c3df9003109a1edc8369313022a224c53d8c5f23de303434482068413151c52586d70de2215c3c8884b0f7e400c42687b711ca338458a8c5f23de30343448113040f1a1c87f41fd8dae069401d86f11096400c426904503fa19d42a1820717f907f600381fd06ba1b5c01d86f1109a1edc8ba931322b907f6003835d001604e40d2803b000e07f48b6859f002a144c29f85110fe61ebc203836d061601aa0fec6d70de221343db916d0a26168429f81fd0dae1bc442687b70a26168429f811120da19d40de89e8840f3fdc33591ee834b001c1ae81a4833b0824190819d0d86) (ReplayFast.packedGroup 6 0x40d20dcc38f060606e4147826704ca4a4c0f987cd08360a120dcc30300762cfc2cd86fd0d960e541db885f239e4a4c2d285f71c4a07cc91191b104ba184c11241b395c606cc56b82f500762cfc5a28ec50746213415c9096836706cc59789eb037a2bbc1a9894883672cfc0908ae300761bd442689eb0caa1a2c822859b22ba1bf42ba86cb162a229445385d71d9a2bbc5a284970f2e0e6434386890cd606e40d9837508f64a0a0ccc20114fd04861798a7f03322cd4179812083330664179c2f322b9170e902809724220d6a179cb3f0caa22a41794591813e2b5a106c04b23f500a6014801d0419153634a8b428a83036c71180330ff1132e1cd9046821b043478340d1905a034215ec0bd057a132a0e0c0df038112be01a806687c7133454343c3938a19044e64103826204b40818490875b0d3c096408d8e8a1d4404642fd9bc6378438942298076079a090c2010249037604f90ae81430374050820108ee011c347854481431b2c016820101ba151405083c30f3a080406e85450d9600b4389859b10fe0f0c050822106ce0482110c355000d04861008591008e170c8cd8477095d02861c882e10141037623b8201008e00b4365865f0a820374090839122aa1c4c1e1813710fe02542cd8d7907c608844e64121808e150430885f908ee04842cd92ec8243011c2a086110bf211dc1d682fd040208a409080dd0a8217ec32f8477008e00b41e1887f0a9a12be11083e398c20f8a17ec6cb1ad6166c016838f078608041148121008e197c06e85410c221b0c23b84af05fa3182257c3e305fb0bf41aa814919850eb638892ec8453037432f89cc81bb15042fd84770402011c359801510fe03742a682290662001a114c5fb05c20eb490983d681bb08043598015005a04dc1e186cb0e26150430885fb0cbe11dc023834f04ea180c3729155075a12bc132824f06a208a41b08131188e02a47bc8f771e363e347c3844b01b91b963598015040221fc2a08477008e001c125829f012a0cc46bc46b3808e11dc2a085f9087d150623b8201008e00b4365854104960284347c015253112c68d48b4281431c4c258829e805b1aec37e8705008e08048cd86930a820284008802d04960a7a050c24b014119fe10082728cdf3b9c1bb89cc8cdb280408b8b868ccf006c9a64633813e0dda297c377174914362ba85ca81eb1434542408781ea021a28ec03b20110e96365851c842328cc3198667191208441a08c5d0cf619fc63f8201152d08463338c89074a319c08b852f0e320844854835516e914be333803b19110e961d28c7f11b61cfc179c2f30a5e4dba333c3671311192e32c8fa4840f17dc32886df040d18ce1a78afc8c531a2c3db835e8ba3005c2e8400b8f161e34005461b841609a2309c20b03f600aa2fec6670bf9183e15290bc8aa71c448ed42258dfe154c11286b28bcb01542f245d380aa10442e9442783620ddc0acc42702b233d22f7cbab0505174e0eb834f041917062359357253212ca2dbc3bd002116be3168e6e884f056421345a3804e135a18dc6cf06351106220843f017e192a21ac5a11539022621a80888b23105c2a24585964202222bed11b063115c601280190419095e12b890687c7172c1f1454f840614bc704454d9af2184c3d243e383620f8a101c5fb040514be3608a2f1ff5148e0a19028894316742508ffb08161242290c48b0a410aae18683ed05564dba290c5210b62166c962858c8a1b2aac08b89d689cb050c14e44e385c2397a1f1c69307c5135e4568423093112de2be8642892711ac25b84b8884b153c545435b8b420d6c16543ab8d9a1bf428a83ab084a487c2a9868e884b1b3437e85150756060418180ce882b005c011842525e10eae37e86cd0a2a18cc2a9868f07551016301918c8533021414c40398f8a00e405944039afe1f246d943f387e2183a1e8c5a10a46100a1bbc377000d0f16301854286ef19d41b089c881a727ac5928b15165e034c0c38ab286e70fdc29740a7a0061efc053436f844618021afc1170632183483e4341824a44da186c51706e502c6058830c858f1bf482680110dfe0aec1e88b708513012c1bb426f81c21392110c5f70f110816330820484271bf42b841cf8ada1c620d2d2cb0ba5066633d8b0a824b1cf4044411d8cde2a92078c2130bd9022604480f1023a0fcc0cc411d8112047407883f301121b941a087870cda19dc4c3411d81e20224372834f023a04940ccc3c50cee16042b38c84823b16746db811881e30224078841106dd03c608e834f0e8200ec04486cb0332073c65d84d7154232cc37687230dea212c80188530ede213482287b701e206942cc8d6a839f1bb439186f51096400c55084d7002a4c2465d81a5996a1a0c65193691935066608e86e50e8200ec37a88550f0202240cc83410cee1cc42c08c8509c634b20ccc67709250476044811d024b104485d8e08823b047465d811d069e1b94044811909ae32d42fa86830b0216dc62e411d8e620d3c37280890e8200ec37a884d1096201482287b702321b2c30d8677189629dc2c0800b180e153437f830306be344a087cceb0b5d03c6092811d01e2043c0cc826f001628e20cccbdb17be190a092cc1d147a06f465040f181e228dc0058b00823b19dc09241198b3a04643ae408984420224323410f8fa62c12078cbd70cee)) (q (ReplayFast.packedGroup 6 0x3e606780b70b4203ac1aa83dd1d5a0eb475440cf8e06144c21b843909220d5400a80cf10da1744448824b077d033e1a78b810dfa033c89f851301221c0c91b86bb01d61ba42d481f7042d033e28980910e0648dc1aa81811d5102461aa809112c202de016913681430d3c135409186a202447548357014216841a084f88143144c29f8091805a03ac37480150a261b3443f80a10122006c00e804b053e09cc0e392450c021f5c21c834d05c61552048c02d01d61ba428986cd01f23b540ce809103be0dba048c19d01f2028400a80b7019e04040758ed5005a180428986cd0c5e1fcc04882830421024604882508203028407580f91daa06742ff8100833b03ac07c86e90d9a2f2a07cc0a1019e144c07c40cf802a21fc01680eb0a263b241ef84d91f4a108c01c87010dfa0b1c5c08297058244fc0d783708073144c3668039019d0286050805305b103e63818490814300b41ab8deb01420a542d087a8814305341d6402d8f0600b41ab80150a26080407c841d0bb202846b7847f009607e2050c3570e12168405092f481f30054100887f01d600b476a85f90a2603e4198819c85b30d3c0c0c039025903ae3618181234603aa14ac341075d03ae17d8303060a0c1c0c091370b424bc40758429025a434a0c0c181060a0c1c16c80810056101c35f8295226d0b660c0830705f60b64754835502590b66182830705b244dc1828303002a19fa16cc51312c2168475680d283030c1418180150bc903ae00a8513012a06040288272816f010c0758074807300e40a686e9085e147c219855b06aa0c1c01382d9069e04c4366841125d206bc1a880b703b50b6601c8355069e04c4206841106820d5c1d7403986a200e416c814d060e1ba497442d986aa1ba41988019003e009c28f8025042e136418381af016e03e4252403986aa0d3c098853b0ca6440416c824900720abc55d42d9860e0d3c09886cd0ca60534374851f004e0d4400f8019004a085c26c8223069a06bc05b862f220209441738aba83b307640eb863b20a906fe45984d916f6195c3e34151837e4cec4248151257506fe2898dbb037e156a0a1c143026210f47d285130641054600c801d257205420f1d299050507162f78210821f078c0e2810f0d4e0c042c0410f8ace043c0f182110f3e44dc47082d91541078e175856119ba19d4175856103c60dec66942eb83c60dec67c41e386b2043c0e2848d0c8d043e7ff834f038a00ec19b8111021e078c59f8cf90aca1b54184908503d20bac17782dd06822fdc690830d1be601ac58441e38cea078c678856522e5078e0e2833702220d3c01d82dd03d20c2433c81e28613159436a857d165d078e2c083091559043e19b8111069e00ec08786990cea078c16e81e906321e2c42b86f10daa31c42b78cec866f0da41ba922501660cda1b4c37505ba0da41008a9a86eb15bc2b28c71016616021b4c0b304c20cde0878675066d078e108856f066d071626a89cf038a129416e81e900761bb4547884d0f6e078c487811106320d2e1a782b0866f490c108431f843e2fda18ec34f165d0bd64848bf682ff376419285a302fd00e6627804b026200e402142f3869e0da2172c09f0de1040e081853c85bb0fb409241c1832a070216cc4110a9d0ae622784ae8113440404442ab9c320aaa158c011168507962b181e4851f073416c4285863a11ca132cd091b51097601983370c1d09560f4811122021612050c20101420492120c09f151d05de0e78cce827310344b084f31c1216240bb851502724462030cf911f9e3cdc7b58fdd03160182113c09f0786351a112c495068107e68de872283e7079c4a441bb82061b0478041b98a2a163c19c923923f506ce1a8837683330ed42aa800682f70c7c89d414b8cda2b62090c6d9208d03e6365834a81a70c342bf40118e2a034c5a2803b151e212c801817b164a4da492d8b2f163e00540a5801081a72cfc334812080232d140bd851d072a004406984790241034e069915d0d9603e48078721092d052e2388121968a1b440698ae302f62c940908b1513d605ac6ab8811102a213c3c686f123261642069cb3f029604843a7803b0dea2134407868b02f6034c5a2414b80761bfc0908b1502f62c94285915d0d9622a40cc8007060619541c78b45151e21340568d970d162c7c2d286e9048225240a5902f209a2f2c95980f90c26479438e4199a2ba1b2c37f838b0e42403c120417ba2ba02f40cc812481f345740908b150ada1d3c2538210817b048458a80bd0ada1d3c2b0821112922c7c3bd81f9000d02f601d8b3f0b36457424a86cb02422c5445288a7115206cc4f581b9044e2cbc5a28ec5109619e48018a8304ba2b5c0dd8b1f017a05e407c40bd9e0a0e2c365859b044e02f40bd82851c06033417285a5012641cc14f83950c3506ee76288550f02212c80182550b5a425415883a7075248d42f081ba82f70e2c13283b3070902f62cd86cb1db2089c0bd8225017a032c13282dd0be6184c20481f30a4210ac281422582f609741c586cb0b36089c37e8225050a09a430983cf15aa0a5a142c59b081207cc2458521073a13d4620926884bb1b2c2cd82270dfa0c0c55c8e0f076205ec0bc8267044a09a41d284090a4108961058095237906e68ae81b3167e166c36586ed1152001c32a8d6b0e462d140dc81790772) (q (ReplayFast.packedGroup 6 0x31e087803b1e0d02ee06480bf019613c420785dd05a102961b08221014a1b2c38386c90b120eba052c0a505ce1b2c55d40a586aa02ec063836100e61114037870d0d5e08cc11e810715da06bc0d3858f014a06bc0d384451c0e360c7868e791ca238b406c91c9006607343a187450e961fac06b87290e8e0c9c196814f0d961b341bb83bd0ad207d41b5832b1d6d041e03786cb0d9a052408383770ad23b1c36586b10e1e1de40d283831b0639e470f83e71c0d041e0a4806f020d053e304864e820f1b3436586b10e1e1b2408392cb0352172c5dd85751ae23b3c70e8e4303a2182415041078d621c3c3648ecb1b0639e47288bbb006607341c180671c3e1d0c70390f9020d0526037870d0d961b2435785a5014a163c0bc800717763b3c72181058c121812052c6cb0d92109a037c06f08720294358870f020a21bc16f4105814a0d840378433020a4e4436486cd188e0632082c24900de1b24366843304224e440b28c471dee115c6bf40e7807e3702052c24b00de10cc0a4806f014a039c3568233135a251c34086c90d9604141bb8e5e820b1b2c36486cd1a7e0fd46218ba5020a3502052c4531bd21ab435480ef014a4af4174414981ce01bc125823d0492208c21b843304f210e4173939102ca052410886cb0d9a0a0c10e816081e31b243668c290736338a073c0e7029e01bc35486b10d5e088c1b6922881cf01bc35686a901ce030c065824b0579039e03786cd08660844073809f01e2251c0f1818d84963c1a078c70d0d961b3407788b7018a105427f40e780de0d54219870d0d961c1c36680e701e2179c2f680ef09fe105439c40e78d9213e2037c24b0d961b2407384e301ce01bc364869300b63c4a037c06f0d92039c6a382c7059a1b2c35486b10e1e1abc001846f031a08cc11e8823085e409414a82e70292156c96585c9227e2f3c73286251da50a563648d470d9611bc36c86cf0a9a2b1c14a86251c6e0ad60f68d3e852b39640f68294831b063416d82e300de0b1c35486b10d5e0ad4066814f0be2128c89f92de856b1b2c364842f0005063636586c901ce397a037c0e7058e1b2c36486af031a000c23782b510460df40378425056d01be17182db00dd0ade36786cb0d921534001870f158e0b3c15d82b724760e7c11e8e591da607b45ff42cf8e1a1c1c31542b58d92039c6a386cb031a11bc36c8003059a1ac4387939106aa26642178e2f09fa0e041cf8bcf208e31420c6c5470e1a1c3c38382b5046639f40e682cf06aa4e447838e2f007e3b3c17e818d02b6382a167c5470e1a1c3c38382b305fa00fc78342b38d9a1b3c098421586460dda073c6cb0d9e00ec3498f13059e085415b8e5505aa0b641bb83230cf619d459f81ed04660d441248e7d1b0e0acc85e87950ea21e846dc828701cd0b6669c86831a810b5636587a71a6d0b3e01d86931e2600ec74d866b0d9634e489e8376858f1b2c45a42b5847a3952149cefd1b0e0a4c10842958d961b246228ba70996350a149c5cf08963b8a13cc70f10fe37a2053c39b05da142418a87b50f76029c3bb853084ab079c12a90a881ab035413f82ce84e70ddc6914177965e05dc530426f8486093c2f4426b955219f466a41e38ada078a123c59f082a13cc43a4241869e004210bc377138907e633c8a7683bf04741b241c185ea2cba0aac195054e07043968154823b027c547811d25420b9208ec1df003e027c5478ac9023a027c5478e66823b077c08481df003e027c547811d013e2a3c16a41e38ade333a0efc2e50da6027c5478d49013e1bd45478ce10ada10cc645407980f212d20edc0790569076603c826e838f01e48f141b980f216e20d9c0792001067603c8e80830301e437d415780f21d8a0aac079048d054e03c9144829b01e439240af80f202ba041c4dd010501860408060826f475c0648152824b045c1494119956219f468541018402022207cc1170632055c88d409b813609f413f8e82813738ec13c8e3e811b1c1c38783d710450136026809a80cb023403240eb807646da067c9cd013e19ba05ec4cf0d2101fe1c5924680fb078c108407b882e151430b85e303720fba03cc0790cea240a03cc90301f201e41e3800700f620c4427810080f7033c07c8079078e001c03e88fd0dce01ec03f88f7122217dc120884d208a203c07586ff0606389405e88ed1aae160c472815511cd02f607c851b0b16239c44988e5069e366c05e407d80fe01f4339891080f303e403c8119151e244208cc03b01f10406120891080f3234c03c80f9036623da03cc34f109a1edc3bf835101f201ec03c88a7117232a483681e90222049459088931ace239207cc90d06ce21e2075c07b00fa23246e788d2819f19dc46f409b8952026a05bc31f165d028637f85b68123181433d87ce807300ac1859374805b0764015401f8a261ba4075802d01220d5400a801f00aa00e435d82d90b5100e600a80eb005a02441aa801f0dd2144c366843307c9007e5d18dbb0e063b5421980a0802b00541aa8091005a0d5c07586e90a261b341a8801f1daa0fac0ed401f869e0464122801f013e13e200fc243077d005604881ff044603ac06780b701f2007c08080390d9a1ba4075814d069a16841e687f3002a04dc1ab8722820303ac06786cd0dd202dc00a813701f2088c0a6834d0b420f341ab8ea90e45) (ReplayFast.packedGroup 6 0x35d46b88d7f067e06ac296803f0a6a151c31e8e1f0592357431581870bf901de2968ec68057003c04b811102c1003e36480290d9600ac116861d0d9e153404b80d1088a07a403780770106028c2ab854701763a846b88e651d8e3af46fc80db0af21ef42948193065a09643a182ed23ea003c87c87b50936188c39340bb8d9608b40b0805106aa0d84367806f0d621c3c366817b230a03cc2b88383032209d406380cf01ae37d46fe83c90175035e36486cb065217ac5dd40cf80de39846f680db04b1031e03780c6814718fc36786cd103a009c15680a2818f35b46b281d31ab1028e8cb81ad11fd020e04b8029005621b406880830e1a1ab435486b10e0e1b2435785e7266e084c01d869301ad020e38686cb0d521c1c357842b0ab6179c0ad81471bb6377402f85db0b2d01de014802b012e034403b81af010618fc366881d004e05ec47f4083812e00a4068842b0aae058402881af06aa0d84436870f010603fc051408390da1b2c02f8aba80ef025c36480290d9600ac43680d10e1a1aa438386cd0d5e179c03b842b0ab6051c0ad805f0666376a03bc09700520d5431f80d10d9a1b3c40e802727860ab40b0402b812e00a4436863f01a201bc38686ad0d521c1c36486cd085a10cc116863d018e056c0158d6d1d5e37d473080d921de01dc750402b812e0344014842d045a031c0ad86ad0d5218fc31e84330c4221b438687070d921b340158d7f010601de03b8134810735946ac806f0d521ac438787070d921b341a68d7107ae43cc19480ab184e15845b640778e1a1c1c16481af0c56020a015c09701a21114014842d045a031c0ad80510d5a1aa431f863d0866188443686b10e1e036c2bc87430e9643e439b80cf04ea01dc07e81d7051600ac1b0835501fe042c09e87e907064d6209ec70d0e0e1b2436681358bce0782085c4031b66062471440fd81b601bc387829b1d2639746f880e9093643bc0c9800f1d0e0964468854b1d2d01de13a8076819f1b2c36686cf0ae205ea063c6ad0d5218fc31e862100de35546e68dd31b8a340c3a1874521f21d448588dc9058601bc6e682750516000436b8c9d092a066c6ea40bb81b6042c6814097812e00a436686cf017604c46ed40bb8d961b2436686cf019d025e01480d10d961b24366852b0f362732014c0d1088a07a4037870d0e1e1c1c36486cd0d9e118c6ca8d871d6a3c1c01a802905fa4c643a19113012e08bc07e80ff1c1638c435581f31399025e1b0911321f2025c0378eb502b6382c1168e7d0f7a0c8c06d90ef1d9e064c15280590d9a02ec09e80f302f502ee2a3854b266e3c3477887e91aa63c4a04bc06f1d6a056c705822d1cfa1ef419180db21de3b3c15286ad0d52188431e825b001e1f0c1b0854b0fd23c32014c0d108c6361c0378eb501b6365401a8f07088a1b2c35686a90d9e00fc03185470e8643e404b8029045a207473e863d0c4242c41618e9a812f04d4068844508c6361c6ca803500de3ad406d8f0700c61d2439787450e561d4401f85470a5a133413a8097103a4cdc1ec8ef107f6327424a8db901d214042eb80c70ae5025e03784631e0e00fc2a38d950a5a04446c38eb501b600d42228621085a05243b3816100de3ad404b8e1f01750526387806f112203cc02f413581a2118c783803f0a8e1b2436685c6812f1b34191835306860cfc04b8c2707923992068c245042203440c68d8681a3034410880f788a20692068c245042235d40bc8edc814b015404ec6cb0d9a11744004097854a432c98c406f814a01bc04b82490422034404e84db23ae06946ba40d1812e052204ec249013a025c01d824b1b0d027604e80a500de1c342e080d0813b092c35686a9013a18f2068c097014a1b2c36486cd01a1027603780a5012e1c3436586c90d9a08d41158d8b1b0e358401d809d0926034620f83791ae9027601d809700de02942358d770d961b248348f151aea35a430586711a75025e052806f0e1a1ab435481a70b82025c119809c812f029410880f708a201bc235870d034e124c83484b310c2009c357809701a2133417386b1050e417c0c1829102ca1b3400e86cf026a0f642e086210e1e1c1c2d786391cfa0bf4718824d1d3503de052806f08d61c340d3849320d212cc43080270d5e025c06884cd05ce1ac4143905f03060a440b286cd003a1b3c09a83d90b8218840d48e8b1ba6388431c80f7068e39a204bc0a500de11ac38681a7092641a404b84b283530294386806f034e124c834846b1dae1b2c3648ee5035208dc78a8ee305e23a2a0d4c0a50e1a01bc0d385c10d5a1aa404e41a784961b2c36680a5083e063410841a5889a35fa04bc0a500de4d0c1088097031b03bc0bcc459089e3b8a077cedd08a23c1a04bc06f014a218400e80ef0e1a39ac04b849282cb00d40198e46829f11442248d7a8293092c1248d8681a301bc06280a5004610ea052c0a5010a1c3c35892cd10da020422286cb0d9208cc124824b047a39f46c38e9b1b72395443f825704fa034410a8896814b092c052410d8d9a1b3c05440a5814a092411e86c9088a01bc4e6810d1b0e041c06c91c90bae1d343ac8225068213cc2758efc821b1b244e686cb013e208c170837e820f1b24366810c8177061c71840a580de01cc05280bb09b21c3436486af0862134c26d858d018e035e0d8805b1e1d)))) (q (q (ReplayFast.packedGroup 6 0x392a013c6cb0d9a08440a784571db6200431c841f20d2015477f84951b5e004c725400f800a1b2c366800f0422053c6ba841f20d2200431c84951aa201546c58d6100270aa40e1400f9afe001438687070d921b3421985ed03c10016007800500a6004c01586cb0d92009a009c00500a6003c03786cb0d92004c71f8ea50c16009e01d8d3e8027001431f800f00de09440268445001e014c01380db000a018c3a5874700261884222864d0c92088c1bb4013809a11140078053004e001436586c90076004c154839320b9004e002803b0d92004c026886d001e1b34357805f057e3fd41aa85330842171a02fc6c90d9634fc037870f0d9e0a5c94b8dad1cb1004e0268445001e014c01380db000a018c3a587470e6e393c76e860b0026017c36586c91a7e4ebc04f8ff51d25017e22286210c91014e22e804d800a18fc007806f0422094402980f700be12b4026405f9aea116476e4053800a18fc007806f04a2133427f80e9009b01bc387829f0d9200ec30f8029158d00ae6b0860b1ae900a6037809b1b4a366413b8da08027001431f800f00bd001600980050d9613b489b4013800a004c2318f06802701340158005088a00a4007806f08c6117475a8e55004e036c03187430e8a444c87c87510b9a39f40098e9b0a8236b40298f130ce23bc2009c2c51caa01bc75a870f03ba0194074829f1b72384c00981891c610196042816915da0f547868e0b02ea38c2029c06f08c63ad490e9091092a42fc6dc404d80560014222800f00de1c3438787070c42118c22e8d951d6a009c06d80630e8a1cac026933708863bc400e83d900a60bf429683fb092a127c8a58db880a71b3436782ac809b0014222800f08ba009c015846300de3ad406d80630e8a1ca43a1911322ca188401485470e1a1c3c383803f05fa39540378eb5072a0cf41288ff5069211d474d81cb1c1609dc151910709c231ec0f8402b9b0e118c002c029001e01bc38686cb0e0e1b2402686650c42014c6b68d61005635d4266862d0c62362c6b285cd00ca07f43ca8d5104be0204074806d09fe35dc24a80051ad20b040b485e6805735846bf806f1ada1c34365870f0d9a107c2568495082a0a7c6a8802b217e13bc27b8753271a45bc06685cd058a3592029c00f042213340338e4f089e391c8eb809d0a8e014c07340678d961b24026806f0cca1884318862d099a00a4033807723ae0274834854700a600fc0418dcc80ef084401486cb0d92013433286210c5a18c4033844f011639a42e690f90e864dca033c4cd00b201bc7578f091cea036c154828f03fa1e548b78db304be03a4036906909fe3bac76e8495000a131c7498153031e38e2026cd87009a3c1a020c23b1b0d00a6020800f0d961b34266802908c608440338d611c9e113c72391d707be08742a380e680cf010400780290d96118c10886310c5a133431086cd00ce01dc27f841f01d201e4045c06f1ada113c752407784220104310806f00ee35b475c8e61089e40c475290f9095a1d0c5138da480ef125402082110c421c3436586cd00ee124c2a38437007e020c10e807980f2113c6b281fd1aa1020e6e281fd000101e673481fd1b5501de007821100da41a401380771cd2113c6b240778c421b34367805d039a126c3ca90f90e561d0c9b98d751ae235dc1ed818101e601dc2b6856707fe00fc1bb8d5506aa04ca03bc6c90d9a337c296855f1aaa2734055815b1ab1019e0378041001e00a4231862d0c6218846bf8eaf1d8e3c2473a805901b60a9c81881fd0f2a45bc8608db304be03a4036906907c63bac76e849507b6131c240819d02a601e42ba8f03031e38142ab91de80cb01bc387850309f61eac074802b1d5e39d40fe8db28057084436681e3153100a60378d871d6a39547678f0701b600cc02684450866018c3a4874b0e5a1cdc014810706c200aa014ce55006601bc75a80db088a018c3a4872d09e601bc75a8ecf0e1e1c1c1eb8028809b1334386870f0e0e08440bc91d7013a151c029803f05f90106026800f0082361c783901d02f21a4c0378d871d6a39547678f0d1e26036c01982a7034613240e3405f80de0942026c00f00de1c3436586b10e1e1b2436686af099e013405c80c101864bbc14c92cd030a091c1a0808a809b01bc0208eb51b0e003c72a80db203a3b8c013805f0e961cdc026825080bf018c15c80ee809b01bc75a8ecf07920a9c358870f228609c406a8e9b04ea36e415f85bb01d202f41c140418d961b2423186648057036c36586c90d9a1b3c0ca83c904e20724613856b0c0a07b4578402981b61b2c36486cd032a0f240e48c270bae15ac048402782ca35d40208d60801f0294014803b012e0d541b080270d921b3400780f1170d003e04b8027001e00ac1aa83610d921b343678f8902960e6c53e402b86aa0d8436486cd0d9e045c7c4814b07362d1a013c22d001e025c014886d0c7e0344222802b0106028c30e835500ee009c2a3842b0aae051c01f805f1e0639d40cb806f1d5e036c018805d00ce1d0c15280651d0a36cc0268eea804f207401393c280ef01dc75e40a380de1ab435484330c7a0d5470f80a31d423af47638e1d01b6061c10d40a39c3e111438686cb0e0e1b2436686cf03564f0c16481670ae218ac074827502164d4c2fe408390da18fc38686cb0d5a1aa438386c90d9a) (q (ReplayFast.packedGroup 6 0x84401386c90d9a00c40148001006a3664727818b0b7a00fa01ac0050056057c0138b370062084436486cd0d9e07b41aa8361162e27b457893531c2a003c01b400180de37046e6827f000100c610880050d961b2436686cf157a2aac07a83f72716374a015c041004f1b3434086cf004e16940158035235a2d440178030806f01bc76383c91d5d00d60188027000a01bc436809f00e22344039808c806300ac01385a50d021b2c1088031006a41fc3ba4035805608440188005049e3c1a018c567007d00ae002870d0e1e1c1c01582110062057c6ed856d006a093c17e40358d961b349044031800a01bc0218243044a01346e680011b8208e46e282a5038500ae017804d1bb61b2c366802b270618cc219849c80570134002870d0e1e1c1c01a4027800a009c232804d004e00c4366868100de1b3c015803700a63abc7818ef701c613048b38ccf165e045c4478a6b02aa401a029c6cd0a5a2b1201bc04d000a01cc6ed80050e1a1b2c38787070d9a16d4319803588ce0bf2015c6cd006a22fc66780370056374a026c0050d9a1b3c0af8130806f11840024035800a1b2c77b8edd22ce11b4783809f04e5009e01886cd000a1b2c10881e3004e00d49c58edc806b1b340f186cb0d9e3bdc8b38449199e0fdc0bb4027804e0012018c70d0e0e179a017c0730009009e076838c8027001436586cd2715003e2af803e800b01bc00280370c32004c013800f005e0a9401883c705ae1eb489991c88063009c002800f002600dc017803110460c8c12e803512ee0a9402c81d90792010406e89ce80831b244e6403586461b2472587bd048a380477e833f013e3b0c1e48c508063009c002800f002600dc01782a500de186402c835523661d2c899873705a6013401a87d500a600c4020405384ea0a940cb815309923bfc1408e4b058609ec747404180de186415291b30e961cdc02082d2806b01bc00280370c32009c0078013005e0a948d9874b0e6e0b4c1aa805903b21f5401a804d8d960fe201ac06f000a00dc30c8027001e004c01782a523661d2c39b82d3008200c636486cf056201bc00280370c32009c0078013005e0a948d9874b0e6e0b4c16b835504221b2c01881e903da094490d8d4080631b2436782b10d964a040f38d410c82014a017c06f0c3239c4018804d006a00bc7348d9d07c246cc73a8e6d0e9a177c25f8a90809b018c3a1874b0e9a444c39b87590faa45447328e79009a0d543f48e7f0552130c10c9121036e071a026c6c90d9e0ac4366882306460cfc6f68193047e05044e689a10276158436a80fb1d6d00c6108806f0e1e1c1c1e3836107ae22f401880630e961d3439b875905ae44848a880b51cfe39e427488d1103e175c21985aa806300c436686cf02623712020c6c90d960e4a01bc037000a35ec38686cb0e0e1b241aa83611afe17b43cc85df04e500de01b82b31aa900de01b8d750d921b346bf852d007e337c2a3810e806f00dc12286cb0d9203ac6c34037801e004c108806f08be0942019c5470b8d004e013800f00de1b2c3648445002635940198d75006e09446b086650c4207f48348d50806f111436586cd002600cc6ba83df246100ce00280131af6111c6bf4013800a004c019808f1ded00ce00984450d961b3420f8005001e39c4013870d07be41a49188bf11b5e392c31081fc80271114013800f0d961b342258457006639f4734841f20d200dc20084951b3a38dc0098e7e806700cc12280568067009c22a8445001e01bc36586c904a21994727862108aa112c22285cd0f2a1d4476e86cb0d9a107c24a90bf20d236ca013c033000a01bc6b6800f1cc21b34367813106aa04440378eab0c32009c3a4872d0e1a1b2c38386c906c2056c7578df50bda43bc0c9806910ba177c1e58ccf165e1f7431487b70c0a41b408a403380de373436486cd0d9e00cc258835506ee1b2c36486cd0d9e0ac466a811714dd00ce037810d1b9900ae2b0803e804f46cc03784551d5d003e00780050d961b24367802704763bf42a6803b009a0ad40378005001e1b2c364802704763bf4116870f00820a5c7fa8355044d009e0378027001e1c34358870f0e0e1b3c116823b005609d40198ff50b760c8c19e835506860e0c02f8eb51caa3b3c705827f033e36e4106808705f9017e36586c9044d00ce13a823b0d961b24019803b1cbd00ce0378eb51caa09dc74d402b847608b40378027001e1b2c364802b1fea0cf41aa8343044e01bc002861900b23ad472a8ecf1c1600cc153819f03723c4c34b82931de2111425f81c6805708ec116806f000a009c30c800f0e1e0a5c0208eb51caa3a6c01584450526377c7898e4d1de100ae11d806f001e1c3c1168297008200ac01340418d9200ec563402b80de3ad472a805f0d263c4a013c22d001e08ec6c3803b0d921b2c0378d6d000a35ec69f890b0d9e1534071870f1ac200ac94b81ed053e0a5c1f08ff51aee0cf41a184bf1ae23564153819f015d003e013800f000a010431886391dfa3c4c032822d1ca9019615486cb0d9a017c222844b1dc6107c8348495038636e202fc03305520a0482e4041801e0102013c00f00de18c475a400f845a01bc0078d6d000a3aac22b86211c7e18d43a582230e8e017a007c621001e0014013822300a71114029805f8c9a0ddc32440538ebe1d342bc404d845a) (ReplayFast.packedGroup 6 0xd84002800b005900961aa802480573bcc01d8a8f109a1edc6398241005607a418c8117006100ae01d8c73005609040448211039e00c60fc89d4805709ac0198031005500ce1208117001629ba018ca9d0dda0ccc1bf856d0422002c3bd8005005b0d545d2402ba3d20902012c1010049003631b800b8016180c89b400b801609041bb811d109a1a2c3db86030cea012c8c8400b80162b041bb800d080e010400f8033087d00362d08ac100160ddc00685a11582002c1c783771c22090408e884d005607a484e8111053a0ce488192050a320254016402b9582002c1c783771c220a7c14b809504ce3fec986400d80560c0c1c78e110dda00dc04a8093050e0e1c2ea8031064a12cc8818043001900de1659215097500c61818e0f247617549498722801700c433a824106ee04744268ac10016007c3148cdc801719d467c800b0063180c8c8400b86ee0474426868b0082084482c82410f6e19d466e800b022200c2005c2410cea0ddc08e884d0f6e002c018c21f180d002e1bb809f04820f1408e884d006e0ce41f8865b0c0e07ac0f78675008208443db81130daa212c801885715820c44393850f180e002c2028391006234b44808d5b036a190c0f2814d01c2076a01bc24106ee047442687b71096004c3ab8909009a181c01b404d809a0ddc560801f098901361bb811d109a004c345804104220dcc273404b86be3372020c04106aa0dda020c041000e0ddc08e884d048242743db83150d461a9435086750c1a0cec66e40438b6209a424481988083001c120830f015100fe2c68012807344a400940378daa026201ac7ab068100ce1ab86750c0646dc01a803319b900d63018e11236e047433a838f0606007c67c84ab0a8602b40098145075500ce33a8a77023a21343018629069e4572000c001046100c60008482805f0004317402b800235aa014c0010d8d001e1a78006802331ec5fb4007800e0d9c014400f8cc62072003c34f002200ac4b0879f001e0ddc1e98df3000e1a7c009840d0b42109c379884d101e00ba008c007081a168424881bb0165003e4e68007802200ac3cf803106ee10340598127001e0d6c23880070b42124428381111be6004c4b082ab084e15ec40887b9241d004601880b302520042018c2ab1cbe003e2d0840d25e20f4410180b3022204a40158961236e043c29790a70561001e6f9840d000e02cc0078e09061a04fc1318519006a0a22003cdf3005610342d092f1000e00c401982f301660f441318e5e80670d3c01940358256168497884bd04c6170a019c5a10062001c20680330166040c028804b237a397a019c5a1081a4bc46f980b307a2098c56140319be625842e5834f006210342344031907e16844b082050cc201ec18b40078002168401580311db2001a018c02b12c20a341bb85a1081a4bc46f980130e46043c01d86ef109a203c0188159005e02cc1e88263157500c66f98301069e09842d0840d25e2199c272920500960834185846900fd00be34f89bb0a0a137c25984711fe626a2015c355069e00a620685a1005200640814029869e02cc2d0840d025a012c1ae9215097100961008024804f009c010c2ab0041009e012817d0041009601082dd004200ec880802503be214c3b78577175e337466c85f50c4d00960109101007608442b6834f175e1bbc429876f0dda0ac438c8a7714e648bc53d402186ee00840028ba480430d8410b4013802634641b389b4802726d40098025023a008452e8027109a342c3148cc4804f009452e8021198a027c009802f245603e42b681e904221c5c1a04025805e00ac0098021198a00a452e922b0ada12341084021869e00bc0188377023a027c4268021068207a458187b7104e427418981110d460fcc2df4021804226d44778524804326d4013803106ee0c140108603004a0462013cbf3002600c41bb811d109a1edc48482ef0cea009c68d8c3510ae1e44426904521b6202c9584031869e2c9452e803100660ff4019802f0682082c0fd88ef094226d2019c65d060226d2018c119005626c4474812f0a4a0c1408e8857004e30cc0128bef0016346a012c525004a006c186806b04ce00e482f80b302fd00be6828a5d004e06f461a402786a20d8c0138d1900570ddc685402786c6009c68c4029868207a41148b94804f004c5ca8a5d00760bb412a81251989004e1a78b24801f04e405940058646001a001c7610eaa055c0d9805d065d0006001800500e61b343678131000a000c03986c90d9a00a401980050006003c222802900021c343878707007e37946e982430472093c6e08dc50c8a0bf2007c00508c2000e00080050d961ab435486c9001e000c002801309a200a4000870d0d5a1aa4387870705fa00fc2a3802726ad004e00080050d5a1aa40078027002500a60078001000a1b2c35686a90d9200a47838073047218f429540298002001436586ad0d521b2478380038006009e11c863c8027004c108870d0d961b2436680031bbe3b8c259826c801f093c00240018d92009c4e6802f000a1c343878707042200ac0af824f0002376c17e844d0026374a000c027270e00ac002802900de1c3c000829f06c208e412780e5112209d40ae8211004e1c3436587070d92003c7578e4f1e0e381473a81d31d8e23442f381048053090c0024001800a45f4002802b02be))) (q (ReplayFast.packedGroup 6 0xa4252802112b20124023820105da0e6c1f889c70e662724090803b090e0b344d58eed041e0abc23b873480070e6c83687b50f6e400c3df87dd23de453460683cb00ce132415481a101be000c3464001806e0024031800500ba0004006802308810006012800b00220024006800f0a7e001c24280c900a2002401b803f0062005c06486b90022003c2488001009e0e2401385d300c9001e0098037001200fc35c8031000e015c000847d009e2aea009c011001e14fc003800b01fe11f49a3400b801a004c99b800a80270024006805f003601f4004800d0bb90046004803700a5002600f8019004900060108001001200dc022806080130004008802d001200e47eb4001806e00bc00680110bae00b40008009002a14340098fd6800300cc00780110bae00b400684910d7a1b14015824f0a1a00d402c80410b4e3cd47f2804300023faa01ac0011fad0046008805b000b167400280688013008c0044011806a00442ce8004806b01a4008c00d19da004401a803988c6003c01b803f0d6e11742484035802200d401b802f807e00bc0124035801a00cc007801309221af43628000802700349a14005806a00dc00693430ee20012008c069063a01a45fb802d0a4e0c3c954804d00720044025816b02da05bc69985b300263f6c7ec88630f6e070405b803d21922172025cfb11f664c442d985490a961f2c8338ba08023003c0348037001a058c00881110aa214f429f805325ae117c064843a807301a401c804b02c604440084069806e4c02026c00d0a1a16941878d330db61c6c43187b7009a02da01bc03700bb001c02b913680233f5c0084037804a00dc01184a4806f00dc006805721424b8402e40678d06008c4e440658042007c729404f871e013a01ac0350bcd018e017803e80c3136402fc00f001a110c41983e8800b06fc002405d840e001200bc0170b0d016e00b839680b3005c0ea405781620012004c01700110156998800480a7497c002404f802e37ba024d1dd0009011634e8004807f165400240378df2001201ac71f000900ce37b800480631b8c002402f8dbe0012016c017077900a600b8976804f005c22d401b819202fc06584cf00350056006820900290096007800d25321712011c367000900861ab8004803f198c002401d8cbe001200dd12b0015005e1b18004801f16842ce801d001e005c54e400f800a1c24007801d0b42003400d801f01622a7200dc0050e12003c2ca85a10d6a09bc00e8a9c801f001433180050cbe003a00cc6590009003e21a800f0032145c006801a801f168429b8173267621240078334803b00142d08367003a197c247401d8b42001438485950d6a164c89b4019800a0034248930d0e120d3c1b385230032006c2ca86df006a313c2a9401b800a198c32c843e8033001412182450b2a1b7c01a4017800a02c427d400f800a003400e85110e12005c34e8413093201140074017800a1444384801d001a005c24c804510c210fc32c801e802f14442ce801b002e006401b84fb0a220154027869b00921c24006824b003f00142ca86df00f90056235800a80271b6c38d85a50b6600e2005c02b00250016010801f00160d2c029800506aa00c2002c005005a009c012804707361b74836802f1d750036006801500150036084800c803f0d84018400d801a00561b380151b521c24132927f0cb2008a00ac01f005200540198344802b0d9c014834f0dc200545d181430e120eea019c30d00660d9c1b1879c80671b84014871f2652192c3424029803e046a011d09b1b76007c370801502a1007e00f8033004636a41328dbb0e222da420e840b0c2a031495a40238066007c08480b10dc20d8c00a85130256048c01f855900520bfc1428023204100ce00f836701621b8400a81430cbe099200fc367021202c437091470ca217dc21b870104ca3c0430b85e906360be417b401586ae007c0848014803f007c019401586ae007c00a405380620c04006405181fe4d1a01fd21d0141004e009803e809b0444025c02b002614fa021c44b042101062b1821080271664009403b8aba12da01bc5a101a500d640e81c4802300445974005800a46a2019c005154500c600289cc805f001402d402d800a3142013c0051a9d00960028bb6804300145614015800a397a006c00525e9002e8db8005800a0034155800b1541003655d800b801605c41a0400b801a080400280070422008400a800b006a047c0ff81f7013e0c8c2d0834f045a08f412282431b622a341d0806107810036002802106aa00142d0802f005a009c01285ed001900be002830d0042001c00a8860805b00140108031044621cc0168419080e2adc3808027013e001c00a8211069e002c0198035023e00dc29c8a8d24520e54017802500160b3439d8970805f088c0178250806f00140108007002a21cc0168419080e2adc0188223006a009c08e884d208a16841a784d707821464375903704a604dc9148395129222bc4b34035800a0d540104033800a008401684190e1600d4003835500e900c600285a1000e008400a85c0805b00140108007002a168423584b3061a2182015c5150025009e1558004804b00140128351004d00960128005000e0404550402586c20092002c02d005600ec0808211000a09044d081cf125100b6002802580162712002c02b004a) (q (ReplayFast.packedGroup 1 0xa44ac89c5139e02a40014007a2ba001600e8023004200040028055135626844e78029069e25244ac80a9014d00163b28001138226844e7834f1292) (ReplayFast.packedGroup 0 0x34f000200140108023000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38201 : (runProg 6 (evenMask 217) (s38201,get4 s38201 0) p38201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),(R Z4964 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1738,(R Z5576 u127 127),Z1738,Z1738⟩,⟨(R Z2556 u117 117),Z6214,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4068 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5204 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5364,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u120 120),Z5817,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3195 126),Z6688,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4840 u12 12),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1495,Z5466,Z1495,Z1495⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6016 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z4984 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨Z2613,Z6262,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z4289,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1129,(R (R Z5265 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u54 Z1934 54),(R Z5734 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2941 57),Z6498,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,(R (R Z4744 u12 12) u78 78),Z470,Z470⟩,⟨Z1339,Z5388,Z1339,Z1339⟩,⟨(R u121 Z2126 121),(R Z5839 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3306 126),(R Z6802 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4865 u12 12) u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5493 u127 127),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6054,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R Z7268 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1009 84),(R Z5010 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5639 u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2668,Z6360,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),Z4380,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6580,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4791 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 Z1374 92),(R (R Z5414 u117 117) u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2186 u108 108),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R Z779 u12 12) 16),(R (R (R Z4886 u12 12) u56 56) u120 120),(R u16 (R Z779 u12 12) 16),(R u16 (R Z779 u12 12) 16)⟩,⟨(R Z1603 u127 127),Z5511,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2428,Z6114,Z2428,Z2428⟩,⟨Z3574,(R Z7628 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3881,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,(R Z5036 u78 78),Z1049,Z1049⟩,⟨(R u99 Z1848 99),Z5663,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u84 Z2708 84),Z6406,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4544 u56 56) u120 120),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u84 Z1219 84),Z5333,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6620,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4818 u12 12),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5434,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2245,Z5974,Z2245,Z2245⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z853 65),(R Z4941 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),(R Z5538 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6162,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7809,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3729,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,(R Z4968 u78 78),Z908,Z908⟩,⟨Z1744,(R (R Z5583 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u54 Z2573 54),Z6224,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z247,(R Z4089 u78 78),Z247,Z247⟩,⟨Z1107,(R (R Z5219 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1899,(R (R Z5705 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2840,Z6460,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4720 u117 117) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5369 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5822 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z6698 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z4846 u12 12) u56 56) u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1499,(R Z5472 u127 127),Z1499,Z1499⟩,⟨Z2334,Z6024,Z2334,Z2334⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1764,Z5615,Z1764,Z1764⟩,⟨(R Z2637 u35 35),(R Z6278 u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4304 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R Z5739 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6512,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z482,(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),Z482,Z482⟩,⟨Z1358,(R Z5396 u127 127),Z1358,Z1358⟩,⟨Z2138,(R (R Z5844 u56 56) u120 120),Z2138,Z2138⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),(R Z4870 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1572,(R Z5498 u127 127),Z1572,Z1572⟩,⟨Z2403,Z6068,Z2403,Z2403⟩,⟨Z3545,(R Z7328 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5014 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1830,(R (R Z5644 u56 56) u120 120),Z1830,Z1830⟩,⟨(R (R Z2689 u20 20) u56 56),Z6380,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4411 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z5767 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6588 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z526,(R (R (R Z4796 u12 12) u56 56) u120 120),Z526,Z526⟩,⟨Z1384,Z5418,Z1384,Z1384⟩,⟨Z2195,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2195,Z2195⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R Z783 u12 12) 16),(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),(R u16 (R Z783 u12 12) 16),(R u16 (R Z783 u12 12) 16)⟩,⟨(R u16 Z1614 16),Z5515,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2440,Z6122,Z2440,Z2440⟩,⟨Z3591,(R Z7701 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3886,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1060,(R Z5040 u78 78),Z1060,Z1060⟩,⟨Z1856,Z5670,Z1856,Z1856⟩,⟨(R u54 Z2722 54),Z6418,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4628,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),Z5344,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2055 u56 56),Z5796,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3060 121),Z6656,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z606,(R (R Z4825 u12 12) u127 127),Z606,Z606⟩,⟨(R u92 Z1443 92),(R Z5439 u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2253,Z5982,Z2253,Z2253⟩,⟨Z3415,(R Z7023 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z864,(R Z4946 u78 78),Z864,Z864⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5555 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2504 u80 80),Z6172,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3656,(R Z7838 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R (R Z4975 u78 78) u117 117),Z935,Z935⟩,⟨Z1752,Z5592,Z1752,Z1752⟩,⟨Z2589,Z6238,Z2589,Z2589⟩⟩,⟨⟨Z270,(R (R Z4108 u78 78) u117 117),Z270,Z270⟩,⟨Z1114,(R Z5243 u117 117),Z1114,Z1114⟩,⟨(R Z1921 u117 117),(R (R Z5714 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2850 u56 56),Z6476,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z440,(R (R (R Z4727 u56 56) u120 120) u127 127),Z440,Z440⟩,⟨Z1296,Z5376,Z1296,Z1296⟩,⟨(R u57 Z2100 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),Z6708,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4852 u12 12),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u126 Z1541 126),Z5483,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2345,Z6032,Z2345,Z2345⟩,⟨Z3495,(R Z7168 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1000 84),(R Z4996 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 Z1797 99),Z5625,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2649 99),Z6286,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z314 7),Z4320,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R (R Z5744 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2953 121),(R Z6520 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4781 u12 12) u56 56) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1363 u28 28),Z5401,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5850 u56 56) u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3323,(R Z6874 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z754 u80 80),(R Z4877 u12 12),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1580,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1580,Z1580⟩,⟨Z2411,Z6084,Z2411,Z2411⟩,⟨Z3550,(R Z7366 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R Z5022 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R (R Z5650 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2694,Z6390,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z335 7),(R Z4455 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5319,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6596,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4800 u12 12),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5424,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u99 Z2226 99),Z5954,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3373,Z6899,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z821 1),(R Z4923 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u92 Z1637 92),(R Z5520 u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2451 u127 127),Z6136,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3606,(R Z7729 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3996 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1074 u117 117),(R Z5045 u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1871,(R (R Z5677 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2735,Z6430,Z2735,Z2735⟩⟩,⟨⟨(R Z386 u80 80),Z4644,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),Z5350,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2061,(R (R Z5804 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6666,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4832 u12 12),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5444,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2265 u12 12),Z5994,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3427,Z7056,Z3427,Z3427⟩⟩,⟨⟨(R Z885 u20 20),(R Z4952 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R Z5562 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6186,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R Z7851 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z4980 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨(R Z2608 u118 118),Z6250,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4240 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1125 u118 118),Z5256,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1927 54),(R (R Z5722 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6484,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z460,(R (R Z4738 u12 12) u78 78),Z460,Z460⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5381 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6727 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4859 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,(R Z5487 u127 127),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z6046,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7211 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5005 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u99 Z1808 99),(R Z5631 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2658 99),Z6352,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4359 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5299 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u118 118),(R (R Z5750 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),Z6530,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4787 u12 12),Z493,Z493⟩,⟨(R u92 Z1369 92),(R Z5407 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2171,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2171,Z2171⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4882 u12 12) u127 127),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1591,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1591,Z1591⟩,⟨Z2423,Z6094,Z2423,Z2423⟩,⟨Z3566,(R Z7394 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z5029 u78 78),Z1038,Z1038⟩,⟨Z1838,Z5655,Z1838,Z1838⟩,⟨(R u84 Z2701 84),Z6398,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4468 u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5325,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5780 u56 56) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3029 57),Z6608,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z574,(R (R (R Z4810 u12 12) u56 56) u120 120),Z574,Z574⟩,⟨(R u92 Z1430 92),Z5429,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u99 Z2235 99),Z5962,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R Z4937 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨Z2459,Z6152,Z2459,Z2459⟩,⟨Z3613,Z7788,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4039 u12 12) u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1079,Z1079⟩,⟨Z1879,(R (R Z5690 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6438,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4684 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),Z5356,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2074,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R u92 Z3115 92),Z6678,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z641,(R Z4836 u12 12),Z641,Z641⟩,⟨Z1475,Z5457,Z1475,Z1475⟩,⟨Z2310,Z6008,Z2310,Z2310⟩,⟨Z3443,(R Z7103 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u84 Z894 84),(R Z4958 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6198,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z4965 u78 78) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1740,(R (R Z5578 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2560,Z6216,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4072 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5205 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1894,(R (R Z5699 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2836,Z6450,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5365,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),(R Z5819 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6690 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4842 u12 12),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1496,Z5467,Z1496,Z1496⟩,⟨(R Z2321 u61 61),Z6018,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,(R Z7141 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R Z4985 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1761,Z5609,Z1761,Z1761⟩,⟨Z2617,Z6264,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z304 7),Z4291,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,(R (R Z5735 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R (R Z4745 u12 12) u78 78),Z476,Z476⟩,⟨Z1341,(R Z5393 u117 117),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6825 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4866 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,(R Z5495 u117 117),Z1566,Z1566⟩,⟨(R Z2396 u78 78),Z6056,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3521,(R Z7279 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5011 u78 78) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5640 u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2669,Z6366,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z4392,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5308 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6582,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R Z4792 u12 12),Z519,Z519⟩,⟨(R u92 Z1375 92),(R (R Z5415 u56 56) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2187,(R Z5862 u127 127),Z2187,Z2187⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R Z780 u12 12) 16),(R Z4887 u12 12),(R u16 (R Z780 u12 12) 16),(R u16 (R Z780 u12 12) 16)⟩,⟨(R Z1604 u127 127),Z5512,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,Z6116,Z2432,Z2432⟩,⟨Z3575,(R Z7639 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3882,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1050,(R Z5037 u78 78),Z1050,Z1050⟩,⟨(R u99 Z1850 99),Z5665,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u84 Z2712 84),Z6408,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R Z5337 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,(R Z5788 u127 127),Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z6622,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,(R Z4819 u12 12),Z599,Z599⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5435,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2247,Z5976,Z2247,Z2247⟩,⟨Z3390,(R Z6978 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),(R Z4942 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5539 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u108 108),Z6164,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z4969 u78 78),Z909,Z909⟩,⟨Z1746,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1746,Z1746⟩,⟨Z2576,Z6226,Z2576,Z2576⟩⟩,⟨⟨Z267,(R Z4091 u78 78),Z267,Z267⟩,⟨Z1108,Z5222,Z1108,Z1108⟩,⟨Z1902,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1902,Z1902⟩,⟨Z2842,Z6462,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4721 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5370 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R (R Z5825 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z6700 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4847 u12 12),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u126 Z1530 126),Z5475,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6026,Z2336,Z2336⟩,⟨Z3472,(R Z7159 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3789,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z997 84),(R Z4989 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1793 99),(R Z5616 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u99 Z2642 99),(R Z6280 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z309 7),Z4313,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5275,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R (R Z5740 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6514,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,(R (R Z4749 u12 12) u78 78),Z486,Z486⟩,⟨Z1360,Z5397,Z1360,Z1360⟩,⟨Z2140,(R Z5846 u127 127),Z2140,Z2140⟩,⟨Z3320,(R Z6859 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4873 u12 12) u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5499 u117 117),Z1574,Z1574⟩,⟨Z2404,Z6070,Z2404,Z2404⟩,⟨Z3546,(R Z7339 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1831,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1831,Z1831⟩,⟨(R Z2690 u20 20),Z6382,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4412 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,Z5313,Z1177,Z1177⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6590,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z529,(R Z4797 u12 12),Z529,Z529⟩,⟨Z1387,Z5421,Z1387,Z1387⟩,⟨Z2196,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2196,Z2196⟩,⟨Z3357,Z6896,Z3357,Z3357⟩⟩,⟨⟨Z811,(R (R (R Z4900 u12 12) u117 117) u127 127),Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5517 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),Z6124,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3593,(R Z7708 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3958 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1070,(R (R Z5041 u78 78) u127 127),Z1070,Z1070⟩,⟨Z1857,(R Z5671 u127 127),Z1857,Z1857⟩,⟨(R u54 Z2723 54),Z6420,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4636 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5345,Z1235,Z1235⟩,⟨(R Z2056 u56 56),(R Z5798 u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z3069 u127 127),(R Z6658 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z609,(R Z4827 u12 12),Z609,Z609⟩,⟨Z1447,(R (R Z5440 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3422,(R Z7032 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z873,(R (R (R Z4949 u56 56) u78 78) u120 120),Z873,Z873⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5558 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6180,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3663,(R Z7843 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4976 u56 56) u78 78) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1753,(R (R Z5595 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2590,Z6240,Z2590,Z2590⟩⟩,⟨⟨Z289,(R (R (R Z4111 u56 56) u78 78) u120 120),Z289,Z289⟩,⟨Z1116,(R (R Z5244 u56 56) u120 120),Z1116,Z1116⟩,⟨(R Z1923 u117 117),Z5715,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6478 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4735 u12 12) u78 78),Z446,Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5377,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6710,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4853 u12 12),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u126 Z1544 126),(R Z5484 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2346,Z6036,Z2346,Z2346⟩,⟨Z3498,(R Z7169 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u99 Z1799 99),Z5626,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2651 99),Z6288,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4328,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5294 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u118 118),(R Z5746 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z490,(R Z4784 u12 12),Z490,Z490⟩,⟨(R Z1364 u28 28),Z5403,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,Z6876,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4879 u12 12) u117 117),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1581,(R Z5504 u117 117),Z1581,Z1581⟩,⟨Z2413,(R Z6086 u108 108),Z2413,Z2413⟩,⟨Z3551,Z7367,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5023 u78 78),Z1023,Z1023⟩,⟨Z1835,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1835,Z1835⟩,⟨Z2695,Z6392,Z2695,Z2695⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4459 u56 56) u120 120),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5320,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5775 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3020 57),Z6598,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u67 67),(R Z4805 u12 12),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u92 Z1426 92),Z5425,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u99 Z2230 99),Z5956,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4924 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u92 Z1639 92),(R Z5531 u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2452 u127 127),Z6138,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3609,(R Z7772 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4000 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1075 u117 117),(R (R (R Z5048 u56 56) u78 78) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1873,Z5678,Z1873,Z1873⟩,⟨(R Z2745 u61 61),Z6432,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z387,(R Z4648 u127 127),Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5351 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6668,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4833 u12 12),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2268 u12 12),Z5996,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3428,Z7059,Z3428,Z3428⟩⟩,⟨⟨(R Z887 u20 20),(R Z4953 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,(R (R Z5563 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z4981 u78 78),Z943,Z943⟩,⟨Z1757,Z5603,Z1757,Z1757⟩,⟨Z2610,Z6252,Z2610,Z2610⟩⟩,⟨⟨Z296,(R (R Z4244 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1126 u118 118),Z5261,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1928,(R (R Z5729 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2876 u120 120) u127 127),Z6486,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4739 u12 12) u78 78),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u92 Z1317 92),Z5383,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2121 121),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6744 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4860 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,Z5488,Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z6048,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z7223 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5006 u78 78),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5635 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6354,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4368 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u118 118),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4788 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 Z1370 92),(R (R Z5409 u56 56) u120 120),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2180,(R Z5858 u117 117),Z2180,Z2180⟩,⟨Z3333,Z6885,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z773 16),(R Z4883 u12 12),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1600,(R Z5508 u127 127),Z1600,Z1600⟩,⟨Z2425,Z6100,Z2425,Z2425⟩,⟨Z3569,(R Z7518 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R (R Z5032 u78 78) u117 117),Z1044,Z1044⟩,⟨(R Z1839 u35 35),Z5656,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u84 Z2702 84),Z6400,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4504 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z5326 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5782 u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3030 57),Z6610,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4812 u12 12) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5430 u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2238 u108 108),Z5964,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,(R Z6928 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z847 65),(R Z4938 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z5535,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2461 16),(R Z6154 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3614,(R Z7791 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4061 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1080 54),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1883,Z5691,Z1883,Z1883⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6440,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4697 u56 56) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),Z5357,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2077 u120 120),(R (R Z5814 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),Z6680,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z644,(R (R Z4837 u12 12) u127 127),Z644,Z644⟩,⟨Z1484,Z5459,Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),Z6010,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z7109,Z3445,Z3445⟩⟩,⟨⟨Z897,(R Z4959 u78 78),Z897,Z897⟩,⟨Z1734,(R Z5571 u127 127),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z4966 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,(R Z5580 u127 127),Z1741,Z1741⟩,⟨Z2563,(R Z6218 u108 108),Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4076 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,Z5206,Z1104,Z1104⟩,⟨Z1895,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1895,Z1895⟩,⟨Z2837,Z6452,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),(R (R Z5820 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3199 126),(R Z6692 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z651,(R Z4843 u12 12),Z651,Z651⟩,⟨Z1497,(R (R Z5470 u56 56) u120 120),Z1497,Z1497⟩,⟨Z2325,Z6020,Z2325,Z2325⟩,⟨Z3469,Z7142,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z4986 u78 78),Z958,Z958⟩,⟨Z1762,(R Z5613 u117 117),Z1762,Z1762⟩,⟨Z2620,Z6272,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4301 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5267 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z6502,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z480,(R (R Z4746 u12 12) u78 78),Z480,Z480⟩,⟨Z1353,(R (R Z5394 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2131,Z5841,Z2131,Z2131⟩,⟨Z3317,(R Z6835 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4867 u12 12) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1569,(R (R Z5496 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨Z3522,(R Z7288 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5012 u78 78),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,⟨Z2674,Z6368,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z326 71),(R Z4405 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z522,(R Z4793 u12 12),Z522,Z522⟩,⟨(R u92 Z1376 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2188 u108 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R Z781 u12 12) 16),(R (R (R Z4891 u12 12) u56 56) u120 120),(R u16 (R Z781 u12 12) 16),(R u16 (R Z781 u12 12) 16)⟩,⟨(R Z1605 u127 127),Z5513,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,Z6118,Z2434,Z2434⟩,⟨Z3579,(R Z7656 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3883,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,(R (R Z5038 u78 78) u117 117),Z1051,Z1051⟩,⟨(R u99 Z1851 99),Z5666,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2713 u120 120),Z6414,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4579 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5341,Z1222,Z1222⟩,⟨Z2052,Z5790,Z2052,Z2052⟩,⟨(R u121 Z3058 121),Z6626,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z603,(R (R Z4822 u12 12) u117 117),Z603,Z603⟩,⟨(R u92 Z1439 92),Z5436,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,⟨Z3412,(R Z6988 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z856 65),(R Z4944 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5541 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6166,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3633,(R Z7812 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z4971 u78 78),Z915,Z915⟩,⟨Z1749,(R Z5586 u127 127),Z1749,Z1749⟩,⟨(R u54 Z2579 54),Z6228,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z268,(R Z4092 u78 78),Z268,Z268⟩,⟨Z1110,Z5227,Z1110,Z1110⟩,⟨Z1919,Z5708,Z1919,Z1919⟩,⟨(R Z2848 u56 56),Z6472,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,(R Z5372 u127 127),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z5827 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z6702,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4849 u12 12),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R (R Z5478 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2342,Z6028,Z2342,Z2342⟩,⟨Z3489,(R Z7163 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z4990 u78 78) u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u99 Z1794 99),(R (R Z5622 u56 56) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2645 99),Z6282,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z310 7),Z4316,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R Z5282 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6516,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4750 u12 12) u78 78) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1361,Z5398,Z1361,Z1361⟩,⟨Z2151,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2151,Z2151⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),(R Z4874 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,(R (R Z5500 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2407,Z6080,Z2407,Z2407⟩,⟨Z3547,(R Z7349 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R Z5019 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1832,(R Z5648 u117 117),Z1832,Z1832⟩,⟨(R (R Z2691 u20 20) u56 56),Z6384,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4416,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1182,Z5314,Z1182,Z1182⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5769,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6592,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,(R (R Z4798 u12 12) u127 127),Z535,Z535⟩,⟨Z1393,Z5422,Z1393,Z1393⟩,⟨(R Z2210 u35 35),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3359,(R Z6897 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4901 u12 12) u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u92 Z1633 92),(R (R Z5518 u56 56) u120 120),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2449,Z6126,Z2449,Z2449⟩,⟨Z3595,(R Z7719 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z3976 u12 12) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1072 u117 117),(R Z5042 u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1860,Z5673,Z1860,Z1860⟩,⟨(R u54 Z2726 54),Z6426,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4639 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5348 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,(R (R Z5799 u56 56) u120 120),Z2057,Z2057⟩,⟨Z3071,(R Z6660 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z4828 u12 12),Z615,Z615⟩,⟨Z1461,Z5441,Z1461,Z1461⟩,⟨Z2256,Z5986,Z2256,Z2256⟩,⟨Z3424,(R Z7033 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z882,(R Z4950 u78 78),Z882,Z882⟩,⟨(R u65 Z1703 65),Z5559,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6182,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3665,(R Z7844 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z4978 u78 78) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,Z5598,Z1754,Z1754⟩,⟨Z2602,Z6244,Z2602,Z2602⟩⟩,⟨⟨Z292,(R Z4116 u78 78),Z292,Z292⟩,⟨Z1119,Z5245,Z1119,Z1119⟩,⟨Z1924,(R Z5716 u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6480 u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z450,(R (R Z4736 u12 12) u78 78),Z450,Z450⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5379 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5833 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,Z6712,Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z4856 u12 12) u56 56) u120 120),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1553,(R (R Z5485 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2347,Z6038,Z2347,Z2347⟩,⟨Z3500,Z7179,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R (R Z5001 u78 78) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1803 99),(R (R Z5629 u56 56) u120 120),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u99 Z2655 99),Z6292,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z316 7),Z4340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u118 118),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2955 121),Z6526,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4785 u12 12),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1366 u28 28),(R (R Z5405 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5852 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R Z6878 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z762 16),(R (R (R Z4880 u12 12) u56 56) u120 120),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1582,(R (R Z5505 u117 117) u127 127),Z1582,Z1582⟩,⟨Z2415,Z6090,Z2415,Z2415⟩,⟨Z3563,(R Z7384 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R (R (R Z5026 u56 56) u78 78) u120 120),Z1025,Z1025⟩,⟨Z1836,(R Z5652 u127 127),Z1836,Z1836⟩,⟨(R u84 Z2696 84),Z6394,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z337 7),Z4464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),(R Z5323 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2018 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z6600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4808 u12 12),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5427 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u99 Z2232 99),Z5958,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3376,(R Z6913 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1641,Z5532,Z1641,Z1641⟩,⟨(R Z2453 u127 127),Z6146,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3610,(R Z7783 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4024 u12 12),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1076,(R (R Z5050 u78 78) u127 127),Z1076,Z1076⟩,⟨Z1874,Z5687,Z1874,Z1874⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6434 u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4681 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5353,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2069,(R Z5806 u127 127),Z2069,Z2069⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6672,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,(R (R Z4834 u12 12) u117 117),Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5451 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨Z3430,(R Z7064 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z888 u20 20),(R Z4954 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1724,(R Z5565 u127 127),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6190,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z4982 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1758,(R Z5604 u117 117),Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z6258,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z297 u78 78),Z4248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1127 u118 118),Z5262,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1930 54),(R Z5731 u127 127),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6488,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4741 u12 12) u78 78),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1322,Z5384,Z1322,Z1322⟩,⟨(R u121 Z2123 121),(R Z5837 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6760 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4861 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1562,(R (R Z5491 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u126 Z2386 126),Z6050,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,(R Z7244 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5008 u78 78) u117 117),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5636,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2661,Z6356,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),Z4369,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5754,Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6570,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4789 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 Z1372 92),(R Z5411 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2183 u108 108),(R (R Z5859 u117 117) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3337,Z6887,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z774 16),(R Z4884 u12 12),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1601 u127 127),Z5509,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2426,Z6104,Z2426,Z2426⟩,⟨Z3570,(R Z7535 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1046,Z1046⟩,⟨(R u99 Z1845 99),(R (R Z5660 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2706,Z6402,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z341 7),Z4524,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5327,Z1210,Z1210⟩,⟨(R u71 Z2023 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z6614 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4813 u12 12),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5432,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2243,Z5966,Z2243,Z2243⟩,⟨Z3385,(R Z6955 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z4939 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1678 1),Z5536,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u16 Z2463 16),Z6158,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3615,(R Z7792 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4063 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R Z5056 u78 78) u127 127),Z1082,Z1082⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6442,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4699 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5360 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6682,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4838 u12 12),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R (R Z5461 u56 56) u120 120),Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),Z6012,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7114 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4962 u78 78) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R (R Z5574 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R Z4967 u78 78),Z907,Z907⟩,⟨Z1743,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1743,Z1743⟩,⟨(R u54 Z2567 54),Z6222,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5218 u117 117),Z1105,Z1105⟩,⟨Z1897,(R (R Z5704 u117 117) u127 127),Z1897,Z1897⟩,⟨Z2839,Z6458,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R Z4716 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z6694 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4845 u12 12) u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1498,Z5471,Z1498,Z1498⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨Z3470,(R Z7148 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z4987 u78 78) u117 117),Z961,Z961⟩,⟨Z1763,(R (R Z5614 u56 56) u120 120),Z1763,Z1763⟩,⟨(R Z2634 u35 35),Z6276,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4303 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5271,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1952,(R Z5737 u127 127),Z1952,Z1952⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6504,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z481,(R (R (R Z4747 u12 12) u78 78) u117 117),Z481,Z481⟩,⟨Z1355,Z5395,Z1355,Z1355⟩,⟨Z2136,(R Z5842 u127 127),Z2136,Z2136⟩,⟨Z3318,(R Z6852 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R Z4869 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1571,Z5497,Z1571,Z1571⟩,⟨Z2402,Z6060,Z2402,Z2402⟩,⟨Z3524,(R Z7316 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1012 84),(R Z5013 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1829,(R Z5642 u127 127),Z1829,Z1829⟩,⟨Z2680,Z6370,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5766,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R Z6586 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z523,(R (R Z4795 u12 12) u117 117),Z523,Z523⟩,⟨(R u92 Z1377 92),(R Z5417 u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2189,(R (R Z5866 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4895 u12 12) u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2438,Z6120,Z2438,Z2438⟩,⟨Z3589,(R Z7683 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3885,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1054,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1054,Z1054⟩,⟨(R u99 Z1854 99),(R (R Z5669 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u54 Z2720 54),Z6416,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4611 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z5342,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2053 u56 56),Z5794,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z605,(R (R (R Z4823 u12 12) u56 56) u120 120),Z605,Z605⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5437,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2250,Z5980,Z2250,Z2250⟩,⟨Z3413,(R Z7005 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z859,(R Z4945 u78 78),Z859,Z859⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5548 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6168,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3635,(R Z7813 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z4973 u78 78),Z917,Z917⟩,⟨Z1750,Z5590,Z1750,Z1750⟩,⟨(R Z2584 u58 58),Z6232,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z269,(R Z4093 u78 78),Z269,Z269⟩,⟨Z1113,(R Z5231 u117 117),Z1113,Z1113⟩,⟨(R Z1920 u117 117),Z5710,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2849 u56 56),Z6474,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z436,(R (R Z4724 u56 56) u120 120),Z436,Z436⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z5828 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),Z6706,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z705,(R Z4850 u12 12),Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5480 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨Z3491,Z7164,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),(R Z4995 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1796 99),(R Z5624 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2647 99),Z6284,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z313 7),Z4319,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1145 7),(R Z5288 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,(R Z5743 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2952 121),(R Z6518 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4775 u12 12),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1362 u28 28),(R (R Z5400 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5849 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3322,(R Z6870 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R Z4876 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,(R Z5502 u127 127),Z1579,Z1579⟩,⟨Z2409,Z6082,Z2409,Z2409⟩,⟨Z3548,Z7362,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5020 u78 78) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1833,(R (R Z5649 u117 117) u127 127),Z1833,Z1833⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6386 u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z334,Z4448,Z334,Z334⟩,⟨(R Z1203 u20 20),Z5317,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6594,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z538,(R Z4799 u12 12),Z538,Z538⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5423,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2213 u35 35),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1634,Z5519,Z1634,Z1634⟩,⟨(R Z2450 u127 127),Z6128,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3596,(R Z7728 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3984 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1073 u117 117),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1870 u108 108),(R Z5676 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u54 Z2729 54),Z6428,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4640 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5349 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨(R (R Z3092 u58 58) u64 64),Z6664,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z618,(R Z4830 u12 12),Z618,Z618⟩,⟨Z1464,(R Z5442 u127 127),Z1464,Z1464⟩,⟨Z2259,Z5988,Z2259,Z2259⟩,⟨Z3425,(R Z7049 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z884,(R (R Z4951 u78 78) u127 127),Z884,Z884⟩,⟨(R u65 Z1704 65),Z5560,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6184,Z2507,Z2507⟩,⟨Z3668,(R Z7850 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z4979 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1755,Z5601,Z1755,Z1755⟩,⟨(R Z2607 u118 118),Z6248,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1124 u118 118),(R (R Z5255 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1925,Z5718,Z1925,Z1925⟩,⟨(R (R Z2874 u117 117) u120 120),Z6482,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z459,(R (R Z4737 u12 12) u78 78),Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z5380,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6713,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4857 u12 12),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1554,Z5486,Z1554,Z1554⟩,⟨(R u126 Z2377 126),Z6040,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z7184 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),(R Z5003 u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1805 99),Z5630,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2656 99),Z6350,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u118 118),(R Z5748 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),Z6528,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4786 u12 12),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1368 92),Z5406,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2167,(R (R Z5854 u56 56) u120 120),Z2167,Z2167⟩,⟨Z3326,(R Z6879 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z768 16),(R Z4881 u12 12),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1590,(R (R Z5506 u56 56) u120 120),Z1590,Z1590⟩,⟨Z2418,Z6092,Z2418,Z2418⟩,⟨Z3564,(R Z7393 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨Z1032,(R Z5027 u78 78),Z1032,Z1032⟩,⟨Z1837,Z5654,Z1837,Z1837⟩,⟨Z2700,Z6396,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z338 7),(R Z4467 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5324 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6606,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4809 u12 12) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5428 u56 56) u120 120),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u99 Z2233 99),Z5960,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z843 65),(R Z4935 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1656 u80 80),Z5533,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨Z3611,(R Z7787 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4036 u12 12) u117 117),Z194,Z194⟩,⟨Z1077,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z1077,Z1077⟩,⟨Z1876,(R Z5689 u117 117),Z1876,Z1876⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6436 u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4683 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z5354,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2071,(R (R Z5808 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u92 Z3106 92),(R Z6674 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z625,(R (R (R Z4835 u12 12) u56 56) u120 120),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2308,Z6006,Z2308,Z2308⟩,⟨Z3441,(R Z7091 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u84 Z891 84),(R Z4956 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1726,(R (R Z5569 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6192,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z4983 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1759,(R (R Z5605 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2612 u118 118),Z6260,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R Z298 u78 78),Z4264,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1128 u118 118),(R Z5264 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,(R (R Z4742 u12 12) u78 78),Z469,Z469⟩,⟨(R u92 Z1328 92),(R (R Z5387 u56 56) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3302 126),(R Z6775 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4862 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1563,Z5492,Z1563,Z1563⟩,⟨(R u126 Z2388 126),Z6052,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z7261 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5637 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2666,Z6358,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),Z4371,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),Z6572,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4790 u12 12),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u92 Z1373 92),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2185 u108 108),(R (R Z5860 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z6888,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4885 u12 12) u117 117),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1602 u127 127),Z5510,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2427,Z6108,Z2427,Z2427⟩,⟨Z3572,(R Z7574 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1047,(R (R Z5035 u78 78) u127 127),Z1047,Z1047⟩,⟨(R u99 Z1847 99),Z5661,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u84 Z2707 84),Z6404,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4543 u56 56) u120 120),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u84 Z1213 84),Z5329,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R (R Z5786 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6618,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4816 u12 12),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5433,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2244,Z5968,Z2244,Z2244⟩,⟨Z3386,(R Z6967 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R Z4940 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5537,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u16 Z2472 16),Z6160,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3616,(R Z7808 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4064 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5197,Z1088,Z1088⟩,⟨Z1888,(R (R Z5695 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6446,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4700 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u120 120),(R Z5816 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6686,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4839 u12 12),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1487,Z5465,Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6014 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,(R Z7124 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1737,Z5575,Z1737,Z1737⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38201 ok38201)
