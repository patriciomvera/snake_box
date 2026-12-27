import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s32802 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 53330676293649) (lf 125356406571060) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144299327662) (lf 1103473178103300116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876195) (lf 8560289163674697580624) (lf 1876195) (lf 1876195))) (node (node (lf 1188963496839159814) (lf 13691617415) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15637815463) (lf 7822239241346715402292) (lf 15637815463) (lf 15637815463)) (node (lf 1468216364241534982) (lf 134704134553680) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15973564586)) (node (node (lf 3288473609) (lf 1035930175722176523) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 1116992771602710582) (lf 4362477615) (lf 4362477615)) (node (lf 14027448523) (lf 828747003226963980) (lf 14027448523) (lf 14027448523)) (lf 2105589)) (node (node (lf 18143619768341) (lf 126459138850827) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 136352864649336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 8191291202118238208026) (lf 6510256153) (lf 6510256153)) (lf 3195173))) (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 981886984891613242) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305118384) (lf 1103492969447112726) (lf 869299194305118384) (lf 869299194305118384)) (lf 1892455)) (node (node (lf 1269899) (lf 819754091852234763) (lf 1269899) (lf 1269899)) (node (lf 1044931881714614408) (lf 109963243405364) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 1103496271203270726) (lf 128107132035271) (lf 128107132035271)) (lf 7449747505)) (node (node (lf 10134659219) (lf 1008911876090232843) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1026937275755954234) (lf 12148170915) (lf 12148170915)) (node (lf 114912724066449) (lf 7453250294686092181516) (lf 114912724066449) (lf 114912724066449)) (lf 3162371)) (node (node (lf 828746454143238280) (lf 1008900884732313624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 1008922873220038740) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 122058139484192) (lf 120410684874907) (lf 120410684874907)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 126457260376166) (lf 12148121765) (lf 12148121765)) (node (lf 14161600707) (lf 1103473179177041956) (lf 14161600707) (lf 14161600707)) (lf 131407143526599)) (node (node (lf 253969) (lf 125356406300724) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 7822257256844736544822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 828744803935240200) (lf 113813212455107) (lf 113813212455107)) (lf 2023603)) (node (node (lf 10182836929063844724740) (lf 136352864723064) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 1117004870659801152) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 8560289126291302236172) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 10403094669) (lf 1026926278357811224) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 1035951068054077536) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 855785095410728998) (lf 1826911) (lf 1826911)) (lf 3244351))) (node (node (node (lf 13221798021) (lf 1008889885857349643) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 125358956707930) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 1103496269055787046) (lf 125907840344261) (lf 125907840344261)) (lf 128108608659657)) (node (node (lf 1302667) (lf 1008906381418037302) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 954875283403079734) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769924) (lf 666609712812425228) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712130791)) (node (node (lf 14295670933) (lf 1035944469373550603) (lf 14295670933) (lf 14295670933)) (node (lf 101717107957911) (lf 136353133691000) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 7010510428015306260502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326229)) (node (node (lf 4228128799) (lf 8265123213309972791320) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 1103492968507588616) (lf 1548461) (lf 1548461)) (node (lf 6510338081) (lf 8560289146082511536176) (lf 6510338081) (lf 6510338081)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 10625756967207516225552) (lf 864791195556511798) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 860289795624386718) (lf 1103489670777962516) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504007363)) (node (node (lf 13490004101) (lf 116559775957003) (lf 13490004101) (lf 13490004101)) (node (lf 12416589989) (lf 1026922981701926964) (lf 12416589989) (lf 12416589989)) (node (lf 12027736546106338197510) (lf 1103489673596534846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523735143)) (node (node (lf 5436219409) (lf 102263910547514) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 8265006138411358617658) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 8781343810401557757964) (lf 13893198023) (lf 13893198023)) (lf 2007229)) (node (node (lf 1677910025) (lf 15301927038) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 1117012568046501978) (lf 101717107974297) (lf 101717107974297)) (node (lf 189124053827608) (lf 855775192826560544) (lf 189124053827608) (lf 189124053827608)) (lf 3211559))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 109964049088576) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231119024) (lf 1103509462390210586) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 57731273252903)) (node (node (lf 1206973497100812292) (lf 109963243479092) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1400875) (lf 8265096207105371308084) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1103509465611436106) (lf 114912455598217) (lf 114912455598217)) (lf 7047094321)) (node (node (lf 10403111059) (lf 1035933474257109003) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1008908579568877626) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 8191147079233580695564) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3252619)) (node (node (lf 50031738740763) (lf 918833290231054360) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 9150621005030519259220) (lf 16711622809) (lf 16711622809)) (node (lf 990912328639266970) (lf 936853181466918944) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 94568201642008) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 119860459044954) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 1103489671851704356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351)) (node (node (lf 385035) (lf 98965107228724) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 900825490804703286) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 101164196823048) (lf 13758980291) (lf 13758980291)) (lf 1108019663920054450)) (node (node (lf 117108257235091) (lf 123158993305611) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 954868682575216704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 936830091722489876) (lf 14698569923) (lf 14698569923)) (lf 3260685)) (node (node (lf 14832328845) (lf 125357748584472) (lf 14832328845) (lf 14832328845)) (node (lf 855787295844155546) (lf 1117019159881777254) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 936849888703545382) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408193))) (node (node (node (lf 188423) (lf 1035911486239457304) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 125359359361120) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 134702523875376) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865)) (node (node (lf 1433735) (lf 1035927976698888203) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989720716) (lf 6493920523659648335884) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 1008926169741606919) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 1117009269243183188) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 7305766419586253045782) (lf 14161600663) (lf 14161600663)) (lf 3277079)) (node (node (lf 6375596059) (lf 8486511163792654336024) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 1103463281961631756) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 909835988728627270) (lf 123710025212113) (lf 123710025212113)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3162463) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 981884785868357686) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 1103509461987557396) (lf 175926223028256) (lf 175926223028256)) (lf 128108474425541)) (node (node (lf 13490135177) (lf 123156846174304) (lf 13490135177) (lf 13490135177)) (node (lf 15637880997) (lf 7822284277342989189172) (lf 15637880997) (lf 15637880997)) (node (lf 13893181639) (lf 1103509464806129726) (lf 13893181639) (lf 13893181639)) (lf 16040911055)) (node (node (lf 11879456905) (lf 112163072041024) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 1008916280176803898) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 1071933684510359564) (lf 16040714439) (lf 16040714439)) (lf 1720444884563640414)) (node (node (lf 2214797321) (lf 126452293746699) (lf 2214797321) (lf 2214797321)) (node (lf 136902151184567) (lf 123158993551456) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 999892582073188384) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 160531180961796) (lf 1008911881190768704) (lf 160531180961796) (lf 160531180961796)) (node (lf 5033730115) (lf 16443179040) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798886)) (node (node (lf 13758505101) (lf 112162266767412) (lf 13758505101) (lf 13758505101)) (node (lf 102816082665643) (lf 1026943872423166004) (lf 102816082665643) (lf 102816082665643)) (node (lf 936859236700815496) (lf 1103512764549021776) (lf 936859236700815496) (lf 936859236700815496)) (lf 679987)) (node (node (lf 14161240211) (lf 13691846667) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1116994970625966138) (lf 1482805) (lf 1482805)) (node (lf 1008921229187940496) (lf 7453340366678639755276) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3449251)) (node (node (lf 10671579283) (lf 7822239225953552613400) (lf 10671579283) (lf 10671579283)) (node (lf 1414164371814629418) (lf 1117018066544164954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 1071984262045827104) (lf 14832853197) (lf 14832853197)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 837753097467133963) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 136353133461624) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459212463387459588) (lf 1103503965503078436) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 9076870068535266394278)) (node (node (lf 647199) (lf 864791188308672523) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 1026926280371077174) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698504387) (lf 828753600028393480) (lf 14698504387) (lf 14698504387)) (lf 2007221)) (node (node (lf 10268876933) (lf 136353133158520) (lf 10268876933) (lf 10268876933)) (node (lf 1499191) (lf 1008911878103760960) (lf 1499191) (lf 1499191)) (node (lf 5704933397) (lf 8191120062033862934548) (lf 5704933397) (lf 5704933397)) (lf 3244303)) (node (node (lf 120956615032972) (lf 981896879154085912) (lf 120956615032972) (lf 120956615032972)) (node (lf 12685107381) (lf 134699301470216) (lf 12685107381) (lf 12685107381)) (node (lf 123710025195679) (lf 8781505954281794551846) (lf 123710025195679) (lf 123710025195679)) (lf 3547567))) (node (node (node (lf 1237127) (lf 98967590330420) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 136354744074360) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 1103492971191943216) (lf 125908377182341) (lf 125908377182341)) (lf 16712016073)) (node (node (lf 1695919) (lf 864793387331960843) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1026940574022451254) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 7305577262904345001996) (lf 6376005711) (lf 6376005711)) (lf 141303956300009)) (node (node (lf 10256632915856606773254) (lf 1035947767908483083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 125359359590496) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577519767) (lf 828753601236353050) (lf 16577519767) (lf 16577519767)) (lf 3195163)) (node (node (lf 10671579287) (lf 125354527146008) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 134702523580428) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668572) (lf 936859785516154954) (lf 140752589668572) (lf 140752589668572)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 100067101884470) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 1103478675795738646) (lf 141300197744825) (lf 141300197744825)) (lf 1099005867797004452)) (node (node (lf 221195) (lf 136350985551883) (lf 221195) (lf 221195)) (node (lf 15637815433) (lf 1008916279774150708) (lf 15637815433) (lf 15637815433)) (node (lf 8486430125394151096454) (lf 1103503967650562116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909393)) (node (node (lf 1204243) (lf 954868679756480523) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1008918479200059450) (lf 3959857203) (lf 3959857203)) (node (lf 114912858317001) (lf 8191102043237306908684) (lf 114912858317001) (lf 114912858317001)) (lf 17249018081)) (node (node (lf 101715094446217) (lf 109962706747416) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 136353133084792) (lf 12953526453) (lf 12953526453)) (node (lf 121510733373595) (lf 104465953177632) (lf 121510733373595) (lf 121510733373595)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 13691846828) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 134703730999328) (lf 13624713411) (lf 13624713411)) (lf 131407277777095)) (node (node (lf 112711552835717) (lf 981883680853491723) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 125356406194228) (lf 12550774955) (lf 12550774955)) (node (lf 1044949476249731208) (lf 6272523563778688778248) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2007251)) (node (node (lf 46732801122323) (lf 15302459527) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 1117002671636545600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704933395) (lf 8191264172823892541452) (lf 5704933395) (lf 5704933395)) (lf 3211529)) (node (node (lf 14698111123) (lf 8264979098121896673304) (lf 14698111123) (lf 14698111123)) (node (lf 11584834533905444192282) (lf 1035953273654001760) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843421) (lf 936849888569327652) (lf 1843421) (lf 1843421)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 109961364430872) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 125358554054740) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 134702523793446) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694)) (node (node (lf 1187975) (lf 954863185621057590) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1008916279908368438) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1044936277747367944) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 117108257235077) (lf 125358553751636) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578646) (lf 9150620994035402981440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 936831191234117654) (lf 121510330671253) (lf 121510330671253)) (lf 3178773)) (node (node (lf 120958896734348) (lf 8043735262827291246616) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559213) (lf 134702523547656) (lf 12953559213) (lf 12953559213)) (node (lf 14967070879) (lf 7674701312056231444522) (lf 14967070879) (lf 14967070879)) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 102266124582923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 136350985601144) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 134702926594110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040681643)) (node (node (lf 2214731789) (lf 954865384912748602) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1117018064128245814) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8559955859918876213260) (lf 7449731147) (lf 7449731147)) (lf 9445854497302812360888)) (node (node (lf 12282159251) (lf 1035951066443415563) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 136354744303736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254024700054) (lf 8191147086930162090010) (lf 135254024700054) (lf 135254024700054)) (lf 3211553)) (node (node (lf 14966579351) (lf 112162267037748) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 1103509461450686476) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 1071984267011932264) (lf 1859683) (lf 1859683)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 10625612834976808763408) (lf 1116991675178090548) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864796144299327646) (lf 1103478675661520916) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 8781650092559614853200) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731907717) (lf 13691617291) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 819754096684089396) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 134705074077790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15168258218)) (node (node (lf 5435957257) (lf 1116994971229945914) (lf 5435957257) (lf 5435957257)) (node (lf 1369129474381430800) (lf 900825491073138746) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027448519) (lf 7010456379322219577356) (lf 14027448519) (lf 14027448519)) (lf 2105565)) (node (node (lf 1677910037) (lf 136354743771256) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 125358554316884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 8781650062872800903194) (lf 8120868889) (lf 8120868889)) (lf 3227941))) (node (node (node (lf 1138823) (lf 3359091) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 1008908582655885370) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 1103496267982045206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 57731273482279)) (node (node (lf 1400971) (lf 837768490630152203) (lf 1400971) (lf 1400971)) (node (lf 1044936279761125512) (lf 125358017249332) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 1103503967784779846) (lf 114912455614601) (lf 114912455614601)) (lf 860241)) (node (node (lf 10403094675) (lf 1008911878976176192) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 954865384040333370) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 8191120057635816423436) (lf 123709085556881) (lf 123709085556881)) (lf 3187075)) (node (node (lf 101165338640520) (lf 125355869536280) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 1035953272848695380) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253867210) (lf 127555697704992) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 136352865026168) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 1103478676735262756) (lf 15235342531) (lf 15235342531)) (lf 131407143526567)) (node (node (lf 385041) (lf 1035926879402246196) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 8264979114614571089974) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410416455883) (lf 7010438362724686807048) (lf 120410416455883) (lf 120410416455883)) (lf 1859795)) (node (node (lf 10182981044251920580612) (lf 13422878846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 1026937276158607424) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794259) (lf 8781650055176219508748) (lf 1794259) (lf 1794259)) (lf 3178765)) (node (node (lf 12684845205) (lf 112163609051160) (lf 12684845205) (lf 12684845205)) (node (lf 102816351084699) (lf 1117019166726881382) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 882806693175001126) (lf 69825498701915) (lf 69825498701915)) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 125354527219736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1035947772606201946) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1103509463195516966) (lf 112713432342661) (lf 112713432342661)) (lf 15638257893)) (node (node (lf 1433739) (lf 125356540485686) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 981896881167351862) (lf 7449468971) (lf 7449468971)) (node (lf 936861435992506508) (lf 6051198665889813790732) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040055)) (node (node (lf 117110136283269) (lf 1117009264881107028) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 13691846782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 891813891356016662) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162391)) (node (node (lf 6375612447) (lf 1026940572009185304) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1103496267042521096) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 891817192172601406) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 87046201075363972919787536) (lf 109963377999926) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 1103490770289606676) (lf 1581121) (lf 1581121)) (lf 15504007331)) (node (node (lf 10268844169) (lf 116559776407636) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 8486340042399976734772) (lf 11879620745) (lf 11879620745)) (node (lf 113812943986883) (lf 1103490773108179006) (lf 113812943986883) (lf 113812943986883)) (lf 7449927759)) (node (node (lf 9731940489) (lf 109964048203783) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1026926280639512634) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 101164465258508) (lf 14966972619) (lf 14966972619)) (lf 1810621)) (node (node (lf 18143619751945) (lf 15301853195) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 119860458668122) (lf 136901614297269) (lf 136901614297269)) (node (lf 1794139) (lf 936839987327189024) (lf 1794139) (lf 1794139)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 112163072344128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620096901296) (lf 134701180551200) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 61029808365607)) (node (node (lf 1206973497100812292) (lf 109963243511860) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10994520702000933650442) (lf 1026937275353301044) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595131529) (lf 1103512764146368586) (lf 128106595131529) (lf 128106595131529)) (lf 974931)) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1117018064396681274) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 882806691430170636) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260675)) (node (node (lf 10404224882845061103626) (lf 7822230218754297856024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9150449853405433594008) (lf 1035944470984310868) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999919527894007962) (lf 999903577189629984) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 94568200732683) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 123158993928288) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 1103490771363348516) (lf 1613893) (lf 1613893)) (lf 131407143297191)) (node (node (lf 647179) (lf 98964502642699) (lf 647179) (lf 647179)) (node (lf 846773498580123812) (lf 918839889314185270) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698520779) (lf 855758700152094728) (lf 14698520779) (lf 14698520779)) (lf 2040053)) (node (node (lf 12147925139) (lf 15302492295) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8265123235300205346880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 12684796045) (lf 1035937875659374616) (lf 12684796045) (lf 12684796045)) (node (lf 846779546229620890) (lf 1103458883646619656) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357932668928030) (lf 999900283486847014) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440961))) (node (node (node (lf 319495) (lf 1035911484024225803) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 1117015864433901664) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 1103486374122078256) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899593)) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1026937275487518774) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 828743704692031500) (lf 1695823) (lf 1695823)) (lf 2023607)) (node (node (lf 10256524826167014998022) (lf 1008926169741606923) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802102669479) (lf 116561655349332) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 8781505945485701529622) (lf 16577716423) (lf 16577716423)) (lf 3293463)) (node (node (lf 4228112407) (lf 1008889887871205400) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956079) (lf 134699569905676) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345490641) (lf 936857586492899398) (lf 141302345490641) (lf 141302345490641)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 1008906383632629814) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 1103512760522489876) (lf 106115691421881) (lf 106115691421881)) (lf 125909316706469)) (node (node (lf 7379382255801213173892) (lf 15302230027) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637717129) (lf 1026926280236859444) (lf 15637717129) (lf 15637717129)) (node (lf 15503794375) (lf 1103512763341062206) (lf 15503794375) (lf 15503794375)) (lf 16040911023)) (node (node (lf 14026940553) (lf 112163071459339) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 125357748863034) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 6272631652368769122316) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640382)) (node (node (lf 84122774184073) (lf 136348502573176) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 126459139686502) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224209946) (lf 936845484885409824) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 1315079680977813508) (lf 125357211877440) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5033746499) (lf 134702925594656) (lf 5033746499) (lf 5033746499)) (lf 131407277777123)) (node (node (lf 112711552868493) (lf 954862086109429812) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 9150593965840568942644) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 1103509466953613406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1666396739890462770)) (node (node (lf 7748434236364146507923) (lf 116561655423060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 112163609378880) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 7674701295563557027852) (lf 1728595) (lf 1728595)) (lf 3547567)) (node (node (lf 12550660251) (lf 8264961083723387158552) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814629402) (lf 125358956331098) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810651) (lf 828753601907441700) (lf 1810651) (lf 1810651)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 864774695634010119) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 13691617406) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 1103509463061299236) (lf 112713432342723) (lf 112713432342723)) (lf 8781695141208057757862)) (node (node (lf 647215) (lf 109963377696822) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 9150449851752004452406) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 855785093397463048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543)) (node (node (lf 12147957909) (lf 136353133035531) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 1035953271506518080) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 891813891221798932) (lf 5704818709) (lf 5704818709)) (lf 3260687)) (node (node (lf 120958896783508) (lf 125358017019928) (lf 120958896783508) (lf 120958896783508)) (node (lf 12685107373) (lf 1103472077786349576) (lf 12685107373) (lf 12685107373)) (node (lf 15101321423) (lf 909828291207708714) (lf 15101321423) (lf 15101321423)) (lf 3178821))) (node (node (node (lf 1368199) (lf 98967589650443) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 15302230142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 1103496269726875696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1117020816129425608)) (node (node (lf 7600842271574581133446) (lf 864793392365174842) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1026943872557383734) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (lf 141303956299961)) (node (node (lf 10268893331) (lf 119855223881739) (lf 10268893331) (lf 10268893331)) (node (lf 105015642742935) (lf 1117015866312949856) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830104774) (lf 7453250302382673575962) (lf 135254830104774) (lf 135254830104774)) (lf 3244315)) (node (node (lf 12819095707) (lf 1116976278928293912) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 1103486371706159116) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942032) (lf 999913478834339920) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 864793394579767354) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 134702523662358) (lf 141300197744817) (lf 141300197744817)) (lf 9003056068993060733092)) (node (node (lf 352267) (lf 136350985707640) (lf 352267) (lf 352267)) (node (lf 15637880969) (lf 125357748813876) (lf 15637880969) (lf 15637880969)) (node (lf 114912455614661) (lf 1103509465208782916) (lf 114912455614661) (lf 114912455614661)) (lf 909361)) (node (node (lf 1543675923) (lf 954868683447631936) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 125358017298490) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 828755799320117260) (lf 123709085573325) (lf 123709085573325)) (lf 17249018049)) (node (node (lf 828746454143238280) (lf 112161730002968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 1026943874570649684) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066955) (lf 108863999754272) (lf 122610245066955) (lf 122610245066955)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 116561655726164) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 134704133701664) (lf 14161584323) (lf 14161584323)) (lf 131407277777063)) (node (node (lf 13758734477) (lf 1008905281906409524) (lf 13758734477) (lf 13758734477)) (node (lf 11745452195) (lf 9150620987438333214772) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 828739306377019400) (lf 1663051) (lf 1663051)) (lf 2007219)) (node (node (lf 29138736029701) (lf 15302459531) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 109964048711744) (lf 169328347742228) (lf 169328347742228)) (node (lf 1745107) (lf 8560199054298754662412) (lf 1745107) (lf 1745107)) (lf 3227913)) (node (node (lf 14698373275) (lf 1026922979822878744) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559979) (lf 1117018066946818144) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 1044936279626416164) (lf 14832804045) (lf 14832804045)) (lf 3440955))) (node (node (node (lf 13221601413) (lf 112160387686424) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1117009267364134996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 1103486373450989606) (lf 125907840311491) (lf 125907840311491)) (lf 1908841)) (node (node (lf 1302673) (lf 954863182198259723) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 125357748830262) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 1071957875511640072) (lf 121510062301381) (lf 121510062301381)) (lf 8523800679)) (node (node (lf 117110136316053) (lf 125358553333771) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512780695877238806) (lf 1116998269160849472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 999881586956828694) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195157)) (node (node (lf 1302559) (lf 1026937273474252824) (lf 1302559) (lf 1302559)) (node (lf 1581245) (lf 1103486371437723656) (lf 1581245) (lf 1581245)) (node (lf 1008928926708908190) (lf 8191210146121038413866) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342661))) (node (node (node (lf 9739988966106397196292) (lf 105564659515403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 6863008549512073887796) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172895966150788) (lf 134703329247300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15235375275)) (node (node (lf 3288473613) (lf 981886979388424203) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 125356540411958) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8781316788803793485836) (lf 6375989319) (lf 6375989319)) (lf 1153058410315284664)) (node (node (lf 12282224791) (lf 1117015861950873696) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 15302459518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830006422) (lf 891813891624452122) (lf 135254830006422) (lf 135254830006422)) (lf 3244321)) (node (node (lf 14966841503) (lf 954862088592457780) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 1103464382010146836) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024067) (lf 8781541996272953114686) (lf 6913024067) (lf 6913024067)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 98967590256692) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 864796144299262110) (lf 134702523645972) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789603)) (node (node (lf 10268778629) (lf 13691617419) (lf 10268778629) (lf 10268778629)) (node (lf 15637880999) (lf 7084387492795500675124) (lf 15637880999) (lf 15637880999)) (node (lf 1468229558381068294) (lf 134705745166440) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 130857051963562)) (node (node (lf 3288604689) (lf 1116994971498381370) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 918839889582620730) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 7453178237092054122508) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 18143619768329) (lf 136354743648267) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 116561923784788) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967193) (lf 855774093314916384) (lf 8120967193) (lf 8120967193)) (lf 3309861))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 1035930180420157498) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151800) (lf 1103509462121775126) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 61029942616135)) (node (node (lf 1663115) (lf 837768496066019380) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230536) (lf 1117004869854494772) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147913) (lf 1103509465343000646) (lf 128106595147913) (lf 128106595147913)) (lf 860209)) (node (node (lf 12013707411) (lf 125357211574336) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1026940574290886714) (lf 12550856883) (lf 12550856883)) (node (lf 123709085524113) (lf 8560054939110678544396) (lf 123709085524113) (lf 123709085524113)) (lf 3195139)) (node (node (lf 101165338624136) (lf 1116987275789402136) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711688377) (lf 1117018066141511764) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 130854232637472) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 13423181950) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (lf 127008828350631)) (node (node (lf 647185) (lf 1035926877187244043) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1026922981836144694) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893214411) (lf 8559964864919107715080) (lf 13893214411) (lf 13893214411)) (lf 1859763)) (node (node (lf 10268876947) (lf 13422805003) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 8486457142587358347328) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 828744804740546580) (lf 1728707) (lf 1728707)) (lf 3195149)) (node (node (lf 14832328853) (lf 954873082366558232) (lf 14832328853) (lf 14832328853)) (node (lf 855787295844221098) (lf 126459139047526) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701855) (lf 891813892429758502) (lf 69825498701855) (lf 69825498701855)) (lf 3350935))) (node (node (node (lf 1105927) (lf 125354526310411) (lf 1105927) (lf 1105927)) (node (lf 11745419427) (lf 1117012565899018330) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 134702523826218) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915977)) (node (node (lf 1695883) (lf 125356539822091) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 125358017265718) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769868) (lf 6124985642184786214924) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712130743)) (node (node (lf 7822230218758660702340) (lf 116557293273172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 1008922878186094676) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 909828289865531414) (lf 14967005383) (lf 14967005383)) (lf 3211543)) (node (node (lf 2080595991) (lf 8486484142194890063896) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 1103509461182251016) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510223393) (lf 909831590682116158) (lf 6510223393) (lf 6510223393)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 10625756967207516176400) (lf 112162401255478) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 35738356162593) (lf 1103496267847827476) (lf 35738356162593) (lf 35738356162593)) (lf 1859779)) (node (node (lf 110511187435657) (lf 119858310889483) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637815461) (lf 837768495193604148) (lf 15637815461) (lf 15637815461)) (node (lf 13490512067) (lf 1103492972131467326) (lf 13490512067) (lf 13490512067)) (lf 7449927727)) (node (node (lf 11879456909) (lf 109964048785472) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 9150449853951027707962) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 855760899175350284) (lf 16040714443) (lf 16040714443)) (lf 140753864720572)) (node (node (lf 2214797333) (lf 1117019160485757030) (lf 2214797333) (lf 2214797333)) (node (lf 12953526455) (lf 125359359623264) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 101166478606368) (lf 52232909840411) (lf 52232909840411)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 954868685662224448) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 134701314785312) (lf 1597507) (lf 1597507)) (lf 65428391780423)) (node (node (lf 147335631970314) (lf 112162266734644) (lf 147335631970314) (lf 147335631970314)) (node (lf 1342097980609806346) (lf 954862085505450036) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 128107132035209) (lf 1103503968455868496) (lf 128107132035209) (lf 128107132035209)) (lf 974899)) (node (node (lf 14161207443) (lf 105561572507659) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 125356808847418) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 909828289194442764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293443)) (node (node (lf 10404368998033136959498) (lf 8264952076524132401176) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1531963) (lf 1117009264277127252) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1044949469739221024) (lf 15101305051) (lf 15101305051)) (lf 3522869))) (node (node (node (lf 4630814725) (lf 94568201674776) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 15302492332) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463387459588) (lf 1103492970386636836) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 135805189808295)) (node (node (lf 385031) (lf 837769590141796363) (lf 385031) (lf 385031)) (node (lf 792728653582860428) (lf 7822284278442500816950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198019) (lf 936823494652723208) (lf 13893198019) (lf 13893198019)) (lf 2007269)) (node (node (lf 14295408787) (lf 15302492171) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 1026940574693539904) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 828755799856988180) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 14832279693) (lf 1117002668952191000) (lf 14832279693) (lf 14832279693)) (node (lf 855786745484361882) (lf 1103463281693196296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913288357382577569822) (lf 1044936279760633894) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3506497))) (node (node (node (lf 581639) (lf 1116976279532273688) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 123156846067808) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 1103489672657010736) (lf 117111747289221) (lf 117111747289221)) (lf 16712016101)) (node (node (lf 1433759) (lf 100064618856502) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 7010429357724455305228) (lf 5436465227) (lf 5436465227)) (lf 2039929)) (node (node (lf 10256632912558071889926) (lf 125358956036107) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 125358956937306) (lf 105015642841255) (lf 105015642841255)) (node (lf 14966907031) (lf 765696601867157530) (lf 14966907031) (lf 14966907031)) (lf 3326231)) (node (node (lf 6375596055) (lf 1035953268822163480) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 1103472078054785036) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 1044943977549987910) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3277151) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 1035927981396901942) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 134700240994326) (lf 106115691421873) (lf 106115691421873)) (lf 128108474179749)) (node (node (lf 1138699) (lf 126455380754443) (lf 1138699) (lf 1138699)) (node (lf 12416589961) (lf 864790092957876276) (lf 12416589961) (lf 12416589961)) (node (lf 13893165251) (lf 1103490773510832196) (lf 13893165251) (lf 13893165251)) (lf 131407076245678)) (node (node (lf 14027202705) (lf 112163072073792) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1117002671233892410) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 828753600296828940) (lf 1712209) (lf 1712209)) (lf 1720444884563509310)) (node (node (lf 101715094462613) (lf 810742501127651352) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 136354744336504) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1044931877552914464) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1035933478955040832) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 134703328296992) (lf 5570617411) (lf 5570617411)) (lf 128108608643271)) (node (node (lf 11610988677) (lf 954862082686615563) (lf 11610988677) (lf 11610988677)) (node (lf 102815948431523) (lf 1035953270701211700) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044945627757707400) (lf 1103512766159634536) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023669)) (node (node (lf 1220629) (lf 123158724870151) (lf 1220629) (lf 1220629)) (node (lf 169328347856932) (lf 954873085050912832) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107603027) (lf 7453376395475658784780) (lf 6107603027) (lf 6107603027)) (lf 3383707)) (node (node (lf 14698143899) (lf 918836588765986840) (lf 14698143899) (lf 14698143899)) (node (lf 1414164371814563866) (lf 9150621008329054142554) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305045) (lf 7453250307880231714852) (lf 15101305045) (lf 15101305045)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 864774700399067160) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 981901278542774356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 1103512761596231716) (lf 117111478853827) (lf 117111478853827)) (lf 9076843046387410583718)) (node (node (lf 81605370723245044590002182) (lf 109963377729590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 112163609296950) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 891813890416492552) (lf 114912724082885) (lf 114912724082885)) (lf 8523817079)) (node (node (lf 14295441557) (lf 136353133191288) (lf 14295441557) (lf 14295441557)) (node (lf 65424633159703) (lf 1117018064799334464) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 101165136347158) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 120958896783500) (lf 1035940074682630168) (lf 120958896783500) (lf 120958896783500)) (node (lf 1548475) (lf 1103473177297993736) (lf 1548475) (lf 1548475)) (node (lf 15101321375) (lf 936849888971980842) (lf 15101321375) (lf 15101321375)) (lf 3195205))) (node (node (node (lf 1630343) (lf 98967590363188) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 1117019162968784998) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 1103509463866605616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040878283)) (node (node (lf 1187857) (lf 112162668757003) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 1008906380545622070) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7674512144379207122956) (lf 5302214727) (lf 5302214727)) (lf 141303956185273)) (node (node (lf 10671562903) (lf 125359358738443) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322663) (lf 123158725116000) (lf 135802505322663) (lf 135802505322663)) (node (lf 122059885166742) (lf 7674611231267590848538) (lf 122059885166742) (lf 122059885166742)) (lf 3326235)) (node (node (lf 14966579355) (lf 819754099771097140) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 1103490769752735756) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 1044949475108126800) (lf 140752589668560) (lf 140752589668560)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 109963646435386) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171377) (lf 1103486372377247766) (lf 106115557171377) (lf 106115557171377)) (lf 1099004218327990436)) (node (node (lf 614411) (lf 11543830654) (lf 614411) (lf 614411)) (node (lf 828759099600830600) (lf 1035937877538422836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595147973) (lf 1103512763743715396) (lf 128106595147973) (lf 128106595147973)) (lf 7449944145)) (node (node (lf 1812111379) (lf 981890277923356683) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1117004870257147962) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573321) (lf 7010528436916257636364) (lf 123709085573321) (lf 123709085573321)) (lf 17248821441)) (node (node (lf 84122707067016) (lf 954857689203769368) (lf 84122707067016) (lf 84122707067016)) (node (lf 136902151184565) (lf 8486511196778003169364) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 111063023042592) (lf 122610245066907) (lf 122610245066907)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 123158725492832) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235326147) (lf 134705073340448) (lf 15235326147) (lf 15235326147)) (lf 135805324288199)) (node (node (lf 7527046280383705464964) (lf 125356406267956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 900822192269770806) (lf 12550791339) (lf 12550791339)) (node (lf 1486230763019452426) (lf 7453115184498247565320) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023651)) (node (node (lf 46732801155093) (lf 126457260073062) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 1008918479602712640) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698586323) (lf 8781559983183671934988) (lf 14698586323) (lf 14698586323)) (lf 3260681)) (node (node (lf 120409073901723) (lf 900825488791437336) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 125359358984288) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810645) (lf 828755801064947750) (lf 1810645) (lf 1810645)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 954846692946640920) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 116559776301140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 1103489671985922086) (lf 125908377182403) (lf 125908377182403)) (lf 8121032807)) (node (node (lf 1433745) (lf 954863185889493046) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1117002670965456950) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 5534689831825006821388) (lf 114912724033677) (lf 114912724033677)) (lf 8523800631)) (node (node (lf 12147925125) (lf 125358553784404) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091763) (lf 119860459274330) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269653364884) (lf 1044917583901622294) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227925)) (node (node (lf 2214846491) (lf 8486457120597125791768) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 1103489669972656136) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 909828291610361904) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 13423181959) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589991) (lf 7084369478396991160372) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167501956) (lf 134703463465030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15973761226)) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 9150620988537844842550) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 7453160222693544607756) (lf 7449731143) (lf 7449731143)) (lf 1121531563521933496)) (node (node (lf 6715326495144419672198) (lf 123154363039840) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 1117019164847833190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568218308758) (lf 909828290133966874) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277089)) (node (node (lf 999903581552459926) (lf 981883686356729908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911309471) (lf 134700106776596) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913024035) (lf 8191291221909447508030) (lf 6913024035) (lf 6913024035)) (lf 3424597))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 10625756967207516225560) (lf 837769597792239670) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 864796144030826654) (lf 1103486372243030036) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892579)) (node (node (lf 110511187370117) (lf 116559776374868) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637733513) (lf 900822192135553076) (lf 15637733513) (lf 15637733513)) (node (lf 1468229558850871302) (lf 134706147819630) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1957999)) (node (node (lf 5436088337) (lf 102263037575179) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 7822284280641524072506) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 8191048000041778364428) (lf 16040730831) (lf 16040730831)) (lf 2007261)) (node (node (lf 2214797335) (lf 136354743804024) (lf 2214797335) (lf 2214797335)) (node (lf 12416639157) (lf 125358956970074) (lf 12416639157) (lf 12416639157)) (node (lf 189122443116568) (lf 101166210138144) (lf 189122443116568) (lf 189122443116568)) (lf 3162407))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 102266125140026) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231151792) (lf 1103486372645683226) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 61029942616103)) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 1044936280432214152) (lf 8043735278220454035508) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 1103496271471706186) (lf 128107132035269) (lf 128107132035269)) (lf 663601)) (node (node (lf 14161191059) (lf 125357210992651) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1026943872825819194) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 7453277316283856453644) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3227907)) (node (node (lf 1269787) (lf 94568201568280) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 125358553677908) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253801626) (lf 909831583300042784) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 126452897726475) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 116561924161620) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 1103486373316771876) (lf 15235375299) (lf 15235375299)) (lf 135805726941383)) (node (node (lf 253963) (lf 1116991672695062580) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 9150422830154240180278) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 828747002958528520) (lf 120410282221763) (lf 120410282221763)) (lf 1728691)) (node (node (lf 99516071190675) (lf 119860458373131) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 9150539929242110165056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 855765297221861396) (lf 1728659) (lf 1728659)) (lf 3244301)) (node (node (lf 12684845197) (lf 1008916277895102488) (lf 12684845197) (lf 12684845197)) (node (lf 855787295844221082) (lf 136354743697528) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913288357932669026382) (lf 909828290939273254) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3375425))) (node (node (node (lf 73735) (lf 125354527252504) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 119858311184474) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 1103509463463952426) (lf 117111478853765) (lf 117111478853765)) (lf 16712016103)) (node (node (lf 1302663) (lf 1035927978913873974) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 112162400878646) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 6272559594774731063308) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023655)) (node (node (lf 1237015) (lf 116556688949259) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 125358554284116) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005335) (lf 1071957876451164182) (lf 14967005335) (lf 14967005335)) (lf 3227927)) (node (node (lf 4228112411) (lf 1026943870544117784) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 1103512759717183496) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 1044939579503476798) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 954863188104085558) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 1103503964429336596) (lf 175926223028272) (lf 175926223028272)) (lf 1859747)) (node (node (lf 13490069641) (lf 123156845821963) (lf 13490069641) (lf 13490069641)) (node (lf 12416491657) (lf 900825490670485556) (lf 12416491657) (lf 12416491657)) (node (lf 127007083520195) (lf 1103496270666399806) (lf 127007083520195) (lf 127007083520195)) (lf 8523735087)) (node (node (lf 14026940557) (lf 109964048818240) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 954873084648259642) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 909804095509102604) (lf 14966972615) (lf 14966972615)) (lf 69826438225983)) (node (node (lf 1677893641) (lf 1117019159478976523) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 1117015866581385312) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224275530) (lf 855777391849848864) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1315079680977813508) (lf 981890283426496576) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 4765294659) (lf 134701985955872) (lf 4765294659) (lf 4765294659)) (lf 61029808136231)) (node (node (lf 11611021453) (lf 112162266054667) (lf 11611021453) (lf 11611021453)) (node (lf 1342104577880973322) (lf 1026940573888233524) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1044949476249747652) (lf 1103509466014089296) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 811059)) (node (node (lf 12013756563) (lf 13691846791) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 9150620990736868098106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322158224) (lf 999900281742016524) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 1026919681287946264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1035953273251348570) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 1071971067906097184) (lf 14832853205) (lf 14832853205)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 819738704125280280) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 126457528811622) (lf 125906229502117) (lf 125906229502117)) (node (lf 178125514752004) (lf 1103496268921569316) (lf 178125514752004) (lf 178125514752004)) (lf 9076870068535266394310)) (node (node (lf 385055) (lf 837769595577647158) (lf 385055) (lf 385055)) (node (lf 846773498580123788) (lf 8265006136212335362102) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698537163) (lf 1044909887320227848) (lf 14698537163) (lf 14698537163)) (lf 2007253)) (node (node (lf 117110136283283) (lf 126457528238091) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 1026943873228472384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 7453250299084138692628) (lf 5704933445) (lf 5704933445)) (lf 3162383)) (node (node (lf 103364428988556) (lf 109961364357144) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953559227) (lf 1103464381204840456) (lf 12953559227) (lf 12953559227)) (node (lf 15101321435) (lf 1071957877524906022) (lf 15101321435) (lf 15101321435)) (lf 3522881))) (node (node (node (lf 1122439) (lf 83571944439832) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 126459139424358) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 1103490772168654896) (lf 125907840311429) (lf 125907840311429)) (lf 15638241481)) (node (node (lf 1695903) (lf 100064014286859) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 954863185017077814) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 7231790286609372577804) (lf 5436465223) (lf 5436465223)) (lf 206716307161192)) (node (node (lf 10256632915856673923078) (lf 125358956437594) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642841239) (lf 119860190232666) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716375) (lf 909811792090497050) (lf 16577716375) (lf 16577716375)) (lf 3162395)) (node (node (lf 6375858207) (lf 1117018062114979864) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 1103478675124649996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958095056) (lf 1071965575314260038) (lf 123709958095056) (lf 123709958095056)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1116992774689718326) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 1103473178237517846) (lf 106115691389105) (lf 106115691389105)) (lf 1099005867797004484)) (node (node (lf 106507) (lf 136350985674872) (lf 106507) (lf 106507)) (node (lf 15637881009) (lf 954873084245606452) (lf 15637881009) (lf 15637881009)) (node (lf 15503777987) (lf 1103492972534120516) (lf 15503777987) (lf 15503777987)) (lf 909417)) (node (node (lf 936845489248239752) (lf 954868683179196480) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 109963646058554) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076880) (lf 7453232280287582666764) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1720444884026638398)) (node (node (lf 101715094462601) (lf 837764098891923480) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 1117019165116268646) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350171) (lf 1071953475719790624) (lf 122610379350171) (lf 122610379350171)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 105564660023360) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 134703462531104) (lf 13356277955) (lf 13356277955)) (lf 135805726957799)) (node (node (lf 13758472325) (lf 954862086377865268) (lf 13758472325) (lf 13758472325)) (node (lf 11611234467) (lf 1117018063994028084) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249747592) (lf 5460866824533992112136) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007267)) (node (node (lf 29138736029715) (lf 123158725189728) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856916) (lf 125357748912192) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933443) (lf 8191246158425383026700) (lf 5704933443) (lf 5704933443)) (lf 3178761)) (node (node (lf 12550627475) (lf 7822257240352062128152) (lf 12550627475) (lf 12550627475)) (node (lf 1414162721943142426) (lf 1117012562812010586) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 891813892295540772) (lf 15101305037) (lf 15101305037)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 864774695634010123) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1008922876307046484) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 1103478676869480486) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266164902)) (node (node (lf 1187979) (lf 112162400985142) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 954873084379824182) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 936849886690279432) (lf 114912724082829) (lf 114912724082829)) (lf 8121147495)) (node (node (lf 99516071190661) (lf 13691240459) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 125357211500608) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 117112149942421) (lf 855766396733489174) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 990895282450497676) (lf 1117004867975446552) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12953559221) (lf 1103478674856214536) (lf 12953559221) (lf 12953559221)) (node (lf 14967070927) (lf 999900283755282474) (lf 14967070927) (lf 14967070927)) (lf 3227973))) (node (node (node (lf 1122313) (lf 100067101294603) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 126455380951142) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 1103512762401538096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040878251)) (node (node (lf 1140957193) (lf 954865381221548043) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1035953270835429430) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 8191020978444014092300) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284712)) (node (node (lf 12282175639) (lf 1035951068658057312) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 126459139653734) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254830104726) (lf 8191120065332397817882) (lf 135254830104726) (lf 135254830104726)) (lf 3178785)) (node (node (lf 12819095703) (lf 109963243782196) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 1103492968776024076) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589652176) (lf 1071971072872398928) (lf 140752589652176) (lf 140752589652176)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 112162669690938) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 1103490770423824406) (lf 141300197695665) (lf 141300197695665)) (lf 1099005867796758692)) (node (node (lf 1155211) (lf 11543756811) (lf 1155211) (lf 1155211)) (node (lf 1044936280432230564) (lf 1117002670831239220) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 110514274869385) (lf 1103492972668338246) (lf 110514274869385) (lf 110514274869385)) (lf 7449944113)) (node (node (lf 1812127763) (lf 1008911876090232839) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8265096210403906191418) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556937) (lf 7231889365801174908940) (lf 123709085556937) (lf 123709085556937)) (lf 141303889002688)) (node (node (lf 101165338640532) (lf 981879286968041496) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 9150593983432754987092) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 114361557975072) (lf 122610245001371) (lf 122610245001371)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 15302459564) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 134705744511008) (lf 13624729795) (lf 13624729795)) (lf 128108608413863)) (node (node (lf 139275) (lf 125356405587979) (lf 139275) (lf 139275)) (node (lf 12550758563) (lf 918836590779252790) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500754599946) (lf 828743704423596040) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023635)) (node (node (lf 46732801122309) (lf 126457259802635) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973740181) (lf 125358017347648) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916739) (lf 8191291194421656813580) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 8043618172539877081226) (lf 8043645190834743672856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 9150621011627589025888) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810637) (lf 828759099599880230) (lf 1810637) (lf 1810637)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 981868287690473479) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 1008926174841929818) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 1103490771497566246) (lf 117111747322053) (lf 117111747322053)) (lf 136904835916005)) (node (node (lf 1695889) (lf 981884780365135883) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 109963377623094) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 5682263784414951669772) (lf 121510062301325) (lf 121510062301325)) (lf 7986798647)) (node (node (lf 14295408773) (lf 1035944471588290644) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 15302492360) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 828753600967917590) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277077)) (node (node (lf 2214846487) (lf 954846692342661144) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 1103490769484300296) (lf 1548469) (lf 1548469)) (node (lf 6510338129) (lf 8191291214212866113584) (lf 6510338129) (lf 6510338129)) (lf 3211591))) (node (node (node (lf 1188963496369373188) (lf 13423181835) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879637129) (lf 918834391621746740) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 134703731900490) (lf 1630279) (lf 1630279)) (lf 15973761194)) (node (node (lf 2214731785) (lf 125356808290315) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1035927978309894198) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 6272586616372495335436) (lf 7449862223) (lf 7449862223)) (lf 1153058410180968632)) (node (node (lf 1253401) (lf 126459139121254) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 126457259999334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967253) (lf 936849887898239002) (lf 8120967253) (lf 8120967253)) (lf 3326241)) (node (node (lf 53330676293657) (lf 1008905284121002036) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084410014100092207262) (lf 1103472078591655956) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 8781695118660283990078) (lf 15504023779) (lf 15504023779)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p32802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b9a3c9c793055901e677e80789daf02647a340818bca0202756c60d006d3a5e26e852a8e771c7c38641d18e7620a43d08302839f074438581ce8fdf0b6c082840d06051f062ed878b8a8616a2214c7030e16108a1f7c2e503ce0ebc74b83ef0f1620a43e0442188521c14210478f8f8a1fba3b7c8350edd02a604b80fb008a02a2396c0170e5a1e3a3a7c105013a3b5c2f28ead0e9d3d36019847a9e9702840fa8f409e93124c2bc4e2380aa388a3a9cecb04bb01ac12e40d58ea6035276bc4ed1dad3d1e08e81aa8f0f01ac1a987869e8b04547a1c50301e53d0608a850501e53cfe18480f28ebf20843af4f3d881a080a79dc09b1d7d3ce613e837c9e6f1f7439b4f358f32082a799c433097d1e1e3c380d49e630b7c74b4f2f83220812796c1151e513cae3ef87eb906e1faa794c0a305d603ca793c06701aa1d3c41a873700fa00143aa45cd8e1e1732792c0f30fc3027c0ea475181aa1d3c3a8883510521cdc3f0807b000e120278fc0d50e9e1d4441a88290e6e1f8478f84809e470dcc2044f2180e60bb4079408181023b7676e820a9e3f001c03e4f1d86a63a8a78dc3531d7d3c6605d84e89e2f17742e54729820213d43944f1589da019c763448380ce120a3abc75701a93c4e38783ee9e2303543a788350e6e01f2787c067030a05aa786cedb0fe91ca6033872890731d3c06a47558eaa0972412c839104a1aca783c0671e0d3c2e07f8f0980ce0202783c03f00f13c160c280ff05b23a8a762c067008201ea751c0671d8a205c3c7825b002200147514ec580ce1cfc3b58ec48f0f1e1c13047c390421f0a754c0d51d52082a781c7670ee51f5e41487d69e03086c1674eff82423b8a3f3c7c50fcd3bf676e82029df7019c07b80a900f63be676d87469def07cc17784048557026c1554ef587ce103a779c83f0f7320e43dc47998ece1dea3a5c799102e1d2a778c82f0f951cb640b872c9ddf1b543774e73907e202641c8808905f20c441747fb90721fea724c319066d1e4e3c98e4906051ede2078e730f6d3bb618c83349dd707cc2044e8586360fb41d9483b907a20ec742475b8eb620dc39c4ee986320ecc3db883d10561bba773c50701e53b9628985da9dc701c40fb836502f93b5618c8ed49dc320d43c94edf90521e2a76ec77b1db720a439d4ed9830a080a75fc06901aa3afc0b84ed78212035276ac3351cca0eca769c83d0f6d3b2607784089d7b3a043774e839d061bba3a2c8370e893ae604d806b042a3b2415687890f2b20dc3ca47879d7a1e2a397c06b1d911c8e3c3878f0e461cbc39b87e51d713b463a880d48e5303543a787510e461ca439b87e11d733ae403e4ecf81aa120c3a88ecd90521f82765c78f102e1f92764c21504b93b1e21984889d8b01e400181688f3f02a41818745106e1e7a761c0a50a0203ca760cebf01a93aee75d80d48ecf20a43b34ebf8ece3af641487509d771d4c71f81688f4b1cbc3d24eb9800e120a3b1c8350ec53a9e0348ea69d6f01a401f80ff030a3ad603c8e9581aa3a5439b4eb38fba1dda74fce9f0f0d3ac60f281689d5f20d43c34771906e1dc23eec8350fb93ab63918eab8eee0812754ce950eed3a9e08f8ea581aa1d44394876702d51da63b488210f193a8e0b480791d431d8c74fc8350e6d3a763bc8e9b906e1d6a74cc72f0f1d1d563c780d50e5e1d520dfc0a1037d3a5e10a825a837f04a40df479d860603543ce8e95906a1d3a749c0db1d2303742044e8f84923932707c0a1037d100e36a8e0e8803100c07684009d1b03bc20247b58d9e117c2dd855a8e671ccc3da4e659cca1eda745c6cf0df5089611182250d9139561ed8e549d1305dc1bf4e87816213a2742c6d50e29396672c87b69d070cdc740c82d0f5320e43d44e7b8da239ea398c82f0e6239fe3e5840e9cfb0bfc2074e7b863a0d2273cc135066d39de37286cb0e360e4437d473590761cd43d383369ceb087401b4e738e6a1f1a736c6cb0a7639b2738c6dd0e2939be0ff84109cdb05842ae4e6b8f8e1ebe41e87ae9cd31b3c29d85bd02aa15723d5c7ab08221cc43e54e679076399641e87a69cc70c5c19b4827904e1aca3fec8310ff939860988e5f825e1b2272ec80d103a1ef2403c83d100d396e4038e59907a20aa72bc8310f5539562df80b103a9394e1ed870c8a630bd416045278a4e037c29846178d9a185a728c6dd07d20d5a727c01d006611d22bdc43f0af53936368839907ae0d1a725cb950cba2e4a724c8350f39391e1e983ca9c8b0f643864e4380ea1b9c24c4e418fc638fe41087688c6b126431a863d0d9138f61e8831f068d38ee07280eb006d087610e821f0d9138e637186f69c6f144c0794e358b6e1392719c6bd0d8615da37fc71b0dfd38c637086fc902320d44084e2f8b6e13a2716c5050a5d38ae28b87dd106a1fc2714c2f10d2915ee052850909a515d62bd86bf0ae917ae2f585e90e19388605284391c41389e2818075093610dc24c4e2580de140c25184989c4701bc08984a90125388626a850109a5387e2a285470d8e1ae41a3823f84a608fc01b4e1d8b7e386e1f0870c9c3316fc3864e1784420b0270ac6c70d7e0e4c137837e9c27192c7024e11824e04c40e9451d8a3a14940794e0f8dde1c4c4158e0d907a20ea705c53f0a8200da704c6ad0669381e18d83e50761381611082f304e5) (ReplayFast.packedGroup 6 0x25e4494897110d623143fe8901076e211e3dd8e571c911ff62dc8847012a026404b809b07aa1ff44b086cf0e1a253c44a902713011ff64c886d50132027480785351016395c41787fd06761bbc2aa822d0cb6112c30f8980a07f1bac0bb837c90d705840a989610b0621aa80dc2b91c8d24a62a1903512f216b42e7901b0b4523a6300867c876f264404c809b076e3a141da831911d20f8c1f388c512520e1481ec3df0e3a109281ad035207715fc4b050398b62132c2d150378dd605dc2bb503582aa1614435503383761692818c4650c2d40be3028036a05b16f42ad45938b86164a810c099013a14cc29e9020a0571ac41db502985ea1012813c60101761c1415c868305a233fc2648251047a06dc01b50258c0a180c01b50238d9a1c32810c59512e13bc67788410a03f05841a6501d82aa157280dc4cb129d406604c809d0b5a16d44b8900f12c1405e15c867ea02b180430c501385720f12808c319076d0ee618d83ed0771403e29a85949dd70bd41e08eeaa01b01ac3f28ecd1d323b44006825c9e4b027427c87e89cab16fc72a83db1e49402e2d885a8a0131d143ef5007886640162448e419e6e01f2414c069105239040b8500380824006080807c9fff181c33e4ffd8b7207627fdcf3700f53fe669e862f1a69175e2eb85430b4517d606f86071eb917be2fa87030bdd3fde0ca817c9feb10340f080789fe707ac1a981689fe3150c2d685cf0b453fbe0d2817c9fdb1cdc03e4feb807e01f2756c60f1d593fa632086470d913f9e2de870c9fcb110c22086c89fc71f9c2404fe187be0d1a7efce9f04b93f7628184989fb705942de81d49fb314ec2ad4fd784223c1c7eace9f04b53f4e35e86f89fa30c741a34fcf893a12627e6c4f10fd13f2e03881f701e5107620e870c9f9301ec7e3cef901553f160fc817c9f87105c1ff4fc18c02185a7dcc405080e0f547dc4fbf81ee00ec03d4fbd85c63b427ddc5bb0e1906ae1d782e10ede3b840d580110555079e08682c9062506ae1d781e703553ee619283ca9f6f0f841684fb587ea03ca7d9c2ef03f63d027d8c1fb1c6d1e7e10982ad0f3e08c27d7c6951f5b181c34147b58a761ed27d5c5e50a2d3bf60fb80711df93ea610280ab0e8a1de27d3c5131eb93e961bb836f0d9138de17e8e369f4718043414fa18eba1d1a7cfc6070ca93e763b482609f373c3428b4f998ece05aa3a5c10500861d2a7cbc31907613e562dd855c9f270cd43d487c9081d3e462f282049f1f05ac7c6ce3f002d3e2e28185289f13037406d84049f0f10643864f85806a11da7c1c5e51e123e0639e8f7f8efa08120a0ced502811e662f082050f3205aa7bbc1071eed3df601882549ef7052c11b80369ef3154c0a14f778bca3aae3f48eaa9eeb07ec7744f738d06180430782549ee3040441e4f6f842a3abc770825b05560d441d683fe9edb162c0d64f6b843a09527b4c07d1d3e3cc27b3cedb00f93d962888f63886e12627b0c61505493d7e36886cb07553d7617e86949eb707dc7acc12102f93d5e28880f29eab0bf42024f53886e127423c4f518ec63ac27a7c3ad08160ffa7a3c10f09ba02f27a2c43708f11d2e055874b05591e4e04d82130f253cce3e784109e1f10f421d86c89e0b07a43f44efb80f63a847584ee985fa101a765c7af0f4d1e7e3c1879681f703ec022879e9d8f03ec16c80450422096c3c48eb98e8a02aa75bc1851d610e06375837a86f30de436083809c733b2c244483d807602aa040c06701011e4e16b87928f3f025c3cf475580d61d5241cc6d91dd118d603a86348e530274394472380da1c8a41bc1df1d6d0fbe03583ee906b040c28b4831813a3cca2e6c4ff0b9920a627b8ec6904f025c77d482380ea3d12410c1df1e1d207e0ef8f04890713bc241481d85be3ae203ec06700f901fe033807e80f7019c03d41ab813206aa12dc06b04b50ab604d82ac835b02640d641af813206ba242c06d090912f604e84bc890301b4240448980da1222243c06d090d097e035825e84c701ac131426180d609820b8c06902e105ae034816a82db01a40b6416f80d205ba0b4c06902d102ae04b80aa815b025c05644bf813a12fa157c09b055d206e3658e38903320c441347b390621eca393c8290e4d200641488008f0720a43c1475d90521d723f4c83510711c8641a87208fa320d43f447cf8fa21f3a3dfc7d10f7d1eb63e887ac902f207440d480d903a2032359c83d0d65205641e881e8f8b1f1440c48058f8a20123fcc7c50ff11f6e3e287da8f0b205c3c24803904220523eac82110051df6410877c8e4b20dc3924781906e1f52395c8370f011ace41186b2802f1cac00b47278e4e005a392c725002d1c86390801680f303fc03380789e6301ac7984eb1823e01a47584ed783ba3b5a736c5bd1cd93a2e3718e8a8a63028c2984e318d9638c237fc6cb0dfd134e05284d2817b027c05e46198d9a18621a5c6d106950d36368834c9c2701cc709427380e609ca160c0a30581385e0518e168def1b2c37b455d8d9e157224cc075093105f6038817c812701bc049461f8d9a187a30dc6cd0c351876366861c8ac71b3c2b1455f8d9e157a2adc6cf0ab51586367856086931b441a4434f8da20d3a1a3c6d1068d1be636586f88dfb1b2c37e46fb8d961bea77fc1951dfd38f63688e3c9c0b01cc7024efd85fa)) (q (ReplayFast.packedGroup 6 0xdfa893c07500e644962ff8654a24703ac06c852ea2431cf43f1911f8902001c03d511d8cf219ec327511b85b21d52391c72304b944662d981d8a22f10bc24051158422444e173825ca22340b40b2510f8912034c12e4f678a2e3d9c3fa510d809e042c049510b9c761262884c5110931441e3038684a20b1a44303864e9e470be4791510389b2440621c84d28b3b167470750ff87aa386287ec58d035d3c4e0f782e91e2543ee0f2811f02e143e62a284470d9143de2cf857aa1eb0b7c13150f380be12dc23b50f183d605c2261c5b10986175a877c47100ba1872876c6750d9143ae2f690890a3943a61f081d51ffa048c707505d879e4172873c3cf0e19439629d90e38dd61b22722c71d1c891bee37283950df5438637585768be716e42f950df8712419a86ec1d503a6015c05e50db8996139a4b8c6190c2e01844b850d98c020acc33f50d78dd615ca86ac703098a1392869c323029e0d322c7c5c30b1d43461f080bb059d433e05884e4a19b115c23480369e9b00747a650cb87d210427d6c0a501463eb2864c6e10df31c6c37c50c5a18a2132863c09f0146093c16850c5813e028c18582410599430e120834e9fbf3f7c03e50c1813e38d247ec0a501461af4341484d909a23f444d50bf87ae0d1a47ec8fd216522de07280d7014a027c45b50078a3e17da7edc0910345255605280a31f46027c017801b12a93d262df84e49d97124c25a488b814a028c7d1484d909a222a448c2490c31222e44589230afe2242426cecb109a248c2c288909d973b2c04f80a107b605540eb4ecb8b7622124aac4e709ca147c23c492387b6241248dc6e71e9124562da88c4921f0fb42014909905a1ea4776453d814a02842d7853c91fb0f6c1d1839911f3027c015801b01423f6c0e7453d8a7a16a2479c09f01460b42319c6330d91233e1ee88ce91c30ea485d48dd8076235e27a900691770d6445d86ee91ab0c2c16748cf84820b4245dc733106521ae368886a916f14bc27248a58b8616423c5c0a501421e2a43ac8a5005603840be8167013e028447e88f3116e233c43a48b791e600ac070817d1cd222940b380e501c6008c04f80a107c60ffc1ed8e55120a073c09a815311ae235445b857f1175235636c831b066e3b2c1ac487590ea22c61ed842490eb027c050887502a6073a43ace69013e028c43a83e1059e0b4448282ff045a23e44848c790e1a103c2df87c90f523bb445848759cd22354482890910ea23742bf88e09213246c2bf8922920b027c05085b903a92356734870b11aa21d448d857f1246243c2fb851f122921d636c831b013e02841f283590f62073c3d48135066e21d246ac70b1cd223742bf88e111aa17dc28f88d691f323e42bf891b07ca237247cc92307ca2382479c02b01c205f447e88f30e0a0f8447c48fd813e02840ca81ce91f342ec44d48f3805603840be809f0142073c0ea81950e0616fc85d8954914b00ac070817d013e028485e8195114a241485d88cf8e061c140ea48a5805603840be8e6911f2027c05088a503aa16e42bf88fc914b00ac070817d217a054c45288cf0db20c5c09a816707b60cdc47987a70f5e24241ac50bd813e02840e750bb8dc61bea85cc819108142de32d84b4a16b1c2c21550b38dc61c6c37d490987d22422858cea102d142be02d80bca15b1c04114c22704521b22855c3e113213cae27a843309123cac25f50a9822a14b2390c06b04221c827e7c4371f9d429e27c84330c5e1222852c62f090d428e04e84f70fd1428617281ef1da1427e108822ea13b015c84d45cb8bbe172a84dc10d058a02f284cc6db0e25425e281852aa12b0bac161909384360b02848c053012520ee41d882aa11301c484450338a8640ca847cffb090142360c48cdca11716244028740a11301d42ba508789de3904243508580ba0592841c64b04e5420638c870c9ef3012c7bc507f81460bd4079507d8aa6161a3adc5530eb601ea83dc3bf080141e608d811f19bd41de17784068eb71d6c0a15075825e383a839c7250e713a960348ea4a0e3018401b506f8c121ba4364506d861e0f6405982cea0d70b5c10982aca0d313f43128488a033142480c4ec183be3b040b75067863a0f7c1a4506583e60f0417a83fea0c70f042985061821a02f282fce570f9541761f883250789416e2df80bb03b141661778408a0ab415421550578a2638a282acfb30bed414e0a98348931f09041a349818b6a156a4a7c5430b4924fe30084610c2d0ede49f83b7131e260433586010c2e11844a750518ab61b0c30b504f85ea101a823c53d0ab54086087852ca03310fc24c447d81760b4a239c473004211f24c8c10f017925e602d84d912e310e423a49618d8a1872494c5af0a7a157244ac31f07950ede4c083b713222254416882b1012383481089792032253c4b089710a8624a24b0c099013a403c2ca89610a66411a826c53d0ac1412e1f383b4a077093c1a65021912a20b440483b7204240ea824c39b069d24a62d886d50c02132c2d189290cf940864c88099013a40842c989710b5e1584232893ea08f11ac2b050458dd615f2821c6eb06f9410629d855ea06b11942b1502787ae09241a74895912a253a494c6870b821c42480c31707d20d62462c53b0ab9225649f899108c23f0432d8eee90d70f5c38647fd88d618721dbc135206a) (ReplayFast.packedGroup 6 0x17946d54da98bc2177c6d452a986560cb401b52a78142027c0eb52a58c0a08aa951c1431d3a0812950c66f0c2d4a7e32f86fca52b16f494a529d8dd209bc2ff86630ca139e629986b11cf144d689a8712a5371b3487f5299a4760fa489a4e799cf21582864c667219138c63338e30a52f19b437e50478b5e411a94ac1550ac54a4e374860b0d914a4619290e4a51f1b141e2528d80be11da945c60504721862944c2b505a14a1e37386c8a3731ba48dc528580c201742b052838d960c9437286c88e631cc43775281880e0f1293fc3e91f253a1e2df8e86a4d309bc934527d8afe2bca93dc6e30d9149e635a86b70c9d49de372839106f5205640a882aa4eb0c5c36f86b2a05f187c30c846f205d39f61f18e7ca4e7150c86b527182364672937c687247549b618b8334a3bf16cc1ea91dea4d70f3c19283f1078d49a637491d2a4cf0bfc165526584de1952931c22d06694986373864e9e673ccc422525f8872482a92ec6d50db62f0a92dc5010a5d19663708658a4b3392419b83171589495e3738658a4ab0c2c14f82a10746024a90cc3d92431494e0528e0b0ab6157421c814d006d494634d840ea49f2dc4926c5851391492e07784069cb7396c2ca524985ea491e0f98404a023069c8085245806600840b252438062383a19cc3170671148629080f2a4830f8405d91fea1031b2c840523f8a8a00da91ec1770ae948ee36e83e90e2548e609a81a703ad39661f38eef1cb23e5a91bce5d201d3a067248e811ddd111e22384390c2d48d632e9233a45248369068840a463151c01b522f9cce1c4a916c3592457059c2ba4555889615528bcc65f22f147fe18591fea4531b6c3448710a44f1b8c2b952258dc2193a1d3c3a70849488e29a858ea44300dc196921f8a8e1b2290ec30f05a539968088e651dd9486e1f38b2aa4330c2c16952178cca194290ac6630c31484e23184e8a42311bc907c2510c3948364178eeea1331a2484c520b848a1872904c3e71da9481e122861ea40b15fc5bc5203848a1862900c30b084147fe12282d2a3fb02440ce51fb8cde187a8fcc30d05a547de7798712987b177c2f28c3ca3eb15fc54f4f6782063d9a874c5b921d147ce07c8fa89fdf07e47f74f7b848e3dea3ccc1e30f313e0e0818f828103040c040512182064482850c06b21413cbe07f8f2e8b9713c42e550878206421a414c1ed10511d2e16b874a9c6f027c71b518980d6462287ec1e921f9436e2d890daa1cb1b3c87251f183da05c284fc03f213d429627e90a4a3df03f405551ed89f212fa418c4f5106117360f785cca3c316cc8f051af83ea46ba829c3df20a5466648a9198a3d7010c8c34f198b7e3c624aac5b712a93c8e0fb8f22a1070bec84151e987d239c2819c5b32065409e1cc9026a00b0c7c802459d83ea1672863c3dd218d479e38c90baa1bf054c86f4e1785e6385a8f2d1db11fd478e3178722a3c306ec2d351df837647762d286c70795476e04c809b2021476628991d785ee03ca8eac65f0ded474e192837aa00b0f441e247518ea20004007908e84bf401412f51d1830a195a74fce9f00f5473e750807aa39b062c01e8ff4a3970c7c1e883c6a39310bc2424723a00a1c8a8e3c513238b07ec2ed50f5842a43d28e1c6eb0ada0dfa8e0cb790cba2dda8dfc03b104d1676098859c9c6f01bc0858e36a37b1da40b751bb84220b9412d51b98d923c3c8dbc60b006d46d62048407079e0f2a884c639221146ce09885a11c1d46c61b28eea889f013422751af8a16167c2ed4ee382523b8a4b0c3dd12c146b630684c90cf946ae010843921f20c748884ff782420d847fb51a9843209ca781c2b9059506be78181aea34f01542558092a22718bc88951a58b7e07628d1c7470f0608c28d0c5bb0ac1467e35c86b50af946760ef81051d49466e1a89064a33301c403a857501d6039c49485daa32f14a448a8474a32b07b40b5519389aa38848c8c92908e9463e0f58656a31b062c01e81df00f1462e2d884e4a313026c10a8724a30f03e405551858b7a23128c1c75d0ee53e8602180f91f4146063618560a2ff18a416c8105201a12240078015223545f603a80730dce19528bdc353103d45e62ff8616883b107c20e51778422096a8bac68907d242628b9c6c70d8215f28b8c10105b21fa47528737000601ea8b7c5c1211145b610a87549f033e0403d516b8c4e4452397c2df0e5d20ee41d8eeea2d30f6c2f55167830e077c10551658db23af473151639f023c1a8b0c82d0f52398a8afc5ff0c31457636186bd0af138663688e188caf0b9478e46538cae1af4329515b8b7623128accce103be33728abc00f091145563b18168a2a71b543885151899619f2760c35305ca3b028a7c211223545361ea84049d4f07947534fa181563e840a15139872a44e2802c015000a4012898c3d52261452e39b87dd0901402680480aaa2931b941c886f89f270c5c7c9513f81d6039c03a8071227e176a8a3c07500e2451629d8578a283450484451438ce21bf28a0c0eb01ce01d403885db0dc644fe2a18578a27b061c660513b84c61da40b8513981d2039c039807106f21b941bf86f9064a101289bc3e91ce244d620791338f9e211282dc3e120b544c62d981bb03a538661ef8e18a25f0f3c213512d8b661c32895c1851b3525861278961068d44a60398071063a))) (q (q (ReplayFast.packedGroup 6 0x60c7cc4ec180d63b0275dc0691d753dbe16f8f6ea2c703fc8b151d58dc247529f3c62f1c72444a9f2c1df26f14f8e3c6873d00f6001412e508f830a448471f88210026000c8474ea781323a9a9f0c0531ce94f7e187830701e54f761f08522a7b70144049498f87ba263a9ecc617251643329ebc3dd0e194f5602f84749de33bc437753d386121082448c5ff11214f46048817703414f3e2e18e70a43b02bc90e47e181421f829e6c09f014a139a9e5c0a1014a16a29e4d0191fba13829e3c179278b15e45988576a7874d5c9b153c186ce1b229dfc6c720854ef635f86c102654eee36092dca77311ac30b402387aa028405180e101c63ee401153a1a55200dc0a281b70a8e4e829dbc10b01794eb62d993aca76b1dc439c53b38c921b229d8c3db1ff94ebe2e085f0a75b4cd42d485d703ea03ca9d5c6e90ca94ea681481f303a94e9e0ec81d5024642125adc05f02c92c065808b5aa74b00dc0db8dfca747151422453a182e604ca9b4c325268d4b3637592cc84a7094c9b4539987be07640ea814b273141be18e906ea45f0f9c9178eeca73f24cc2bf8936a73b173c2f8494f8b9e253a9cdc45d0a7e158290fc6e7243d4e660508036a72f028405183caa72b1c140ec539382a2018a921d24305812c460528b10a723176c8d7938f83f60f1a503c3e907ce281a9c6d35721c52a0e1f28a82a4bf06e492f50e38a86438a9c5c7c10b4d4e2617582f10cfd4e1e17582c0a5b3036c96c538587c6100a9c1c0610c2d47be02391eea7030c7c1a4537f83e204a40be537d83e6383a9bdc31f25a12c4621c8036961f2c442bf8b0ea6f3046c0b549b78afe26da9bbc44509a5477630091dc8f571eac19a537582a606829b4c3df26d14dce0e081a49663143c24c49018dba2402580cb3107ca2c029b8ce0f03a54dbe1f38410a6db0c741c04add898e138256cc1b50b492b5e56b8ad90afe2b729b4c23f26c24da2569c6e926ae1b22563cac715a54dae1768650a6d3052c1a44abd87ce2af2885c43722154d9e21b9360a6cb0dfc09686c8a6c71bac90f4a3d829600da51dca3d0afe28ea9b0c321064600da9abc32726ad4d7e99a8e0e9e8f016c7a3535d83f2068a9adc0ef09314d662a19334a3bb477433f5357865200da9aac5050a5145c68b889c50b0a2d928b8c5830afe271a7c1c06b22e12c360c88f8295a72c341f68ad2a6a705f42ba49cd939a2da29a8c1b90b513bce1f387151de60ed29a7c161069d4d364b289930afe25f29a5c6eb0a8e0ca436453498b7a382c01b814d0ab94cfe5c0933f16d507f60ba81fca68f1bac744534581763d229a1c17706f14d060a9834ea3ef0f9c8fb83b4a67f15fc5ba475180da1d4299ecb0707da2b32563c3e907ce2b1a99dcaef1646381c5a4504582f6411299cc7b31081049609281270d914cde2df84e6a66b16cc2d1490992123bba8eec6010d06143412291dca66704ac2bc533187ce4262996c0af03a943a607980af21d1497e2a585a4a3bb0f8430c82cb0cc638a253eca7d07da2a12893c3e10c020ae433f912724be06ec2d991dd07920bf40fd8fb8a4bf4cb492f532f87d24bda996c2b907c202ec12282d0a41b48348a9529b9dc21dda893c601057219fc341850d014a1b34994929b0d824cac996925f0d9a4cac15c86010d0619fc286932925361b0405283e1017616fc90890d109920b449548e29224e198430a852f09d1497e15c86010d0619fc286925f09a53ed61f98fb4a65b4ca41f081bb0b6647741e4913f1f614cae2dc8e44a53702941f08e47078a06cc0dd83f301e600a4269929b08364342994c3e1015e0c3c1675327803200a4037807508f612d2992c1771fb70e4c7ed53238a3e17ba988c02b26214c863738650a63f15e47e28572a63b06ec2d4531b81ba036c203531984ce0dfa98bd2fd068d4c561f4840ea62703fc03e531180360594953530f8b9e40ca986c39d08494c2e1ea85238b72420228dc5230a3603ca984c5bd0ab94c1e0b3835aa60b1b9c36491b78c1246da95fc60b257d4c0e0dd83c6a6031fe43bf52ff87aa06ec81985d9209d4bf611b8247006d4bee374826f0c12123c32a4819862e1b7440c52bd8dd64af297cc5450c124a1a97bc5c3114a39cc73852f5812212d2979c0d510061722978c0b723494bbe18b813d066d4bb60d381d29efb01747be50c9874a4322975c5bd1fb14ba61d09142a5cf0ea437e52e5a3d2399c93652e39cde417c19b529588be4a52290c5190a413d5e03a8f56a5c3071438652df8ce2206a96ec5770af2143c2ed52db80ae05922aac535069a187409a8554a5b303bc29452d781de14b296ac545091a1122969c31f1d1d4b461cd9052a59f092430d52cd8a8a1b22965ce9b0fbd4b2602d81d6a58f0e5437e52c584ee1952827c3cb209e0f1a961c3e321314ade37392b6a583124c25b52bf84d2195295ec3931d114aee1c7903ea4c3124c9304359862e0d6295cc6e9256f124c32a52b587460692959c01f006a11d28fac5670d91229629a88a496e7092c30f49cd96e627325d0c6dd0e252dce2c08b7293bf2e842c289de95330c5c36c8356952f2a648fa8a96804702840118dfca56301bc0d152afa5520f12956c3a303452bfe36a86d90dae2bfa955c06f00ea0364075852d096537f61e383c901464aa26d5c0a101460f226d4cda91bfa) (ReplayFast.packedGroup 6 0x2f142e08fd28aa31b3457b413f826a17f425c865d027d0d6e35b82fb05e619fa09fc6cd0d961b3c3688ba5156e154409c813f0d961b3457c8bc70d120d6a2fec39327a10d6e36d86cb0d9a26143688ab702fe0c5c9e98713107e210441287b30bf6188c2fe835aa7a71b3436583e307d22d541d193d2a92f1b3436794958cba2e8aa48c6b50d7212442b98505096d12e60488135033a5244248848d27de15b425c549181224fbc32d81350d6a1ae42bc8573096e05d42829490a9271aec3849492a7df1ad435c93ee89731ad435c857702ea196c09a87070e12525c07984b9021e076225cd4970122525425c54978e0e1c24953549581e65254383870903b1525636686cf00b602c423d5493a72e21d2a48c7070e124a9c0ec948d01e5523e08681d8a91b043c08584b6a9171c1c36687010be22dc2a44c6e90705521e303867ea4cf0f94703840f0552499a7f3c6cf07c23f9aa42c125006d0ad615a8e469f0b007c7c254838b7611ac2ad53c3a78600da8f0c4cb23c1520614f82a101220eaa9c7c1f5271d51fe2a19376a8f70404a3d547d946e426451a547b820a042466642098bc60822a3cc06702020b5c06a40fb881a0b6c07d5477806a00b4013801f07aa4abaa3ac1d11e0d51ce29d94718dd651be0bb8578a2a7170c8a952a38236077c95154198b7a50629dbc04f276d40de29d9036a8db24542da946b80be156aa34c3ed06360ec2a33c015000e51963c4872b04613f461c38fd0a8c70b9413052bf8dce4afc3048036a3c713f48f1546181ee01f2a2fc1e1020e1d5a3dbce0707ca1edaa2ec26f053d44ce2dd8562a19744cc8654f9f9f3e1a52a20c27f2881516627e9458a8b713f41089459885e4f9aa2bc21509fa4f9aa2ac2090f471df43d1513d832244f2a29c11f02d551461ed8522a89f0f6c0ea544d84520b02a25c50b220151260ef818500f1511e280852aa88b10cc27a8488a887036c077852aa8770074a1d43b386360ecaa20c37306d21082a1fc09b013233faa1ec61314551e4e6748ce30f26339aa1dc03308ed50e601a8033065e3c3a79ac1df1e6950de0ef94351e6b3cd40b45435830233aaa19c21104b950c626a852aa85f1f6c3a651438dca0e548a1542d8e3217da7c8c1071f2150a62ff865f0c3150760288164a1732ee45d1857f178540368068489001e00543aa4f8da21a0a721adc35b217201a47c6500b8996402a999c3cf0b4a16a428584391f6a37f2525c177034522464488a5114961b9ca0e4a4b949628e2527c60926ae4d1a525c89114a21974527865b092629342ff86cd110222149ec8a478a8e4ccc3644a2b80c20952448c65b2856292ca14889113f20ea41ca83a513362834515831714a60fa49718135027a4614523542b8e32206aa14c65b284f1b8c37e4fd38d4a44da448c65b11222944526834787420924a1383470e0a3f4c30c54278d8a1862a12c26d01e5508e9b08037028e0d22a10c3d106992246448941d8cba293a448c65b11222932304c609092e1952833c16120cd42e61ab835b03d605aa38ad0b90e29268628584d2933b50744d0857f1339507e52d8a6b0b022692a0ec5850b06295a837c6d120dd204e2e481ad0ee2204aa0dc6890cba243aa0cce0b0ab5505e1fc8420a8170f5ca05541586163c0a90ac6012429504e26885a2a823151c2bc540f9c0a0a7aa06c38f08410e161c28e7aa8170e147e8540980c22c42810c4d72041501e38c86f6a80b18bc3138deca8070f541e386bb21fd005e218804d002d3c460338f10a76b00f408e80ff035a4ed403d537983da4de2a00c4fb222d4ffe2779116a7fb028c17980f2a7f713d42198480a7f304740ee81aca7ef17840f18f2e8eb700f43ad53f583ca05aa9f9c42f0aa611329f8c66f20294d363378601240525f6300867e925725f43e449178d9e3f9a481c45f10b5236639e807a915b181c80b48559c7e05aa35fd141126e240c2c2857f0d7e22b448b8e6910a922b649b89030b0a15fc37590890b8224ac46c934d115a22ca46cc8d91cd2213a9a6c07300de0fa489b92e510760bfc116865b054124ae9a68e6910dd240e35f86c1126e03ac073807100de24ac46393f10bc207fc436819d1326422409a85db0dd64bfc475890323d2399c72453f18d7e24ac36080eb01ce264c84485c10bb61bac97f88eb120647a4899936e925745044954d6b87aa0f1a6b4c4fd04224f9a6b0c4bb0cf925f63dc897b86320eca4bbc07500e601c46b58d610c5e35a235fc6bf12ee25f44bd90478b76156a4bdc97712f624ba4bec97b125e11ac49c497b81d6039c3da90890bb6411c232894a915b22a43da88ac92ef24dc4bb897b00e201bc9f881a312f94fc61d1897d8afe21724bdc9370b0a25de371893712c625dc4bd858110d925ee038806f033925de038806f004a00649568164926f45044bd893712ee19744be868922de48329f7c07500e215e2894c6eb225124de49b866927db181c8be5129870e44a27f6ccd10c5e3352390c03f0e423fb2839d07300f9404e1e99012a7d7405c15c928e8e5b084439691baa3ff0f648ff43a78e360e9a890c4ef22414f960c093e4a66f02ec99b534187be4d0298ec5b3263940762de901ca5f719a497d53e98e3a17ca71bc1fb1c6d3c0e1e98f02929f16b44a7525f8b66497a9c0c3d1270146ae22291aa9f33)) (q (ReplayFast.packedGroup 6 0x517aa19c7031035235604f80a3109a0f6446a527181460284932c3cf07911d5610882e50ea9225605180a107a22252919c0a3014a0394071920f9f5e1a027eed0191fba13928e6c241268146060a481730341458e2dd846b23021ff2763c3d3058a0bbc1e581f301e53af6238920e8c0b181411e87fc9c730f7412082ca92570f9c495936e9c571c1c38085f6994f0bf433f4c9d8a1a3d7264bc6b70d6a124c9324ab58cba2ad22f6c103020231ca2a8cf210ca1085e1088217066912e636c8ebd24d904fe3ee87fe827706ec9354137827e1c1c36686b50e021ae42a881370aa604ec09e8c970afe12e44e489e70ae652bc2f644b9826e04fc2a8813b027a325c2e08c9d027a48cc36689c9097227b264ec1370aa204ec09e86cd13e1326679b93fa992f1b2c36689ee992b135c087944682771b3436586d1156e1b443668583135d04de36686cf0da22aac09b86cd0d961b3c09d8585174904ee2a886cd0d9e276a09bd4a10aa2325409b813a8e5b0ae4167413b8d9e271209bc551027e04d40c1818d031e04dc09d872d221a2f42396c7070e121b2c36893b103ae1cb41a88c968e5b1c1c38481d7193232745f28bcf17960a141488ee3012e2f545e98bdb00d61cb4a3391ba993b0a54147829b050631d46298bf91d8e318a64ccc8517b22fc414c8293050e31a46228ec718b1325e1d5937f1835325636686cf174e154425c86cd0d9e4f445d1813f1dde20ac70687070e024ebc9144c3d857241723a9c6b50d7217640bd8576897319a425c4551827e1d4c61e80850aa2526436786cd08f210e464a842d0d96325c3398293050e0a643108c4518b231a463e8c7f04220b6427a8e3904b9325e09f8753187a02142a894990d9e1b3423c8439190a32560bf829b052a0a0c0cb8ca5195231d461f8c63184a027427a82d924e115463a9813f0aa2326c14d8c7a8ea730f409f86cd0d9e325c65391cd02fe325c61e8753193a329c03f87371d5e1f7436686cb0d9e19cc1428291052e18847158c990c42325462e8c490c72458ca1951cd9932326a8b1c2e705b231da7a9c2111d3f0b6412e4e2ba392121c2428c5d01a6005412e4ca7994e1c2436786cd08e61374a554ca78d9e05fc71594ad12f2329ca594e2b826a1c1c38494991943016c0ec4c9d992e30f43a9817f027e154436686cb0d9e321463d867308e6188464e8c7d210e01fc640873709aa529264ec621293218e431f805b00c2321c62c8bf1188a445407b8e9e8aa330f42a84c998aa62d9a64bcc3d192e2f742a8c5530aa1325e64c8bd3187a1b34365813f17ca19cc31086cf17b20a1414b8bd517ae0b64108825d0f121e443a287e701522f2c02d8c971ea62f7a64cc13f17ca0a445ec4c978d9a1b3c8e4848517ba10b423c4753827e1b3436586cf0072001401e8043009601245f28bdd17962f4c3398f5312f209ec146862117be2f845ea8bd709ea0b643a98486987b04d404881a5295a529c1488c3d007a01245e94c3d812205fc09a819d034a0e4ca4994ad294e0a141488297192e04fc64e8c3d09621b34367805b1c5611eca598c990bca32845f194a9195b3cdc03f4c99812205fc09a819d034a0e4ca4994ad294e0a141488297192e04fc64e8c3d096238ac38387010bee1b345c64c3d893a15b4a518c351892326461e81e322c5327638387010bee04d40ce86cd0d9e112c2a984b10ada2e6c61ecc3d195a30ea64bc10f0942129c64e804b192d32765ee8c3518ba31b464a80ff05b2478c8e68c9d1dfa322264bc553192e2f7c61b807f01fe1ce43ad87810026113264bc553021e10bca2c84d7089a325c3e9807f0fba4fec5f05459a8f601fc5e88bd517a62f5c1089459020a2f9c77e850717b614b40f0840d0bba080c2c388050efd51ee39b873d0fba1f5488b858709d64fce2ee852c992f1cdc39c87dd0f024fcc64a93fb192d4fce2a993f3089a10c464f4e2ba96613646538bd717c62f845ef947b0bca13bc71593fa994f00f403f87370fba329c9fd8ca10bca13b47b34ca7993e329c2f284ef1ecd52ce02d86cd0d9e30dc5e8803d00fe1cdc3ee93fb295252c461c4cad8bc2179465654b189b211eaa53c17f027e02445f2803d00fe1cf43be87370fba04d40ce94b1292215b465284b5096e4fec26e94a7195152c665993f7187d52be24d84a1193552b638494ab826a1c1c0ec500981fa40249fd54a9a7f610b421c848109de329aa53c7070d9a1c243678439220211ec2cf92c8a94b1f749fd8c7ea9472f9424e8bdca9431b343678b9aa93f040c762549d8e0e1c042ea85f09de31b64778548b96e248145b3413f827e522aa4dc295033d526636686cf1e89522ea4586cb0d9a2de2a45c551026a1c1c36687090e0215fc5b8948b0ba617dc7fe810f0a56135c26e9337147d4f4e2c189c88aa31b343678b66827f196c36686cb0da204fc25c89e90aa24f4636686cb0d9e2e927e9c38d06f52e769f787070e0217c42fb85d50a3927a636694970b0619744f649dd973a16144ee45518aa22ada2fec57f0b0627a22a8c6cd0d9604f44f744b9a7de1b3435b86b50d9e1ae4249864f0caa15e42b9826f05f607e4289817d2926007401980f3011e12dc25a852108f504fe32d86b70d6a12e409f849304da195209fc13f026a17f42a880910e0e1b3438086cb0d9e42e495a8b530be2) (q (ReplayFast.packedGroup 6 0x13ec1308cf703f207ec66e835319d9555e33c8cf2aa9f1d8c77080c52a8233940ed954f19da530c67b81f919ba47468e88ce0aa9f07dc0f98ce119ba41e441054c3818a034caa08ce503b613dc6798f1d03e2337c33c8ce7042a530aaa0d5412a1e553ca9f5551820a3382aa7cceb050632dcaa7873f0f4a554467695558fde3382aa8d5510ec6554e0ed81f703e6337483c816aaaa31cdcaa0954faa7e55360808f089d6f07dc0f98ce11d6e3372aa5d4f119d955263b695478fce121aaa2d50f196e076c670818719ba33ac0f88283052a337c6728ce9013201ac172840d020a1e72aa1c28519c95506a978cb6aa7f54ec6744eb79d6e337aa3accb719da103416d80ff29ae51d4671553daa6e54ee13e8ceaaa7301d491980f305de54de34f8ce8995b18946568486a2cf0b8c67d82d719d253548b351a981a6030c16a84332a6e18848d48ce3007e452c03e55378186235c01f8e5e84bf18a412f5535886212f2a99c28119d154c613f86a119d154be1418ceaaa5b33a4a95c29719d53e767ce816eaa531a8467d552783d601a41a9913b1da23afc76f801104c544ee005800d2275446e04d821522355496a8b820aaa4733741b98ceca9ab18ec67c80df01b6037406b94d5196e044ca83951d99ea546e3548ce8a9ab03d401f807d0e6e3b84a6a906b19d1535608a8cf5007e1884a6a908719e1535608a8cf5007e53e431087371d5e546c672864b0c7e535467d551b84260b7c12e5167822232dc01f8ce1022a33d407a80dd03be0614a8d8ce522ce5474139835100f63a84a6055218e6e1d8c0b7551f9f4e33ea8b3c0f5022232dc08a8cf519c206140ef80671e0e179439b873d1db61d8c3be950502de459c676835108164c6aa8ecbe909de13c46788d5919ed546e04d818503be0b7c7eb88370cae0d4427884f319d633b467b8cfb2a33105c7ba551782fe06140be8cdc9e9f0b5ca3a8f4f055554560f18ce0aa270be45f48031025e544c36493630dce09caa89c03105f2190ca788272aa231cdc784950f832233829f3c56d19ed1d3e1e0807503f6143c83f80f505ea1d3c6748111212a32dc671818527ce33947eb83511f873f0c67553e7861a385a72fcceb04ee338a3a7c3c10b3a07ec5f4874f19e6167c2b58e0f0cf6397a3a7c069030e1d3a8cbc2e70226465c6788503299a4f9c3139500a99b01bc3c4878d0f2a1cac71f816f02d60d4c001811f20f233ac676828f03e641fc67194cd19cd4f9e88a94e319c5465e9f3811305ce18bc27e950f214e533c2448cf319de10b428084d500aa465aa87c7e30fca38fc74c816b2a1b004412e53e7894612a46788cef085e13f4a6793e70fc6004442a550b84be54263108694aa0f01bc08880f2aa0b026c1708ed09e5b0b6416f8ce91e5a339a838cf0f20e1540e1b98ce4aa03534c67c410985b213bc03681090a26143467b8cf3013a33840f18ed129ff3b349fd54fd807e53e2a7dc4f319f553e6081807ca9ef33a4a7ac29519d553ce1b48ceaa9e30d8c675516d813645b2a77cce720ca337aa76c10929d70b9c8f154e983f61414037811320fe0bf47d880a51f5d539e39b94e583223c227efc6271fbe52daa71c28f19d55386670811703c23ec46764fdf800200347ef54df83d615b466e4f1d99ba423478e54dd87aa4692a6dd11f19d553662068ceca9af09dc675545799d2515ca6ac69d19f1515e16e810923c633948dac28519d546c617e91b4a23f33840ed81dd03c6078466f8cf719da4dfc0bf81970ada32dc6788ffb1d9a3b6c88f4ffba362339c9bf87971ff6339417c82770746338c1ff8213075a0aaa7fdc56d2362339c678937f032e32dc0bf85670ade02840388be91ff633ec17e8fb108120efc2fa86c89ff7515c85280071ff5534e14d8ceaa9a3065c67554cf8c5e10bc27e84889e2f15b467b852f09fe1c3c0f78f16a99b084c11782ab2997211c4bd54558fde10340f0945487770eec1f08530a9930b247a346338c6e18caa63c49d2211486e1f080af03b127368b889cc9b1b178c6c64d5b8b0616145cd4a37969e15fc5a14a27a4362d5250dcb4307ce2c8250ccafb16ae0f945964a0994122b441f68b0a94130fa41f38ac4940f281c5048a1b07da28da503ca0714320f945134d598aca15ac1124d559ab2177c6ad4b09999206246aa4b01958e2c02567cacf07da2c2276cc0ff1db1391e1e98e46a83f2f5c2068bda933b2674a0f50e182f6438256cc5b315b153162df84e0a9870ebc15554c1830a05baa5fc42f20d152f60ef816ea977018423d54b180b61b3436794b0a9731fcc3f584bca96310e4a5854b785ce3c9aa5ac137181552ce00984809c8f391c0f983c489bf043c26f9354a36b1b1433b91b4a95b08b478146598c0e1962561c3e707d22b0a591c5db271603ca55ec3e915792bbe5778b2307ca2d224b8c97108e552ae29d9286a94f0584a53549381c6035ca4954a984de0a92a53c3df0b7a4a9aa52c24924290f3605280a301420f241e6870b0d8e16a2467c09f0146233a433c8670b062572a51c5bb08d64f32865d0cb23d14e2e07280e1014a02849c554a18e061c143f05499879e4e5aa49c2a3054a09041895107814a028c883547b8d821b1432752c78dca4b1a45bc8b708c24f32a33c0a301420c94723545f81c6035c1895459814a028c34154478fce) (ReplayFast.packedGroup 6 0x338a4e5c4f305d23b423c3c7e719de14549ff8cf08a2b1794271851519ee13c428b45158e9e1454a94474f8d5233e228ac5e509c61454288807505fe129431c8fcf196e045c67781911d8a1cf43a0877d0ff21d3c05294e11f625364105474f89c633cc27685168ca7144406482f12466541a30dc629053633e22d5cce5042233c488987910fce4292227c2f11dcd0b3617182ac82df044c282808319e2338403780c929a633e491980f329ea33a4082816f29d20bec17b8ced19ca339c0f0840d0c521cbc3c6877d04161774297416f99f233c467d862500de044c064923301e60b540b793fd04f209b41668a4082df33e46788cfb0c4a13f46708ce9020a339432994e3201a272c14f81df032e3372041d501010610fc679843719de10b40b78cf509da33d42718ce10bca145c3fa87d7089e338c145951a82df020c0108113012605bca688cdc82df020c21b80c900de143c017811301e60b5401080930cb6110c6708167033e0a3c14a83a30c3633a459b840d19da53a467d8ce103be0a0c1478ce519c653348b540838a1e01bc0648b3101063394325863f19f633e4919869d19ea044ca124083810605bc67a850f19c2032491985ab05aa0b64a838ce88b572cc4310856d19ba077c2d58ced09c645b47538ce70e9e337a041c16f19ea33842b68cdd03be1594598862100de03245f480d309e613b467d8cf31fd202942d58ced1f620bf47ce83510812020c95445ab86a646f4a31416f99c2143c2b68cdd03be2cc4310806f0192044c2d58cfb29d233b4919835301e605bc17b876b19ce194674c90f48b57338466e81df232d09660c38ce08193194467a84e3019213c467b82592abe32da12cd54119ca194467a80c909e233dc0fd8ced03f233741a98ce103ea41e427185e5030e3b0479a40c98ca233d427181db19c2032467681f703e607ec66e907919ee178c0c3946502d503263288cf509c609642d58cb701923384aa08ce500d6076c17280d50efa1e1c66e81f919ee178c760954504153b0620694f68f0f5504672865119ea138c06481db05ca1e1a064c65119ea138caa08ce50132032466f81f103e63374a938cec8b5733843288cf509c6550467285ab013200040058cdf03e207cc66e8ced030a473c7f945ab8ca233d42d58b5d8d4633e22d5cce10ca233d427193f519e2550467280ef0b5633ec31c8fcf19de2d741728ced03f6559467b8ec50bc63e6a5aec65119ea138c12c954119ca076c79345ab8ca233d427182592a8233940ed94b689c7041c67042598c424fd4678865119ea55046728259196e338427184a5093e33e467786270bca33eca61865119ea5504672806b03b616ac5ae8eb78fd21fc63f8851696bb5504ab08ce48b57194467a8cf3086252e428b44e399c24fd467886512a82339407780db093240640108437088233cc2718093013a05fc0ba8cdd1d8233b40f981fb19be16ac67b858d16b9096696c954119ca0b9412c8ced2aca559c75b52d9aa1e558c00092d8a987026c04e955719cd4fd63288cf509de4fd466e81f119be02640ed954119ca01ac670810703ee33b41728ed11d9a03bc0768487214a188434a8cfaa97b0a6ca1a53f599c2194467a84ef020e17949fa94658eda1fe428b53f5830e550467293f529791946a328ce90ca253d465b5465a98633e43288cb719c2550467281db05b20414a3284a3095233c46778629085e4034aac87910fce1212a32c651196e530c67c94650d3e33eca969508aabb0d4c8dd5509aa82339416c8ceb2a82339407780ed051e338c108950904b954b60bf954119ca0b640ed80ef01b633ac0cb94cd19b9519606d954119ca0b64a618cf90ca232dc0499091004200e467182112a5a519412e552d8c4218a47128cf0a7eb0d4c67681f327e9530e32894d3196d1946a618ced03ee07cc6708cdd20f21944884ce3f104119463288cf9298633b40fd8cf72aca07dc66e81f320f2338407f952d2aba33c48848cdf01325504672806b03b61cf47838ce32ad20352884c4ff09ee33ec8848cf2aad3550467282d92ad15576a618ced03e6337c04c8ce101fe07ec67b81f719ba41e4ab2865119f2550467281db09f646547c18e3f19d21cf4783956caa5b129c6778041239e4652a61c65119f2530ca965109887e4422a61d50f2ad6337467080ff03f233dc0ed840d2986178410554c3aad6337467080ff03e2337c04c81f919ee550467282e500d6076c3bc87770f2a1fa4aae94c319f555aea87954119ca0d4c172865119f2338407f917b1fae55aaab6c28d19c555ae6719569851a33a2328c6512aa703fc670554f8e7a01fa328d54f2a8233940ed865119e218a480682e519da5594aa995679d423c22328d50f0ca155960fb908c8ca31944679809d2a9e558eaa08ce52abe33dc78487371db61d8c850955319d94fd666f907927e91946aa08ce52a9e076c328849b19de01044b88cfb25b2558616f955b8cf2339a96cd50f2a82339403581db1d6a026466f81f103e6556a4b8c2e71fbd194621f954119ca196c07790191c8618844b88cef008201f439b8eaf0e5e339c30386790ca125c680c84d525b224543038970aa9f557467d80c52a9e5442aafd54119ca076c0fc81fb19ba4744676555d818a034caa08ce503b613fc67b81f903f6556e78e8cecaab3034caa08ce50c52))))) (q (q (q (ReplayFast.packedGroup 6 0x47c23e2c263036e337a3c3c00519e219d467d862f21fa33740f6812d201919d6a618ce107fe33a4178864321fa33740f6812d02323a940c29435052a32da1ffd0fd19ba07b40028cf1025a0464aa883ff196e33848bf8cf90cea33eca6194bd1d4919d6aa890fd19ba07b40028cf1025a191e317900c87ff554487e8cdd03da0014678812d201a18bc67d94c321fa337409681ed02324234752426d9f4e33da131d0fd034e4ef4002941082d3001467890fd19ba0464012802b019203d427180f319ea14142808cf7105233ca002c169000a3394325863f19f654f467c4005a1fa33747f9800481071cdc7844005806600ac012801d21fa3374002835319da04b40b48621010609b41a880c919d6098c674841707fe4aa44118cf509c645b467390650a8e04ca131d0fd19ba098c65b81690c4204b408c955119c2061442a93e284db0bbc17a8ce919ce55448b64263800a43f466e88d90f0e03240b4808321fa337467081df04c61f1467a84e30c422fa46758295051e0a6c6748ce319f2453c34f809919f6337c32386411cc1098e31082ef04da0bd46748ce519ce554488d408384c632dc00290fd19ba19d404188d999da0d4c3c3d52f19c9020e1318cb709d605a4012802b0192020c079907f05fa521a041c08f0226020c67a84f119ed19d667090fd030e3372131d0fd211a098c0628f0884c7034487e8cdd02321cdc3b1816a84b343f466e80250056032433a4169a1fa337408c803302d2126412c8cf5094632dc846826301a203140b58ea11d75098e01981690932096467a84a3196e126c677804121fa423466e811904c633dc0f6816b1c7e553a131c25919ea05a400290fd19ba009401580c904c633a433acfb3022a33b4790835319c9098e01981690932096467a84a3196e43f466e95511fe6098a12cd0fd19ba3fcc12c46538d42547a12cd0fd04b232dc84684e319ba046428ad56702d509660198169093243f466e8119094a09646708cf903be1a740b58cfb0eda194c3fc851519d1098e87e8cdd025a0464131816b11b23a92131d0fd211905b60968e0519ce026c7884169a1fa3374096811909d6143c284850319ee33cc67a81ed013a138c752825919b9001687e8cdd025a046400284eb0a1e14242818cf719e633d40f6809d09c63afa002d0fd19ba04b4019801d019205a424c8621000a33d40b68cb70f8a044c670809303be09b40bf8f9d19c905b60b690f519d105b60028cf5006605a424c80250056032408a844f1e52521a002c03302d2126431090fd19ba04b4271878719ee44ec65b90f502da4234674876b1c7e19d474c873d19ca01ec0028262a277096404150f5a1fa05b471f908d0e7a3b123c3c4e3006605a424c86210a8e43f466e812d02322fa40f684f11d7e026489d8cdf19ca04bc31d4169a1fa05a471f873d0f0e32dc87a8ce50cea33a48468ec5aaa23c2275dc49b211a3b146774675805603245f48ebb05da208c7f4867519e943d63c38cb702d238fc39e876b1d3204b48cb90f519d2031475d478782d21db43fc84a3093e338467a878719d23aec32994faa1eb04b487a807ca32f400487ac00504b505a687e8cdd02d23fce0ef8ce082db43f466e8119211a05b20b4d0fd19ba046412c81689d7743f466e8069025a04640198ebb05e20bb417782eb19f633946768ce703d6026c8cb8ed109c633d496c84a119f2189c87a8e9909461dac65b908d1fe54b6624c862121e21da63b490f49d7743f466e812d0232009401580c901e6541c07a8cb719c206140ef81691d76236671f800111b1473ea9d8ce48ceb13b467d867519e5465e3b38170a1f742347844fcf84e60d4487d4f2786a6096a4b8cf271e2225c4310804119f23f3c67750fd8252073a3bad553196d193621984888c8b1a54310872f2ab5190e012802b019203d427180f30a0e33d231dc6450c9a1b22187c27b19c504b60188be905aa0c3c3218cfb21fa09cc31d8cdd025604b41bb463b80560b5401280c90c8633ec018830f21fa09cc34880f30c7633e406781190eea465c65b816b030a33828cbc27f022654723bac2d500620c3c87e82730c421dd467880d32a9143f6187953b19d20b6caa54775861e2fa43ba8cf30cea190c67d46758062420c33a934a8c87190c1874775861e1dd4aa5832917d20ba41708cfb19ce19dc9b14f438782337a3e2c0250056044c7a1477589760c3c16a803104e6420c7ff464385ba54fa1bbc64327650c3e67282df19ce0b94676830f078200cc0158025003a4aa41738cfb00622fa433b837719ee151c910856f02650dde67282df19ce0b9c67d867919e60b94676830f0782337c1d6802519c23cb467a80d3019e04642f1858d21fa1dd43e285c8861f339416c8ce9019200ac16a837705ca33b401280f305be339c0188531061e40a21bbc02519ca3cb467a82df19ce0b6467482e519da0b9c67d80c305aa04640648be90a2633dc8cb8409080a0d441948ce10816105c33b85e326ca0ddca1b8cdca32f0b9c67d850d19e6144467884330a2633dc16f8ce705ca33b40698119075a0f0466f858d21fa1dd43c784be9e5b0b9c67d80c90a0e3cb28b5c0cf03de447c1b28ceca22701a4035950319b93fa627984fd09f233d46788cf3014a208a79ac1eb00d2138c39b800b0fd20b9416d953f19c93b0601f8ea784ea) (ReplayFast.packedGroup 6 0x339c13095568b2f0bf43f78cec87df10dca6343bbaa5633e21d6c005019205f42b6835119ee1c3c78985cd07de0eb42c5859682e33b841dd817119cd0eee27c95330442027417f95510c3609ec7028373222633743f481e519be418c1dd82d28c371f74310863f0c9a33c20b8c1712a65165e7078cde82e341ac187416fa466126c6778cb700ce01d40648ce51e5a05bc679817119f605a467490030e6e165c6768ce12aa2019c0f0826127ce3c722cbc0c9246601d40b48ce92aa233841308cf709263e9a130c1e3214505c60b78cf3013a01d46728f2d196e126c6778041094248cc28180c909f205c4079882301ea0a9403e897119c23b6c0f081e303be07746768cf719ba337c1b28ffa82e333e4672862709f210c404e8cb70082032406e953919da05c467382eb19d20a94aa8900312e21cdc0f58eaf19ba09841a8911e82e3032410a872f0f123abc3ca87eb0e6e0aac8f6807f075a0ebc2c5908d037e337a0b7cce5196e126c6778041094233e40b78cfb0c4e05c41ff8ce905d6339c3978eaf0e6e113e9898ce087ff1a7c67c4171894233e491980c9104654da0b7c0752466126c6778cb70a0603240b48ce920061cdc7578645196e126c67780c9246601d40b48ce920061cdc7578edb2aa20bf417b8ced19ce026c798835319ba15b467b90a1196e031424d8cef008201f439e877d0e6e3abc06880d3246601d400280c909fe33ec0b48ce902de535c672817105fa0bdc6768ce71e3a3cc41a8817d19c205fc12cc5e1081a082a0b8c0c9246601d427f8cfb02d233a427b8cf3018a126c677804100fa1cf43be873701a233840c885e10cf2082c673840b081a3dbc676416f80ea05a4250850305420bec0d74169822a113a096cce1196e061406280d101a605a4039812d19ca33a4675816f19da54641a88ea282df0314068807302db195c6724169a46603240b682f11e8104b60968185018a034400280c900e601d46728cf1103e45ec27a835119da33cc7848f750e7a102c0b484090efa41e466f83ad2a4a17740b7416d99c232dc674816d19ca05c412c43758ef6098e76d931284b332dc0c29474835f192c34a417199c232dc0b68ce509d604b40b881af235e33cc27a8cf10c963d720d7c0c9025a41e466f816f075a53c4204417182ce13ac064851b1f4e192c3248cf109ea33cca3f857882db04b40c280c501a2034c00280c9103e45ec675835119da3dd4204840b08320eb40b6907919be05bc2ee95251f4e1df431093e282df03448e3858b035e20820b6cbe92762471c2cb90e682d34ec48d7412d85f60bf4672917b19d90016064802b004a00cc87e8cdd000a33c41318cdf025a13ac27e84fb09ea13bc67d8cf719e633d42cf84d3235e338428d851f05f60bc417e818719ca33a4676816f22f632da096c26319be43f466e812d0232009401580c902d233dc0b8825919f6530c28980f302da33d47a5811319c233a465b8185233905b60b8816919ee096467d94c302da0dd4672800519e243f466e812d023233840ef908f201a3a9465b861b286909660b8816919ee0014678837519ca18bc0b690fd19ba04b47f9900c82e30dd4672800519e243f466e812d07fe05c43218cfb0c5e549c67682ef05ea33a467386a10e5e33d43c887e7214e533c6798e2119dd05c6078837519ca05a467b800519e243f466e81190182138caa88cf519d2096417882eb02e233ec673876b0c5e1942321c37519ca43f466e812d02320bf417b8ced19ce07ac1a98f3a87ff0dd4672816919ee098c66f90fd19ba04b408c859f19e602741ff864319f60bf467681eb1e35190e1318cdf02d233dc2cf8cf30b160dd4672800519e218bc79543ff81e205a467b90fd19ba046406084e32aa233d4674825902e21d943f583fe86eb0dd41798ce7013604b41768ce92aa243f466e806905f233b40f58ed10ece04646708ea5104250d41418cb687ff098c66f800519e2162c2cf883119e50dd60b48cf704c6337c098812f21fa3374096811900622fa40b6837519f60ddca61827306a23afc0f5951319d90dd61ba9531196e0014678953b28ad0dd60b48cf702da43f466e80250056032467a850519c203cc0ef8113196e06140028cf1025a1d420b6c0250056032407a84e301e6141467a416987fe33940b495512a7d05a61318cdf02da05a41a8803107fe339417c82731dd6339c04d862121fa33740f6800519e201a409695470ead05a61ff8ce502da0be487e8cdd03da0014678826319be04c4097812d023200c45f491f10eda1f9c0b48ebf013602740078ce719e6122431082730cf60dd43644169800a33c4aa8864302d233a43b48cfa82db0ffc672800519e2009401580c902da19d407a84e32aa233d4674844f05da33ec0b487698c4a0a0467c467599da19d40028cf1023243f466e816d23e21db43f3876707fe33940f6826319be04bc034812d00623afca82800f19ce12241798621208609ca33ac16d000a33c408c90fd19ba47c43b687e707fe33940f6812d04fa33a42409551001e3afa0b6c3ff19ca43f466e81ed000a33c409683512a7633a46759551050609dc65b8ce3007e01f43a0816d1e221f9c310915687ff0ffc674800519e219d467d862f0ed243f466e80c90f8a1e1c0b4835106a63f0c6764769a1fa337408c82eb05de339c67683530ed2)) (q (ReplayFast.packedGroup 6 0xeee12c810919e201d412f817119ca0b642d58cb72aa2019c0648503077648cc07982f719ce026c2758ed122da3b6c31090031c4e33ba275c3bb021233c403a8503019248cc07982fd19da12fe0f794df19ed0eee0848cf1077612fca8a8cf6897f15b48ac43bb84be05c467282d92aa20eec679809d0b5632dc12c8cfb021233c42818970877733ec12c810919e2097c0b88ce505b216ac65b9551077633b425f9019094233e42e68fdf0ada07bc67b44bf821233c4310849302e20424678825f19f60eec676825919ca0b642d58cb72aa2549c66e856d19ee07bc25f8fdf19f112fe1dd8ced021233c412c825f2aa205c467282d92a4e33742b4843f0a0616ac65b8be90c6a0d849f188031e2d0d8600280c902fe05f41b08cea87770424678850300ea16ac65b825f02e23394064907f2a72339c67c84a1203218841dd872f19de3abc020826d8e6e400212cc10919e201d412f817119ca0b642d58cb72aa2032427582590b9a4234676907f19ce09b467a84bf0c8e33ec71384f919de33cc020901900f6128439b8cf91d5e189c397426d84da33dc12f817119ca0b64aa885ab196e09642e68ced021233c403a84f309da33ec67980a51f61191e064810919e201d425f84eb04be05c467282d92aa216ac65b82590b9a33b483f9486897f09b467b825f02e2339416c95510b5632dc12c85cd19da0424678807524663ec2136c25f02e2339416c95510b5632dc12c85cd19da04246788075019213c427f84f719ea33ec67982fd1d8509660848cf100ea16ac65b825f02e2339400280c917d209640be83510ad215b467b84f109fe13dc67a8cfb19e648cc21f8ec305ee339c7988eaf0e6e4004801803919de4d5c8dc8e2684b303440848cf10b5632dc12f817119ca55440bf856d19ee13c427f8cf519f648cc77e864319da1dec12c8ce0821309b4068810884db05c467281a904be0b642d58cb72aa21c8a10ac501077506a63178214821306a4038826d09ea0424679426d84be05c467282d92aa209868068647042b18a40358cfa8213042467a80c91d86097c0b88ce505b216ac65b955123c633ec03582f70c52339c39787911d5e1f9c39b8485000e40020d4c25f02e2339416c9551035233ec27e86468353097c0b88ce505b216ac65b955100d618a43948cf30cf2339c3978eaf0e6e43ea084c47f04be05c467282d90b5632dcaa880c929da04242778cfb0e4618840d48ce701460bdc079807119ba0854130876a842b07ac1368cec835305c467285ab196e097c16c84ef2aa21c8c31094ed19f611fc08482150c9a33b417e876d04da33747e580a1014a337c67984330c861e5c3f682ab035212fa136c1ed04d91db60b88ce5013613bc2d58cb704be0b64aa8876b80ce3c7a326c17119ca085404d84ef0b5632dc12f82d92aa2019c78f84ef0b5632dc12f817119ca0b64326825b0f223abc39b9001000e3f8a326c1eb19ba097c0b88ce505b255441a894da861f00fc03e87371dc241aa0b8c17105f633ec12f91b507fd05c603980c90ed633d47618cf3061e05c4678430f8ed633d403980c90a060c3a0b8c76b19ea01cc064817119ee1414187d23301e505c627a809d0ed633d4039825f2aa216ac65b876d19f201ac67d82dd02e23c4401f830e82e316ac65b8005019219340f781ed19da33740b8817d0e6e1dd60bf8f088edb13d412f95510b5632dc064923301e6141c67d862505ba1ca430dc61b19d51dae12f82ff236a546c67c461ba2d607b466e425f84be33a21ddc4a72861097e12f83ba89c71f4425e43ad8f0a1cfa12fd1cf04be48cc06486270c5233ec67882f11ead097e2d58cb704be01cc03a955319ca33c4675828919c6084401f807d0e6e1f74757825d01a6121a12fd1cf04be33ec91985ab196e032417384e31e5203cc673877505de1cbc676878d1d5e1f0c4018737075a33c427e8722875b16ac65b8f0902fe0eb484644e385ce48cc2d58cb7019203c427584e30e4633c4411869d19e9138e2d5877484bf48cc2d58cb7019205a41788cf501e6138c27585110a1a33c46798f150fca1f9c74c874111ae00fc671827519ca16ac65b80050192097c30d8f088e9f545c67045aba9ee16ac67d94d307fd16ae919806f0e9e33d408980c90b56140c079955105fe338417b82fd19da1034a7187928b571d3c67a81132466338403780c919e21dac2d58cfb0a0e03cc17d82f705fa33946738ced0e5e3b7c3d087ee8b57538c671952f0b551dae08994d319f248cc03780c90c5218946728cfb05f63b9a3a7d4d30e9d1da67758420821333c467281092a511d5e76684808c9b07b40f7952285e754ec287807300ce03245f48ce90ada356466e908d1d8a1cdc76d876305e63f3c66f80a10c9a03ca179c4e305f20bcc17d8ced19ce33ec0f5809b139519d67f78cf68c9b193400280c919d233ac328817f211a0da40be46518e6e3b843288ced0e7e1e94aaa465181ba09dc67180f501920d8c1398e05041e3d3c673464d9cbe191601f80f500f9190e16c9551000a032476d8edf1e12465c30dc17f211a0d440be45cd99ba07ac78e45978c021872130c679013a33ca035cceb19f2550c67c83bb19d233ac6709551019201ac16c829b052232dc671821103223f5c78383510e6e1cfc7708eaf0f4a09742cb87ef0c4233b47d38f4f19ee) (ReplayFast.packedGroup 6 0x4e52069c1071f99033e1eb83848193016c58840838d2a1434341406b813e0f5405b93a4802b13147ff400d89b242ba002c12d19ca54ec0028351025a33942d58cb7002a33a416e82d7010633ec6738cf100d638148d4865b0c9244746794005825a33940068cdd0b5632dc6708185002a042407a80050192033c67482d705b6339c67682211e1205b439b8f5119bd033e0968ce5002a003466e8109019e339c8b38ea6819f033c676812d19ca003466e85ab196e33840c2810901ea0014064822102da337c7608efa819f042408a8cf5025a33940068cdd0b5632dc6708185002a034c06780f51d8201ec39b8f3522a905b61e090631c1e16cc90d412d99d6005408480d91e5a33d416c8ce9052e2d72041c01505b633b416b8ce705ba33ec16c8ce529e2384a00ac0150b5606a40848117025a33cc670816d19e2003466e8cb7010633940b887370ec63abc0b790190c425434410412d801a33742d584f909ee04b20b8cce1010633940068cdd0b5632dc0c281a90212045c0e8801502da33c407a807b03da000c6778e270c4244249f140839cbe003466e85ab196e06140d48ce903a2042407a80dd01923c1c39b873f1dc21e940b88ce70fde020c6764171835233a40e8801502da33c47028e1302e106a60e8801501a2003466e810901ea03742d58cb7019204547f48cf519c233ec27881a9030a33dc6728ceb2a32195c67641d1802a0d440e88ce501a2003466e810901ea16ac65b908d1d4507461a880d1001a337408480f50b5632dca6b8ce319c20614a908f06835305b467885ab196e13c42798cf719f6192c179416d801a33742d584ef09fa13ec67a812d99f604b467b40c7863e5082041c2131e9d005600a80c719ca020c08480050192026c04e809919ce33cc66f82210782418c70785992435031e00685ab196e423408480f502da33a4063840b03a20962063c015001a33740638ff30351096608480f50b563c2465b41a982da33a40068cdd0b563e0c65b40c7801a337408480f50b5632dc04d8099018e339c66f919b1d4505b600a800d19ba042407a85ab196e33840ef8ea319d60d4420b808301360264a774083801a33740848ce103be03d42d58cb700ce1fa4a734015801a337408480f50b5632dc67681eb19c206140b6953f021203d42d58cb700ce003466e8ced03d6020c7688edf0ece005467283531e4e00448784015802a003466e8ced03d616ac65b8067021203d404187e90e6e07b467781a9007200fc67182190212037406c80d70b5632dc00282730c4200dc588843719e61ca467841a9801a337467681eb0b5632dc033810901ea020c3f48737035107b62d58cb70082042407a85ab196e0014064874f00f5020e6768ce10b5632dc000800d19ba06147fa401599da00540418ce4835316ac2278cb68107020c005800106a2003466e81eb021203d42d58cb719c20614858807a8107003466e81eb021203d42d58cb700ce1fa439b87770352020c2758cee8353003466e81eb021216ac65b8cf5022a3384674840d1db1020e0068cdd03d616ac65b810901ea036406b800517d233ac1af836b0106338c01f8f10810708648384015801a337467681eb021203d42d591d1196d00362d58cb719c2064412e80831d5e042400a80f501be03742d58cb717d206a41a886eb03da33941888f3104b2339c192800d05ce33ec33b86c92a1615a4678400d83da33940418eaf03520d447988ce70212005418882590dd6097467080f50b5632dc0338fd704b6338c00682890fd2474c0ee8f4284bb042400a811519ea13bc27893e719e109660f68ce501063abc0d483511e62339c0848015212a338c8dd8f8919d907b6a7981a9802a473c064800502fa020c4088109002a338408a8cf501ea03742d58cb7035233c42b681a519ee078c2e583a30512101c0408ce319da0fac1f48fd68353020c3ee8109002a338408a8cf501ea16ac65b800509de42949fd8cfb19e619e467382df0ea2078c88f867481071cdc0848ce101ea16aca728cb6802b16ac65b8ce901063394321877b002a33c42b68cf719d216ac65b810901ea33840c881e30bc2082c675840b081a33b41b2931a802b33a40418ce505b207b439b87dd1d5e06a412e8015090907b62d58cb7021203d400280c903da1dd40be41ed8b5632dc674808319ca042407a80d901ae00145f486eb03da33dc2b3864500fa3c24671804106c208748388cee83db0b6427d9515021203d41304083800a032404194f302f9020e674810901ba2fa40bb808319e215a42b8822504e6420c0b8c63f07fe33ea041c17f021203d42d58cb7010605fc674810901ea16ac65b87dd19d609dc9fd8ce319e63c1c3288621090e13f467d94d52ab5042612f9551021233c412c85cd02e2143c30d8cf682e3042467880750b5632dc12f817119ca554406484bf19da41fc67381ed0c421cbc757951083db12fc67685cd077633d412f864d19ba07b43298cf68c9b0eec67a8259021233c40b88ce504be55442d58cb70ada33dc2ef86430c8f1fd428b44bf8b9a042425f8cf08b9b191c67380a3077633d412c810919e201d412f817119ca0b642d58cb72aa2019c06485cd1da20274679850901e60bdca94464784b2097c0b88ce505b216ac65b955100ce026c76885cd8b5632dc12f81710c863392275c04129f1))) (q (q (ReplayFast.packedGroup 6 0x38c2024225844a18ec137832e930314ec4c04a7b87d20f9c53d4a8395062a3276ac0ff231d365e76a8b1487670f941d94d939b2e364c34f8dae9b2f1aa434e8d969fbf180433692029faf0a0c1c14fcf8cf61b22170c2e505c236f27e6c6bf228d3f0e702827305f625f27dcc6c10af1286611692089413282450c415987da39c20a4c14902b200da760c1dd1d810df6194837c93bb07744ee437580820dd2793c2e51e4d3e760ef94c09f331b3ca554c978cd2325a7c5c09b28f13e0e1ed921c95bb16e456e4cf3822a33ca67bc71d19ed17a61d48e3089bf17a426f4f6f873e47327abc6012541087e10f943c9ea3525c9e84f4f80765182304c6e70c113d0e28090209e77060c9bc401b805e006a79ac097287d3cc629d946c837f07c40df43478cda0d1a796c6eb23553cae03793e09e3f046c7cc4f1d8a164e4278dc3d527493c5e2a193ac9e270ca49b24add8e0a4e72040c5bd24a5008e0c880808037006c01145b18b622b7277dc5b7200d3b9e19392929db319f4341851123ad3b1624d8f8a9ceb017473a4ec181f2081275fc3a923cd07960f294529d77017401b908504aa1174a0c436b80e2028c10d812100ba00dc29881f7077a0dac7ac4ea780b610e426c84769d4b1404a184ea380aa12a471184dd1e8e091423b84730876407274ec3c101b603749be92430246486a744c1f320fd105620a841b0e191e660c387989cd7057c0a691b69ccf32dc7454e618f660d5a72fc687241939060ac8e2f88ce157a709c66d25cd3806138822a9bc31c742dc83db20aa0faa32bc66f0cad377e2dc85f69acf04d49764d598d12100a6a2c4610cde481a48bc66f122d33ee3fe86c3290533e69d382d299ef16e42f84cf59b4a359c0c28cda99e7141c2974cf1870205f2677d3ad099e03cc676c5d915b133ae341867d19d30bdc34a4ce78af2048498f4ce5857e08aa671c66d229133866c38d5f030a33421d7cdbd075e3702660c29d197f0be41394cb78a7623142ad805f08ee00cc21e84370ae615e40fc819502fa3fdc8724be99cd60d5a5b9c3f1064a40fa2fac047089a50bc055437784de19241bb8225065d0d761ae87010d9e1b446608b7305fa07ec5f48cb7197e0f6c0ec81230142144c2fa8ce1235e3ebc27384e51dd62d6c08a838f0855338628d8e2a8beb0d743808cc116e62fa465f83db03b20bf40fd8cb70a2633848d78faf1dd60e342fa4ce18d6a1c0436786d10d72048c0fd82fd0a26173c70783c11f5e43dc26992451c5615e408a819508550d7617e81fb17d232dc65f835d081206ec41491c68c671c7438645f5862210aa1aec2fd03f62fa465b8cbf07b6076409183f126fa33045b980a10dd618cc7d385f521c60db41ae8609271a014402e82a28c671bac17e81fb17d232dc65f83f10b3a3e9c31c863306de15e2660cfa7197e3384671865b07c61a1c3348cc099c743247d34ce19f4e0bf4289807500e61b9c7cf4cbf85fa07ec5f48cb71eea10141ea81b703b21bac65f801900e201d48a28ce122520592670c2fd03f6101465f8f750dd601c4192807307260dfa660c9410806250a65fcfa705fa07ec5f48cb7080a06ec8e38f750a260f540ec83c1036e0c94050860721ca1a0c65f851b09d2017c5888271045633041c9883099bf13bc8474cdd83be0812660c6eb064a0bf4289837f26d2470c7cf856702ca1b443194cbf8dd64ddc87b84d320de51bc9224cb783aa513c8a64be98b6616e48e34b7383f60bf42898fb120fe02847dc944f124616cc7724b5d831a3e42584c18d1ef127760c593b493971c7438c83aa92e31c6c1eb930c922f118430f48d980ea4d9a27cc4f92a6922c60188035256640bc23c485582ba052c8db4831868a4212414c71d21cd03162c387ff10021f743bd848101a20314102413f89f61784240813f0b0d200e1f283ed16751fb628084d28f8b13dc2f085c886eb0dd49fb47c3831a3e4474e8f788f2f04743ad4795a9f213bc8a5479383aa015c0e9479180ba01640eb478d9c824fea3c4c267268d1e1e093923e8f0b0e4c13583f726851dd62e985ef0a0615d23b6c39302ee1bac1378e1506fe15e435d86c5092e2b4c3b5c08503451d3e1c58e7a80a71b9c1378e89268605dc9b486c70d761b142bb85791f12143c0fd849701e62b4c177808500a60a72397c68305a2143488145d18ba22b62394c0910cd20a9a391c03505820bdc8d6470b873e4d0233ac2b907a60b422ccc15d0b310df61f8926b02520e341be4657a7b24a2c81290cd16e5194e9368e67247519461ee93610699193623691a08c8b0f5c824438587ae502c02e838487130c741c4903e8c870f840e9461b8a8a125c2bc405380ba014c0d045fd863a0e249a345cd892644922e5c3dd207516ae1ee82411fa1166612680c68ae30f541e245698bfa277225fc51f1c5d12162428e010d3e377a242c69d0d423782227c70b084910660fa8e0e87ff0ffc6a2818f19810ffe0c48183197d0fae38e88b087771c6c8a492770502108a1b5c60d25990d9e89e8b0886cb14eca41436187ba0c8c0a5903a86bf1b449eb42f388be44ca16fc6bd20610986343897c84bf0f7c80f425d857e43347e0425b828a416a12cc2b90d0507b61b38419080d07462658682835308ec944417188b2157a0b7c3d5122d05b61229214825b0f6c21341098e06) (ReplayFast.packedGroup 6 0x19bc0378075096e19a4436897e910f039c72286be90d3260c0ad807500de19bc259846112a1056e434815b0b6a039c42cc71d0bed056e4a0886902b624dc2c288589103097c07348699282218c073825f273e2502431c0e712660e8c2c1885884bf1c741ed842a82b7056c8cc420d82c2097c363855e840f058412f86c70ab9030610680c1040d216e2c18965246a216c4af485d8b5e4132136ceaf04d9213e277848081d3090412f40e781ce03a4427893901ce03a4427866912fd216e03a8071211245742e08e5e909f198c337893c81d34fb4074465984924fc2074c0e700ea01bc49e84b510b621a4074895f0b0616044c6942b126d03a649e8465110d039e42e884f0cb2188442d890d01d603a4073869510c6262489c88e3080e0fa4799818712ed213e32c884f1305217632c884f130619c449c8659909e1964337866d12811966427807500de196425a846112a219640378075096e12d423080d901d650ac2964659909e243407480e7128244e44a188d3080e0fa44a1862101d603a403a80730cb21a546ff8dd10c5237ea427c85d1272213c80a824510f9213e427829710fa0a4423e892e90bb2174337886d931245bc91a485d80ea01bc25a885d10da2204443c45f129522062c1895890db01d403784b508c2220403a807122ba480a42ec85b10c64d34424485b909e0e4c427885b10ba0ea44a0485d90b624e4436885b1152234c42e8887127a17fc8be48878cba12e4438c22d2029217642d88d3121a1b6432d86630dde24f44158e0d22ea250a42dc84f0752217442d896302aa16f481a898290b7217442d807100de21c4436888702aa0672443c6d91166221c377865d12b205b44af488780e201bc41687a91cc604d40ce487190ba221c94a888090bb216c486807300de217417f88970db221c443682a10cb619a4377882d10561ea4706889c88fb0f8423e489d80e201bc0ce81351cc6230c8ba88c890e3213c1cf822d113a21c412288bc913b243444b885d05fe153442d807500e249b425c87a70cb615fc706893711ce15d42e091e91139225e42783a910da225c481c66f1305225e42e884f07520bfc0398897290209144c146bf8d7e01d4038913f0ae923b62308f5691d719a425a485d91d6217442d890d00ea01c42ba85c1226e264a475c85b0db224342a680eb01d201d4038806f0aea45742e088eb0b9e067409a815311da1bbc32d84b7096a45f428f8e210d2a23a499348ed905a20ac3d48e0d1cc647a446448eb8afe24da473c07500e601bc25b82a10a3e091499348c79d420792436c39f109d216e8b7885a90bb0ea4427485b909e23b442d807500e2457472f923511cd216e1d488ea82b7056c7e6484fa37201d403791cd238621b442784b10a3e216a427d1cd238646e4427890310b921b68e6884f238621748cc81611f99213e8d5884f1aa6231c8e6891110d9213e8e6890d00e601c48e1916d07c60de442783e910dd45b603a8071211245742e0886f1cbe20ec32e88689aa747348d5890d1aa604d403a807300e245b4436908922ba17044378e5f10d2197441d83e307d20de44274d53a3564734038806f1aa6068c4364d53a112170403a807122ba0cc42a6806f034601d40398025003205944378d531a96397c434862f0c5248327dcc6c71f714736038806f06cd470e03892b0a37b05841ef855f0d8e0d228dcc07100de068c1b38858a36b092414e465980ea01cc34386890cb224f28d5d4270cda24e4492c671284d2446038806f26e92436486807500de249433784b508c224428d4c4651ead397e03a807322fa495c32d8e5ea3431b1c894919d857e0f2a8cdc05f2591465e15c901b07921b1419281fb1dd2405a1e1c6c9078651328bfc5310cfd45b60378071034145ae33e868305ee5132828c66b08ca1bdc38190509c271b8c70951678d9e04942ab8e74a2b31c140e951579762170c5dd515587c20b4a682c097013a34122cdc59b0a164dda2b8c5711c1d121e27e8486a29b0f4c1e2514b8dd615e48ae86c72289451e7058560a28b4b349e14ecf80da13f4767513d8aa604fa228c55300961142894c54b225144ee48d8545246144ce2dc8642a253152401b511f83be3e4288ec66b127d446e3008fe99fd233aa88cc2590a1a405a889c6012415442630782b70cfd14560c48514a1fb381433f472d87a61cb2861c3dd21853c9e0f58353237a3c9a87dc0a323b13c1604c8f04a1ef036c077852e9f771b3c7dd50f5879e0f127f9cff31c6543c603780512909439e0a281ce86e70dcc65f50e38a8615da858cdf9280a3732853c60d09a21a12852c4012552413a851d3572781428607284cf0b4e16a47d886c30d09423e361867ca11b40643738576a0c7418c0e75079839e07642d9937ca0df00f407f818b00f541962bd84aea0c744640df505581360b5c7685049822a14ba4bec2b912f940fe363853f0a824bf412f4f339e664262045c08b053908ae15b822aa0770adc307822a97d32fa42084e5d9cba164a818c53b0ab651cc80f9036a043385448d501f886e2cc20a4c53b118a51cc0a484370ab52c5e55e8b16a01b4d5c01b860f21c9401e28684d2a00717548704ffb8552521a099c17902653fce598915c9fd31a4c7ff44638172118c25f4fe38af64ddc2bc47a3846a090c01b420b820a0c0c3d1820a8c77)) (q (ReplayFast.packedGroup 6 0x2b261128de11f6628fc54d8ac9105a1ea456d8317066a08b4a0a4fb396f62b241128a3f1056383415c8fb3200a4b0c5bb4fb3857222b4343938520093ec63528697253106060c092a29e530c7c2cc901b036e1afa6f0cb7b15b6089459b8de11e522a6a7bdc2ff26293ca651f8f2916be1a9405d927f045a19d2794c3e90db2100c34d87309bc3089400d8de11e513d2e2da85f09e83173c8714f33a11a15d241cc3e109b702ec2df81d4844b08945bc44618b6a3912112c46109b6470411288391d5b2dc4734924c90730f6c2de871d0dce2fec7dd8cb6844b136c8e092330cb63ccc23082251cd23b62112ce690b7a1b3c1d5853b0dce23147988981287205346738c211cea089475644db88c23ccc26d883916253cfe7fd8f9690730f6c2de8b7b15b62a6c1f688391ace3a0226dc4610b7a136c799c461294e378239ac30b1f1a4862096c71d025911865bc8b6715b62c4c7998b7b15360fb418d86d508c22d7c51f869720b61c4c09a873488c33ccc5898b7b15362b6c1f68e81107204d40d38a3f22661182799cb791e532c0c7b78a3e9e37173c67b4f1787323dbc8618241061605741538f8301252fee4918bfb19ed2b7e0a98ade96074f4c5b34adf8b72074c0df819e95931bbc77786d915bd2af6348869301e5200e55e8ac9157a200c5814b178d2244142848ffe957b2c5c1f28abd15bd3b669278b789d8f0c1418680f29d87037417d809305413aee0d9894a883b0f8420e44db96262de459b8adb09b62a6a756c2a31d5a0a7a75ad1a705393ab608880929d434dfc0e94de18b7a05846f0855c9d1307cc0e949638622258a00cc019234139d600c91669cd700648a34e5f803243ea72ac0192295387e00c91289c1700648a24dff803244ea0a4c019029137f600c900c9bf7006473a4de1803240fa3d1c0190f45374600c90a09aa700648514cef80324292620c0191db1308600c8e6a983f00646774c1780323a225fdc0191bc12c8e00c8eba84bb006412e4651803219423b6c0190ed922c600c88b08f0f00643c34b11803246da569c0192609215600c885480a700640294a4f8032293a035c01900d528f600c8ec2819300640644993803241c24c6c019281105a600c816893130064763498380322b4a4bfc019204925de00c8b2292cb0064910496380323cfa4afc0192831256600c92be92a30064957494b80324f7a4a1c0192665250600c94228caf006432b493d80323c6a49cc019274124de00c8f1692670064588492f80324e32488c0192731094e00c8252921b00647da490380324d22473c01926c1146e00c851a91c700649ab48d3803243a2290c0190a41232600c92fc9187006495448bd803237f2459c019205d020600c808091530064866489d80323ca2443c01920fd220600c8e5490fb00647bd486f80323ec2434c0191f65218e00c8f4a90b700647a0423f803208fa42cc0191c3d03ce00c80f28a3b006428e4037803200da424c0191c151afe039901689b70f9436c83191d0620e409a81a70c8628fa230d20516e1107605d82d087ff103c15482ff21a10e6e1e9919684c30ae4947825884bf4e24086831281cf039c1e0900a81d7144c3e040e78996074434086071f4d036600c9129282600da03ac6c900e70064756407180324c5a037c0af0e590196154826080530e8c210402788b2411a012c01902ba28f200cc025003251440734025a282006600c802701ce097c012802902ca0e64230402980ca009c1cd80eb00520064037828900e24fc423d407180de4fbc07380eb0b7e1072037c0e701d60c2c12f83fe80cb009c1cd80e707b603ac12f840b00ea01cc0378025003211841cc8297082e0e3414481650966036495585bf0c3e469447184d7083a01940388353185a2f54620803f289101c607380eb08c2105c00c825f004e00941cc8165073601bc03a82970966036495583db234a135c2df841d00ca102c6198c07231a2f6a032c07500e601c40378065184230545fd8c1f179e307404e84f501fe00f40c581e11d6a0b9460b40d9873601bc03a80eb08c20a5c259801904be009c01280e70732059418580d90a3e21ba230d1cd08c10ffe038806f07fe2122013c5bd1fb216f436780e701d610741cd845f08ca16f407580e7061601cc0378019004e136c12a82a3094e21647e644db81d6039c185801901b202f42de83db02c20762230c25f01d6039c1858848873703ac073830b10f9097e073807100de4ab20adc39b207903ae12f80eb01ce01cc03783a3054903ae12f86bf10d2056c43180d927de01d403784b500e60a84075852d004e118426d885a90c7039c06c80250032147c431816511ce21be05e93b090c701d403784b500e60a8401386cf08ca16d442dc88714551afe12f886902b6039c039806f054a250443186cf1f9a45a4844425f81ce01c403792ad0cb621a40ad888104be129c35f80e70e3a33dc09685c107c620ec0738cf70b82260442d886e84bf220407383db02b6097c43186cf0b7a18cc891425f81ce03ac06c825f0a5d2206481894090d32204434486d8e3a10aa434c86901ce0e640ad886d2246129c8de486d80de039c1cc8073053a09244c1893700de039c1cc8073053a09244364897849e0b4a440c0e707322202436c57f12b121a6073807300de0e64152415b90d2056c03a806f096e) (q (ReplayFast.packedGroup 6 0x4236019908ca0b341641ce52779f5a493a939c1fb0811416682c8970a47f2cc424c923f0aed49a685f82a3064209ca92bc6c70d8215ca46cccf711b1494e3008c40a49f181c90fd21f15a600da926d10119d53e663038f98a47f03bc7ac5235833e4432918d40b1c7a102283cc10920f2109a326d4a702c21932910c15325694876281852e909321242af520ba1261a0a0a7ccf7014a10e40a752098d8245aa0a7c8e7029d481e2dd84e6a40b0294264820ca3e306246af51eda3da189c3148deea3db37143128dce88471c6c8648422a3c7020c33f51d985ee0b02754ce911c52020c3068e3a9d2319fc34080a500e50e761eb839d0e3610aa660c0f91d510eb676490f71d2214ba119c3ad0465108e66084228c9b1164326414f829e0d22764c0f11d91475e2d99022a3a325fc8e7c8e321c94736238815f10b9205640a86eea38749f45754605a2c611ac30282511cd546e629d90468e770f8436685b30e7546ae49e91ab006d194611d8650847f341411f88b2935b41fc90a464d8c9a0d224d5c9ab0afe26b22d8c45b0b6146de24b931ea35706dc7448ceea3433c6449993449f1b05b412282cb1c0a3e34337829ea33310bc3ca519788e242928c6c6c12246123447351399c0a0a7281ac10703013e3616582d31c0a3e327f9c0f723191936363864c869719bc1a543cd879a44e27e6c5ff1fe5215644a88549e5322547944fab8cd23f32327c6e70c9d337e1ec932c916300b44584661820e3eaa104c1070411173607f8cde8aaf19842e64207a94e081a093c557024d09861e9826085bf19ac16f4d058c0640d2397c0991a0905c629f817087771cbc33f439187220eea4a1d3cb128541ce03390729e5b00cc7964e678dc6399a656c4fd1959262604f8988a31b011c7e4481383d2204a60fc543183d45f6020878ca2df00fc7fa425d81460972458c01f11611f160f187c48f2f063c3cb40d383c6034a172c2e52a4d45a608294549f5713bc7d5420983c6082200bc09d002d1d6e0c7875a9b5728ec52149519b562542129c2532209439e33190e6966b0f4c8b449bd966a160c4de516d8db22bea25fc453097d45a67239280a2cf125c9d1513f80be11ea894c6e7092614ec98f50d38d923c3c2ab93d49bcf281c6f34063816e018a6efc3df269d33de123805f069d260e01984972251250624b91228c9b0c840a7864d11cd08361cf88e7128104b638e8cf71bbe17542e985250a3a2434184812c81d303a410690d30642119c4c145b58b6a44fa8aec5c119ed25064a0803100e13bee38282ca8697092477d839f0696051c32b506187322fea77dc6c506420c8c45492ce8c8b0b248304157848e055c3224729873e0c2c120872893671c7477d49b1936615fc2c289b09f670f641858fb2a29707cc774514789262562802d1cb200a06cc15e80f2a28b1b6436b8af695d3381416541bd837a2ba42d386c7271d2ba60de85a8936726cc2c18ae897832e9c2c189f097572eac2bf8bc093cf356c4f351418b7a39a489fc6e7092614ec67388c4a2774414123823721f544e61ea88c3260544a62a2931ea2471b1c191931ea20b0f7c7f0834f02ba239a87dc3df004a239c1a450e983f607dc2ba4ac987461ca22e6c6e70b9915763768ac8840f16f40b0939b040e15742a0823ea1cf17fc9dc470b84921c2a871c6d50e2543363d387af1ca1429622e8902a1470f8481150a180b201740ec45698cba15a21b1c2a706c60a82846c5472099394e2dc871d1ca540fe81f907e83cf079c844c6eb0d9a48cc32d8601202a3f0482f9203251641fc4c6899308760c948b5507f849608e401b5071884a17c443485f6824f049c5ad4f8781ba03c4296441388263e1a82fc6cd0c024d2a826c6eb278d40fe21b8616a07b07cc7aa503588b6185a459c61f08b622ca7f9c6031fe5279e4f3857f13b540be22a890299db150c676500d8d9e1b221fed0f30965058e1fd83fd01e5053e0b1814e8c9f1b0c2b2864e9fff00940ec4f31a8d615724e4c1fb01e5260e22a803680a70e4c029476d82f239520f3c1e70cba1bb48e0876d13da160c82641e78dda079c3b68fff139209bc4c1858316cd260e32d860924661b3c29d89151e6230844c14fff8cb6181c7e64fdb8b9e49ca3b6c1770eda3f6c8e0476da4661db27f2cfe50969053e0a780369def0e3476cc31108413ab6776905f1de9293e1c68bfa83cf196c0f38b710cba2ee41378fcd0ed61b145cd92bd0b06279a3b5c5bd2466196c80641e783ce197481e8ed903cf079c32e86ed205e0e3c13786e92466196c0bb876b149d079e32e81e7207a1974734857f1745079e81a8ed904de3ffc9a186ed03ce3ab4a4541e784de48cc32d92fb012252a41518f8905de3bdc18981e721ce1e8a7ffcfff0cba0e4c81f903ca09b2e8c3da8e4aa07f3ffc81ac3931db31bb4919865b0afe3b642c289db0b7a40368068fcc9fff19747ff9035207b16144f650358cba1bb4817ce692171409634f840e9fff3ffc19292330afe16144ed85bd21ca403661088c49fff09bc9b44ffb87e20e349344fcd84de4ae2464c8c928153ed61e993ea90ab0e649c0831f1c9a08dc12386d110aa1e1c9434ad38a8a2b4a6f0c1350abd2b265648de1044a28fc8e0893b079e0c2c5af82b91e0622b4303868320da090c34884c9121a25427d9c3a310d9) (ReplayFast.packedGroup 6 0xd7e1a38895063e263c9c08e3d0492033c36886090e160d7c1e39005087a070428386328c1338c41a39381063e033c368871f087a0d7c18f86d1112a110e89d860d1c7a091c11b921e887b4b841e3435f9eba0bf49254347868e44ec3f085bf0c110d1e1a391ad068e0d7c21e84430cf90d7e1a3860d0cfa0d7ca13835f0872123c3388b5e8883199c912435f8872123c266822506be12bc25a81130a590d7e21c848f044a033c38f84cd08820904861835f039a0b4c14c90a90961110621c848f14990d1e1a3843d088216fc3f0913b086e26ca220c44122761826467888488830d1c2208443087a14447188cea891f09242cb4441891e3dbc3688347087a110c220920920a5123e1a384430c12122e247848a8c130d1c21b91bd139910f6052843f22750d1e426860910da0d1c4d98cf70c9a10f489d847911fa4ba221ec035006610f4229839904824684679847c936716fc9e69337128344ec30688e78e4621f2436c0cf0c121c7c70c484d8c120294264913a8e532ca45a883e515e91c2e06e80df0d2918263048f6f0e162932304c6090e52263a304c7290c123f82394c6c12245180e36e87131cc22102298c2bd10f9122e21f848b19d5108e577933d07ce0fa456043d78146038c46c43998d06476433e43898b2e24cc8b5415782ae2f1a1c2c5b721010d2e3608940841b339c21f8495092e33aa0a3c31f11ce1c8c0a3415b81da036c18941478d8a21f447340cf87320f5c0a380cf00e2056c04881a313663ecc436830903ee18249184147819e4dec0a341578cba2f120a3c0cf07ae0e641068e7b028e3f4411b831d0b56055c03886d107121e14298896113d508361c280cf00e243141a5839907ae0d3c8618157041a180c9028a4c870b108c1a080cf02ae0f5c862820d006601c43688ad3091a0904067815707ae4314106860d006a01c40488603240a10e41c284b0884701c4067809107ae0e64211830b0e522ba414e4423a18a393436086c7019e055c1eb820d0c1a00d403880910da245ac902843f087212d42588669070b3e1c1ce41538322368a067d06107ae0e642118349070a0904067884d048e054a464cf2305f249cc2be442388460e141cc88c907e2108413a936c93d723644b8d4591c1523260388385046e091c211814b11920fdc4b082410a62236429883f723c525863038faa9193108c375814b070a0d04123824107320dec13d82791c2e09ac13788c901ca1a5474848d98c1a3a4471d8694919308dc03886d11192264c7f2487d89921a0a42dc7b51499216622a848d096921562c189ea8c0718343014423870a09044268237004a091c3c3842310aa134498e485588460e14120884d068208dc012860d02960eb40be83d700e212342ba8ee51e3a19f237fc5811749180e33e868305ee482a211c385048e431411b814b00e61bfc21182410732108476486028dff1b441c28247046e0d04862924e8d0b1fb48324633a1aa29322ebc4cf0bad18261248a4c8c073d748bf4423a18a0e14145828d061221f421183ad029605f4038848d096e216c2ba45fd8cba16c64f6858317450eb60d983ac88470e1412382370612052c84a8275218a21f414686091d511026381944e875b0fd48e5438580e20e6485f940b218a0e14044918c873b0b048f1438580e20e6485f940b06420f5c1a78385054e0a743348e0504e6057417d83231d210e160388399217e431471e8321220a0c2418583850cd2123ca3d84b5096e114c28390a8870b0b04129c6c523c5093e57f86ee82a74634038414fa122024c028834e80e30e640a783d70da2054ca058385063a1bac13c85fd06fe024c0bc823701ae01c43068e0a82a7053c1eb90c5227600d4019824f26f6054c9a08f6f05260a2c13c842b08421824381853103a63b249be8f5d214d093e862913b004200cc0a783d7221a024c06e80db062210ac21087030812075442a81bb1d3a01cc8f1424d88ba18720cdc55d16f1053e1eb86d1029e16e4319414f829e0e64833940b21be27348a4828d0739053e1cc8bfb07320f5c0a7819b049e0d844b090c710b24d047f09105086e08fe360931e833743140a78f6f0336053a11dd1050476093487d419b87320f5c89d8241131e0c2c78b8035006615143608422829f053c969884d0732053c129802100660f5c42c819b084210ac1d68703047e41e474481d308124df406e85b1017908fe01a81530d0a32fc8da419b909a0e640a78253004200cc1eb88590c0608fc37f81532682066c32290628dff0e643428309049249a2301c14f204e21341cc814f04a6180c1eb8153051a3a3c360912311b21872342c0330dce46da0a7c68507320f5c0a792d1069205841ce89cc875b0eb421046f98da219cc569913a829f48841cc814f0dfe0c8c36086c70d0a21341cc913b073a4c7c24b86728847108c14e931f0c7e19ca0a7c321063e1b1436086c707320f5c36891bd029e45aa342c68512e21be41cc92d1051a1bfe37f89cc8df32134342897106820c7c19186c107320f5c1848311051a091c37c89cd033605d483180f30c8a130c2df937092e30e641eb85bd02c246f467b864d0c8a0762342c3991fc221346ef93411c7a44144e68321270e1b14864830912e2125421f86950d0925c61cc8fe10d820f5c6ef93411c7a0d3c4e686c712e23d6c2be81fb20b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc41687a90ba2398c09a89290c89174622186d90dde20ac706882d0f7200bc90a85d10c66281232cc5b92436307a328c59708e2117444588c3120619363008ce5242a16aa322c6cd1116165c00c86010b724fc490a92b3073a0374078911b215e04240e7859f0be118ce487806580ca51a2304c02f13f117465468a8b22ea2a1200cce530b720f540dd843d233622f400c85d119dd17f66768f830b660f842eb8c1f12960acc16544698dda36ac4ce846908ae24e22e5ce4f0c020d3c25545b182ea4ab22d5c6011c0a3f0c13291e28957180492680ef02fa12ac2ba851311d115a61e982b90775082e16d840d0415156e926832301e2089c8f145558eea4932261c57f10a912fe15b91dc89574934a2580ef26a5123e5b58583139d110e32d901487bb036c96b43d7856e0eea1e8ca71074329a42bf8a58873f131407943878ca200da1b0c0590c890d362c289b68693160c4dc431b8db20c6c45d433f88de187219ec46523f50c8e1ce80f124990c865138bc6863b099c135839c84932e942c08bba848f0cfc869415d8cfe1a0430684d2805f05742d5802e848300dc3c381210aed05760ae8249005e0e1c18e8fe0846f01cc47380368117022c07942078956156a0aec02f063a05743688207112a38f411b824712e2183489d420782ba081c526423f8a2633aa103c3df0b7e1f844a0419b8cba2bda0aec387005d052e3948ac3159d031e2df84cb219e307a031c187082100be01783a1018e018c32c94a5091e092480a8297073e081c300834f07be290c44b836112f223a467580ef0a264d4a067c4c3099633aa063c0cf018e018c32c94a5091e18041a7802f0492405414b865b073e2bfc377882d0f721fec0a583df040e057444b83611c7211f44bc80b5055211d44748ceb267610ec2899335033608fc2e5419b867e15545b7415d934e160c52e414b8296033c0178063294a2bfc12490150cb61bbc4158e0d105a1ee406382970cb2123c1ef820702ba225c23e897911d21a1c1a4840282bb281c0ae8065080505765039099144a381c50a414b819e018c32c8b3b019e00bc03194a515fe092480a865b0dde20ac70680c70cb2123c300834f052e0e7c0a583df040e0d3436386c10646066c44b897911d233ac077851302fa15f20a5c0cf005e018ca528aff0492405432d86ef105638340638297091e196402f820702960574959847d0337281ca3e415d926623a43438803080503a62e9924c818f033c01783a100c65294247833d0492031c1e88601063e0c841cf8659202a196c521805f111603a40a5803708b6294a074caff0dde20ac706805f063e0f4444580e902ba100c91d83e3078e048c506845b006d057657f80e90dde20cc3e7805f063e0f4434388e91266048c1e383e324a103a602f831f07a2222c074840307c60f1c091803708ba26f2074c6891469018e031819b02ba09041ee88cf01d10576031885b0335018e0ae8063019e00bc1d083d70482110c5e18bc716020f7484c883f108a1ee43e78b551656499c57c444387ae0f74120802f0742057403180cf15fe110c0ab8b57165a1bbc41987cf105a1ee49338afa8887018c0ae80cf005e0e7c2d8865d0d12282420143d7805e0e84538802f02ba018c067839f14e617f457f86ef10563834503909914dd057601783a1067a0f4444a819b019e1b44221833d063e0f4444a819b019e00bc1d086d1068a05740a5807306420094304871f21fe293219ec31f019e090415c8f03060a2cd2190cce5057e09941a1422b8ad21bba0a3c0bb097d02260448191030e330a044cccb0312355a031c02f033608ac1ef806304820d341cf83d680c71b440318237005e0cf47d68247249d018e319822b0336181c52683df069a0c8c19085bf11ce4a9c0a380370112018a319c6d1019e00bc1d0819b04560f7c44a8443818e08dc1238a4d0b7e43fc8d584430e3d0f5e360849322450d2e08a834a86870f1420383c503e60f2a115c343005e0cfc1a2822b0da2057493b4343949a052c0ae802f0686066c1d080cf0da216fc3868fad0e3e110c0128269073319a48a3419b805e0e840cd434fa0323d9433e414786421b141ef92a70732132c0a3422b8c0e09a4115414787be32840a3402f87be00ba106c60f04190d2e9c4831286930d241f683e916090d2655f83e715950d1e92d84e6841b0f5c039414f83a618cc0ec402f805e38f41248347029e0c7c4c788950c1244ea0a7c02f1c7a0d1c12491e7033500be1a38523069608347f08249131e0d1c304820d1fc2091c1a4814b005e033c124898f0802053c37c91c11bcd0d062e780d8841b1b14a2c913b00421b0436383470b7219341a09341069e1b1c36086c528b2083489d4341868209040a3c32303b2051c0e98633817a036c7074609949a110e22984c90a3e53121a5d2332275053e368814f112a0c7c221414f829e3f841238237068e16e41a5802f013e24421a5c6d1249d053e37383470d8e193456f83470dce1b1c32686330642033c1a5913b0c12035c249814f2926420c883464d8b724f2c7f885cf227610fc2b94633868e2b7c319834b220e44ea319c6c70dce0d1c31c86330b9e15ca319cadf06461b1c373931e8c131b1c89d88750af110f60dd85b30a9213442d4435f81e2492a1a3c3471c7a092444a831f2276263c1af91ad1499) (ReplayFast.packedGroup 6 0x4efc8e3864e84f340dca39850f238a4d0c13c8a4a8b9702d42e5405384de05dc9a193691c2a400c31d8052879b02441e64a6f846a263486087a294bb0fc48e9495fa05e257a51ac4c908a653124dec3d50b7e26f2467c7a90f72233a23cc4792791289e78c899d81760f842df905b133a0752512c607157a498250fc5bf016e484a1ebc60f07ad285615b841c940f095410d8f72940b38d433e86830162397a4fcc1b7079527ae36180730372402a11fc23f0cf9277e2648036939f3be47a740eb87aa244436180ea937b252c4db898881b316cc92f80d893731324229860d25a9130e26189de92ab181c4aa49b7836e05140e949b3898a141ca6249ab8a0e19f24d3d37f0aed263e4c78092933b048c5ad44bf897e1cb24c7c1131d0d26268d6867f057e00da4aacabd073d252e0a892f092830f6c36293970c1e1834035893d1282017c8d244e189ce1384256910c9283183c30686c50b7e43d4035867b09cd2446265931c921f26ac2c1858515510e7e33f867d057a0e7a075c5bf099645448f081bb037a03aa47ec4cb22a223f455e8cea91fb16fc26581b50b4d239e2df80bb07b63ecc9d39218869b4ca44864349869a0d2458f48cf9c92359c4bd4895912a24f245dceff1dc6074a454c77d19b902e61e982b91e0619d429f809f0172230c4a8835f0ca1225e15c8342912b0afc4a84885a4da27da436c5b712aa391435d86b710d921f61d1809106160f641658ac9227121d634388ac8aab454c2aa858e81cf132c12c82610d86039a436c2b920264464836890c8d270ae4456869306852166367853b10b24604373821d1c8200da3f0c32b0fc121568098e7d1e0521362c5857a8337079c0cd47fb8122044c29541af85f606ba3f0c60f19c9182e44592528b37182c2cd45318c1a14c229fc60d10f9009e29f802685bf0b7c8284377805e0dda3b5c02f29010f7e1ef8ffe8e770bc47614729805e3daa0d7c511035d04b6491812c86471dac8a040d986460362073c0e723c11be6078911a8cb3037c6e84651821a2622326c1d902464df22f9c7b91f2d14962c18b8288c31b3c23044bf857209849328fb50a1a3aea20dc2b9202e391c55e91e2867b511c240408d8a4a023408b4323814202942d3428787b644b20d0d21501d34fc40748633003103a637680e9034227320d2c0b52725068637690150b2e180420d80e90e3e00640d083e1224e477485191d705664934746839326860a048aa8287039a06920d0c01902ee1bac80a83930b2e1804366864d064a4da48698287034104260a88ca081d30064319833d0b2e405400c802f01d2449c9f88a3881d3180482f8b5b097e0424253849d1fb603a42f741098b724acc191839d0bae3fc42e780dd0a5625e408485f2897f222c25f88a90ca10cf63008019067a165a328ce4f07c218042dc8ffd03a602d44bc847511d233ac21d80ef0a264d7a326d2b31c9e0e4c18e839d01e24e24675829d010a24ca2aac6871ac10cf637581771e821552126c33d049918ce445859720be11c22e9c26719c9155e13785568ba314ec22e904d08e311c422e91d0849b40dca39817716623f3412645cb8b7a057c0ec45ab8cc651722cdc3271c01156e90f80370d8e125c2be44ab8a761bac0bb92dc88d305dc0cf441b8032180420d859708ba11c444591ce829f0f6c0a7441b82de18042cb80190dda4fc490a838d069e27340bb94710aea150c9df859b238e23a21e6c38f14950c6e37591f5208505be3668e52803305bc00c859708ca2b520b7c01902de405433786ed15ad05be3008597003200bc22186cd1ca605bc18d83cd07c20eec1548acb14fe2afc72c8ae6879b0c6c0b785970c024fc490a92b306450c6e00c9127141905be3668e530b2e222c01786ed02de0f848ee84bf05664fc4727863307563e341868c1e82df283400cc0190b2e05bc445860107c20c6c1eb864480531c7c7f340198dda00bc0b79127063618042cb83e107760aa400c844300524fc454b83170db21bbc41687b910060ec4587402982de449c18d86010b2e0f841dd82b306164fc490c816d12f223a434a8ec90052172a18dc16f00320c6c376873a863705bc44585fc82df0c6c00c86d908861bb438f86ef079a16f40b785d122c204d446243cd8dda4fc46d5431b8b2e180418d83cd27e248542d5924d0ab60c8c07880df01de4a949599243215e16f4a2743cd863600642cb86011116485492680f123c60afc8cb84688637110c01783db063616cc36c86ef13f2458409a81d3034e1b643778a53105a1ee47428a1e86371b341ed912d0b66165c44581bb087a466c46183cd0c9a49dc209841b1f86513c9db829c8033006436685b90db200bc22185970c02449c72286ef10561ebc25593f1242a49341a7880306360c5c2e9922c8c8b3af4852431b90062a1c18d85d3245512ae22186d9003216e437788330f9e1b341f08e4523ba0acc25f8597111600bc37693f10956393c31983ab1f1a26f47bd848e8c6716e432c8151068112ae8e690a480331b3472986010b2e405400c802f0dda12ac9f892150b56493419180f101be4acc1898e6907563ad2255c6cd1ca618042cb801907aa19449f892151c9e493407880df062642bc2cb93f10c0248541a7924d0b5616e42e984ab0aea07640c98195053900663668e531116165c00c86d90886)) (q (ReplayFast.packedGroup 6 0x68c03b83a308660dc4060837988fe0de414c827f051647b46dd8dcd1ad237e21bcccdb0c4a18bc66c828119a103061d181a306e201dc0bf840b288a1f8c3f2877d1d3203042f28cd71bee09fc1458dc9222a36e21b8d0570c4251143ef87eb049b13d421984bc84070e8c287824c8347068c1b683a302fe102c6f88de9020e143c919896303b607d40fc82031afa054c6b241a386da068c205817f01821dfc3fc83a31be2041c277851683470db41d1837880ef0db41d1817f08160dc4784873d0efa01dc06081a306f317946f841a382fe0e8c1b88f090e7a1df4205807701821cdc3ee81a327f60e8c2b685e51bd501de1d1836d1b3a05fc1d1807706e23c2439c8745107a0de41c4851312c6027c6854389874636921bcc17f074601dc1b88f090e721d1441e83791b36342c287809f12c50de60bf8f090e6e1f741d1843329d641a46c382811b45068e1d181a280ef01dc1d1935c86e303fc0818d9e834701dc0d1436d87b60294285896303ea0e8c0fd842507d610241858311001a0e9c734836d01220a64145861f29150db61d180a50a1609369ae896282a71dec3b381e4829f028407288810a5904ee09d888b149e0e34126413b9116115c671860111161b34527806b029e1bac82f815320fe151409d916a8117258c045414f8c02222c1c6806b0f0a1e241fd839c8277222c32b8ce3149e054c83f844704f6222c1c683fb0d9a04ec1bc838d11160fec30086cd1f4a053a0a9c6331399053e82f860111161b34375838d005e01ac01a80210a8a4b340a9837106da1cd411b838922d60a3459184d10852053a1b6c6010d9a111c901916a82a7008401a888b0d9a054c72a84371f81054e445908d0dd60e340a98035027639541bc843719c9054e01b88e3263104ee1fb8601071a01ac01a92cd073a0db439a40e98b1a204a035c13b064a52647fd905d057a0afc93583f1072206cc07481532112470429089b900d63d220a9c38d07e2108407485bf02760e341e78325005e417415f83f125761bac52e8281190a25044b88b810d9103a61e7832529320e347fd905d057e30f41f8842508421c040a98a4d0c0203a41468af482a70e4419283cf07e241749358c3d29320afc7fd838d036e3bdc21287010e060e7c1f8838d08420c9461e83912576410c52e9441050233640a989a4873f196c1cf8fc11c950e7e85781d900be01cc4b8413b871a0fc4210838d02760a0452e413ba4d606dc82e82bf064a52640d98963099a00dc28482bd062228f41e7867919f21c7433d839f0276358438183f107224054342805b00aa43cc0ec4685a57643943424d6199f21c0c82e82bf187a49ac1e781b7131a358414690a11f8209526b0c38d07e21082342c685139933e61e7838d07e21092667c23f0b4529763758a5c97034bc405b812709cd2db60fd88869673199c5984b158dc24a7a1abc6dd06ae4ce47384a05862e0fa497149b18a761b8c975930908ba48fc67346e98616091437442518dde3bbc128492f97022ce41f38b1484a31b5c5bf423d84a208f401b4911925e05f2487c2d922ed1e460908f0f1bf51be60ec81d502465072337c1870312333a31ac5650c69155e3c88255843600bc12a437da0361b1412c41bd87aa16cc265891123c206f435c86c30bd628121a4cfa30df2424a12ec3d30c0225f415c92110a7e254446182fd112d08ae30081d122a2132c1598b832689006678d80191362130c0f38eef105a1ea44f3802f121e1bac8b8866f0aae2db41168eed069241741be825c80333c6c1a889e722e200bc487822b122e0062115cf1b0db208b493687ad10660cc48b885b319da0f6c9d3878b097208ac32d84930c0e4984a468abc99ef016485585ea8aab20b441588091c1a1552672c27b0b2d20d6276883491af00f446b4cc38ec61f7427d94b323293286020807b293e03fc6c54c4185660b425fdd0f909a5091e36882469707141c34a4b6d922e03a239ac2450e692dae38190b496a3371427d8dca9677079c2014b358cda4b1a4afcd931b5a36c43508d948c9f142c2ed426b87c233e2126c16d0dd647fc920845704d605dc3c4824d0c02417c889834f00b611d44998545047e15f2135c30b048a47fc0b686cd0e6a099c13594171f0602d460f908d0c9e25fc1b88e0a8dd311f40d045af8a0e33aa099c3290265115e7ab93f120be115c83f45ab8c02478a13cc95f20610936818824d0b5e09e21fdc6630bfe4a7413793ab0a2216ac1fd89628b5709bc2ff86e90d9a198c78993ab207e16aa594c60122a12c7e2848c40961f2a4c0ff89ae960b1b9432f917922be17fc365826f224a3c4c57fc43720fd2bd630b861900c2382a577cb7b0b862db2574d3891d512b9e0e082ce95bf134411f80d892bf14ec773814888371b1c1938f3112bd0d1e1a3852687f70fe40bd837880df0c94809901b07f62b5c20d830d00dd2b5e30681b700e61e8c05a867495a710cc3ca4acf9e2600da1c8c32507e20f3c1c84ac19582257a565c5bd02be466c2af4ac3861629c2560c15f1c5d122e18580bc8893122c2648448819f033c80581b904192afe264933688ef3e5423b855e95530f6c4a54a8d864a404a545d039099608fa3c4c3270f112a1619285d294ff523c1894a4b856e0362099c5470265193e375908d25ba151401b463b82ee124c48d923d0a86) (ReplayFast.packedGroup 6 0x23a011cd871b8215ac668811100aa10842b58cd1022236fc20682db03c2008c68a8097000e044c6e480db01ae1794046817f031a061c6a58d5f0ada3d646e288e300da10b419e408d812e330448f890b011a214a2b5c1e1004634540898dc9007617942b2d31304371cf43be8f2e8047044c6e4810b021a33446df8d87081a0784011408f8bca064476e9312800f044c6e4808f000e316427984ef09da373c6e28dc70aca15ac8764007800e33446c381131b92179407a821b1f364c4a10dc21b1b86361c0038cd1011e044c6e480d718b2000c01e803f1a9636cc3208dc50b9a357c2b785670f2119066c3800719a2023c07a856d1abe077c28a421b800e33443208d151b0e06440868dbf0dbe086a320c6411b0d191e2768dc68c83001c668803b26261ce43a2868484c7044c8f78dc8800f042c68a81131b92098c6e180071b8a361c2f2808f01ea47bc3a4874d0efa1fe428b80d11f2218d60c384838ada357a131c0071b8a04446df808f0226372406f8c59086e127c31a8262800f044c6e484ef1b0e19843fa87f31d9a1d1424180070901120e08586851a290dae6c3810b1a2a044c6e480f5008e198475c87f284c71aa46e6421b821633446e280f5008201ec39b81131b921f749ff408f822637246e585df1b96023c6e2821b1a2a361c04b806d0226372427880f504c6034c3f8426386d6044c6e484f104c633440888dbf05ae36f43aa87f51d9a19e49fd8dc684c7044c6e484f101ea191c01d826286d7373c1b58dbf022201b424181131b9213c407a868d0c8e3b34243448399a200ec6c3809702263724069873726250dae08986a11b91086e0478dc51b96044c6e4810d1b7e0dac10d86a11b9d086e0858cd1022637246e584830436370a241c4f100823d9a10dcdc70866361c0f1810d1b7e01b40898dc909e203d410d8dbd0eae415210dc05b1b8e04340858cd10226372410d8483058e3d8412a448399a253f46d9421b8226372439b87dd04363c521b5cd8703c604346df806d0226372427880f509063b6c82a86a106d5120e6c381e3021a36fc03681131b9213c407a86a11b9e19e46de90550c823b3424146419b0e042c6688499800e4c4a241c1131b9204346df86a11b9e042c668848304371884385408f9b96086c047436b8e6a373a10dc1131b9213c43aa87f50fe63b6c3a2821b1b7e04340888d151b0e334401d93128437044c6e48c5905b60b7416b8dc11b9e36f41b58d15015236cc10d91ef1b8601847a78cd1093216ac6c3449981be035c21b849f006e1264721864102490dae6de81131b9231640858cd11b0e5534a7e906f02fe33846d98d4b058e0daa3aac1131b9203d428b408f811e34540868dbf0dbf044c6e486a10d52373c36f8dcc811f361c6e581e3012e044c6e484f101ea3adc089806719a2023c2f789348e6b19e46de46df8c721c2a361c1911b0d044e07a8113021e34546c38cd100763f1c989468581ea02aa319c3c11b7916ae8f58d4a89b7361c6688ce103163d646a5447f98221c32239c6df07d21a2489a43ff89964d141ed80eb27160e4428380bb21b60fcc896847303a233ac15b86e708fe01844c983ff065e114c038447f89963fa49a280bb08fa3e0c204886311f911ce36286bd0c1e19dc4c9841c872302ec86d83f30996454488486810d861b1435b86bd0566402c1c8899305a5111e0eb82a920210e360dd82b9071910a60178aaa87ff387c9a8803687f709140d043f7919e20fa1f9c1b90a96402a1f5c23501b10e9e1f082d3059602d4525439f845a110a1cec8e307010e462df934510c6168a11ec3e109b6416c09183910c024844445823d142a00da1c8c45b157d0e361cd91de845708ac5978a75224e2f0a183c7032435094e82d81351c921e9c3d48ed30f920ffc7cb422b97920e341158eed0f521f24129422b94ea08ac11682ff073908ae1158b5907ce103c75687c9045a1ee47cb82a914ea10745cb425384562d6453a83e104a62e5a158c3e70176094c3e487a90f72392491c897a84a73bd417f84db08fa069c50c422b94ea094c183822b165e0ac48688b9684a729d41158b2f0722404c15c8252872308ac5978a7507e62f0c15c85aa84572f245be8bc3045646a45d4422b978629d41c88bb504562e5a1c8c39115fa0fb45e1839f177e4f3c41f87b9101251a491182a909763e8a1cfc16f17850e7623e8b96872304ec5e1438d805e2aea1c4c89720260bf479443719f5a2af21b6c2fb04ff38148f142659c46067c111c05b013e388c25484dd1e8e05140aa847312fe480a101c04f0bd642ac0e584dd0a3e526c4c741a38b3e26820a7c5051391030613282230685021604d8fbc80ef0e8c188830900ee218c282808507d638b4296809126ba2202042c1fb10d2248c0a74077818201dc1b683a306160c441848cc91b3e3674048808505320a2c6d1869d1b4a0dc41ae838d1b35030603b83a30182068c66a850f0406028404f80e11246513c2d985da834703040d1809d06da0e8c185831106120244042829904fe0a2c1c490570c420d741c68de31bd637146db81e109da041c3aa435d9c6e0d721c4c09105160a64042836d07460c2c18883090712143c1c681fb2466258a1c6c50f07b60fac212870312ee39a407081f50812074c05e814511663d14a6243899bd637b434e8dee8183))) (q (q (ReplayFast.packedGroup 6 0x357c1b580ab0e8e1d0c3b38cc303ca372c8d78d7086d7054c104812709ae3454151c0f91b0d08260a98209024f0a8c07a81270072044c0e684b519a2370c6c38375064715b46e542a381ea049c01c8cd11b8e054c0e680ad094237141918dc7039a054c2508dc509ea044c6e1800701ea049c01c8cd10082019c04e809f0382361c6b880ff26260dd40ee87371b961fa428281f9040f0b5407941279abe371c0898dc302a607340568127094637149fd87df0fc61d1471f81e51ae207046c38d15008e461a093cd5f19a2044c6e18041015a3fcc68a81c11b0e35c446393128227054c0e680ad0952126c6688dc5040e357c1518dc702264fec68a87e31c7e070409342a399a237141b58208840f054c00382a309aa081a151c1cd02a6126c6e284a919a202b46e382a303820c8e0898d148547001c0e681532466361c6b881dd093637146e384f50952334407f80ad0546372c28281f901e60b543a842a386464fda0a9c1cd01ea361c151803902a6357a1ccc7dd0ec61204009816a854733446e48d87069e0a8c68a434f820e02b401d8fc885473344028cdc9038235c40ee8b0c8073048402881930071054e04881df1b9203d4056802f283a048c7c881531ae1073607a81cd0546522a160c317219a398a151c0f5054607348898daa839b0b0437682a31b8602b40038e2d1b920d3c668949f0e7a1f540e68588869f0b040038e2d1b9201440498d870bca384c5b842c18dda0a8c00390bb284e1b8c38182c119a201440498193052615d42bb8e330c3a38c42a293c916bd0b066e582a31b8602b40208d870bc2422c98942a3854637141608cd1069e0dac6e48d8709de19843fa8ecd1db61264240436b815a137426a8d150226371a1a7c2a31b8a03d4056800727aa10e46e3811327f634543f181c10efa361c6b893f703ba372c7c893551b910b06151805f000e024c0c98d871abe0b042ba43239d664fea160c1df0546371405682c11b9219849808f908583001c71642a381ea017c21b84751e8a16fc45b80f500be3d1421b800718b20b041518613024a390c0778b1e8547001c0a293db01ea017c7a283230c220a8a191c05f1e8a316409286190c7a0d3a160c0f500be3d1421b8475047a00dc57f88b10cda36aa131c05f1e8a0284091843708ea16fc0e089ad1fb903d60568263058203d40e68dc8858305544e3426384c603d46e4854d015a001c29d82c11b8a407497591a719a244843ea81cd0b0d0b0624e92ea84c7055407a8263096e4b042488dcd1b920a94714869d1b9d098e0a694270f6a4bac232805f1b9a48cc056849f12b207144ea41cd8bca361a0e2c65d13dd03d607a8527038a098c6e38dc3086215340568fd9039a3454023844d0fa61f6c3ee874127f63efc6e284a319a1098e07a8209800e081a0e2c0f5000e0714103c5010a59071607a80071d8a37142a68dc7038a372c282852c838b10cc056813f1b0d052e0c98e22824f07946b8411399323efa07ac54d000e361c8dc845f09aa371c07a921d1b8903d60568007086604fc7168dca815b02b46c340d186c20a8a056c36b032233440bf800701ea04a40568dcd234e06340688d4a815b05fc07a937f03ce196c37581f1025202840c88cd1000e509c0c68d4b00a200bc049839902ca08ac0e280ad0a7647b420d857310de33c207ac0f5031a352a07ac19119a205fc0038051024200bc049941d0b7a02b407a8fc52286159c975820708aa373491981e706460e74115886f23d903d60bf819119a2001c0288093005e0484a0e80ad0b7a372c07a8e2308be049c6e485ef0bc6435c2b98f5b0d8237046b5814b0842122ca2740f5824205fc0c88cd101a300bc975941c815b127c9754039805e0592011c06703c613c482a8edb1e15001e0568d15021a36fc0858cd10046372c6c381e30226372427880f501a21dec3be8edb1f161aa46de8dcd000e3284783807b1b8636cc01c8615058e0952003c007015a34540858cd1021a36fc0898dc90046372c2788d8703c603443be8f8b1b7a089c06d80dd02fe136c19280af058103460568d1501a204346df810b0046372c6c381e3022637242f1800701ea036c1048205081a05fc6e0836f09b502b60118dcb1b0e044c6e485e309e203d428b87f30e8a02b210dc06d1b8903460898dc90046372c6c385e3021603d46af8ce119ba1dec76d808e811b047c6af4023822637240118dc301a2086c668949f0e6e1cf43ee87630efa4ffc6e2856d1abe02346e081eb1b0e1794797421b81a2008c6e181131b9203d4085821b1a2a361c6e2856d1abe179413188a90e9103460688d87043618d46e2436b830e357a10dc02306d6370a068c0231b86044c6e48cd101a23714020919881a315b48f840238226372401180d109e613bc6e78dc507de15b46e683bf19a247c410d43bf82263724088833d8d5236fa10dcd8719a2044c6e485e50436023e7858cd08047008c19e8cd10d86023a19ec0070d821b1c06b8055067a15e421b88c311c63a4a19ec10b1a2a015400386c10d8e044c6e480d706de04ac2b6931f1b8a064c6a580432012371c21c88c31d25023e0118007022637246688d87011e357c1b7856d1b8a44843be8f9103ba35c41df8e92811f361c0468e3f0e7a3c2a046cd8703be001c0898dc901ea3e7441081e506a2000c6b8907b0816) (ReplayFast.packedGroup 6 0x8143bd88010eba1ddc05284bb0006352c0038b090012002c10a820701a5068e668810301f9064e0d185a118b2001c0c08d1503262b640038a3d0346316400381811a2a064c6e584d7014a12ec92f8d8703c603140d58cd101fe03f20d5c2d5009e4edc01b82b3041e44246de82ad25360732062c5e10006352c056842d087210fc6e18dc50aa603120d1cc59000e060468a81931b96135c28080031a9602b4881857b09a6370c6e2842d227a361a0c9c4d70b3e07d40d18033004218340e38e0f017a405c2f58ee48303000c6a58007014e010c6c380f904c6004c6e581931ae2167c0fa8e21147a370c2a981ab1abe06042ee91ae8357167c0d581bf07aa3ff47c341939b0e098c6e580031a96004c08e81dd02aa07e4104875d1612064c6e187791c421dc47b642098ef60822131c0031a96010c05680f903c617847d440d189ae325425084a319a204040688dbe81fb03f46e3421590221f7427885df1b8e02b4284850d1b8a373c34e84870c5a1a2442785890d1a1bbc2e384351e0a396a07ec0fd1b92177c66884f1015a000c6a5803d1f3601ea07eccd1000e140407e852d0006352c01e80ad09ae209c68a40fd8bba000c6a58cd1007a02b403d87370e7a1d8c40887d51e76357c07e907d1b8503f62ee8cd11c42162c2e080a50006352c01e80ad000e08547528dcd093637145a88cad0b92373c0f78efd1b81004e13180131b920a4c17740139b66000c6a580130022372407e8043234602aa131ccd1015a46fa009c0031a96010c0568013104e3342009cdc90026098c00180550546127c80c82c922b63d14331921505df3734145833c859310e48c8857a854737246e280fd0006352c02180ab0e9a1fe43308d8684c7372407e80031a96010c05680ab0e8e1d740a18013015a000c6a580431b92371c4138cd100aa153405390091b8a10dc24f8f4908e9004e6e48dc3015a000c6a591ef0e8e1d7407e85531ef2004c2fa42238006461400380030446016c26c843908f64d348574223a30a25e20d5d4dd037d064e0018d4b023a02b40c98f7919a206ac6e14209800e28f428080031a961dcc76b82091b7e227417783ae8413000c6a5811d03ba1dcc0d6858b000e28f40e68dcf015a04141028e211b86000c6a5811d015a05547bc85e10eb2372c3ee856d1b8a13f488b41cd815a0bc417e8dbf02a637020d5c43900aa12a48c941938006352c0ee8b5d1b9203fc3cb8dc31c42162c4ee415583ba000c6a5811d1abe055466880ff1e3e1e5c3b98dc3035a162c71041558006067c6af8d4b023a02b47118dc31ef21d643b181e482a7041479e414b8006352c08e84fb015a204c2c58e211b86044ea0092cb1ef103d607a876300da36fc0018d4b015a001c3f482dd05ae373c6de80a310de372c0898efd26f2357a089c76f000e19e46e380a310de372c0018d4b0226047e6b8811d0b1a06b2089c0a310de4fa40f983c11ea903d6003809b012e027404c8dbd1a2a371c6b882f5087213640d181f3078228f49f49246811f02b40fc81131abd0236a4f8f0d106901460209312800703d40018d15015a01446e1808d1b92361c0e08d7103ba177408382050ef63b6ca4f8cd10efe1fe43bb85ef0a2e13cc2768dcf1b8e38dc33c8dc1035636f2046c0511b86000c68a8d87038235c40ee80f50bba02b40468cd1008203fc7c0408d800634540e08d710396015c07a8007011a140c25180930326357c295811f0bba316426b8dc70bd6372c2c684f7102502360018d150396015c07a800718b23714046851f012617ac0c98574811b01446e1842f00da000c68a8d87038235c40ee80990396015c07a80ad000e316405e808f0592426c2f58db31b7a372c0268213280204fc3ef854d0e4a00e4046408f8bba02b462c8dbf020a08143bd8ecd28020732028c0031a2a361c0e08d7103ba03d4003805109ba054c0478cd104460a64254814b1b7e14ac6af81050a0a047c3cc8dca811f177405680ff040a1dec3be8edb011e3c1c6d9408f9e8e137462c94c9058e33dc6df8dbd16a23e2a028c0031a2a361c0e08d7103ba03d42ee80ad1b92041c102877b1db6023c6e480511b8a13bc0018d151b0e07046b881dd01ea17740568107040a1dec400816b1abe00e42a6858680a3000c68a8057013e03d4003843700a2334424f85ef01262cc40aa8145135a3d12028c0031a2a01446c3404789b2191c28b4003800633446c38047069e3722023c0471ae2361c0018cd101ea028407b85dd015a3efc39c873d0e8a1df410293f703c2372c6e088691ee236fa0a9c49b212d011e6c3800319a203d42ee80ad1d821dec76d8fbe8007361c0018dc901ea011c6e182a3000e017c05385b90bba02b42f785f7285a1c140ea80a1024607d40a98dc509de05ac6af803903263d6423891a71b9a25640f381c5045505ae0ef8cdd07321dda0a9c05f093e098c0aa80928007011c6e1814b1abe02b407a85dd0546361c66e877b0ece077c0b5800323e5011e1518046824f15ec2b94047824e357c0a98dc5085e011a0e6c5eb1b95011e02380ad104e17d4668854d0071054e6c381271abe011c07a85dd015a02ac3a4877d040a078c1914127808e049c3a480aa824f03d42ee80ad0efa044e66e8d8681eb02b407a81cd02a6044c6e181270412135c68a8047104e334425180391b8a)) (q (ReplayFast.packedGroup 6 0x240098dc30aa617840568586809703146e3800910221f12021c11d0b1a2c248c193f8802f030c00b8cd10006352c0098dc300960024056807b0e7a1f542f0907c802f03146e380131b8610c400480031a9602b400b84a3227a371200bc0551abe00242e080c50006352c00b811d1ae207c40219359037d005e02a8d5f00d236fc1458db3019a030c0098dc30012078c0628dc7015a02346de82e30426373c00b8cf30efa1774102408d80aa357c0348dbf05aa004c6e180090006352c05680a3011a373c1748dc103ee208c0898dc4811b03146e3800909ee05a467981f10bba03a46b84069800e0b6c16b82dd1b8236f46e780a31df901560628dc70026370c21880031a96002427b93e50eca1fac06284bd1b8d010e050800705aa03cc2838dcf05d20b8c3198dc0802700240f180031a9602b42f0801319a201542548e23033e010c10280f9020a34546df84dd1d463d1c14c944300d2149c0949132808700240f180c51b8e000c6a587790ee2047c3bc8745008613740018d4b0012078c2f0801319a212a4a2180551d461ddc711819f018a371c27b80ad025201a414c8dbf0ff6149c082820b0a06370407a8dc480d3027c14f816921363a42021c0431a29004e01e8564801303146e380031a96372c00484f51b8a004c668803d26261cdc3b1856d27ca357a009cdcb018a371c00484f51b8a13b46e480030946004c6e1856d008f000c6a58553015a357c0cf811b221a3e8468a401381a2388a004c0091b9e011c6e081e11b9603146e3809d0006352c003801319a200f407f931302861ce439e82db05c21d143be8dbf1cbe010c04781f51a2a17946b882c51b921e5c7a38dc2802700246e780471b82372c0628dc70006352c003814100d203f41708e5f03ea07e46b8819f023a004c7118dc308622c2422887db0ec1004e0018d4b1b9600246e78007008e37040a0806901fa0b8472f81f51ae204740fc8d5f03c202b46e480130bca1f0c68a816b1b8602346e240699b9601b46e28069090505066e585130006352c0568c59020e03e40828dc91a2a36fc04f8169053207e4145819f04ca080c30f910d1b8642a4179855313b503f60048dcf008e37040f080c51b8e02743f487771da21f5c0568eab02a63e442ee8dbf1b9233cc25480fd1b85010e00185aa8013011c6e081e11b9603146e3809d0006352c056868705d200246e181411a2a010c07c801302863344711819f0ada371403684331d9e3c941bc877702a636fa0a1c067028505060238dc105d207840628dc7013a000c6a5814119a2019c01e80ff02873a5498941418012370c0238dc105d2372c001800718b202346e2806d028237242828f4709ba12a41f085eb0a5105060f080c51b8e02740568f76811b127c2b692348013000c6a58553011a00240628dc70862000c6a5804b015a11343ec875f028502360628dc7013a011c6e081e105d2021466880031a96154c2258dcb011a041c07c81051b9234546df82991b9a03f43e987dd297e3714251828b09be187c2b18b6681fb03146e38431000611446a5408d818a371c04e81e105d210c40018d4b0aa6012c76887d70899021603380ff1d2a0142023c0c51b8e000c6a580851b86012c2a98431008e334402887390f021132023c0031a9602146e185531b9602b400380471b9e38dc4378d1501423e8408e8d70808f000c0428dcb03f6001c0238505110e023485e8868811b03146e38dbd1b8636fc04682931b6641ac3cd878f09f102366df869f1b9902166e58007008e0214668808d1b9a48cc43788691b9e1a7c6df408d895207ec0038505110e36f414982991b6636fc10980031a96001c3a58e971a29021607f80031a9600f46e5804726261ce43a2808501563452042c7391d361cdc7708edb01fe000c6a5803d00ce07ec0038505110e36f41f180ad013e21bc0a788691b9e0b546df82cd010a0abc835801103ba0502023cdcb018a371c0018d4b015a001c6e48013020e179468a809f10de373c07e8cd1007a02349898dc30e6e1d04350805b1dc21fe46df804721360d846de8db304260b3207ecdcb1b92004c68a8007013e21bc6e780fd05321a746e640fd802634546e58dc9000e027c4378dcf0d4236fa068c56d033d031600181811a2a034402780fd018a370c26c849f0591031607e843f0a1203146b881551b9607a40018d4b023a060468a80ad0aa63de43ac87610ede20140d6858b09a6135c6e485df0b0d03f60aa8dcb1b8a000c6a580c51ae204740c08d15015a044c1118dc281a305546e580c51ae2060468a84bb000e03f40d18dc90a02135c0688dc527e6052a0aac1931b86361c0018d4b018a35c408e80ad1ef21d740ee87c31b9208240fc8154832706041118d14818b064c6e481811a2a03146e5850b0b3e440c6e180031a96154c02581ab1abe361c2f29034835703146e5859f0a1602940018007025206fc0d58fef064a058c1c041ab830234540628dcb1b0e071c2cf81bf0252142c8818dc303ea001c05280f30326372402781ab057a22544378e908357000c6a58553009610b421f844d1b8a1f5c3fa8660818b064c6e481811a2a12ec0018d4b015a177c0d18d8703c6031408382050ef61ddc3b388011e76357c0f88129039a370c26c81ab0a12086c10a41ab814a001c0d580f2839b041c2ef80ad03c6) (q (ReplayFast.packedGroup 6 0xa601483e1122a4bac23384550f6a0534106826503360adc88483070d0614347148ae7129d00a60148e69022e0f8429d86cf0dc64b7c38188c519ce1244194823504520b2c714910886530f8473492eb08aa119c0178903005b00b40158380864f00d4183c60f060d099601680a301c614f41328384860f0adc1c242b5806e230c15a42c3829a00da149c2291f6d045e29d802f06f20c9c19483070732045c0528933006e10fca399110822f00bc1bc86c5064e0ca41838399073e0c9437583e10a7619f434180a3056600dc1d284710ab210dc22a8cb721ae15e4289817b06de397c057815523f21b1433e86831cbe0b0c08b41558b9e234a08bc22d0a26170434383250a4e1f040d3811708420a4c37e815503ce48346d18df50bca2dd21d2c3a506f21b1434180a307320c9c1948037206e4e8c24b823e874b0e641bc8329005e0c1c29d9110873f0e7434180a3006e116499b439d814a277a1ccc15f060d0e1633f90070d050c1e151837906520c9c36283e10a760e144798037073224cc21b8683056616f47f38307126e190c194832508324114707439986f20c9c1f0838511e621221c2c379064e0ca4362838507c214ec2de855f03ae24cc1638682870b14ec1c281f521c10e161bc8329064a24a47074155925e05521bcc37923090e0647c803686f343940a6815f04190dae24f9410869319bc1a44361980a1c321acc6e713050d3e48683c6869333140c88d5c86830e94859401d803a0d3ca1d8f850681007629d931f0af204ac00e43418692442a00ec547006600741a09040869f14ec8208579203e15da1a4c01d00424d6c0be4341a01a184423b433d802633a2191c45308910c7609a9184861f52545d241c5838a27b217ac53b19cd0bce01783aa85c326d417089ba85df1ab4174c1e70ddd0b8e36c8e57105e49b41cf86ee85c308f44cb42dd82b2270c11e899885ab0fb45d042cd918a1c0c74542c98b72428a131c2df25d6098c4d842498b5a092215dc6d906b1054e0f0815280130074004406987c201a2157c39708d10ab6445845685470f842e5428b87aa26da0dec60f150903ae0de80ea82d7528c0b5428787261e2213cc38f16e50056348801484db1b9c2ad42658c0e2362131c4650ba10946838842a84931e2c1a042379ab60922106c6070419088e3818278843750cc46242098db249fc1f4822d0411082e0ac820b040d085601f826d121d082e1058b3520be222c30083250d9a1bac966907f0ba6449c2cb896508de0684521420b966a082a093c66d25160e5437286cd0c02222c7ef90151f82049c582831d069210e4567420b8276084c0f38107143a082c116921504a220ac7068a4514524cc45204213948608f45b0420b92122912104c4430e61081e0ac820595aa08f450541e983ce3bba0acc205166e056456d820702b22b6c10481e9162508265bd86d502b22b6c0f386ef105a1ee41028b3700e22a6c48482091d01081e73b8b7882b3081459b815906a215745bc871b0d96081c5b8828715dd081e1028b3722ba05661a88205166e01c454d8b7b040e2c4c0ac883f0f521ee492c926d041304d41168a3f01d22d7a103c205166e0d442ae8b790e361b2c87f8b5e840b08245b8820516f62b6c103802f1536084c1058a3e842717048198aee841744dc97282ff045a11f45af4209840a15745bc8207147e0f4c1c28b5e840f2c4c5bd83e7147e2d7c129802f153508160178a9b16f628fc5af820504062c4a102c93b00dd080e1f3825283d30c940f48b7b03ce1b54377882b1c1a0f8c20190990d0e2ddc4568a3e83d3404c51f41dd8f723cfa0e6c1cd15662ac430089ff048a4d340a58a96839b27fc7ef8ab0835b10040d5c3d3112d068e1ca8b04833714ec56041938e0a1c0c53f4181964e2c6411e8a2282d716ec30241559b2e2a7a0a5c7fd0341050e25c813e828350e4946413f935226bc11e8994824f4e0c30c411f87ea44ba08ed1ed2161046e24986e7282244a2089cabd1159041e11e83fa81fb245c0d040f98a6a1552063c3f30996462c9a280c7016e01cc11b82bb03a103d625d825881a30f642df80bb03aa0e8c185876921a10336467882c818700bc05689af0b062aaa056c0f5066203444f380ad11ce030a056c0f507c203444f385b7178202b415880cc815b03d40688bc113ce219c43680c3015a118c58140ad857214fc1e988c312a20f8c02180b90d2608b405640f59346160c52c40e98b7e0f8405d84470839034629289d2819b26ec2c18b20818b1b5c40a86308087079c02140c39686160c4e040ada28a02b425c86ef15ee20ac706909915f502b632e86a503363e4c5a9408fa8fe049a046cab5156d01ee080830e80d302d416740559fda336a025c04b14ae3f7c5cd404b97362e7c52b83fb047a295a023c3e71675010e59d8eef10661f3c928401787d244d2009c5110a0e12ba004c02b00621db2003c0dd05e21542001cd87000600246e485e3018a371c27b81e3015a041c28b8f7f0fed000e00b80c51b8e004c6e18431001213dc0f1809d0006352c2a9808519a2010c6b8804b0b16015402381f1037e410400485e1018a02b400389c5027e2d949b48dc523ce2da4305855c80ab03146e3809d0026370c00484f703c6005c0428cd10006352c2a98431015a128c09f8dc48097012c3ff80031a96) (ReplayFast.packedGroup 6 0x89406c800b0192026404e80971a0e3424681870f005624b4483897312ce0f9480788ef101e1efc68091db0716232a010c22501b219e406483e1012a026404b91090cf60adc2df91ad275205046838d0903ae340c3878135004a00820a0c5bf07c21b2c8d6910901b6036400580c9012a06fc0d891a507be00dc09a90f10546017c0a8802102aa0d341a387a722860504044858108450ade00593770af6489c112c00b01921b8c11280ef03ea07e439788391fc5089600580d90192193c37186cb0e5e41d42ce86c90bb6025c04e85130a1e181c69e8d35076e3fe43128d171a760a14696420d812e026c1cb8d1a83730e5469640d98192036404a82b922322b5c79a40d9812a1cb415c8f3503663b1a005c38d0056002a010c90704ca232a005c02f001603241f08095013a025c04d84cb21b60e447a48d2105ee2e0c2f4899c801716cc06483e10132025c04d8913001633fc9d4836f1a05002e04e800b0192025c0da809b1a4240a46988d0f122610340dc802b01920084005d1af001500862a185b307c2076404e80970b4634b46938295197a027404b8d0f012a026c69082b3126e0adc2d980d9004200dc0128151061a09aa010c0210c1a459c56f40d9801e00040658095013a025c02f820d006e08fc21b86211a6a12243f387412625002e2a186e3037206d401585b301920f843658095012e4d6426880d9183e0dc462082b321b23cac6fd94bb0016001206cd35909a216cc2eb8543019206e4015809501b20ddc15b830d04490dde1f082d10702076206cd33509a216cc1f086cb03b2054406c8329056e4424714837705a10dc604e809701360dc41c28d210cee333a1c2c4cf0cf238a41674381a10a0d1411d43778dc237ea1a6c099013a026c490896b0302012c91b904a819302ec1bb89570192252404c809d01360d3448940c987c2032405780b50176252404a80990136406c1be82b9065a3d0c7488d75079221bc6b685e31aed0dde05780bb071a244c1bb80950132026c498895711ea412c3df884521320edc676866514490dde05d836f92ae0f9c47a432f805e229a064c0c9065e06d40dc80af016a083433e8683056e397c06c432f8176026404e809b065e25244898957069b23d44a38e5d20950d1e04c809b1da60d1c48e8973209623ea1a3ced3100e026404e809b0b2616548158906865f032405a81b7025f083412c40c9825e46bc05a83eb065e04bc16391dd017603248d78113837e15ec36586e322e615f45fd80ef2365032605d83270382072405780b5012a06cc0db81130d7e032464e8e6b151a249c4c5809911ca256c997896c865f04bc16391dd01762e32097c095025e0c1e05780b501760e340d981b705723c0c0898327041a2ba2097c32f016a04bc019860d09a21334222843f1c1e0c1c162867908820d3437886e5068d0d3626881bf087e11148d7857c860f03b43658e9123c61b841bb86671f3d04be04a832f235e072405a80bb07c204bc77d830701b200dc2bd81bf070a384435e857c860f02bc05d8307221206d426783711c5104be0e480b507c21b2c15b82c50cf600dc708812f0d921bc437286e1068f1bcca07432f83921b2c70d41c3a7ba070a16ecd191a8618bc69b41c3805e070a005c0bf0016025c04d8cb90eb6347a15ac3b31141070e2918ebf0385072e43b86dd1de5070e1ea82b511122b742dc8719118a26040e581c30bee388439742b590e6212c09e826510f10a4e88c82b90699099642391da84c70d04130c985113208f44a9424984523a9c4c6867484530ae4130837d22961a02112c3e10b660e9c85080d8843b0c7c1c4419b8b7e531427480b7073905866068c030d42304a0a0c13f1c920b82095c4372519046e29d9309005614ec1f0812b159639a42de8029022e05340a0819b041a0874a27811b046a0b1c0408682823704ac1f085bd022e00a4734802b0a762b2c0a0902d03360534106821d023620e446a8cdf0bfa0eec1938e050c8a19cc92a411b822e066c36780291cd204ac015816107c216f429d8acb028240b40a6820d043a2354373811b287239d42fe411b822e0f8429d86cf0dce3e6408d832e843b200c20082f319a60b740c88d98833714ec816814d07c204ac5658e690b7a00a408b819b19be250c10e88bd056a3d6c1fa892327764e5a10ec53b205a11740ac419b87c2006c15a8437263e1b046b590e9209d055605d83471e310506049810b03a900ae9758e690b7a231408b853b0dc6339c21b814d1cda0f840958acb00521b3c01594a107020ad46fd8229083a0504a148262825739a408b853b0d9e02849bf918502be05340e0812b0dc64bac2bc8437006e37ec149412ba30a07042de8029022e0f84367870d02aa1c7c095841f0e5a47fc1124155a30a0534050815f00e60584734811726fe1b3c4c0877502aa0ae415b832f006e0e7c12492f924990556734811726fe46143ba8461029a02840af807307c20704014853b059e1a0c748938901023ccc8a594770baa0552095d185029a02840af80731cd2045c9bf80290a7604ac34191af1e6504ae36783e10b7a1c3438f81171dd6480208dc21d07ad00ae1f08fbb0052408c7334029822e1b3c73492eb08ce00a4894811b006200ac095924e805300a4975846708aa1ed429d9309029a09940cd8307046a17f2194cf0105a5))))) (q (q (q (ReplayFast.packedGroup 6 0x521c1db41298002041c06e411391ea05ac47b40dd8132000441688090f72027444988770c02037401781a1029621cc44491db201e21e4075888c81bb20b440487a90132027411680dd111a403c444888302261c7444f8593111d044e2dd886b24da21ca06ec8830c022ca40e882f701d6424a06cc8b5201e22e2064c00b105a04ec3dc802f117e476c03588fe801721ec064800101ba20ac706892d01b22a341f18b3b2132002a06cc0dd105a1ee406c40dd800203240f4892c81930cbc43d833111a2000404a892705c61eec064825d1225036601780c8819f00bc43940c9914e476c47840b786be0572015c02f1169008601788ca803f23d4893894c80030004130400b90ea0eda000c263038600ac005888d00020084005888f10ee227c1f48099013a164c73993ce801f04f4502400181ba1b2c00f83250dca000487c800b019e036415f83d5072a4a5c04a803725e22932000c09d012e06e4067801f00020f0406c82bd0042002c1ea86cb013a07243868193072a37946ce840d1bb9000604c809d019203640e780dd0d96007c19286e521f200ac06782bf012a00dc02780b70af61fb41ca800f000202646638d7b0f2a35fa06ec0d9003e06dc09940d981b20e5404c809d012e35f40e08d2c81b3007c06782bf064a1b9436580950132025c87c867b21e2049401b805700be0e5465d8d011a560f0418d8d0b06ea34ba067c01f001600ac0178395064a0f541e581b70dca1b2c04e80970136374c68d90f91e3a07240e08dd7019e036405b805b0fda165c089897481b3026c36583250dca02746e990f9012a06f401b40cf8136353436583250dca02746e990f9012e346c04a8059019600dc0898219039a4da44628861017f04f4025402b803e002c0758882803f0084015801f001602fc1ca8099013a026c6be8dd3249237941f3889e817f00ac372801f0016027404d8181017e0f8c1ca8dd31c2e36741bd840d044e4e1c6ee40c9872a35f205fc099013a03246be8397017e35ba064c09d0136032492483951ba5032604e8de5072e369c05fc1ff05c100ae00588790016227c005801f017e00ac2e080990136412c3de880d013a223c2c99359111902fe04c809d11e224b449088d107da3a143de87bf101a21142c98e71123a17049ac402b8132026c0e58878803f032400f85c100160264017802110f221cc4958265026a033a010c00b10f5007e005888f0016227c04d801f0042364401588f103fe214405f8401119a0fa46ed40bf872e375a015c09b0042007c01580971a4607046a881c9038e02fc462891901b2100446883ed1bb503663a782af114e04f442b40bf8016008404d80991de60f9c36d80bf076d033e04c809b111e21ec43c889f03fe3bcc42586dd055e21da05fc09901360ed43dc87c926de07fc2f4884a8043007c005809b0192008405f80d9111e033c7a18395022502fe01580210382007c00580dd080202fa06ec09b055e3d0c44780dd022736346ea40dd8dc636a40f98ee3236615da010c02b003e032437180970136008468e840103e608348d98d1b1dc615da010c0d90042033a06cc3e907da23c2067c8d107ce2332010c09701360082064c00b113d02fe04d8d8f1e8637642f180c8803f00ac00586790cf602fc06c888f003e097c067848512be179470140cf838e1b2c0e4870d0dea36842f28df2803f002c33c80bf01b200ac04b8d431a7e1a743508d411a524e1c175815b003e19c433391b32486033c49840d9817e19ec33c802b0a023d0c04b8d430016385c098834b1a521a7c6a080dd0a4e036429740dd812e04a425082dd076d02fe33d800b0cf2385c01580bf01ba044c098c3dd21ee447409483b70d12262a094c6e1242d044e8d9867b0cf21b2c089915120ea49ea089d1b30cf61b2c7c386e30785037606e80bf0056002c44792490bbe025c699870f113d037633d800b0cf200ac7a1888f0bc203741d481c126e6067c9db9151037d03760e086cb012a177c6a4884b031e060c6668d55009e4edc09481bf03e21c8c48840bf801619e444780dd1e86178405f40dd812e002c44786790bc2344206cc0dd22a2490a05fc5df1b5d00ae01586790056002c04c80970cf602fc6838d831e86360412f86a11af1032e26b89908193002c44740bf805619ec005888f1106227c8a885c3111900ae04c809b1aee3cd40058f431aea177c4474021872a346a005c113019200843978097013a026c69080d9001634c47c48c168017027401080970192002c69e802b044a34e438789568017044c00580d90192008439781bf044a027404b903d1a6215d404e80970e5e06fc67e809b1a4233a405f80cb013a025c310864b05ca345a015c09d0042025c064800b01b21cbc0df8225013634841f085bf09ca4ea4698802b1a7a0bdc5c18621013a025c67e80bf01960b9468b864b0ae900ae1f080c9013a025c01080d9013634842df93a91a6208f4112802b1a71044e00580d9019200841128097013a026c69080f10e5e03bc707813120ea1b2c9238d31022619dc93d4113813a025c69c8d3d11d200ae387898a8043089406c800b004203c4077850d080a00ac26281128043089406c800b0192008479a809502a210748688ec7036205020a8c1131e69050626487a280431b8c06c800b0cf21b2c0109029005641d48d98fce8057) (ReplayFast.packedGroup 6 0x5b451640d583c20b6c0a9877d01a9014e19f81a08013002408b814a8013052c17486d703ce3bbc0048b7f016e2f12004c13303ce3bbc0a0800900a6123a004d2fb03ce05447778141029600245e083e111e6124c17486d302ee3ee4a088087006e09c481d40878b72021c08481a48013124c0a58c9700123eb43d1415182da052a0a0c1e71dde1bb499f81410985052e17486d703ce3bbc53b81e71dde181c7d58a4480a70e4c029414182ee4082099c133071e293c0f382e90dae3bbc376933f175619a431d4133949e079c77784c28263151421f9470800300047c7408580020212069c00101a504a600092f2823f0004839411380023c42075c0010e410376000914e81ab000406a40d980021c9a067c001106d0326000879c818b521c11540b7848a03f204ec09d176e2dbc5d9866b127e2e2a04eca67020e2eca04dc137180902663808709084e3d7a04bc6390ce5025641883451ef9020611b81c480570bb4702834280430f6c1fa81b3023e074c0ea9403213a499200fc01f13dd001600289f2803f275c11e89a4801704d4074400593de002c00282e0801726941f3802f027e094c4eb4005a24e2692000c001000a20b400582e90dae0edc0f489611289002e005802b113e4d344a2400b8002002c0108005105a1b64377802b088608b400f883f07d248ec343869f12fa3e4c067402b8002002c0108005105a1b64377865d076e007c41f8893115a49bc4c54021803e23948938876803f007c48380210136000400588ef1c0e1eec171898a803f00144168001003e3bbc04c809b0016000436a91f7000a1f2434f8ef4803f0014416800100162334777883f24761f2434f9314800b00bc0028001012a08b40158097003e07a4192837912cd007e04a822d003e025c33a8f030056002c20580c5071a02d404e800b08160e3419382ff07a60ae405b868705e20d0c36282590102236c00b8966818b002c20580b8812f1ee40058099012e031415a88a2818b025c04a822d000a1ee400091db119a1b6437784430261025e04a822d0056007c00287b9000207a404b91db120d025e08b88b4812b1ea404a8097018a046c00f40c5916a49b446d409d9012000435586d90265025e00287a9000207a41748e091195025600f800b081602541c687b9026200ac122801e812b027404c8809201e153400287a9000203644b9926d03d2237a015c09d01322024807854d003e0014005840b000200ac04a80c901ba25cc0f480b8812b027404c8809201e007c3dc81288057001404a401f805e007c0158889045a00bc0008893034203ac43940958002110c07e89451dde0002015c893000218040a5822d005e007e00287a9000221cc936833505de21da002c02f003e0014439401f8236007a002c7b923b6001443c802b000a0cc400f87b9012a08b467d8130812b1ee48ed83310a9a1ea419d8135022604c2015c0050f72476c47a4005803e20243d48141012e0014116833b066a04d4358885d013202740624005812e0014000801f10121ea40d085bd1cf200ac1ea809510ba06ec21e815f029a230c8ce8036812f00140a08001003e025c0d08892812f0cc43d4822d043e49b49488876800b05040008331003e1ea404b809b000a08b4936815108da11ac22f8a0704aa239475381e71a4a0a4468d4151803e1ea4002822d067604d40b883350d6202542dd856110ba150483f815080af13144d9867c800b007c2dd87a9000a11b42cb8e7900ae132c0a8c8090055015e2dd87a908da39e4404920700ae217401540c58b2a2232002c01f004e007c0a0815502a2025400282bf0585001618b86af00020254002816b018a3cd40918073006e052c0c0416b812a026404e809b1ae61a0c0918072818b025426c859711ca03141614005862e1abc2dd809522c600140b584d91cd6060606288e482d7027404d8db50666353a002c0970136344c1998004818b00040f3809500621f84307859b1312095c1db8687018905560a0801f0f520cdc09a8151a2c6224a0a0c00b08160e34005801f10661f3c3d48141045a215436383150d8a0cdc2b48de082831ea48938809066a1ac4015c099013a16544b6401f8f72050400f802b11ee449c4ad402ba3b600aa00fc141003e027404c8809201e1ee4005840b02a2251c1c688f523b600bc4574151813a0264404900f12da03263dc80e70191007e0a087b9047a00bc45791db003d05064448883019e03ae04e80991012403c44687b923b603ac43c41298016102c00081a112da0e34064c02f026102de005840b05723ed41c680b68017000400580c902520ba404a86ef0cb619741db81410aba05441d1809111263ecc4ba857f12b6216443e4151800221942c2858312ea16d44ad41418002032409486ef0cba0edc0b6887f0192000409486ef0cba0edc3668607012a195c3738493148d04a600086d50042000436a86d911de04a400580010daa01ac48341298132026c732822d0252000436a898a8253000436b81288267026404e859511bd04c68f288be81bb20243dc8099013a036409891db01b904c640487b911ee476c06c4129a42a0eda06ed00f11f5036604c809d01b1032600580c9105a0374000882b1c1a1ee404a812911ca262c36c813311fe0ae409883e3097e02ec4a641318e26426409841338132026c1dc41318d0e)) (q (ReplayFast.packedGroup 6 0x26c0c892db003e00640a8402b80fe0084003802b0d6a1aec1bf8417291101fe010826f00550086015802100ef124c004402180ee001c188827d050248cc015807f1e421c1c35a87090e021ae401088c9084901fe35a8b1680ef00ac35b81410011001e0158007008b19a4004400780ee056ca2f802b0c421adc03f800706260444086808509264adc13e827519022f645f88c4518fa0114843408580ee00ac03f8e2b0d9a1b2c367948a800f1adc35a80f1000d01fe0ad945f0d6e1ad408a816926d60c4a03bc07f00ee02140fd81f70d6a1ae42bb4085860a101a03fc07f00561adc14b827d256e002203fc07718f21b3435d9013141101de0158c97001100ae35d86cb00560a5c140829900fe01dc9a38bd9003e0644618407780ee021435d80f9011e06b40ad840681f31b2c366802b0ce61ad435c8e2920ae12442b9408f8d9601fc03b802b052e023c5808c78811f1adc33e802b052e0a0403b808501f20a340b786b50d761c2435c92ff078e404c78e81b703660c4c2bb8cf101be26f404740f98d961b34015828d00ee05bc5ce867280ff1b2c366802b051a01dc0b7829905020a5c3398085173a1aec03f9347011501fe367865b0d9a31140018bd9024e00fc108882d0f5204dc6ad91c300fe398c11940858d6e4e2203bc02b0d961b3433987070e121b3c3688309010a01dc04593111739022e36686cf13cd01de36586cd00560c2414c8281052e0a3433986b50d7216c446a808b092201dc2b940858616047a015c6cd0d96021456186b7005632140d1829517ca00fc9c480f91c522e0c288850d195e32945698ca881f31adc042802b2712478c0d18c85052a2f9401f827d18c603e4365822b196a19f417381c9020605c41a881cf03a23d0c07b8bf8820705fc64287070d6e1ad438487010d7233ac03f8737026e1d8c23f8195184a15dc0f291af185100ae07c86cb010a08ac0e186cd0d6a1aec38486b92382055c081802b04fa0a547af94911c52047c76381750aee4e3c2ec91c5158e316c3138c92823f1b2c3668a7080571b2c11586bb0e12047c83b8c79160200ac00186270c52321c63e85111c51047e365822b0d6e03b40778e29190e189c13f80028207040c182830d01f2070c35a86bb0d72047c079817b0ea643848e28f390705047e36686cb238203e436786b9092251c404041038d9a1b2c0428a7081f31b3436580f92382070c35b9389173903e638387090e0232140d1827d18c6084407c817f0726527483b8137192211fc7938195184903e6642829517ca0214365801f032230fa042c1c3010a040c36786cd0d6e1ae45e28ba3024e047c5dc80f9175e2a2c5c9411f83861adc9c481be82071adc9c486cd0d964704081811f0d461a5ca4e8e4b0a4232c208fc6cd0d9e0602081c6cd0d9e1adc9c486cb02064702042c65d0109040e38387010d2a415c07790eb0301021635b938923c6071c33c8cb50396318c173862f194a406421f8103022a28f4a578e2503b62f9461f868b0109040e6578679196a0b9c36686d7190a1bbc41581cf03ae068c31582110d121b3436786d115722e9c14a927517ca14dc29c8103007e047a0ebc68915f5073e6578351039d07461088fd51fd5073e64281a3052a45dc5f28eaf007e1cdca7c41cb84fa32120e4c5090a16467c652862f18c638141b48c84838f1adc35a86b9047e33ac33e85110ae5070e35b9458837f2e7400441b18d9e069601c809a8347314c1448c8482df1c24479945e82b30acc9c482ce80cb16cc05d84c708a6139a004c15900ca06940b7802f06a200240d1820b115505be00481b1219205640b78a29047a2cca09dc5c3027505be0b78a4502b208f45b1416f840e06c4004816f147e50a411681b9005e27da0dcc6530d3649fa0d8c15900ca06960048fdf14810196032816f80123f7c0ac413b8a6a1c52032ca3f00ca29143448a45001200bc33689f7041621c4329406580120d04514404787ce0fdc998400982b201941a8820b00ca00bc4fb91271542002409d8a8e80132a1c0d280091056383402393310d0e4a7454e4065834a00bc0b782050db206c422186ef105a20ac41987b91c1a01940dc8a45037b45d406e41b9834a00bc0b782050362110c36c86ef105a1ee44158e0d00ca459409a905b034106c6116824513ee291425c86530d3e49fa0b7c1a5040e1b6430081b10dde196c32e92031452290451c86012406439c0b78a3a836300bc103882d0f5206c41168245110906c64158e0d0c0206940298207111648542cb81a108b606c45228a412132506c1f18133143906c608381a480cb27dc5509127150e019416a41a5842605620cfc4b915c9014e125805283270cac8ce41818dda197485c417185e632120b5c02f13f9057e2dc8e1a82ab1af43608f030572391c88c8ec682a30f6c326944e829708b443e41418cd24ada093c009049d037691d91e909fe0fa418b87cf0f5a1ccc207841124da394408281e301b904263359406801728b40058b4502da2d0a005c00b0d122d22005c1410212002c5a381271685050651691271685002e5a4810916760f8c0058325202628b2005ca2d160e0424004882d0f722d245a1810903ce00bc5488909045a06840058e8082132d0c51681091fbe2d1a084ca2d02122d145668b4928362d0c8938b0682670f5444a41099686) (ReplayFast.packedGroup 6 0x24008806d010a029c05184a700560a1403f87370fba31f48e48c7a80ff400403f40c39896472462440a3800e31d46298101007e028a053c08500da00240088005000e128424d8c7518a600ac08080a380fa1cdc39c87631d5e1d147a98c6300f60be4629800718ea028c08780a917f1028e0518fcb182e30941a481e5185102160048005010a126c015806d0942001c63a810100fa1ce439587370ec63b8431080110e0e1c24380813708fe314c0038c7507c60d8c15382a11c0a32fc77f8c67041e309416b82ab03120794a65822e810b01b40048005000e1c1c3848701014e31d462984b5194a040401f81370f1a11fc654805f0109029e00280110012129c31080a70d6e1ad435c8579026e030c1b982210cfd030e003829d1dfe302c5ff8c091802516c60940a78c423d72036c06d012f1adc28089aa80db00245f284a1094e001400886691eba2f9c028806c811f2f94028c28517b101360038c6f1ea6317a008c04d000a0024008866918a500460048051009a00443348ca48023002404784a700223242047c04d00a223ac004407f800e4c4c61740778422443a028c077009b013438080510e0e17c203dc07b18cd01e609b8c0280a31ad402680050d7201442938f87170601e40038be518ea314c6488cb3196a040401f82db03de13fc089405180121adc0288ceb1e860014003807f17ca31d46298bf9011b273c054407f8d6a013435c8079894215ca036cbdd17be2f4ca2d8bd480c3001c08080f717dd017600382a080a31464004404d809a2f9402e8c9b187e014439f87a5000e31d43f78c90809b001402e802b0d9a1b2c33984a1009a01fc030810100fa1ce439f87450f4a01b462387ef185501b608080a900da01e461a8c3717d6135c8be8c3880db32246458bf309ae45f464640618d96001c36686730a3e12840028bd117b62f7c082941f05b60784030806d1796135c5f084f5019101fe002802b0d9a1b2c33984a1009a04dc03f808d17ba2f445ed8bdf17a601b42178bd9050a2f5410887ef0f423b7c06c91bb2aba04641a88bcf032a3f12046c0070e121c0421386cd011a311c615840d167d0236080807d0e6e3abc00387090e02109c0468c3318620a1461682152aba0d4460a81951ebd023636686cb0ce6040403e87370ec6128435d819100f23224645842f18f20a1462d821529d60b640758351192604647af8195183a033c0f284f5184e32342cf81f50cf215c203fc02b180e2ff45e6807983c210340c88078809b001c3848701084e00146368bd7185e31ac62180510e6e3abc634828518ae46ecaae835118323d7c09b8195180500ae0158bdd009a2f4a030c6cf0d961b340038709014e0b4c1e8405d8d9a1b2c713805d094e19ca02ec00518a63244652801197ca00fc0038c7505b630fc0f0801109ea32a4a5880fb17f100465f2800718ea0404089400580fe001413b86b505221adc03080c30caa021435b85af0cf9001609b807f0d960014366809704ee3d44368808d011e05fc32d8009045a001c06580f1096a15b4246805d18d62f6c6198c5b19123074080954d103e153c0ef83550a2a1cdc18b833900223abc3d38e9f0c461aca02ec277033a01740bf9233028a03e401b8bd5179e083c79340f9800e03e460c8c2f1daa315a07cc1012a9a1cf43be8153182a463c61640f1811e01fc00292330cb6002438386cd0d6a1c0435c92f5091a15dc2f8819502e62ff460787a30bc229a2065c0cb012e023c03f80050cb6002497a848d0ada067402e81fb1f4e0e4c1d192330e1203c40918cee81e3017491986cd0d6e1e8c12a867e8197023c36580050d9a48cc32d80090e0e1ad438086cf0d7212d42f8848d0aee05cc3d183d0812f0014004807f0926196c04b408f800a196c00484b5011e1b3436586cf0926020428f8b94811f124c4f440418d9a1b2c24981c4800b002403f822d000e1c1c38487010d961b3c368808f094252bc5f28c750082040409b847f04ee318c16c90010e6e1ce439f87630e8a1e9406588310242048c6128c290606062475881430009032e3b1800718ea0654612817f03ca30a40e08f7117f1023e004808f0969025e35b86b52589023e148807e810b1b34367843909aa11ea03fc085000e1b3438486d117b231ec030809704f608646428a2b018631f403f8625190e032ca58808e81972f640038c6902021adc63f8683058e2fc401dc03b0f1901fe63d8061018631f40038c6902021c1c36687090e021b3c368807f297610e463f88d7288a0d843f392450e8205fcaa6407f800e31a40808c7b09aa01fc46e8c7e81871b34367849b1e89025e0428c7b000e0a942538008810b02140038c69190e025c34f8c84812f2f64042827b0006025c2508008812f001c6348101190e53ac63e4085800e025c15280850d6a1aec6348bd9000631f40808041085e002480086690e6e1ce43ee940119063e9c1bd8c79018619e46328f6923120d4c08c8c1b03f205f40bf8ff51861030e5ec800718d204048be8c7e812f09ec0038c690d4a3212047c679059d02160038085054a0bec3258b82810b1b3436584a1012d01fe63d84dd17e100ae020803f1891008602780ca8033030c00f4007800e1ad435d802100fe3f4c0158007082e00640d88bd88033008400383f1082e00ac0bc817718621c1c36586cf0da2))) (q (q (ReplayFast.packedGroup 6 0xec2003ca0915722d5c57d8b2d0cba1a943db840f103a1f2c3d98a98800b1ae436786cb0e021c2435a8707000a00440048091000e12b425192790025001e004800500221adc36780190072008c93086cf000a006401c80230022001c0108c7719621aa465a40218d9e002400280190072008c00380910d9a1b2c71580810041008e00280090d6a1ae42528578804331d43508cae80330044003813702c1004e2bc81370072304c605847f13d218941154011800a004414781370022001414d80230026001438387090da21b3c37c40138d960064011801f0012004400280070d6e1c24141803b002600f40158c0302821aa419e8ceb181a0b2c010402b800a013c04f86b50d9e1b44922941d007200c40158240807b001438387090e021b3c23f8039187e061c612403b800a002438386b50e121c0436786d1007611fca0e803906d500ee00280110506002438386cd0d6e1ad438086cb0d9e388c24f86550bee0202011c0230011006609b80090022001400c8197033247f200cc019000a0d7400880070e0e1c2438086cf0056026414d81e7007211fa015c011000a001c35a86bb06ba3f5c04c401980320024011808a80331c1c38085f08023004400480050122006464280050d9a1b2c36786d10d72026ca0e81211236020200cc0190009008e04880048033129400286b50d9e1ae40d28578802338ac00286b70d6a1b2c2838009095a128c28f8c8518fa004400186550c5208ac3fd89e88023002491982fb293a1472002c02b0d4e004400c80050046001c01d85ed02fe3c2439f87a50056318416c830280470024003801100460a843348019000a00ec2f6817f1e121ce4395873700ce00ac01e803f046208443538c60807b0c046158c4f081a1a84069806c804700f4002802b05221a943538cae8033001401d802b0d9a1b2c36780230d4e30ec0c58018804700f40038005007617b4004802b00221b3436786d1008a0a440118c3b181a32bc9229085012a04845138c2307fa061402040238e0e1b3438487010d9e1b4435486a1187e11fc6318cb5210a025498893a702420b1c0578c2518ce45ec0c28023192221bc6594045807a001401d802b00221a9c00387070e121b2c6308c3b189e00fc10a835105e6026420588bb2892308a01ec00500561a9c640403b805600143538be2805700140038c7317ae17b4015873d0efa1c1c38086cb007600f46348045003e17dc0454045800e065460c911f185d00f60038078807700ac39c8745000e00ec0c78c028077001c01d883d17dd00ee0bf86cf0da2001c96d812100c100ae00386cd0d9e1b442758c6d1fd63d3c03e8f0918862fbc01e817f180631a404a9245017644fa008c007000a00ec2f68011008a0144657805b00563fac39f87a504ee31cc384804d059638141b18c8f0fde30ea02dc005008a3202028c285190101160288285008a001c01d80110d9a1b2c02d8e0506c60e4c1b4805d038a1aa4003806198320614617405d800e00142f68c7518a63244612803f05b607ac3508cb50cf232a4276811280b70144142800700221c2402282cb00b6013636686cb009a29c202dc0070d6e31d43508cb505f6020a028c0070d4e31a2022c00704ee31a413b827b0d52321201dc05117ca001c5eb80050d522f8a008c011011e0114003800500c200ec00886210e1232bc3508cb50c96329402e8c8504ee016a030c03b00220014030863f0c9632bc3508cb480c3001403082690076004431086cd0da20114652927900ba28ac629803f20021cdc3ee9445195219e403d40618022023a02ec4b30011016e1698c53296200fc8008ca91e6e3c5201dc011000e011463a402b989e09dc64040118012196c96080058022196c004802b096a0014003803b0542016c365804d0456001c3668157035e1a2463b405b8cb63b2a026c6b703ce0db487e403b8d4a0042015c0090936001c026805b005601dc07f8c2e8057001401d800909361b34367805d1e9a016c026802b06b648cc0808061007e40043c6873d0efa52d408786cf0da22d6c0bf8c3722de4fdc645814f19450186080810f00ce126c1ad92330d9e1b4462584f50f1a00f45ff8b5b02fe30acaa680d50e7a311c3be814f27ee314201dc05b009a0014004849b00c200ec03bc005000e01da02ec05b009a0014004849b000e1374030805d00ef31bc621803f0f190176030803b80ba312c01d8bec80db31546238fa718a1017601f90010e6e1ce43e88745015209345fa405b809a0014003805b09aa13746268c71011a2fda02dc04d000a0044004849b00560d6c91980070d9a1b3c02e810f2962016c64f8c4d18e211ec01f9001085a1cdc39e87dd0efa41a465585070a5a03cc2ee81db1e5e30e202ec04d000a0184003805d189a31c45fb8feb1df202a202ec7070d9a1c24367843900b90136015835b0e0e1b3438486cf009a2f8421c94b109aa017689f81d8809b01340038bd7012e48cc383870100ba043c29680f30bba2f442f8916903f62f6a02ec00909362f7c0028bd3000e2f5c5e580a929fe1d1a026c00909362f7c21984f5000a2f4c0038bd709ba2f2c05484e30e8500ae008865b000a0172008c09700da00240088005010a029c05184a70056032403f87370fba3abc0618007009a31bc62b8c6d085e01da026cf53009a472462e40c9800a) (ReplayFast.packedGroup 6 0x29cc0518fb11465028e00c83a08133160c4d18043a64a0022020c0410086011647680088087041c304404188520104017857f03990106020802f01322a240518a9307ce01340218044814700bc0478a00813302640968008813300bc4608a0101322a8a04eca1f146a04ca04bc7b5001100c636a926d006212e203dc51f028e01ec5378f1880f7107405d851f1c6a468433c910880df519c03740718b06268a00bc40b06a22e9c00b82ff0ed500e636a80391d050196777882b1c1a06f4419405b8dde3bbc8b640258dda002418784b902962962002c005004a02a2002c0cb00b601c4143802516aa0e3c0328987291612ac0a4800507f2113a032c05b004a0f345aa405b80b62cac5e38af907da1b745dd80a3063200945aa80651cd200045d2813b279e14d42fc883f0f7220247cb858f055212ec341405b819e00945aa805b011e29c202dca711776016c00f811b0dfd016e017802516aa09e457c8001178e01ec7349157174a14d45dd8ab7062e2f1c36e8a710572016c388883f101220942c785f901e901ee0128b55079e261c38e807b0746094203dc5b717290096051807b081629c40128839172901ee595840b0642029c538407194e200bc55b806516aa16cc1f08bc7013a4c3c59582b1172901965388b9507b616cc4c380bb00f6025c03880d300ca107c19483de812f023c2d980e70196416c09a8839036a2aa455b8b2b00f602ec1ed898701920f8c06389eb02b2175c04b852120925032069c07100ca08ea067ca7101ce2e52065ca7113de046c11b40c98176532c0d38408815300645aa409d805e02a4205809d172903168988000815329c420580a90641027655b809d1656027e38f8076813b2d541298a70804b2e545aa81b7130e02ec5e380a905721cb429f805b05fe027c55b8599013a00941c340c395ae0962059c39b06fa406c2bd9256815f06ec2d982b9071a49949948659121902a61f183e9151a2be204fc2b9130e103c89a87c90d5a1b7492e87a9066a2be404f8015045a0c9454686511f6d029e1298b94814700bc55b409f802a2a3439680b302c502761e981a8813712c4004409981760ae433a872d00de14fc1218305118606aa002c0050445025e00283fe812b0014136408f800a4caa03ac00500e902360029276811700142094085800a45aa041c0051c1502060028d5280ff001420a407d800a20a203dc0051c3901e6002812480ef001487f406d800a3cb2030c0050e19014600286c8809f059c15d4049800a4a143944019800a394a000c009003200041a08b4d003200041a08e13137e0b7c00586e3021216045a54001805e00240008aaf00320b7c3358aa71c2650ac09f85810399011e15c914d06860d7c17e815c801f450c0044001801e00647098000801f0274007800100320ea471888e1175e1c0c3828a6108e6011c0dc82ff295a2c92007c05100c2284411e8ae2800302740078049009e046c000806180a22bc202ec31707d21eaa024c049009f003c5304049800a006438c815e801f006400787190592006400787190b720124028809d1422017452a804f25dd017600c871905be47544d8400f8092014404e805d1422297c007831d1409017604e823d00ba046c000405d80a22b8a024c99f13a208f44f1400187d2017403089d900021f2441f84110bc247a2000c3e90f521ee49368e63000208b409c8049081e0bfc4cf83e10596499c15c82e0809308043e587c70f663834480879923d10006731813924da0124116885f07d21b7418b801921962fa420885c5042e1f2c3d98901000214dc40c85fb13c650a44f2406187d2281473787cb0f66060c480405d87d225a402589e125de04f43d387a9058238343e4923b23d2103c20882e703c613fc0828128801f284452a899f001e297a028c051055a0022028c09d14c2014459283e704a62e1a028c96f00dd006604e8061005e2abc4b78019169a01b40288eef105620cc7068a6100462c94037805c80470f9c0118e5880db01440f3806115e200645a68fb10139018600c8051020e0184517406781fa0022030c06d047208b4028806100ce027400280510c02014c44581071422079c4848a21064a382a036c0510c02014c44581070342110c90a859708b60274093882b1c1a298c010933107c604cc5104067820e05aa030c09d00a2041c0178061041227f2030c05107d20084083802f13fa298c1719215108208b491d869f097101761f08af100322d3404e821d22ea03745574019813a01740338b2500c200bc557831900a201b40f3865d15e200245d783ed0c0e006412b814080db01447778e81121220b409a822d0f7203a45c3406780c20c2c02e82b921a22e1a030ca6100bb0144374800911da2922028c0511711016e3438689018901465d8823d14c9013e3d38e0d275e47a2026c82b106638343e7925121c501160088eee808300bc55c403d862e0fa436c8be90bc20d5a01dc3070ce900ae36a83e7063200ac01cc33700631e9c3d48e0d0f924094389402b8daa00ac024869721c644d441f83010f3e17ca015cead0d3e48ba011c4031d02242434780490f3d008632e8d5880332a6430187b10d0e0772009c65d0026207454c86030f661a7c73f40139f2e1edc3df869f108a438a008c6d50cba1a9434b913521c62a4c5688b0b107e0c5c3dc8603103a)) (q (ReplayFast.packedGroup 6 0x475432f85ff06b21c1410d90ef0c2e1864123802d1ce900460088b350029005e07087c0802b00541b28010802b045c0294011802a1c0c37d8010802b23140088fd900be14ec37d9143072a38c484694a1002a053402f86eb022e14ec6fe807300ca021200ac0732505004608b805a801b4d3400440038056000c00881b7001a0f5401c805300b6180483f861d08de00dc461807d057e4a92001c02b00a600d400881b7036600ac0068003007214c429f851b002e066c01d805a80230f5400185b903a600ac02980110c1a132402d8d0508b6198c02b8cea80230f5400185b90f26075401580390326014c03b8133006e38441458121003e016c01788ed0c0244341b380811395003600c80038056000c015805300560d9402d400380a616fc0068003013d003603b871f00560104015803d0056010c00685c3005601ac0d981a72466229440688430b0248a4011801f00ce4bdc1d1895507c63b62006c0a30021000e935802b008e0f540c99233001a037c00d81d503a61e4c86e801504e6013c1e383cb00fe022c3c38003051624e4039807b0042116c3398557053d000e00a8f5b00061af4063823f0ae9000e00f8f5b0f0e005403380ef00aa0144019814d0c0246c402e8003023a13841b5910c80bb124423c405580e600dc03a843b00ad013e01592330d8a230c02b845b00b5006e06f802b07aa131486e400d80560f5491981d50f26006c7a1800d0162014a001ccf500060154317912b1ac500361ea8193001a02f4048832d0335006e1ea802b24661e4c0ea8011003602cc06d83f503f202f44a08133010e33aa00dc3d52466074c3c981d50326006c086810b009e022c3c38047241e0ef41ea879303a6064c919805d0242023467586bd0aed017603a807319d619f431b86490549013e1ea923303aa074c3c9801b021a036c0c983c708421b141968ff7010633aa00dc02b2466011c07980bd012224341d6832d1186009c0fe81648023025c00880a501ae038407180e5003602bc00c897680230f5404b8061008e004405480af015a144c847404787aa0af41e583c90d8a329a008c097008e0f540c981d503a61e4c49e88c3006e0f2c008809902420a2c5b681fb015a007c085867b00f207b41b34047813a029c056403b88b611bc49e402b80da023c02e81b3036e00ac00b806f003641dc7748068805701b4047802b00ba06dc0d9801b0b72449c1ea82b9078a51dc36386c5064a2b0488c803b04924a147358ec715cd00ae809806d00ba0c9405181a7011e006c027880b1082030c7da84bb0d0e403c015800b2476011a027ce5700da0c7c027831500ba023c931803b803600ea02ed12710720172036d12700da0172034c0690d7d01b615c80bb0b7e01dc868871f00fe01b2057c0a3012e02ba063c0ef01be039458f40c1805e013a05bc11b00b502ce2c585da8003169400040af8b4e0002056c5a9000102a62678000814f134400040a38376000204ec549000102662a58000812f16cc00040958a860002048c3cf069d01f6110807c810f1b9c30d407187aa01c2041cb11012901f613380c080f71834191406da4e212fa032c13100d9001e9988006809f0194027823d000901c619689f8800f05b40334005800e001200fc007003d019e003822a80cb001c501405d800e2e5202dc00714e1014e0038a50809f001c552404d800e2d02025c007171d011e0038aec8087001c52d4041800e29aa01ec00714f100e6003889a8063001c5cc402b800e2eb2012c0071639008e0038a168043125426093a2802f0f049244011a4be0002003c011000e004e8d480088023004400380971499004608d8007800e041c0154007808202b40158107008600ac1f080410012024400b80130b72241401080110486008c00380af008e0a2c11488c30d7e1434880843f216e067a010c22d002300ac004801307c2021c01189050b72005c010800780560f840208a09000e2c6c066805a800f00bc00880068047096c03d4011805e28240084021809e02bc33a83070165004e00b80130afe470c51b8bbd0db20fa40268fb10ddd005e00480910056010418583a301a248cc5b5842110fa08b411a8243033e196c1528017197e3c8c6ff4017851601cc149401380124c9400983a300560c2c05b8ba70daa2574048804115d60c5c012866915920a9411682350486095c93687a70f5e4c1c6ff4013805602dc5d3895d00822d0c00b802115d60c5c1f480650b720f8401c8031002604d41168b2122660c1c0ec402196862e9c0108a1b064a00f2010c1e7174e00ac0208b3b0042008c3438ba3115a2c8201ecba700560f8c8098a1a802f00ac05b8b43264a012c01580b715d600ac05b8ba707d2005c7d88ef0802f010401580b7174e00f4029822d04ae0fa436a86ed0bc220ec89b869f0cb6005a029c05d0bc24b92015c0710056010403e8eef105a1ea4029926d045a019a029c07100fa3bbc41687a90056010403380990c02014c445822d04720cd418a808281330114506407d80560024476889080e300ac00488ed14a500ae52c83a10b7200ac03e83a100560f5404c8905001201c4526804f8b720a2c1ea93230a3e252c04e80731eea26f2015c07114e602640518041009e2b14568802b0045013e04c800914e6028c5048041014e3bbc8b2882b026a1ebc02791fc814f) (q (ReplayFast.packedGroup 5 0x940068aa3002200bc003802502fe02ec2df826a800f009401c8025009a013c00d800f005e0064003801f005a00340bf81cd00560b140238d89199634346c2803f01ee427c3c18747015500ae00c802f039a0044012804d07c20b4405a801b001e00bc00c8007003e00b40bf802b02ca0484044402b801e00bc00c8007003e00b4012800d1a8e07fc024400780220094919802f001e05fc0158305009e013402180410cea001c0aa86c5065a446412c92db1f3e2134062402b804a00e40128f0300961cb402c82b9246601c43d1812f087210fc7a1809a804b00bc00c8037039a00442c089fa803300dc0128019001e2bcc0068a12804b0064010c011001e16040104001812a00f438180008033004400c800b0012160401b802b0062351401240199cc61e9c3d487af0f9200cc02a8581006e006202ace630f4e1ebc3d487c90066014e0048011174e23b45c2403392020fa403140018066269c00040079e063ed480b82b9000e1b1472340518b02004a00dc2950035013e13e801a809b0a2400d404b851e006a011c0230035009e3819158803f007c541802680074c2c0014007800e41da024c0071525011e0038b0e8087001c0d54041800e02e201ed2df000500ee003842280734f740014037a856000a01ac81b000500ce37180028017001c0054031800e2cf2016c007080100ae0038b4e8053001c4e04027800e2a52012c0071461008e1d4800280432bac570823d141d00160038003034e0f8c2ee840106be2a0405185c3000a4f3c41f88090dc615dc2998590801f003c001401f800e29ec53e401d800e002c1f48a8080370024492800280332ef4536823d1721005e38b86990bcd00563388002802702fc0e640078682000e0088002800b07ec059400380060034002400380061774029800511da36aa001c00300a6011400240038006001411e804b00620094047804d23ba0f9c15480071f2e0302003c04d0f7e211400340118022004c05b401180220b341d48011118a1c0c10d92df0cce0062008c0150dc6004400d8e6905ea4bac095853b0b763cc4013904700221b8c73482f5003600541a080170aee3d6407080ed01b603bc08d89030626024c7b1804904d2199c1504017804e007429d85bb1e62411c00886e31cd20bd400d80150a1e2cc400b86670dee1c1408d89031842012413490ad26421cec7d791af1d4e075200ec0110dc639a417a801b0e32501c59c8f4a802f0284052801680370054014885a8033456c820821b002a1b8c008801c802b005470982df0dc6004429d801905ea40b47b1845d01de3d649e240198cda086a00ace1306ca0b7c3718011162a) (ReplayFast.packedGroup 3 0x48015004600140008003008a266a002c00d000700040148011000616fc0178001027e00141f080bb262227c410182e1057201c429f8376800b00044d1400393a60006017800f000e001409e805300120044001817f000a001c09e800b006e004c73781ff0f8e1f347068817002e17042e18000800700440028007027a002c01d83e9000600440108012800b00dc0e68005001e160400c4005802205fc00d8351000e04d401b8035039a1c0c3828051031a060c55680271d4200146ab401b8036003c00881cd0b022a0200dc039001e27d200cc011003a2ab2003c019005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32802 : (runProg 6 (evenMask 217) (s32802,get4 s32802 0) p32802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h78 h80 h84 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32802 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R (R Z5202 u22 22) u50 50),Z778,Z778⟩,⟨(R Z1601 u127 127),Z6118,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7846,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4210 u22 22) u38 38),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1003 84),Z5317,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6550 u28 28),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4403,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R Z5508 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2007 71),(R Z6922 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3200 126)⟩,⟨⟨Z547,(R Z4675 u50 50),Z547,Z547⟩,⟨Z1392,(R (R Z5707 u36 36) u127 127),Z1392,Z1392⟩,⟨(R u44 Z2255 44),Z7389,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5227 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1653 u80 80),Z6210,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4255,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1019 84),(R (R Z5362 u36 36) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1850,Z6634,Z1850,Z1850⟩,(R u56 Z2888 56)⟩,⟨⟨(R u65 Z415 65),Z4443,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5545 u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2069,Z6976,Z2069,Z2069⟩,Z3317⟩,⟨⟨(R Z596 u108 108),(R Z4777 u22 22),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5773 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,(R (R Z7450 u28 28) u80 80),Z2339,Z2339⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R Z5253 u22 22) u36 36),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651⟩,⟨⟨(R u7 Z304 7),(R Z4292 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,Z5421,Z1070,Z1070⟩,⟨Z1898,(R Z6754 u28 28),Z1898,Z1898⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z461 u14 14),(R Z4506 u36 36),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,(R Z5606 u38 38),Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z7034,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u78 Z683 78),(R Z4832 u50 50),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,(R Z5846 u127 127),Z1487,Z1487⟩,⟨Z2401,(R Z7588 u28 28),Z2401,Z2401⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R (R Z5286 u22 22) u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1750,Z6430,Z1750,Z1750⟩,Z2695⟩,⟨⟨(R u71 Z324 71),Z4344,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5454 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1971 u118 118),(R Z6886 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z485 78),Z4571,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1370,(R (R Z5661 u36 36) u38 38),Z1370,Z1370⟩,⟨Z2187,Z7218,Z2187,Z2187⟩,Z3420⟩,⟨⟨(R u7 Z713 7),Z4876,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6006,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u44 Z2461 44),Z7730,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z782 u14 14),(R Z5209 u22 22),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1605 u127 127),Z6138,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u84 Z183 84),(R Z4215 u22 22),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),(R Z5334 u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1791 u43 43),Z6570,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u56 Z2830 56)⟩,⟨⟨(R u7 Z344 7),(R Z4420 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),Z5514,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z6931,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u44 Z555 44),(R (R Z4690 u50 50) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1423,(R Z5730 u38 38),Z1423,Z1423⟩,⟨(R u44 (R (R Z2267 u36 36) u43 43) 44),(R Z7414 u80 80),(R u44 (R (R Z2267 u36 36) u43 43) 44),(R u44 (R (R Z2267 u36 36) u43 43) 44)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z5235 u22 22) u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1657 u80 80),Z6286,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2623⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4266 u36 36),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1023,Z5375,Z1023,Z1023⟩,⟨Z1857,Z6666,Z1857,Z1857⟩,(R u56 Z2897 56)⟩,⟨⟨(R u65 Z424 65),Z4451,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5571 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z6989,Z2078,Z2078⟩,Z3322⟩,⟨⟨Z615,(R Z4788 u38 38),Z615,Z615⟩,⟨(R u84 Z1440 84),Z5781,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2346 u125 125),(R Z7456 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R (R Z5260 u22 22) u38 38),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,Z2657⟩,⟨⟨(R u7 Z309 7),(R Z4310 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5431 u36 36),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R (R Z6783 u28 28) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z470,(R Z4527 u38 38),Z470,Z470⟩,⟨Z1337,(R Z5616 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2126 121),(R Z7077 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3376⟩,⟨⟨(R u78 Z687 78),(R (R Z4843 u36 36) u50 50),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1497 u125 125),(R Z5868 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u43 43),(R Z7592 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5292 u22 22) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,(R Z6494 u28 28),Z1754,Z1754⟩,(R u84 Z2702 84)⟩,⟨⟨(R u71 Z328 71),Z4351,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1976 u118 118),Z6890,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,Z4621,Z514,Z514⟩,⟨Z1375,(R Z5670 u36 36),Z1375,Z1375⟩,⟨(R u107 Z2230 107),Z7258,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3427⟩,⟨⟨(R u7 Z720 7),Z4884,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,Z6030,Z1560,Z1560⟩,⟨Z2482,(R Z7748 u28 28),Z2482,Z2482⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z5214 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6162,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2589⟩,⟨⟨(R u84 Z187 84),(R Z4228 u22 22),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1011 84),Z5342,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u107 Z1796 107),Z6594,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z366 71),(R Z4426 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1225 84),(R Z5525 u36 36),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),(R Z6945 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u44 Z564 44),(R Z4707 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1427,(R (R Z5737 u38 38) u127 127),Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7431 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5240 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u1 Z1666 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2635⟩,⟨⟨(R u78 Z288 78),(R Z4272 u38 38),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1051,(R Z5397 u50 50),Z1051,Z1051⟩,⟨(R Z1866 u108 108),Z6686,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4471 u36 36) u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5586 u127 127),Z1288,Z1288⟩,⟨(R Z2082 u120 120),Z7003,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3333⟩,⟨⟨(R u78 Z626 78),Z4803,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5826 u50 50),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z7488 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3995,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R (R Z5266 u22 22) u38 38),Z909,Z909⟩,⟨(R (R Z1736 u36 36) u50 50),Z6390,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2661⟩,⟨⟨(R u7 Z315 7),Z4319,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),(R Z5437 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1914 117),(R Z6808 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u78 Z477 78),(R Z4546 u38 38),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1341,(R Z5637 u127 127),Z1341,Z1341⟩,⟨(R u44 Z2140 44),Z7115,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3385⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4851 u38 38),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u126 Z1533 126),(R Z5970 u80 80),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2431,Z7604,Z2431,Z2431⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4190 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5301 u22 22) u50 50),Z958,Z958⟩,⟨Z1758,Z6510,Z1758,Z1758⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 Z332 71),Z4371,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5482 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z6894,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3102⟩,⟨⟨(R Z519 u43 43),Z4631,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,(R (R Z5687 u36 36) u50 50),Z1381,Z1381⟩,⟨(R u107 Z2235 107),(R Z7322 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3443⟩,⟨⟨(R u71 Z742 71),(R (R Z4893 u50 50) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R Z6062 u28 28),Z1580,Z1580⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7754 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5221 u22 22) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z6190,Z1639,Z1639⟩,(R Z2608 u118 118)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4247 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5356 u36 36),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1814,Z6618,Z1814,Z1814⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨Z387,Z4431,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5535 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2057,Z6968,Z2057,Z2057⟩,(R u126 Z3302 126)⟩,⟨⟨Z586,(R (R Z4772 u22 22) u36 36),Z586,Z586⟩,⟨(R u84 Z1431 84),(R (R Z5752 u38 38) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2330,(R (R Z7444 u28 28) u80 80),Z2330,Z2330⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u84 Z894 84),(R (R (R Z5247 u22 22) u36 36) u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),(R Z6326 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2645⟩,⟨⟨Z292,Z4283,Z292,Z292⟩,⟨(R u117 Z1058 117),(R (R Z5407 u50 50) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1870 u108 108),Z6719,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2952 121)⟩,⟨⟨Z450,(R (R Z4490 u36 36) u50 50),Z450,Z450⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5596 u36 36),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2093 57),Z7024,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3352⟩,⟨⟨(R u78 Z632 78),Z4819,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u61 61),(R Z5838 u50 50),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7526 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R (R Z5271 u22 22) u50 50),Z935,Z935⟩,⟨Z1743,(R Z6410 u28 28),Z1743,Z1743⟩,Z2665⟩,⟨⟨(R u71 Z319 71),Z4330,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5447 u36 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R Z6846 u28 28),Z1957,Z1957⟩,(R u57 Z3022 57)⟩,⟨⟨Z481,(R Z4566 u50 50),Z481,Z481⟩,⟨(R Z1364 u28 28),Z5645,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R Z7197 u80 80),Z2180,Z2180⟩,Z3412⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4860,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u126 Z1541 126),(R Z5990 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2440 107),Z7655,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4199 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R (R Z5312 u22 22) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,(R Z6534 u28 28),Z1762,Z1762⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z336 7),Z4384,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5497 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6899,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3119⟩,⟨⟨(R u107 Z535 107),Z4655,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,(R (R Z5696 u36 36) u50 50),Z1388,Z1388⟩,⟨(R (R u107 Z2239 107) u108 108),Z7350,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3470⟩,⟨⟨(R u71 Z749 71),(R (R Z5197 u22 22) u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z6094,Z1585,Z1585⟩,⟨Z2507,(R Z7768 u28 28),Z2507,Z2507⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u14 14),(R Z5206 u22 22),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1602 u127 127),Z6126,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),Z7847,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4211 u22 22) u38 38),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),(R Z5326 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1788 u36 36),(R Z6558 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4414,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5509 u36 36),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u71 Z2010 71),Z6923,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u44 Z550 44),(R Z4686 u50 50),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1393,(R (R Z5711 u38 38) u50 50),Z1393,Z1393⟩,⟨(R u44 Z2258 44),Z7396,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3833,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5228 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1654,Z6214,Z1654,Z1654⟩,Z2617⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4259,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1020 84),(R (R Z5367 u38 38) u50 50),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1851,Z6642,Z1851,Z1851⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u65 Z418 65),Z4444,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5550 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z6979,Z2071,Z2071⟩,Z3318⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4778 u22 22) u50 50),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1437 84),(R Z5774 u50 50),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2342 u125 125),(R (R Z7451 u28 28) u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R (R Z5256 u22 22) u36 36),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),Z6358,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652⟩,⟨⟨(R u7 Z305 7),Z4294,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5424,Z1103,Z1103⟩,⟨Z1899,Z6755,Z1899,Z1899⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z4510 u36 36) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,(R Z5611 u50 50),Z1326,Z1326⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7035,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3372⟩,⟨⟨(R u78 Z684 78),(R (R Z4838 u36 36) u38 38),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1490,(R Z5855 u50 50),Z1490,Z1490⟩,⟨Z2404,(R Z7589 u28 28),Z2404,Z2404⟩,Z3610⟩⟩,⟨⟨⟨Z87,(R Z4026 u50 50),Z87,Z87⟩,⟨Z943,(R Z5287 u22 22),Z943,Z943⟩,⟨Z1751,Z6442,Z1751,Z1751⟩,(R u84 Z2696 84)⟩,⟨⟨(R u71 Z325 71),(R Z4346 u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5456 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1973 u118 118),Z6887,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z486,Z4582,Z486,Z486⟩,⟨Z1372,(R (R (R Z5662 u36 36) u38 38) u127 127),Z1372,Z1372⟩,⟨(R Z2188 u108 108),(R Z7250 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3422⟩,⟨⟨(R u7 Z714 7),(R Z4877 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨Z2463,(R Z7734 u28 28),Z2463,Z2463⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,(R (R Z5210 u22 22) u36 36),Z783,Z783⟩,⟨Z1606,Z6142,Z1606,Z1606⟩,(R u121 Z2548 121)⟩,⟨⟨(R u84 Z184 84),(R Z4216 u22 22),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z5335,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1792,Z6574,Z1792,Z1792⟩,(R u56 Z2831 56)⟩,⟨⟨(R u71 Z361 71),(R Z4421 u36 36),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R Z5515 u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),(R (R Z6936 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3209 126)⟩,⟨⟨Z557,(R (R Z4691 u50 50) u127 127),Z557,Z557⟩,⟨Z1424,(R (R Z5731 u38 38) u127 127),Z1424,Z1424⟩,⟨Z2295,(R Z7418 u80 80),Z2295,Z2295⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R (R Z5236 u22 22) u38 38),Z859,Z859⟩,⟨(R Z1658 u80 80),(R Z6294 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2626⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4268 u36 36),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1044 u22 22),(R Z5376 u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1860,Z6670,Z1860,Z1860⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z427 65),Z4462,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5575 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),(R Z6993 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3323⟩,⟨⟨(R Z620 u14 14),Z4789,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1443,(R Z5782 u127 127),Z1443,Z1443⟩,⟨(R Z2347 u125 125),(R Z7458 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3983 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R (R Z5261 u22 22) u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,Z2658⟩,⟨⟨(R u7 Z310 7),(R Z4311 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1124 u118 118),(R Z5432 u38 38),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1905 117),(R Z6784 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z472 78),(R (R Z4530 u38 38) u50 50),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,Z5625,Z1338,Z1338⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨(R u78 Z695 78),(R Z4844 u36 36),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1498 u125 125),Z5954,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2426 u43 43),(R Z7594 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4031,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5296 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,Z6498,Z1755,Z1755⟩,Z2706⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5467 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R Z6891 u28 28),Z1977,Z1977⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z515 u43 43),Z4623,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1376,(R (R Z5671 u36 36) u127 127),Z1376,Z1376⟩,⟨(R u107 Z2232 107),Z7264,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3428⟩,⟨⟨(R u7 Z722 7),(R Z4888 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1562,(R Z6042 u80 80),Z1562,Z1562⟩,⟨Z2488,(R Z7749 u28 28),Z2488,Z2488⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z5215 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,Z6166,Z1633,Z1633⟩,Z2596⟩,⟨⟨Z189,(R (R Z4231 u22 22) u50 50),Z189,Z189⟩,⟨(R u84 Z1012 84),(R Z5346 u50 50),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u107 Z1799 107),Z6598,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z367 71),(R Z4427 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),(R (R Z5526 u36 36) u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z6947,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z574,(R Z4730 u127 127),Z574,Z574⟩,⟨(R u84 Z1428 84),(R (R Z5738 u38 38) u50 50),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7439 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5241 u22 22) u50 50),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u1 Z1672 1),(R Z6314 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2640⟩,⟨⟨Z289,Z4274,Z289,Z289⟩,⟨(R u117 Z1053 117),Z5401,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1867,Z6702,Z1867,Z1867⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z436,(R Z4474 u36 36),Z436,Z436⟩,⟨Z1296,(R (R Z5587 u36 36) u38 38),Z1296,Z1296⟩,⟨Z2083,Z7004,Z2083,Z2083⟩,Z3339⟩,⟨⟨(R u78 Z628 78),Z4806,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5827 u50 50) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7491 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3997,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,(R (R (R Z5267 u22 22) u38 38) u127 127),Z910,Z910⟩,⟨Z1739,Z6394,Z1739,Z1739⟩,Z2662⟩,⟨⟨(R u7 Z316 7),(R Z4322 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),Z5441,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1919,(R Z6839 u28 28),Z1919,Z1919⟩,Z3018⟩,⟨⟨(R u78 Z478 78),(R Z4547 u38 38),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,(R Z5638 u50 50),Z1358,Z1358⟩,⟨(R u44 Z2151 44),(R Z7130 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3386⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4853 u38 38) u50 50),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u126 Z1535 126),Z5974,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2432 107),(R Z7646 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4191 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R (R Z5302 u22 22) u50 50) u127 127),Z969,Z969⟩,⟨Z1759,Z6514,Z1759,Z1759⟩,(R Z2713 u120 120)⟩,⟨⟨(R u71 Z333 71),Z4372,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5488 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3104⟩,⟨⟨(R u107 Z523 107),(R Z4647 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1384,(R Z5691 u36 36),Z1384,Z1384⟩,⟨(R (R u107 Z2236 107) u108 108),Z7337,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3445⟩,⟨⟨(R u71 Z745 71),(R Z4903 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z6066,Z1581,Z1581⟩,⟨(R Z2504 u80 80),(R Z7760 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z5222 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R Z6194 u28 28),Z1641,Z1641⟩,Z2610⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1016 84),(R (R Z5357 u36 36) u50 50),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1845,Z6622,Z1845,Z1845⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨(R u1 Z389 1),Z4432,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5536 u38 38) u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,(R Z6972 u28 28),Z2058,Z2058⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z593 u80 80),(R (R Z4773 u22 22) u38 38),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1432,(R Z5768 u50 50),Z1432,Z1432⟩,⟨Z2332,(R (R Z7446 u28 28) u80 80),Z2332,Z2332⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R (R Z5248 u22 22) u36 36),Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z6330 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646⟩,⟨⟨(R u78 Z293 78),Z4288,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u117 Z1062 117),Z5410,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z6721 u28 28),Z1871,Z1871⟩,(R u121 Z2953 121)⟩,⟨⟨Z454,(R (R Z4492 u36 36) u50 50),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5597 u36 36) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7025,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3353⟩,⟨⟨(R u78 Z635 78),(R Z4820 u50 50),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1475,(R Z5841 u50 50),Z1475,Z1475⟩,⟨(R u126 Z2391 126),(R Z7529 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4006 u38 38),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5275 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,Z6414,Z1744,Z1744⟩,Z2666⟩,⟨⟨(R u71 Z320 71),Z4331,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R (R Z5448 u36 36) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z6847 u28 28),Z1961,Z1961⟩,(R u57 Z3029 57)⟩,⟨⟨Z482,(R Z4567 u50 50),Z482,Z482⟩,⟨(R Z1365 u28 28),(R Z5652 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),(R Z7199 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3413⟩,⟨⟨Z705,(R Z4862 u50 50),Z705,Z705⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5994,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2451 u127 127),Z7657,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4203 u22 22),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1000 84),Z5313,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1763,(R Z6538 u28 28),Z1763,Z1763⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z337 7),Z4391,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5498 u50 50) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6900,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u107 Z538 107),Z4666,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1389,(R (R (R Z5697 u36 36) u50 50) u127 127),Z1389,Z1389⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7355 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3471⟩,⟨⟨(R u71 Z751 71),(R Z5198 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z6102,Z1590,Z1590⟩,⟨(R u57 Z2521 57),Z7781,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z780 u14 14),(R (R Z5207 u22 22) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1603 u127 127),(R Z6130 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u84 Z181 84),(R (R Z4212 u22 22) u38 38),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1005 84),Z5327,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6562 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z342 7),Z4416,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5510 u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),Z6926,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z551,(R Z4687 u50 50),Z551,Z551⟩,⟨Z1421,(R (R Z5716 u38 38) u127 127),Z1421,Z1421⟩,⟨(R u44 Z2261 44),(R Z7402 u80 80),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5230 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1655 u80 80),Z6226,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2619⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4260,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5371 u38 38),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1854,Z6646,Z1854,Z1854⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u65 Z421 65),(R Z4446 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5560 u50 50),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2074,Z6980,Z2074,Z2074⟩,Z3319⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4782 u22 22),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1438 84),(R Z5777 u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2344 u125 125),(R (R Z7452 u28 28) u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5257 u22 22) u36 36) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655⟩,⟨⟨(R u7 Z306 7),Z4295,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z5425 u50 50),Z1105,Z1105⟩,⟨(R u117 Z1900 117),Z6762,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u78 Z467 78),(R (R Z4511 u36 36) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1328,Z5612,Z1328,Z1328⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3373⟩,⟨⟨(R u78 Z685 78),(R Z4839 u36 36),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1495 u125 125),(R (R Z5856 u50 50) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2411,(R Z7590 u28 28),Z2411,Z2411⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z4027 u50 50),Z88,Z88⟩,⟨(R u84 Z944 84),(R Z5290 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1752,(R Z6454 u28 28),Z1752,Z1752⟩,Z2700⟩,⟨⟨(R u71 Z326 71),(R Z4347 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R (R Z5458 u38 38) u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1974 u118 118),Z6888,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨Z490,(R Z4586 u127 127),Z490,Z490⟩,⟨Z1373,(R Z5665 u36 36),Z1373,Z1373⟩,⟨(R u107 Z2226 107),(R Z7251 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3424⟩,⟨⟨(R u7 Z716 7),Z4878,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,Z6022,Z1554,Z1554⟩,⟨(R u44 Z2472 44),(R Z7735 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z784 u14 14),(R (R Z5211 u22 22) u38 38),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1614,Z6150,Z1614,Z1614⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z185,(R Z4223 u22 22),Z185,Z185⟩,⟨(R u84 Z1009 84),(R Z5339 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u107 Z1793 107),Z6578,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z363 71),(R Z4422 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5519,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2019 71),(R Z6937 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u44 Z559 44),Z4702,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1425 84),(R (R Z5732 u38 38) u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R (R Z7424 u28 28) u80 80),Z2310,Z2310⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5237 u22 22),Z864,Z864⟩,⟨Z1659,(R Z6298 u80 80),Z1659,Z1659⟩,Z2630⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4270 u38 38),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5381 u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1863,Z6678,Z1863,Z1863⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z428 65),(R Z4467 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5576 u50 50) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),(R Z6995 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3325⟩,⟨⟨(R Z621 u14 14),Z4792,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1447,(R Z5788 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2377 126),(R Z7481 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3984 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R (R (R Z5262 u22 22) u38 38) u50 50),Z907,Z907⟩,⟨(R (R Z1734 u36 36) u38 38),Z6378,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2659⟩,⟨⟨(R u7 Z312 7),Z4315,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1125 u118 118),Z5433,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1909 117),(R Z6788 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z473 78),(R (R Z4531 u38 38) u50 50),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1339,(R Z5626 u50 50),Z1339,Z1339⟩,⟨Z2136,(R Z7108 u28 28),Z2136,Z2136⟩,Z3380⟩,⟨⟨(R u78 Z696 78),(R Z4847 u36 36),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1499 u125 125),Z5958,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2427 u43 43),(R Z7595 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5297 u22 22) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z6502,Z1756,Z1756⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 Z330 71),(R Z4366 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z6892,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071⟩,⟨⟨(R Z517 u43 43),(R Z4627 u50 50),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1378,(R (R Z5681 u36 36) u50 50),Z1378,Z1378⟩,⟨(R u107 Z2233 107),(R Z7295 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3430⟩,⟨⟨(R u7 Z723 7),(R Z4889 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,Z6046,Z1566,Z1566⟩,⟨(R Z2501 u108 108),(R Z7752 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z5217 u22 22),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,(R Z6174 u80 80),Z1634,Z1634⟩,Z2602⟩,⟨⟨Z194,(R Z4235 u22 22),Z194,Z194⟩,⟨(R u84 Z1013 84),(R Z5351 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1802 107),Z6602,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z370 71),(R Z4428 u38 38),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5530 u36 36),Z1235,Z1235⟩,⟨Z2030,(R Z6961 u28 28),Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z575,(R Z4768 u22 22),Z575,Z575⟩,⟨(R u84 Z1429 84),(R (R Z5741 u38 38) u50 50),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7442 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z5242 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),(R Z6318 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2642⟩,⟨⟨(R u78 Z290 78),Z4275,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1054,(R Z5403 u50 50),Z1054,Z1054⟩,⟨(R Z1868 u108 108),Z6710,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u121 Z2949 121)⟩,⟨⟨Z440,(R Z4485 u36 36),Z440,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5588 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z7016,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3341⟩,⟨⟨(R u78 Z629 78),(R Z4815 u38 38),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5830,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z7506,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3998,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z5269 u22 22),Z915,Z915⟩,⟨Z1740,Z6398,Z1740,Z1740⟩,Z2663⟩,⟨⟨(R u7 Z317 7),(R Z4324 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z5443 u36 36) u38 38),Z1129,Z1129⟩,⟨Z1951,(R Z6841 u28 28),Z1951,Z1951⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z479 78),(R Z4548 u38 38),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1361,(R Z5641 u50 50),Z1361,Z1361⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7192 u28 28) u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4854 u38 38),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5978,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u107 Z2434 107),(R Z7647 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4192 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z5305 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z6526,Z1760,Z1760⟩,(R u117 Z2757 117)⟩,⟨⟨Z334,(R Z4379 u38 38),Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5493 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6896,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3115⟩,⟨⟨(R u107 Z526 107),(R Z4651 u50 50),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1385,(R (R Z5692 u36 36) u127 127),Z1385,Z1385⟩,⟨(R (R u107 Z2237 107) u108 108),Z7338,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3449⟩,⟨⟨(R u71 Z746 71),(R Z5193 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z6074,Z1582,Z1582⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7761 u28 28),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z5223 u22 22) u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1643,Z6198,Z1643,Z1643⟩,(R Z2611 u118 118)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4250 u22 22) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5358 u36 36),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1847,Z6626,Z1847,Z1847⟩,(R u56 Z2884 56)⟩,⟨⟨(R u1 Z392 1),Z4439,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5540 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2061,Z6973,Z2061,Z2061⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4774 u22 22),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1433,Z5769,Z1433,Z1433⟩,⟨Z2334,(R (R Z7447 u28 28) u80 80),Z2334,Z2334⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R (R Z5251 u22 22) u36 36),Z897,Z897⟩,⟨(R u65 Z1695 65),(R Z6338 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2647⟩,⟨⟨Z296,(R Z4290 u50 50),Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z5419 u36 36),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6725,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2955 121)⟩,⟨⟨Z456,(R Z4494 u36 36),Z456,Z456⟩,⟨Z1316,(R Z5601 u38 38),Z1316,Z1316⟩,⟨(R u121 Z2115 121),Z7026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3355⟩,⟨⟨Z641,(R Z4826 u36 36),Z641,Z641⟩,⟨Z1484,(R (R Z5842 u50 50) u127 127),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7568 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z5276 u22 22) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z6418,Z1746,Z1746⟩,(R u56 Z2671 56)⟩,⟨⟨(R u71 Z321 71),Z4332,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5452 u36 36),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z6884,Z1963,Z1963⟩,(R u57 Z3031 57)⟩,⟨⟨(R u78 Z483 78),(R Z4568 u50 50),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1368,(R (R Z5655 u36 36) u38 38),Z1368,Z1368⟩,⟨(R Z2185 u108 108),(R Z7200 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3415⟩,⟨⟨(R u7 Z707 7),Z4863,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),Z5998,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,(R Z7691 u28 28),Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4206 u22 22) u36 36),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),Z5314,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1764,(R Z6542 u28 28),Z1764,Z1764⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4396,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),Z5501,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6911,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3121 u108 108)⟩,⟨⟨Z540,(R Z4670 u127 127),Z540,Z540⟩,⟨Z1390,(R Z5700 u36 36),Z1390,Z1390⟩,⟨(R u107 Z2241 107),(R Z7356 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3472⟩,⟨⟨(R Z754 u80 80),(R Z5200 u22 22),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1591,(R Z6110 u80 80),Z1591,Z1591⟩,⟨(R u57 Z2522 57),Z7788,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z781 u14 14),(R Z5208 u22 22),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R Z1604 u127 127),Z6134,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨Z182,(R Z4214 u22 22),Z182,Z182⟩,⟨(R u84 Z1006 84),(R Z5328 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6566 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,Z2825⟩,⟨⟨(R u7 Z343 7),(R Z4419 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,Z5511,Z1210,Z1210⟩,⟨(R u71 Z2013 71),Z6929,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u44 Z553 44),(R Z4688 u50 50),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u84 Z1422 84),(R (R Z5726 u38 38) u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R (R Z2264 u36 36) u43 43) 44),(R (R Z7413 u28 28) u80 80),(R u44 (R (R Z2264 u36 36) u43 43) 44),(R u44 (R (R Z2264 u36 36) u43 43) 44)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z5234 u22 22) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1656 u80 80),Z6258,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2620⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨(R u84 Z1022 84),Z5374,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1856,Z6654,Z1856,Z1856⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u65 Z422 65),(R Z4447 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5566 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),Z6986,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3321⟩,⟨⟨Z599,(R (R Z4783 u22 22) u127 127),Z599,Z599⟩,⟨Z1439,(R (R Z5778 u50 50) u127 127),Z1439,Z1439⟩,⟨(R Z2345 u125 125),(R Z7455 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R (R Z5258 u22 22) u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),Z6366,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656⟩,⟨⟨(R u7 Z308 7),Z4306,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,Z5429,Z1108,Z1108⟩,⟨Z1902,(R Z6769 u28 28),Z1902,Z1902⟩,(R u121 Z2963 121)⟩,⟨⟨Z469,(R Z4523 u38 38),Z469,Z469⟩,⟨Z1336,Z5615,Z1336,Z1336⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7073 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3375⟩,⟨⟨(R u78 Z686 78),(R Z4842 u36 36),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1496 u125 125),(R (R Z5862 u50 50) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2422 u43 43),(R Z7591 u28 28),(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4028 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5291 u22 22) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,Z6486,Z1753,Z1753⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z327 71),Z4350,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z5463 u38 38) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u118 118),Z6889,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z493,(R Z4587 u127 127),Z493,Z493⟩,⟨Z1374,(R (R Z5666 u36 36) u50 50),Z1374,Z1374⟩,⟨(R u107 Z2228 107),(R Z7256 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3425⟩,⟨⟨(R u7 Z719 7),(R Z4883 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,Z6026,Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7739 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z5212 u22 22),Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6158,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u84 Z186 84),(R Z4227 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1010 84),(R Z5340 u36 36),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1794,Z6582,Z1794,Z1794⟩,(R u56 Z2834 56)⟩,⟨⟨(R u71 Z364 71),(R Z4424 u36 36),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z5522 u36 36),Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z6940 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3231⟩,⟨⟨(R u44 Z561 44),Z4703,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1426,(R Z5736 u38 38),Z1426,Z1426⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7425 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5239 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u1 Z1663 1),(R Z6306 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632⟩,⟨⟨(R u78 Z287 78),(R Z4271 u38 38),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z5391 u50 50),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1865 u108 108),Z6682,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4470 u36 36) u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z5579,Z1282,Z1282⟩,⟨(R Z2081 u120 120),(R Z6998 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3326⟩,⟨⟨Z625,(R Z4793 u50 50),Z625,Z625⟩,⟨Z1461,(R Z5823 u50 50),Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z7482 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R (R Z5263 u22 22) u38 38),Z908,Z908⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6382,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,Z2660⟩,⟨⟨(R u7 Z314 7),Z4316,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),Z5436,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1911 117),(R Z6791 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z476,(R Z4535 u38 38),Z476,Z476⟩,⟨Z1340,(R Z5632 u50 50),Z1340,Z1340⟩,⟨(R u44 Z2138 44),Z7112,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3382⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4848 u36 36) u127 127),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u126 Z1530 126),Z5962,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2428 107),(R Z7596 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5298 u22 22) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,Z6506,Z1757,Z1757⟩,(R u84 Z2708 84)⟩,⟨⟨(R u71 Z331 71),(R Z4367 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5472 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6893,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z518 u43 43),(R Z4628 u50 50),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1379,(R (R Z5686 u36 36) u127 127),Z1379,Z1379⟩,⟨(R u107 Z2234 107),(R Z7301 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3441⟩,⟨⟨(R u7 Z725 7),(R Z4892 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z6058,Z1579,Z1579⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7753 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z5220 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,Z6182,Z1637,Z1637⟩,(R Z2607 u118 118)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4246 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5353 u36 36),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u107 Z1805 107),Z6606,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u56 (R u54 Z2879 54) 56)⟩,⟨⟨(R Z386 u80 80),Z4430,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),(R (R Z5531 u36 36) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6965,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z580,(R Z4770 u22 22),Z580,Z580⟩,⟨Z1430,(R Z5745 u38 38),Z1430,Z1430⟩,⟨Z2325,(R Z7443 u80 80),Z2325,Z2325⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R (R Z5246 u22 22) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),(R Z6322 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2644⟩,⟨⟨(R u78 Z291 78),Z4276,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u117 Z1056 117),(R Z5406 u50 50),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1869 u108 108),Z6713,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u121 Z2951 121)⟩,⟨⟨Z443,(R Z4486 u36 36),Z443,Z443⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5592 u36 36) u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2091 57),Z7019,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3351⟩,⟨⟨(R u78 Z631 78),Z4816,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5837 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z7524 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3999,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5270 u22 22),Z917,Z917⟩,⟨Z1741,Z6406,Z1741,Z1741⟩,Z2664⟩,⟨⟨(R u71 Z318 71),(R Z4328 u38 38),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5444 u36 36),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R Z6843 u28 28),Z1954,Z1954⟩,(R u57 Z3020 57)⟩,⟨⟨Z480,(R (R Z4551 u38 38) u127 127),Z480,Z480⟩,⟨(R Z1363 u28 28),(R (R Z5642 u50 50) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2171,(R Z7193 u80 80),Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u78 Z703 78),(R Z4857 u38 38),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1539 126),Z5986,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u107 Z2438 107),(R Z7649 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z4195 u22 22),Z141,Z141⟩,⟨(R u84 Z998 84),(R (R Z5306 u22 22) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,Z6530,Z1761,Z1761⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z335 7),Z4383,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5494 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6898,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u107 Z529 107),Z4654,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1386,(R (R Z5693 u36 36) u50 50),Z1386,Z1386⟩,⟨(R (R u107 Z2238 107) u108 108),Z7340,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),(R (R Z5196 u22 22) u36 36),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,Z6078,Z1584,Z1584⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z7762 u28 28),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5224 u22 22) u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,Z6206,Z1650,Z1650⟩,(R Z2612 u118 118)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4251 u22 22) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1018 84),(R Z5361 u36 36),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,Z6630,Z1848,Z1848⟩,(R u56 Z2885 56)⟩,⟨⟨(R u1 Z398 1),Z4441,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5544,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2067,Z6974,Z2067,Z2067⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4776 u22 22),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u84 Z1434 84),Z5772,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,(R (R Z7448 u28 28) u80 80),Z2336,Z2336⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R (R (R Z5252 u22 22) u36 36) u50 50),Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z6342 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649⟩,⟨⟨(R u7 Z302 7),(R Z4291 u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1067 117),(R Z5420 u38 38),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1897 u53 53),(R Z6738 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2956 121)⟩,⟨⟨Z460,(R Z4495 u36 36),Z460,Z460⟩,⟨Z1317,(R (R Z5602 u38 38) u50 50),Z1317,Z1317⟩,⟨(R u121 Z2117 121),Z7028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨Z651,Z4830,Z651,Z651⟩,⟨Z1485,Z5845,Z1485,Z1485⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7578 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z5285 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1749,Z6422,Z1749,Z1749⟩,Z2694⟩,⟨⟨(R u71 Z322 71),Z4339,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5453 u36 36) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,Z6885,Z1965,Z1965⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z484 78),Z4570,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1369,(R (R (R Z5657 u36 36) u38 38) u50 50),Z1369,Z1369⟩,⟨(R Z2186 u108 108),(R Z7217 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3417⟩,⟨⟨(R u7 Z710 7),(R Z4867 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6002,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u44 Z2459 44),Z7724,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4207 u22 22) u36 36),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5316 u38 38),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1765,(R Z6546 u28 28),Z1765,Z1765⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z339 7),(R Z4399 u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5502 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6920,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u108 108)⟩,⟨⟨Z546,(R Z4674 u50 50),Z546,Z546⟩,⟨Z1391,(R (R Z5701 u36 36) u127 127),Z1391,Z1391⟩,⟨(R u44 Z2254 44),(R Z7357 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3475⟩,⟨⟨Z777,(R Z5201 u22 22),Z777,Z777⟩,⟨Z1600,Z6114,Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z7796,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32802 ok32802)
