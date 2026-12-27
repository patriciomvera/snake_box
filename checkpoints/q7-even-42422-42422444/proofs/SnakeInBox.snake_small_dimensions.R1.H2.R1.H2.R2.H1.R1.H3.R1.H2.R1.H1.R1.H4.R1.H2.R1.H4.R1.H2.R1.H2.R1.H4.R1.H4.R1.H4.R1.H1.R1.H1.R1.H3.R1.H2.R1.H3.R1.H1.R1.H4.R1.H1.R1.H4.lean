import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s12158 : Store4 := (node (node (node (node (node (lf 286725) (lf 14295793812) (lf 136353133035596) (lf 1116992771602710582)) (node (lf 828750302635278472) (lf 8121147479) (lf 9150503878454858579992) (lf 981894678385999944)) (node (lf 12617908397) (lf 3408183) (lf 136347898544156) (lf 101166075904012)) (node (lf 35738356211743) (lf 12080021532) (lf 7822257255745224917044) (lf 35738356211743))) (node (node (lf 13423018121) (lf 991257) (lf 1032294) (lf 954865382429720634)) (node (lf 2214830105) (lf 210015244697694) (lf 94566456066076) (lf 9150548947436481200212)) (node (lf 169328347856932) (lf 3424597) (lf 9150404810258172526636) (lf 855785094202769428)) (node (lf 9445602264933595545760) (lf 11543543852) (lf 7822338320538517733428) (lf 9445602264933595545760))) (node (node (lf 46732801155093) (lf 1826911) (lf 774702707247513624) (lf 900825487046672448)) (node (lf 12148121765) (lf 3195149) (lf 100064014286876) (lf 8456552548)) (node (lf 101717107974297) (lf 3424627) (lf 8043681230626878980140) (lf 747685506053357600)) (node (lf 1646665) (lf 112162400469046) (lf 1116991672091082804) (lf 1646665))) (node (node (lf 13745439023113) (lf 66527500755045) (lf 837753100420202520) (lf 9150566950839874437184)) (node (lf 32438747504683) (lf 3522845) (lf 109957874253852) (lf 720657306387382284)) (node (lf 1414164371814563866) (lf 3506559) (lf 963864886713696300) (lf 104465953521726)) (node (lf 5436448781) (lf 112163071557696) (lf 7822320307239519846454) (lf 5436448781)))) (node (node (node (lf 2483200005) (lf 122609976533143) (lf 136353669906516) (lf 864793389747929146)) (node (lf 10404368998033204142098) (lf 8523800631) (lf 9150548914451132366872) (lf 1117002667207360584)) (node (lf 3288719399) (lf 3440955) (lf 7379508371979579588652) (lf 12348882956)) (node (lf 69823216705591) (lf 13422362652) (lf 7379562419573154644020) (lf 69823216705591))) (node (node (lf 1140957193) (lf 1558297154224275530) (lf 900803493189877784) (lf 963872581550260282)) (node (lf 4362346521) (lf 2105593) (lf 918833285130780700) (lf 1117009263874310228)) (node (lf 103915996881045) (lf 3539291) (lf 7822257251347178405932) (lf 738678302235164698)) (node (lf 5033746499) (lf 102266661453876) (lf 918833286875807796) (lf 5033746499))) (node (node (lf 117110136316053) (lf 8523604055) (lf 7822230218754297856024) (lf 918839883811356736)) (node (lf 10847144907794593103878) (lf 3326223) (lf 954865381221548060) (lf 720650709317664776)) (node (lf 12953526453) (lf 3424633) (lf 7822338316140471222316) (lf 891813892027105312)) (node (lf 7047028805) (lf 136351656640566) (lf 7822257256844736544822) (lf 7047028805))) (node (node (lf 18143619751945) (lf 827469) (lf 7527136356769936703512) (lf 918844281857867848)) (node (lf 26941055131685) (lf 3260711) (lf 1117004865827602460) (lf 81368826675212)) (node (lf 12752224443) (lf 94568200896536) (lf 94566456524844) (lf 891820485338775620)) (node (lf 5302214727) (lf 12885737536) (lf 918834386387435574) (lf 5302214727)))) (node (node (node (lf 188423) (lf 712777) (lf 14362329174) (lf 9150485882748046737466)) (node (lf 18143888187405) (lf 2097401) (lf 1116976278928293912) (lf 963882478899740748)) (node (lf 1369121227842879504) (lf 3440961) (lf 9150395803058917769260) (lf 81366679240724)) (node (lf 12886466746) (lf 819228) (lf 8043645206227906461748) (lf 12886466746))) (node (node (lf 3288473609) (lf 14899970267) (lf 6715389545532692463640) (lf 1116994970223149114)) (node (lf 1573025) (lf 3293443) (lf 1116991671687872540) (lf 981902374967394390)) (node (lf 846777897163456660) (lf 3539297) (lf 7527136367765052981292) (lf 855771894291628058)) (node (lf 14228717765) (lf 119858847760436) (lf 9150539922645040398388) (lf 14228717765))) (node (node (lf 1237015) (lf 1827034) (lf 6863008534118911098904) (lf 954868680830386240)) (node (lf 12416589989) (lf 3227927) (lf 918839882200645660) (lf 101164196904968)) (node (lf 12953526425) (lf 3539321) (lf 918828888829296684) (lf 855771895097180192)) (node (lf 114912455598217) (lf 112162668904506) (lf 837769594705231926) (lf 114912455598217))) (node (node (lf 84122774184073) (lf 1712305) (lf 864774699795087384) (lf 8043735289215570313288)) (node (lf 3020251173) (lf 3244337) (lf 116555078336540) (lf 2818785292)) (node (lf 12685107373) (lf 112160387203096) (lf 6863008549512073887796) (lf 12685107373)) (node (lf 6107603027) (lf 119860189937736) (lf 954863185017077814) (lf 6107603027)))) (node (node (node (lf 79791760533807327459983364) (lf 991317) (lf 835684) (lf 918836585276473402)) (node (lf 2080595991) (lf 2105565) (lf 918828887084204060) (lf 112158642569292)) (node (lf 3691421747) (lf 3227973) (lf 7379517379178834346028) (lf 720657307058569236)) (node (lf 175926223028256) (lf 109962706092076) (lf 7527172400960118521908) (lf 175926223028256))) (node (node (lf 1812127763) (lf 1818843) (lf 7822194189957278826520) (lf 7896107289032050409536)) (node (lf 3422904355) (lf 3383707) (lf 918834384642424860) (lf 1117012562409193562)) (node (lf 104465954168982) (lf 3285391) (lf 9150449846254446313516) (lf 12348637210)) (node (lf 98530627489893313900199942) (lf 12080627764) (lf 9150566944242804670516) (lf 98530627489893313900199942))) (node (node (lf 12215058583) (lf 7047258149) (lf 7379535382582227583000) (lf 8043744292016778559552)) (node (lf 96768164659336) (lf 3375389) (lf 105559827677212) (lf 7305793433487435923464)) (node (lf 9150449853405433594008) (lf 3359103) (lf 9150539918246993887276) (lf 101166881308714)) (node (lf 1486230763086635074) (lf 12483084346) (lf 8043645207327418089526) (lf 1486230763086635074))) (node (node (lf 88520954912905) (lf 679987) (lf 9150485864056349065240) (lf 9150548940839411433544)) (node (lf 3288702989) (lf 3424565) (lf 1117010363385823260) (lf 87963749056524)) (node (lf 1564735) (lf 10201382936) (lf 819754096684089396) (lf 1564735)) (node (lf 5704818709) (lf 13422805064) (lf 9150566945342316298294) (lf 5704818709))))) (node (node (node (node (lf 9518817198302440767492) (lf 120960574849172) (lf 117661971955796) (lf 7379562422871689527354)) (node (lf 828750302635262088) (lf 8121147447) (lf 918817895323631640) (lf 1117002666804543560)) (node (lf 12617883812) (lf 3424567) (lf 6715425585324827770924) (lf 12348375052)) (node (lf 69823350956087) (lf 12214255644) (lf 837768493448773684) (lf 69823350956087))) (node (node (lf 42334217805837) (lf 8120770585) (lf 16644030584) (lf 9150539925943575281722)) (node (lf 35736342732817) (lf 210015244697662) (lf 819754091852234780) (lf 981901273710936148)) (node (lf 169328347856916) (lf 3359067) (lf 819749698637578284) (lf 101165002719252)) (node (lf 9445602264933595480224) (lf 11543560236) (lf 7896125296833490157620) (lf 9445602264933595480224))) (node (node (lf 29139004465157) (lf 6376087639) (lf 6862999526919656341528) (lf 7822338327135587500096)) (node (lf 12081004709) (lf 3244301) (lf 864793387331960860) (lf 136347898544228)) (node (lf 12953526455) (lf 3252619) (lf 900814490185564204) (lf 101165807517728)) (node (lf 4899528773) (lf 116560447045686) (lf 7084387493895012302902) (lf 4899528773))) (node (node (lf 1677910037) (lf 57731273498697) (lf 9150422813661565763608) (lf 1116998268758032448)) (node (lf 32438613270563) (lf 3244321) (lf 1117002666804314140) (lf 738671705165299724)) (node (lf 1414162721943142426) (lf 3539327) (lf 981879283478380588) (lf 999907981276201030)) (node (lf 14765654221) (lf 116561118134336) (lf 9150485880549023481910) (lf 14765654221)))) (node (node (node (lf 4630683653) (lf 14899929238) (lf 14228111444) (lf 9150449853951027707962)) (node (lf 18143888236565) (lf 7986667575) (lf 981868288362102808) (lf 954875277900152908)) (node (lf 3154468903) (lf 3522875) (lf 7527082324569524437036) (lf 828744804740546580)) (node (lf 106115691405495) (lf 13690830876) (lf 7527136372163099492404) (lf 106115691405495))) (node (node (lf 2214731789) (lf 1558297154224275482) (lf 954846689523630104) (lf 9150548933142830039098)) (node (lf 87045020344130017658339344) (lf 17249018049) (lf 954862082686615580) (lf 116556689080404)) (node (lf 103366442524836) (lf 3318163) (lf 8043618180232095678508) (lf 87963749056538)) (node (lf 1613893) (lf 105565196386356) (lf 9150503893848021368884) (lf 1613893))) (node (node (lf 12080840853) (lf 69825364451415) (lf 8043591147639215128600) (lf 9150503900445091135552)) (node (lf 1491111) (lf 3195157) (lf 102261292744732) (lf 101164196773896)) (node (lf 106115288703129) (lf 3449251) (lf 7896125292435443646508) (lf 101165807779872)) (node (lf 4899512329) (lf 12214845494) (lf 8043618185729653817398) (lf 4899512329))) (node (node (lf 2214797333) (lf 827437) (lf 7822284261949826400280) (lf 9150503904843137646664)) (node (lf 26941055131661) (lf 3309863) (lf 112158642372636) (lf 82465117093900)) (node (lf 1540283) (lf 98966247473176) (lf 1116987273641771052) (lf 1540283)) (node (lf 1712209) (lf 136352327729216) (lf 918834387998048310) (lf 1712209)))) (node (node (node (lf 319495) (lf 991319) (lf 14630551642) (lf 900822188511789114)) (node (lf 1279039888305635348) (lf 17181909176) (lf 810742494416699420) (lf 981896875664425036)) (node (lf 12953460909) (lf 3506497) (lf 810742499382820908) (lf 792714901499101204)) (node (lf 12819316918) (lf 16643981340) (lf 864790091213045812) (lf 12819316918))) (node (node (lf 3288604689) (lf 14899970267) (lf 6862963498122637312024) (lf 102263037919290)) (node (lf 2617548835) (lf 3318163) (lf 98964502642716) (lf 117656200708182)) (node (lf 1499191) (lf 3391845) (lf 7822284272944942678060) (lf 87965896540186)) (node (lf 14228750533) (lf 12080414772) (lf 963869283015376948) (lf 14228750533))) (node (node (lf 47832447000599) (lf 1827030) (lf 7084369463003828371480) (lf 954868680964603968)) (node (lf 11879620745) (lf 3277079) (lf 954868679756480540) (lf 999900281473581064)) (node (lf 16711688377) (lf 3187075) (lf 918828890439909420) (lf 101166075953188)) (node (lf 936859236700815496) (lf 116560715481146) (lf 7379562420672666271798) (lf 936859236700815496))) (node (node (lf 101715094462613) (lf 17181573296) (lf 7822320290746845429784) (lf 954873078876897352)) (node (lf 3020251149) (lf 3309873) (lf 1117009263874179100) (lf 12348243980)) (node (lf 12953559221) (lf 116558433779736) (lf 7084369478396991160372) (lf 12953559221)) (node (lf 6107619411) (lf 13422592072) (lf 963870382527004726) (lf 6107619411)))) (node (node (node (lf 9740205138888510980100) (lf 696345) (lf 16643981412) (lf 9150503897146556252218)) (node (lf 1318945) (lf 2105533) (lf 981879282806915100) (lf 112158642585676)) (node (lf 3959857203) (lf 3342663) (lf 7527091331768779194412) (lf 828750302298767380)) (node (lf 175926222913568) (lf 112161729380396) (lf 7822320306140008218676) (lf 175926222913568))) (node (node (lf 1220629) (lf 14832853205) (lf 8043555118842196099096) (lf 900825485301841984)) (node (lf 1351717) (lf 3178761) (lf 954863182198259740) (lf 119855223963738)) (node (lf 104465886920854) (lf 3482023) (lf 864785694911365164) (lf 122058139484186)) (node (lf 1638599) (lf 102266795671606) (lf 981883683269722164) (lf 1638599))) (node (node (lf 14362787991) (lf 6778560549) (lf 7527109335172172431384) (lf 963875880085143616)) (node (lf 101166211170440) (lf 3391773) (lf 1116998268757737500) (lf 882780300735184904)) (node (lf 34638576050203) (lf 3383707) (lf 954857687458938924) (lf 104465953177642)) (node (lf 5436448843) (lf 136351925076026) (lf 864791190724673590) (lf 5436448843))) (node (node (lf 101715094446217) (lf 203417570656306) (lf 900803496814116888) (lf 963880279876485192)) (node (lf 3020201997) (lf 3506485) (lf 1117012562409111580) (lf 101165807435788)) (node (lf 35738356244535) (lf 136349643374616) (lf 7084387492795500675124) (lf 35738356244535)) (node (lf 1531270608053633044) (lf 116561923440716) (lf 981884782781349942) (lf 1531270608053633044))))) (node (node (node (node (lf 872488965) (lf 120960574849172) (lf 119860995244116) (lf 7527136375461634375738)) (node (lf 50029859676187) (lf 8523800679) (lf 954846690597830680) (lf 109959619313736)) (node (lf 103365905588388) (lf 3359035) (lf 6862999537914772619308) (lf 101166881308684)) (node (lf 69823350956079) (lf 12482723868) (lf 9150422829054728552500) (lf 69823350956079))) (node (node (lf 9887797121270329483268) (lf 1794139) (lf 774702701744455704) (lf 954865384040333370)) (node (lf 2214830097) (lf 1720444884563509310) (lf 864790088797028380) (lf 9150566961834990714964)) (node (lf 1387137825643986964) (lf 3391835) (lf 7084387488397454164012) (lf 828750302432985110)) (node (lf 9445602263833815416992) (lf 136350985551916) (lf 8043699249423435006004) (lf 9445602263833815416992))) (node (node (lf 46732801187861) (lf 6376087631) (lf 7084360455804573614104) (lf 7896125303430559924288)) (node (lf 1368103) (lf 3162383) (lf 900822184887795740) (lf 828743704423596040)) (node (lf 136902151184567) (lf 3375481) (lf 9150485875051465343020) (lf 792721502327144480)) (node (lf 7047028807) (lf 119858981978166) (lf 7379535399074901999670) (lf 7047028807))) (node (node (lf 18143619768329) (lf 66527500755017) (lf 837753102030815256) (lf 105561572802624)) (node (lf 1342097980676988962) (lf 3211559) (lf 109959619084316) (lf 81366679191564)) (node (lf 12752224443) (lf 12482723847) (lf 9150566939844758159404) (lf 122058139566174)) (node (lf 14765629636) (lf 119859653066816) (lf 900819989488533558) (lf 14765629636)))) (node (node (node (lf 4630814725) (lf 14430027926) (lf 14362116182) (lf 7822320309438543102010)) (node (lf 18143888236557) (lf 2039929) (lf 9150566928849641881624) (lf 954875279644983372)) (node (lf 4228243495) (lf 3375425) (lf 8043591158634331406380) (lf 720657306387431444)) (node (lf 105565935583414) (lf 14227767324) (lf 7822284277342989189172) (lf 105565935583414))) (node (node (lf 3288473613) (lf 1558297154224209946) (lf 83569594826776) (lf 981886980059775034)) (node (lf 1319064) (lf 2105537) (lf 981883680853491740) (lf 1117009264277127252)) (node (lf 103366442524820) (lf 3490145) (lf 837764095402262572) (lf 792721498568917018)) (node (lf 97926681079912863791333380) (lf 112162266251316) (lf 918833288486420532) (lf 97926681079912863791333380))) (node (node (lf 14228324501) (lf 69825364451407) (lf 9150395792063801491480) (lf 918839885556187200)) (node (lf 12416508069) (lf 3227925) (lf 1116994970222805020) (lf 828750301493461000)) (node (lf 12416622745) (lf 3473785) (lf 8043699245025388494892) (lf 999900283084193824)) (node (lf 7047028745) (lf 105565599039546) (lf 837769592960401462) (lf 7047028745))) (node (node (lf 2214797321) (lf 630829) (lf 864774698050256920) (lf 918844283602698312)) (node (lf 3288703019) (lf 3195179) (lf 981901273039798300) (lf 87963077918732)) (node (lf 12953559227) (lf 100065759117336) (lf 94566456541228) (lf 12953559227)) (node (lf 14027432137) (lf 12885934144) (lf 8043735279319965663286) (lf 14027432137)))) (node (node (node (lf 581639) (lf 712729) (lf 14630568026) (lf 7822338323837052616762)) (node (lf 1279039888305586188) (lf 17181909176) (lf 837764092583575580) (lf 9150566957436944203852)) (node (lf 1450157) (lf 3522881) (lf 6863008545114027376684) (lf 855765297221812244)) (node (lf 1581121) (lf 100067101294636) (lf 9150449850652492824628) (lf 1581121))) (node (node (lf 1543675923) (lf 14899970267) (lf 7379472332187444281368) (lf 1116994970625966138)) (node (lf 2885984291) (lf 3350935) (lf 837769590141796380) (lf 1117010363788755030)) (node (lf 11437512784544503578662) (lf 3359079) (lf 8043645201829859950636) (lf 12348375066)) (node (lf 1630279) (lf 1116991671687872519) (lf 9150548929844295155764) (lf 1630279))) (node (node (lf 84023517438318590189256710) (lf 778273) (lf 819738703521300504) (lf 9150539929242110165056)) (node (lf 12416491657) (lf 3293463) (lf 963875879145439260) (lf 101164197412872)) (node (lf 136902151184537) (lf 3219847) (lf 8043735273822407524396) (lf 828759099465662500)) (node (lf 50033081294923) (lf 119859250413626) (lf 7527136373262611120182) (lf 50033081294923))) (node (node (lf 101715631349911) (lf 974931) (lf 900803495069286424) (lf 9150539933640156676168)) (node (lf 26941055082509) (lf 3375413) (lf 116556688949276) (lf 104457765601292)) (node (lf 12953559213) (lf 119856968712216) (lf 7527091336166825705524) (lf 12953559213)) (node (lf 6107586627) (lf 13422608456) (lf 9150548930943806783542) (lf 6107586627)))) (node (node (node (lf 9740205143286557491204) (lf 991305) (lf 1032292) (lf 918836587021303866)) (node (lf 35736342749213) (lf 1810621) (lf 94564711235612) (lf 1117004866230616140)) (node (lf 3959873587) (lf 3244363) (lf 7822239236948668891180) (lf 7010483405318030360596)) (node (lf 106115691323553) (lf 116559775957036) (lf 8043681235024925491252) (lf 106115691323553))) (node (node (lf 29139004497941) (lf 14832853197) (lf 774702705502683160) (lf 900825485436059712)) (node (lf 55528894341157) (lf 3227913) (lf 100062269456412) (lf 1117012562409209946)) (node (lf 106115288719541) (lf 3359091) (lf 7527172396562072010796) (lf 12348882970)) (node (lf 14362935495) (lf 105565330604086) (lf 98962892423220) (lf 14362935495))) (node (node (lf 1253401) (lf 1603338648727093284) (lf 7822257240352062128152) (lf 9150548936441364922432)) (node (lf 101166882275464) (lf 3440925) (lf 105561572507676) (lf 891787499989942280)) (node (lf 1414164371814629418) (lf 3408255) (lf 963864884968865836) (lf 12348882986)) (node (lf 5167996997) (lf 12483280954) (lf 9150449851752004452406) (lf 5167996997))) (node (node (lf 720660063086346376) (lf 8523817079) (lf 7822338305145354944536) (lf 981894676641169480)) (node (lf 103365905588388) (lf 3522869) (lf 136347495727132) (lf 855771894291628044)) (node (lf 69823350956091) (lf 10201579544) (lf 7379535397975390371892) (lf 69823350956091)) (node (lf 14765695172) (lf 13691027532) (lf 1116992771199893558) (lf 14765695172))))) (node (node (node (node (lf 1409392645) (lf 1761367) (lf 14227898452) (lf 7822284280641524072506)) (node (lf 50031738724379) (lf 8523800663) (lf 9150539907251877609496) (lf 109959619330120)) (node (lf 3288719403) (lf 3391803) (lf 7084360466799689891884) (lf 104465953177612)) (node (lf 34638576148511) (lf 12885426204) (lf 837768495193604148) (lf 34638576148511))) (node (node (lf 9961593105864873607174) (lf 52232909840411) (lf 837753097467166744) (lf 8043744288718243676218)) (node (lf 4362346525) (lf 210015244501054) (lf 900818886352863260) (lf 981901275455766612)) (node (lf 169328347742228) (lf 3490139) (lf 7527109346167288709164) (lf 999900282413105174)) (node (lf 5033730115) (lf 100067638165556) (lf 918833286741590068) (lf 5033730115))) (node (node (lf 83418980732527781374738436) (lf 8523604059) (lf 7527082313574408159256) (lf 8043699256020504772672)) (node (lf 10846928735012479320070) (lf 3211535) (lf 918836583665713180) (lf 828744803935240200)) (node (lf 12416639129) (lf 3408249) (lf 900814491930394668) (lf 855785095008075808)) (node (lf 4899528713) (lf 12214632502) (lf 7527109351664846848054) (lf 4899528713))) (node (node (lf 2214797335) (lf 66527500738633) (lf 7379562404179991855128) (lf 1116998269160849472)) (node (lf 1417261) (lf 3227943) (lf 112156897542172) (lf 855765297221763084)) (node (lf 12752224443) (lf 10200776728) (lf 981879285223211052) (lf 891817186803892286)) (node (lf 120960239378628) (lf 12885721152) (lf 918834386253217846) (lf 120960239378628)))) (node (node (node (lf 73735) (lf 712789) (lf 136353804124246) (lf 8043681238323460374586)) (node (lf 15944730714125) (lf 206716307161192) (lf 1116976278525476888) (lf 9150548943038434689100)) (node (lf 1450033) (lf 3408193) (lf 810742497637990444) (lf 738671705165348884)) (node (lf 105565935583414) (lf 14630469660) (lf 7896071253637961613364) (lf 105565935583414))) (node (node (lf 2214731785) (lf 1558295504352788506) (lf 1116976278524887064) (lf 9150566947541339553850)) (node (lf 12886220952) (lf 3195139) (lf 98962757812252) (lf 981902373222563926)) (node (lf 101167217803412) (lf 3514795) (lf 837764097147093036) (lf 101165807435802)) (node (lf 117111747322053) (lf 116560312827956) (lf 8043735278220454035508) (lf 117111747322053))) (node (node (lf 14228553877) (lf 14967062742) (lf 810731504266543128) (lf 8043735284817523802176)) (node (lf 11208532105) (lf 3211543) (lf 102263037575196) (lf 720650714149552136)) (node (lf 16711622837) (lf 3506553) (lf 918828888695078956) (lf 101165808025632)) (node (lf 110514274869385) (lf 109963645616186) (lf 9150422830154240180278) (lf 110514274869385))) (node (node (lf 88520954929301) (lf 2105553) (lf 9150449835259330035736) (lf 7896161336625625464904)) (node (lf 24741897609229) (lf 3211569) (lf 116554944118812) (lf 90162369609740)) (node (lf 12685107381) (lf 102264782405656) (lf 1116987274044571692) (lf 12685107381)) (node (lf 14027423944) (lf 117661166649416) (lf 9150539923744552026166) (lf 14027423944)))) (node (node (node (lf 9739988966106397196292) (lf 696393) (lf 136354072559706) (lf 7896125300132025040954)) (node (lf 2214846487) (lf 17181909176) (lf 864785690750451740) (lf 981896877409255500)) (node (lf 1581233) (lf 3547567) (lf 7084369473998944649260) (lf 6051252713483388846100)) (node (lf 175926223028272) (lf 102266124582956) (lf 864790092957876276) (lf 175926223028272))) (node (node (lf 1812111379) (lf 1802459) (lf 7527046284777389129752) (lf 7822320312737077985344)) (node (lf 2886000675) (lf 3449251) (lf 864791188308672540) (lf 119853613351002)) (node (lf 11437512784544503578646) (lf 3457383) (lf 864785693166534700) (lf 104465953177626)) (node (lf 56630687899719) (lf 136351522422836) (lf 981883681524891700) (lf 56630687899719))) (node (node (lf 118209782161559) (lf 193520355377184) (lf 7084387477402337886232) (lf 954868682575216704)) (node (lf 101166882275492) (lf 3244315) (lf 981890277923356700) (lf 855758702970912776)) (node (lf 16711622809) (lf 3416479) (lf 954857685714108460) (lf 101166210678822)) (node (lf 50032947060803) (lf 12483067962) (lf 7822284278442500816950) (lf 50032947060803))) (node (node (lf 101715094462601) (lf 974899) (lf 900803495203504152) (lf 954873080621727816)) (node (lf 3288703013) (lf 3391797) (lf 117654455762972) (lf 4966268940)) (node (lf 12685058221) (lf 10201366552) (lf 7822239241346715402292) (lf 12685058221)) (node (lf 1744981) (lf 136352864600136) (lf 981884781036519478) (lf 1744981)))) (node (node (node (lf 13490135177) (lf 598041) (lf 16643981414) (lf 954865382295502906)) (node (lf 35736342732825) (lf 17181671612) (lf 1116987273641295900) (lf 963886875201421396)) (node (lf 29140480991253) (lf 3391829) (lf 819749696892747820) (lf 720657309206052884)) (node (lf 9445602264933595545776) (lf 119858310889516) (lf 9150485879449511854132) (lf 9445602264933595545776))) (node (node (lf 46731190542357) (lf 14832804045) (lf 9150359763266782461976) (lf 9150485886046581620800)) (node (lf 55528894275589) (lf 3293449) (lf 1116992771199516700) (lf 1117012562812010586)) (node (lf 12416639157) (lf 3391859) (lf 7822320301741961707564) (lf 999903577189629978)) (node (lf 1753287) (lf 109963377180726) (lf 98964503035956) (lf 1753287))) (node (node (lf 18143619768341) (lf 13208400238713586106406) (lf 837753100285984792) (lf 981890278594658368)) (node (lf 101166882259080) (lf 3490077) (lf 954873077803057180) (lf 81365605449740)) (node (lf 1414164371814629402) (lf 3441023) (lf 9150548925446248644652) (lf 101166881767472)) (node (lf 5167996941) (lf 109964048269376) (lf 864791192469504054) (lf 5167996941))) (node (node (lf 828746454143238280) (lf 8121147495) (lf 918817893578801176) (lf 9150566955237920948296)) (node (lf 11812577444) (lf 3359031) (lf 8456536092) (lf 87965896540172)) (node (lf 35738356211759) (lf 11543085084) (lf 7527109350565335220276) (lf 35738356211759)) (node (lf 14765695124) (lf 13691043916) (lf 100064014663734) (lf 14765695124))))))
set_option maxRecDepth 524288 in
private def p12158 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ec0cb830f05ee1eac06083a68057001414e800700a20474141802b070e04dc1808303060e0c443b68197021e03b4080837e8057063402c80b1003201cc04287368033007400c401587060ef404380a70e6100160028015046e07fc100401d803a1c7404786fc80531df41af401980521cc200ac00503fe001c0f481ff00320a0c08e808700a200540ff81890432102a00bc0d3034900560af877d061100160c98237002e001400a817502e60e7c02781fd043a0fc4136826b035e1a4a002c007005600141c1405b84d60f1a015c01700b201cc003805100560016043805900e601bc038805d000a1b2c0e6873c805700ec015838702ea05cc1bf804f03fa08741c4826d035e0e2a015c17b056a1d6c383838102ee03cc1bf4017802e0a7a00ac06f00b201cc02d83c5071e00541f2401780b201bc039805b002e012401581e8830f091c115402b846e00ac15681808057005400cc2190719005e0038237002e0e9c1d88381010e0ee41758189048e1cfa00bc04f03fa0164038806f00e600ec003805d00a2087415d82b502f6061c002815b0e061b4400b8742800b1cbc39c86f30e6a1b2c0ef802b01e6001400c82bd05890aee1df81af078209a41e342b58506047409182ff026d089e10c83fa8403086420241e984320f0a0c0c21907c5009e141811d02f61e32003c385000e07a4156802680ef0c5c1af402780b2001c0f4802700ee0e5c0ba835a82ff0a740d24077852e0f6c1eb80e7043a08641e783d30f420f44011807700920ea406180bd0e0101de10e8083079d009e00381e9052e0f6c037821d04321ba2003c007044e0f6a003c07707520eec08c805900a20a0c0a8818d079a001c09b830106060bdc18881230332022c0134077829a0162014c715004f024437a401d811602343734007879a0eec053818102fe07a411383db00b201cc03b807506ca01741d482b50dda1ccc38686c9043a08640038029079e00741e982bb06ae08040d7802707aa07541e842b5856a1b84022821d0dd30f4c1e78201035e0cfe1e8826907ad0ad619f821d04320f3c1e98201035e077c1e8422782ae0162104c24707a907a61e683bb031a02c4374808503060f720d4c7370e0e023c39040158dd202140bd801507a90216383808d0e8d0056374808506ca081c0bf80a70df61d2c04782270e361d3403882090d9a1d24014821d035207a415a80148dd3029c39740fb85ee03ec093456b850a0a8a1acc26b0ad50c961ac834483f30c94115400b801607e231cc03500721b7a261c779062105960c5816486b7044c0d24357847607fa041c01f01050d560b9829e86a7015c09c4231847a08c21a5c05704150d0e15687a486830cac0cc433986720b620b1c11b02c508be0f8822e85ab08f411b42b385660b5219ec23f053d005e002808d002d0cee08d815c85a308fc0ff41f983f2011a044c05505a2022219bc1ed04e50bce08382f2857f0acc15f432f820e0cba17fc2ff05e90cd608380e9065f02d417942e785ce031a0dcc2830f2d006e31c876a801f003c00d401d801e007200cc00f0031031e00980c6802b00540dc40558022015218bc34b06810c0e1a5830285b70d5c16d42cd86860b32013c353004d0c5618b831486170c5c18542fd862e0bf2170c31705c10cb6197832c864f0cbc19342df865e0b7a157c33b066d00be1ad802e84f70d6c19a400386aa000a017c33d04f5000e1578002802f00bc007801685c7004c17140ab80ea016200bc0ab002d01be0378058867f0cfc046808b0dd10cfe37f808f0e3d0bae11b8250833f0a6414e819e8563000c15882ea863312d40c184c285c7042c3d141eb83d609ca162c0050049009e162802685af0d5c19f827a85a30b4416b42c78006009c16382ae85870d0c18c40ab85c602aa15ec2bd05851ed60f9824304550d260be8196860f0d5c183432b86920c42158c32b05611ece13e828e864b0d74182c35706490ae615c830486930d2c1a4431f86ae0c7a3d8c11b02451ebe3ca81208f5b0a1c12482a48f57046c09047a9822e067a3d3c11d0312057a1acc35b06b21e623cbc11b02be0c141ad8345051d0bb60728027058e0bb2173c34305cd0b8e17182bd86860af219cc35b06090c6e09082e98f2a0a3a160c2e905810bce07282ed05d30ba408842ef8f2e0a3a172c2e505930d5417640c98026032215ac31b004e0ad416442b385660442064c0b701910ba61aa82ee85a30d0c16842b385660bca163c355058d0b4e169833905d10b2e1aa82ca8f4b045c0d247a3816e031a3b8c27d0ee11e860d7823f03f91e163c283048f3f045c15682728f3b057c13c822a8f37021c049479984fa0a923bfc77f06091e5e0918795868e0bde1ab82f6856f0d2415b8311032d0aa60878196828b0aac0a2829485270aa4149479385520a423c8c27902451e3e0f8822a861b0a2415242b985720c340cc478d833204dc3c5c30d05ff0d6c17f4789814e066217cc2f903320adc188478786b21e161ad82f48f07046409147818556054c14a4341868209ea190c34b06410c8e1ad83228eff0d6c1a2477d856e0c0c09b477b85ba1de61a582f88eef05c40b5477582ea0a7a3b9c07900410a5e155829683a30744010433386ae0cca3b8c28f05460d143b7c35b06b11db608e817b02b918e6109821d0c711dae32e82110c7d) (ReplayFast.packedGroup 6 0xff61fe830e846708ec1194409850e00a43d6440582a60ef20abc72702ae1b4a1fec30705610fee04387b4872b01143c142b18236057a14fc11b005d031e11d829e81670504096405f81660ac4063403580be00d207ec1730729025e0b880fc806b025c01a43ed83e6021c11543e5808a1ec21f1c79b07ab1dec3d8434186820a3a1b8c371077901fe00f805700fd0f36123830c878705f4228420d80ae08321adc3c306b50f061e0866680cb060c2b8406180c21b3403286c484ef09dc15240858eb202143a943cb830605f428a43c982fa057a1e2c24104650ee610c83b8806b00d402a43c3843a0e621e0c63502f618021dec17d03310e662f082190bc507be0f7827284530e6411443bb82fa17121dcc21d0c190ede10c853e8763151410b8558875f159c121856086d3086411084728453182c0c485dc843f0da410f822887530a8c1d782a086cb0ea410c8364875f0af40be82470b950a9e153856b048e1af21adc35b0bdd0d561aa863f042e19521aac21906a90ea634482170d590e9e0be815c873f05ec232439d8c0e06242eb4399830605f42e7439786060d7a1c7c27d071d01d603a87b2823f047c0fd439582920d0a1c7c287051217d21c6c15305450e1e1358564870b0864109869e870709a42a6438184d2154a1bfc58b0f4216221bdc1ed0f3d0dce15687a883f30a1c0f9824b03f20a921b8c4c30245082e128820a843f087c33a413b80ae04ea0c3c1f1030d0da610d822886cb087433b435b842e178a0e2c1c50b3e085c2d841c5838a08742cd4355843a18da114c479042e121a0e6c1cd04521a84108867482ab05541514249848e0922068c23f01a1074e00f81d28407029c101432584fa09fc34d431d80760d5a18bc0a701490ade15b828e8473029c11c427b84f60d12154c17905510c26328826b0a650bae13f82ea85ff046409042f9821e03f211cc18304710bae130828e858f1e440fd42c5810e13820ebc1d709b10b0e10e822108e9092612486ae820b045408242bd8512060c15142bb808a0aaa15ac17d0f661dfc19d42ab8f621e543d942958116066211cc2f90f0508a6109821d0cdd080e0cd832b051d080608a833683d3085c10c868283af028423641d5814e024a0e6c2170432083c33c41cb822a09ca0e4c27d050615e20e2c2170432167a0e1c219043611320d1c1c7034504360c1830c803b09b400e40c781660434063407180e201320d4c23f040506960e281c90db1068e0e581cd0ed1032608580c883430c943d9419f8dba070c36d419385060ba43c140d1855a03420b2c27d0541056e17c87b080d308f41aa406780ce1b1a032c05f0d8d0186030806500d21c2a030c71b00c21c920abc0650e9905560cb8153862a0d8a089c17102cd03d610984f681c70b0c18e4089813200e4045805f011103860b6816481a700f4022848481a305b414f40bd848e08a2052c183033102460038113018203fa039c01f01bd010e3ae870901d61d7a003c00700860e5a003c073000e023e1d2826b0835023603783a4810b03d43814007800e0a5a039c073010a0682037c26d00dd021610c8073000e09ac203802b0826094420e8087048e1cea039c07304320e72039c1e9003a1e841cd4015803a0e6a003c153000e0054055815104420da200ec269074100560a98007002a0072021c26b07ad00760a8822106dd00560a880ad034205440a4804b01ce00140398015010a023c37586ed00be0dac0618377017a1bba00ac1510292005404382370762021c02580e706ea00f40618413017a1c5c04686e2802b012c03980e301c2001400a815b0326007200ac04b00e6021400a823f011e1bdc37586ed0c72004404b805f06e20dac0528043012200ac1ba409183aa075c163408f81d603bc048872d01a21ca2042c6df01d603bc38980d10e1d01d61a382f70f5501ce0d28073011a023c38c4073834a1b9404586f880df09ac1fe402b847608da00ac01500560dac0228372805700fc01e83ae802b0d9c1c080410719001e1ed83c9002a0e4c0438417005608ec2048007023a011409182f50ede108c11c818900e900ae1ed80150726021c11b8416802b0e4c00a802b02a205241bd804b076e00f436f870f01de1c42015c15101a205241bd804b076e00f436f871301d61c4200ac3a500b20e940ba80d10201001e0a483b6800b001c002802b0326005202cc11301fd005602c8015052e0e4c0d4873700de021200ac15500e60e4a003c02b000a001c02c818d002a034c03981570725034e14983eb072604740cf830b02be021c20b82d501a608e4058840106c20904053832d04ae076c3a8419f86c6034c20b80870e6d016e0bb805a81a708e4211807584820c3200ac05907060f240398295053208dc0588015078901ce03a8073003100ae003804f000a001c01582ab01a500ae0038059000a00ac06940ab82ea02aa069c3c90312108a015c15505290016002802b02f201640698117053a0a640cf8075034507a610e8398834b1bc439580910e21034e003802b009f013c1e5817d0779013e0bd818907d900ae002802b009e034c1bf81a184d60e42069c29d0155013e002802b0326013a055c1130201013e02c804f053a0a64039806f0341013e00c80ab035100ae00280070056013c1de405b8182040a027c29d00b60e540808103021e)) (q (ReplayFast.packedGroup 6 0x181a020c21d02e20f3c3d0833e806b0634309400b82ee05c400582190b0208742be87a10afe09a42c1400b85a605dc0058035008208742ce40418f42169413485b6806b0b4c0bb806b00170a6c0ba81770006002c01a8041014e0eaa020c0870f360b6417082df06460cc418982190082163403e82470b2d01f61168257043a076c1bf4041884606640cd817b00fa0904020407d869615e2020c10f03d6095a01ac00b05a605dc0ba800302e20884221844b088a021c0ea82df0626108c227400b82ee087410c84a709561e840204003801605dc01a828d038a01f40bb80350016000c110844880fb05dc01a8003051a070a001c457000501ae10c85ae8007002c0bb80350006011e10c8576808312bc13484a8806b00ec14e81ff02ea00d4001803b051a0f5c10c85d708d601fc1aa4035808e0b4c01d8003006a0a740ff80a702ee0104269844c8083011c01d8041053a07fc022803d053601fc0698269040211f2031c17d0655014610c84f4808f00ec14e81ff0082000c10c8221097601fc2154041851a0a7401d81ff05a600d410c821d09be19c4053808708ea0d9201cc3fd033100d614e817102ee000c01d81ff096a0ee410c858100fe0102001c219053a05c4001803b03fe0f4a001c175000600ec14e81ff0301004612383ca80170a7406c400382f60474141803b040e05dc14e80e703fe018c183876d02be00e408e828302f6018c183815f006e1db417b828d00d6022c1dd8003026e0c0c18881970066041c08882f1059a0864255804700120bfa001c08b00d6026c01b82f7007600440288035011201f416782cb003e002c0e282ff001202d4001804703ea047a031c17b023a0a0c180830f026a04dc0cc82b3032d00e60cc80270622018c01c8303059e04d416480b7821602dc07244dd860e0c0c064813489a701142f6808708e90cae0cc832b0f6512de31d82eb0c790f2e04383ca896b15c425a80450b91114e2c384cf008a1892226c579098201142f84319863206b622984dd031212da01fc44d035a00fc01e85b0889b121c2178045089911c62bd87a70ae5115e01d807e84ef05f413b83c884f709fc13d445582f6057a229c17d02f61302211c0a70779108610c8614883b086434644198536080220ac625043218d2020c415099201042134415808a00f422e42b3806a00cc08482b28827022c1de43c184321aaa1d1c3a307810a4614d82908673075419c828a85a70a7411b428b82fa0ac20aec61f043218c2064c15f02ba00e416980c8818f0e3c145860081330ab40634039813200e203dc07b0041102602481fe80a7014c0c4811d0811103605380668127011404944078cae011426e41258236049216bc78b0269047e18f811f05ad0fd612a819887d31e4c2af43d982fa1eb21ebc03d0082134a18dc26104fe0c6a1e5c799078f0d741e1c307060a1e72075c0eb01090de60bd81890c81031e0ba80c686d309b4134856286a70bfc3c382bc828305041a941af82ee030403641a9835e06a20cec19d06f2060c0c48456843f087c10e8368854f0a8c13e82a6857f0afc21e826d08fd0e061358380857f09ac134843684f70bac13d82be877710ac10c842e873f0e7c1dd826b078317fc332817b0c650eee13583a38746176c0c486088747060c0be85cc873f0e7c28b8525031214ea1cfc3cb0a4605ec2974379833a0e7c238419d833a115202ac0550e8d08a611483c086ef08642ad421b8846086a19ac0330669040e28a8102833b0f0c229418d83060eea09ec5f10c4a05ec32b40ff84d609a429e40f3814e1e6a06ec0dd01e6098407f826b074503fe1fa80dd01e609840ce81ed07b103ce07983b3027a063408a810101fe05c405d83d70f560bd43b78378831b03741d083f500de1e841ff413d81e60ddc0558151022e030c06f801f07e903ce1bb80dd01e604f402483fe81e705ac1eb805b07420ddc0a683e907ce101c1e3818d02f61d6c0798706880f05ac1eb814d0722021c1f383d7032210741a9817d03f210321fac0dd07ea0fcc132841888070864109840287d30fa406e841304c210521f4c3e9005603741ffc219080d0fa606e826105aa0f6613483fe86f30374210827d06f20a8a09ec173027a02421bcc0dd06f209841eb817d07cd0de61ec817d07d10dde06e822101ba0ddc130837888430374210826108390fd606e826704c20fd2033c06702191006015804c833b04540e58100812305ac04841698186037a06ec79301ba0454080829b083609cc20f826307ee07b4134840081bb1e4c047400782d20544003819d01960372003c34302ea05b40034515822a030a1b8c11b06e105a6199816d02d105ae0b7816a83970a6c0e544c382e2040a240c17d071a0ef223ac17d07fa0ef2239c24104610cce055800684bb0ccc12e42e985060ba417f437384d2120217cc283068107a60f486a883b307a433941ad89e60104258407f828e01fa0d3c14906e505660bd82f9032d036601d81fe81af035c06c801f02b10596123816481c7069c0ec80e3035911b60c4811d02b901b609f812a80cf054c052405580da019a01cc03900a9057e08e815e857f098412f408180ae0202007c031057e003a228c7ab0a4d10e6109854a80ef01dc15244238442086421c421b8ab2086c21f440b853a07fa09ec13d025900a614480290619) (q (ReplayFast.packedGroup 6 0x732014c26b0931009e205812c804704fc002401f84d2149a002c05b000a053c00b816b029a007c046839f031e01f405780c70dfa0884011401f802e00140a7814d00aa009c11e8029046a0904135801e804f00140a780270f42015400b814d00cd0156002814d004e1e840904027800a05340a78091004d013e054804e805311cc02a4027802e05ac0c78005029a053c01482290376009c058835904c6087c1688767038e01ec36b4029800a05340a78029012300ac10f4029802e05ac002814f004e05340488223005102c62fe86c30cc613f435c8247081902460c082230121020e1b4869280df09a4135853080cf07c402a86b9048e1b0a02ac0c70bfa1b0c0338662809f11bc05084da803f10fc24f85210a7215bc04f8066803300642174005809e01540028017003e04a40588082803f007c0374055852601540278177025504f613581fc80ab013c14e8409000b013c14e8055000a07b40f14055809e05dc0b78017073e0152098c1310312060c30241318b8e05f42ea412b83fa09ac0ec821d03d103fe343868904c21a1206dc1a704d209ac2a440cb81fe057a060c13d073a05f40c185c880df032c06d401580de0052014c26b0051015603e818f015e0152030c26b087d013e0b5812b0182005c06e804e80ab031c3a3404f831e07da00cc0a708dd001600b80af02d6024c010801908020014057825100c201540ab804f04120f72030c36d06fa0dbc1b3804106e900660028061033a00641b340fd814e119a048c2c3091d01e6135848e80d30dcc247401d84861aea00bc14b02b6005c04881af028a0dec046801d044d00a62188425086610ec0208440802f052407e802902e61dcc0108017026100a63c08091033e05cc1568029067a01a40bc818b0362068c0dd807883470fdc1e7838907e200441fc419f822e0ab40f740798346069403c414b815a03f200bc14b055a05cc00b812c80f3068c0cf401780f2005a0ebc22103ad07ee14584130f61040e081810083af086423540c783f6029c0eb405f8502031a009c01300bd03ae08780ea83fb07e41d841fb89b202a421641f9843a0eda0fbc39f0ec10486146812103e309ac10d41eb8212003a04dc09b08e1001e00f800683bb08642f841db843204f20eac15100e502ce02480b2839f007c0a380de8223044400082e705e1057e0af8668838715a41368698835b139c136849c834f155c136868a832f14dc1368648804710b423f802308790636109865a8243088410c8484823b099436040c9823602ec3d7404183120f341238087078d009e01385e30d061a2431f84e3081a09a4123866b05aa19fa01ac24702320f340d0812106b900a60b981a6804f0ccc01a8027077e03240cb83df00820474141818d0442084c12a81a1054a00a4130835d09ba0d7a020c4e1014e01020cbc603098a103412382410466183a0c6c28309010106020819703190326309868509ca19040538269008219b404382d50d01009e01a839906ca0ee410f81cd06aa076402e8207004e029c10c84de804f047414181990656009c072830f04c20c1c064419183121dbc0c8830c832f019c0c8c24104650636162867c806b00d42e9803506f2180a01ac03502f606342f2418784d610d20c0c2c30d05048617b82590241057e136854282bb0ab419e415b82e601240a5812c826f1864136852c824b09a4135852681d303a438040e3810e07e2049c16b0321022618c81ad099d01f613582690735003605d87aa8007000c148839305a60a44001800d0d72000c1698291001a01f433f829b00ff09a4100869480fb085c03e400d801a01f40fb8003052205c4043807f042e184203fc291000605c420c861b04d20572006c08900fa01140fb80e3014e000c169829102e2024c16e82d90ef20c84191807f030e1054006812480ff0f94317407d81c6029c00182d3052202240b8807d0d4a188c043808100fd03ce1428247054901fe0b880030522121c0ba80e30c4601fc0a380b10e5d01fe02085ee80fb038c00182d30522022414e80f300fa01fa08fc2690d2901fe053807f010e17e40ff817b0076056a03fc1ff00760ce403f860080fb0a740ba817700fa042e02581fe80fb051c03e40f382e20a4400183da80fb01f400540e585ae0662040c03d0101038e001829102ea0faa069c0a7010e010205ac08708a9022614880888137164425280870af50226001817705a605d42ca81710b0a12c42dc8087011216e404d83c306ba0a9c2e0409b82fa1702044c17700060b4c2dc82470b8102061ea80f280ff1e0c3c28454801b07c43c7822f03f6085c12281dd04b60034071404182f60ae422a400b83760832001c21d0016010400182d300fe020404483890f420e44134838a81131ec417b830f05f60b7c21180f307e21e8435d82690d2d02060058003008201fc3d882fb05be0b4c04080f301110206001800b00fe0b4c10c8041010213ba044c2190f620bdc18784ed08461a9a040c7b105ee0c3c17e835105f60b7c17584f1084603cc353407f8016010400181750f62086417e8351010201fc32882eb0ca502063d882fd06a212da03fc1750f420f9c13483e080fb07f410680b1039e0202035c057028e04e2020c06b02e2010410c84c907720a3414d862102ba09fc1308203021e09a419b861480d701040b881750432) (ReplayFast.packedGroup 6 0xbf418581fa803b007412486b2803b092400e4051853205fa024c0dd0ee1011e27f85bf008a1aaa020c0870b7100d612583ec80171e84005402984d614a2011c00501ba008a013c2130cb1008e0208047004600a40208081004e00d411f804900a2016c04980a70bf603ec2e8405b804608fc04984c080a3024c2ef404984fa1ecc1a2876f0752008c11f802900de02fc2e14027808e07241478351062a0d143b78347060e016c01385bb0b0e12cc05a8578804f020c2118065004d00d60208035008f05c4081403580520204023803503ba0a0c0c9828f08a6101c1a8817b0372014418a8294806b00a43d98351062a00d402483f50341012610c80c0806b1ecc1a382f70052012410c80c1006a175a023c029010207241478347060e016c02385bb0b0e12cc0698578808f00a404081c9051e0d1c183805b06a20c541a2876f008e01f41fa810c8107022425183cd0959020616a802280b7026c2cb40498c9e17641ca84d68083008c024823f008209ac28980930a4501060118049010209ac3d08029051e0d4418a805b00460104037c19300760b4202dc503012a124a024c08100de016c0148081051e0d4418a834705ee008c13580830092025c04a8395062e14ca04bc4970936124c0c18034812b0c5c283408383da08f40f1408184fa0a0c040406f851e0d1c17b826b0ab6128428983950a4500a606e80050156020c0378023047e00a4040809381b2064a037c02900dd020e014826b06ed0206135852280df09ac2894029800a00a2024c2190a3900a6014804900460ab40ba833d040201bc174805981760162037c28d06b5012601182ad02ea0cf41468201038900a613580230f660d1c17b837b005201043c1803b05a207e2020c21d0a3100a61bd8048804f029c1954023800a09a401180dd002202ec1748011017609ac28d85e90636046c3bb85c6804709a401182610b51008e13480d704d201041108007088d004600280230022169c34c802901ba024c00880230c92139c053827d0f66018c10183470c32009c2a780a101ee03e423f81470e0100a601180110126192427385e70d3208643458239081a00ec12383570d25008e002826d004600a403784c300f501be049801101ba06343d98351062a025c008806e80530044011809301ba0634014808101ea020c1c2806b05020a3c1a382f70f6200ec18283fb06ae1aea041c0110d650206008804c80531ecc1a2876f01020134014806a810313dc1ec84ca80df084c2ae406b842618a2026c2130b6500ce10985f280530d1c1a882f7060e0c540fd4023800a00a40268011004601bc01980dd00f6029c3d9806306560d1c1a7813702f20b6c17b8305065a01ac091809504f2077c0f08167017a095c14e83c5010501ae01e806b057d01be0088390804703740088093004617fc27f807b014e130c1d182f88047004404987b306a20c54037802309860e8c3c4402380220c5c011406f86a20c5425e81ad0006130c0ac84ca809b00441d940338006040a014c09307ce00460028010804f029c195802582f2044a008c02701fe09ac008809304d20374261807b005201bc01280a7065605e421c820d027615440da80c504f5009e013809304d2037c008803309d602c411d864d0c3a1a5c04082130906013434840b1812609a406f864d0c3a029c058869701f703641f140b184d2187406f80dd064a046c18e82ee806709a41d6402784d6037c13480dd01261ecc019834706a20bdc18383150162009c07d829d020903ee06e83d1017f0364155409f8426185a013c1290b1500963d98351062a0d1c17b82db086e009c04f8127012a0cac0cd80bf005a00940c282c081bf0014134841d04d20374049827d0f660d1c13582f7063e03ec3d98351062a0d1c18382f70066037c09481fb084104a6211857e81f704a407d409782260aa404b412981fe130c06d811d808a049c12d82c681ff130c04840fb8126134424c8113012e05e408782b681bf190c2c582bb0c0902c6135806f0162142a019c7b306a20c541a382f709a2131c2548349077a0ad43d58033065d004606e801080db084c322401184d20014036826901be0a0c14783450ede0af404984d100de086426186430c0a04c40c880110c8d037e049826b0baa12e428d80a70986171c03185ea81af162c2ba84a9014e0be40c185ac816f084c2d1406d812602dc261806c816f16b42f5864d09d61874141811902f60be40dc808b05dd02c60fd852681430b6c050803d01f60252054c221057d024e0558221043a032c15f811703a9024613582690a15023e14680ff04ce047202fc20700bd01f60c181da80e3001406b406d84d6154a033c50f04da169a02dc28d0279015e041826b07050156109821d0cf5013602b820a809308742844041843a1662013c437007a142a011c51f04da179a010c6b509f218ac02085f4802f0b8c17280b6802b188c107862a800b1e4c00281af011e016c00a80170042008c013823f05a204a419e826f03c5009e026812d053a01c200bc005002e008c2018049004d0086002802300aa00540368021053a078a010c1ed0042019a03dc38103850156002806d053a008c0978049002e0154038c1e503c607b40d84017802e024c0a040558046005c002812f0092024c0d981bf02720154038806784e2037a02ac1d3051a)))) (q (q (ReplayFast.packedGroup 6 0x40018005016d003606e80090002000c3d983450ede0034009800507b2168a009c7b30236009c03a400d801a00240008003013d003606e8001022605e43b8400b800a086400580bb000200241348051068e0bdc2d087ab0eee1852005c01100130154004800105320802004c1ed0002072c06e8051068e07b40f381ab04ba02ec082800180520014135800104d2142c1bd8054800300a4135828d000200241bd81fc801301441a382f7001202c43d540098052008c13580e1003d0006014802300a20d1c07082f70002004400681248003000411f8005021500060118051000209ac13e83450ede002c129823100ae0a82000c26b000a00a401181430002045c0708051069a0abc1a3830705ee0d1406e85130a5e11043d887ab017615b4008807304fe002401f81bb018a083412f81b70ac1002600481330106005c0b1833b006e004c16a829f03ea0092024c233004900a6002802904d2019c025402980a20d1c18f82f704d601240148059092a0474282405984d60124028834700520bdc02c84a107ca144a02cc26b009201440148351062a0164283842309250166028834705ee09ac08d87ab00ca009c24b404b802202ec028834705ee0124135845101210126024804b02410126135804900e2008c005814701ba0b54127876500af009412383ae809301441a2876f043209ac2ad80db05aa05940124029805a156c0248028801f1e4c00d865d0cb600142c784d500a20d1c17b831f001e1e8408e802c801f003c32d404f896216141fd85b48067011c01940458f56046c013c351062a0d1c18383bd06920cd41d340258f26015c01286610cbe09ac29a8003004d00ee108803e804b105c01d8045009601640128777093500960288351062a08643c48025009d016607380788097019c03840458c5a09ac29580030426189a01dc005007612b42dc80a701ba018c025403b80b213ec05386b900960dc4134803b008a1a5416886a480b30124025405781561e4c02c800500d201f4055805d00ae03843c980590096037411f807f04d602fc316407f8f26016402580dd017e14aa03ec0ab0f26016403cc219009d017600285b704d602ac286405981560e1c35c40578f02015c02c86b904d6159402e82ad00fe00fa02cc05700460864351405780f201f401185f70442122c02b86b704ca001c01f405785d201642b1804b05d21ecc1a3805701e20c1c068846d0c5901f63c086b900fa1e040ba82ad067a047a03ec781070d01e600287810b72008c2db4071800a1ddc034c0c30021011e099802300d201c4023864904da1ddc29b40718266008c03480110176011c002859305fe0bd43b782830cca0e8c1514069808e086401680678f420152023c0670266008c023807b0426000c35940478266008c0338283000a011c1a38070808f019c09980230b7e01a427f828305ee0c1c17f8783017600ec02384c303520e8c319808f01160d02034c1330046019c27f856900f20d1c1a882f7062a01a417f80f7014e066a03cc13300460a0c038c28f011e1e841e04069800a16fa033c133051a01a4087806700f203141a980bb043a01c401f40678266008c03380050b7901a6141809280cf04cc0c1828300460a34033826500d200fc00284af00f203140aa8353021e02ec03840798232060c14180e504aa01f2033c283051e019c1a240698306029c1c680a480cf1dbc15e4055843a00fe3c9803f00aa0fdc02883450ede019c06582d502ca1502033c3f70006019a02ac3f7007e151c001805480cf084c1f74061800a019a021c085008603a4382405d843a085c352402d861204543c9865500ba0d54328802d004602ec0e7405d8f26075c32a402d805a1e4c32a402d861201441348347068a190c17b876f00ba181c3d5802c80bb194c08982d50cae05e4079864e80a3037402880b505021ecc20840518006037405a827f0f6615b413586c0809f155413586a28097012c3c986be8097012c2b3826b0d75012e00182130d61010e04280eb01de1d5200cc069091e006423782ad008608fc3ba806080870064237837b043d006624880190086022200cc04f091a06540258113083e12440bc801902a603ca027c2d500d1010e021804b80f210fa021c00506d610bc02d836307b2000c244401988de00640cc403f84d60fca016c0050b19003e134864480030174000816d015a0d0a000c117055a017414b8333009e09cc00080ab022e03740b481d10136012c01f4001809e04cc14b811701ba1d7c02881c106f60044384802d00861d7408382f3002e0004041800f019e1b52028c10b043d013e08b80ad00a1010602085848007045400181008033013c00c405f871e017c35a408b8562022c3d840898f26117c002846508c602f43d9834706d6109c032845d01421e8410e8088817b098423040b581ba0a3a04dc04b040902261f98187011202ac233408981121e4c23c4089816a022404d847b0f660d4418a80bb04d610d4261845900c60d2419a82b4816b098423b408988f609f40ca800506d609ac03a843508b2044c0bc8089068102c605d8010807f00fc39140a184d2116a04dc00506d5025e0708022812b199c0538500809305f4024409383060552044c0fd0851020e06e875681030894127407d851204d41cb830c80df10141ec4065863e0bdc08e405b862a) (ReplayFast.packedGroup 5 0xa941208048803309a4014401384d6004a004c00700121e840154009800e02ac0018001037a01a400c8025010200240a18763004609ac0324009800a0034003802b01a2006401080690046000c0408025000a06f400481510ec5008600180208033000c0164009804e001c0018019001200f409182f5064600bc016c253009100ae05580668013000c00b80090016014c00e4015810e00fa003c00104d6001c0228003041e004a003c003000e1ddc00a400780060184055820f005600b403780a7000d01060208000808709a402640038f26000a020c26b0085000e0398003008500fe1238075078609d4036402f80be013c013802f03e60082012c247048600c2011c1b7007d004611b8024801b0044006807100ad00363bb800d00460b540128041008e02ac008c0730021011e023804b02fa018c03c8069050a0a8c1ae8363060e0c541de83490792028c04e80ed020e09e405c8075049a0bb203cc04702fa0584185836302fa15ac034407584560ca4193830b06c209da028c26900a1009e08d8119004d00d6134803480e709ac000407184d20002036c35d05490006000841a809f000402740218002008200cc0010031017e000805e80830004020406b80020252034c001083d0056000801480cf0004046406580020fa2031c00107690186000840e80bb000431540598002182a02bc0010b550156000868e80a30004325404d800213a2025c0010b29011e0008584808b00042ac404380020e9201bc0010ccd00d6000869c8067000431a403180021ad2015c0010d5900a6000861a804f00042e740238002170200fc00109b5007600084cc802f000428040138002157a008c0010a21003600084b08017000427c4009800212fa003c4f30003002c028800100e20022000c007001a000c00080dd002200ac00e824f0066051c3b2401180aa001c05780010016004406381150382011c073874f0e8a033406a87410d9e04240f580310221002e033800c801300040038013001601ec0048196802700040304007800e045c0b68101000a001c00680d100d1001e00381430026001400080c30742045c02140078026003402a8067000e02a2009c013017605d4006815d0021004e028834705ee000c002800100261eac026401380060004035400d80020ffa005c001026d00261a382f700890006134800900020034001806d012e008c004800b0002000c00680130132001404f802500a20d1c18280010006002400b85ad0b4600d42544013802202ec00180dd0c9a181432280750b1605dc059821508d10036009800d001218743bb80008027004c00bc0090022032402840138012)) (q (ReplayFast.packedGroup 2 0x3e00380030f42002400d400b80121ddc00880030016003c00f803701c60162005c777000a0034003800300221e8400580170076005402e4017801200cc03580870071002e3bb8005001a000c00880250016005c00e81f3050e046c03b4011800e08fc0084021800e000c02d817d06c609a402a828701c6) (q (ReplayFast.packedGroup 1 0xc0008021008500263bb8040800f000400480510007002c00387a1000200ec001801280171ddc005800f0022000c018817d00b9004600387a10075) (ReplayFast.packedGroup 0 0x3c98009000a000c000800d0032000c0008035000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12158 : (runProg 5 (evenMask 217) (s12158,get4 s12158 0) p12158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h54 h64 h69 h78 h79 h84 h108 h112 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u119 := (R (R (R u117 (R (R Z2769 u85 85) u101 101) 117) u118 118) u125 125)
  have u113 := (R (R (R u117 (R (R Z2770 u85 85) u101 101) 117) u118 118) u125 125)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u122 := (R u121 (R u113 Z2951 113) 121)
  have u123 := (R u121 (R u113 Z2955 113) 121)
  have u105 := (R u121 (R u113 Z2961 113) 121)
  have u89 := (R u121 (R u113 Z2962 113) 121)
  have u49 := (R u113 Z2507 113)
  have u114 := (R u121 (R u117 (R u113 Z2538 113) 117) 121)
  have good : Claims4 f s12158 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2186 u105 105) u108 108) u122 122),(R u69 Z4548 69),(R Z5508 u127 127)⟩,⟨(R Z597 u108 108),(R u57 Z3021 57),Z4857,(R Z5686 u127 127)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u118 118),Z3574,(R (R Z5056 u78 78) u127 127),(R (R Z6949 u28 28) u70 70)⟩,⟨Z1559,(R (R u69 Z4060 69) u78 78),Z5330,Z1559⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u48 (R u44 Z2261 44) 48),(R (R (R u69 Z4708 69) u115 115) u127 127),(R Z5546 u115 115)⟩,⟨(R u48 Z771 48),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R Z4936 u78 78) u127 127),Z5759⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3710,Z5220,(R Z7128 u28 28)⟩,⟨Z1655,(R (R u69 Z4232 69) u114 114),Z5363,Z1655⟩⟩,⟨⟨Z456,Z2401,(R Z4783 u127 127),(R Z5597 u127 127)⟩,⟨(R u84 Z901 84),Z3373,(R (R Z4965 u78 78) u127 127),(R (R (R Z5856 u114 114) u115 115) u127 127)⟩,⟨Z1423,Z3837,Z5250,(R Z7421 u116 116)⟩,⟨Z1818,(R u69 Z4328 69),(R Z5417 u127 127),Z1818⟩⟩,⟨⟨Z548,Z2668,(R Z4821 u115 115),Z5630⟩,⟨Z1025,Z3458,(R (R Z4996 u78 78) u114 114),(R Z6886 u70 70)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3885,(R Z5284 u127 127),(R (R Z7739 u28 28) u116 116)⟩,⟨(R u54 Z1940 54),(R u69 Z4428 69),Z5444,(R u54 Z1940 54)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2233,(R u69 Z4584 69),(R Z5515 u114 114)⟩,⟨(R Z621 u5 5),(R u57 Z3031 57),Z4874,(R Z5707 u127 127)⟩,⟨(R u7 Z1135 7),Z3593,Z5196,(R (R (R Z6999 u28 28) u70 70) u116 116)⟩,⟨Z1566,(R (R u69 Z4076 69) u78 78),Z5340,Z1566⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2316 u46 46) u61 61),(R Z4739 u78 78),(R Z5553 u114 114)⟩,⟨(R u48 Z777 48),(R u126 (R u120 Z3301 120) 126),(R Z4941 u78 78),(R Z5777 u114 114)⟩,⟨Z1331,Z3741,Z5225,(R Z7293 u77 77)⟩,⟨(R u1 Z1672 1),(R u69 Z4260 69),(R Z5368 u115 115),(R u1 Z1672 1)⟩⟩,⟨⟨Z482,(R u48 Z2407 48),Z4789,(R Z5602 u114 114)⟩,⟨(R Z940 u20 20),Z3390,(R Z4969 u78 78),(R Z6764 u77 77)⟩,⟨(R u84 Z1431 84),Z3860,Z5258,(R Z7446 u28 28)⟩,⟨(R u44 Z1832 44),(R u69 Z4364 69),Z5421,(R u44 Z1832 44)⟩⟩,⟨⟨Z557,(R u62 (R u54 Z2789 54) 62),Z4827,(R Z5657 u114 114)⟩,⟨Z1077,Z3503,(R Z5010 u78 78),(R (R Z6895 u70 70) u101 101)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),(R u69 Z3984 69),(R (R Z5302 u114 114) u127 127),(R Z7801 u116 116)⟩,⟨(R u7 Z1990 7),(R (R u69 Z4452 69) u115 115),(R Z5459 u115 115),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u48 (R u44 Z2247 44) 48),(R (R u69 Z4620 69) u127 127),Z5530⟩,⟨Z663,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123),(R Z4903 u127 127),(R Z5724 u127 127)⟩,⟨(R (R Z1205 u20 20) u56 56),Z3616,Z5206,(R (R Z7056 u77 77) u85 85)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R u69 Z4100 69) u78 78) u114 114),Z5344,(R (R (R Z1603 u79 79) u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2342 u101 101) u105 105) u125 125),Z4769,(R Z5575 u114 114)⟩,⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u112 112),Z3325,(R Z4950 u78 78),(R Z5795 u127 127)⟩,⟨(R Z1340 u122 122),Z3764,Z5236,(R Z7298 u77 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R u69 Z4284 69),Z5380,(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z493,(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),Z4799,(R Z5611 u114 114)⟩,⟨(R u84 Z1007 84),Z3425,(R Z4980 u78 78),(R (R Z6819 u28 28) u85 85)⟩,⟨(R u84 Z1437 84),Z3864,(R Z5263 u115 115),(R Z7455 u101 101)⟩,⟨Z1857,(R u69 Z4380 69),(R Z5430 u127 127),Z1857⟩⟩,⟨⟨Z574,(R u120 (R u119 Z2914 119) 120),(R Z4837 u127 127),Z5664⟩,⟨(R u54 Z1083 54),Z3547,(R (R Z5016 u78 78) u115 115),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨(R u126 Z1535 126),(R u69 Z4008 69),Z5313,(R u126 Z1535 126)⟩,⟨(R u57 Z2089 57),(R u69 Z4484 69),(R Z5472 u127 127),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨Z163,(R u48 (R u44 Z2254 44) 48),(R (R (R u69 Z4676 69) u114 114) u115 115),(R Z5536 u114 114)⟩,⟨(R u7 Z716 7),(R u126 Z3202 126),(R Z4926 u78 78),(R (R Z5742 u114 114) u127 127)⟩,⟨(R u57 Z1239 57),Z3635,Z5210,(R Z7070 u85 85)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u69 Z4208 69),Z5352,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),Z4774,Z5589⟩,⟨(R u1 Z828 1),Z3341,(R Z4955 u78 78),(R Z5826 u114 114)⟩,⟨(R (R Z1390 u89 89) u123 123),Z3823,Z5245,(R (R (R Z7356 u28 28) u77 77) u101 101)⟩,⟨Z1787,(R (R u69 Z4312 69) u127 127),Z5395,Z1787⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u54 Z2573 54),Z4814,Z5617⟩,⟨(R (R u84 Z1019 84) u116 116),Z3451,(R (R Z4985 u78 78) u114 114),Z6856⟩,⟨Z1443,Z3880,Z5275,(R (R Z7633 u28 28) u85 85)⟩,⟨(R (R Z1894 u5 5) u53 53),(R (R u69 Z4404 69) u115 115),Z5435,(R (R Z1894 u5 5) u53 53)⟩⟩,⟨⟨Z583,(R u57 Z2947 57),Z4847,Z5678⟩,⟨(R u54 Z1092 54),Z3566,(R Z5027 u78 78),(R (R Z6934 u70 70) u85 85)⟩,⟨Z1553,(R (R u69 Z4032 69) u115 115),(R Z5326 u127 127),Z1553⟩,⟨(R u44 Z2151 44),(R (R u69 Z4512 69) u127 127),Z5486,(R u44 Z2151 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2187 u105 105) u122 122),(R u69 Z4556 69),Z5509⟩,⟨(R Z598 u108 108),(R u57 Z3022 57),(R Z4858 u127 127),(R Z5696 u114 114)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u118 118),Z3575,Z5193,(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨Z1560,(R (R u69 Z4064 69) u78 78),(R Z5334 u114 114),Z1560⟩⟩,⟨⟨Z267,(R u44 Z2262 44),(R (R u69 Z4732 69) u127 127),Z5549⟩,⟨Z772,(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z4937 u78 78),(R Z5762 u114 114)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3733,(R Z5221 u127 127),(R (R Z7135 u28 28) u116 116)⟩,⟨Z1656,(R (R u69 Z4236 69) u115 115),Z5364,Z1656⟩⟩,⟨⟨Z457,(R u48 Z2402 48),Z4785,Z5598⟩,⟨(R (R (R Z915 u66 66) u81 81) u114 114),Z3375,(R Z4966 u78 78),(R (R Z5862 u114 114) u127 127)⟩,⟨(R u84 Z1425 84),Z3854,(R Z5252 u114 114),(R (R Z7424 u28 28) u85 85)⟩,⟨(R u44 Z1820 44),(R u69 Z4332 69),Z5418,(R u44 Z1820 44)⟩⟩,⟨⟨(R u44 Z550 44),Z2669,Z4824,(R Z5641 u114 114)⟩,⟨Z1028,Z3471,(R Z5000 u78 78),(R Z6887 u70 70)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3886,(R Z5286 u114 114),(R Z7751 u28 28)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R u69 Z4432 69),Z5452,(R (R (R Z1974 u70 70) u101 101) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R u69 Z4588 69) u127 127),Z5519⟩,⟨Z653,(R u57 Z3034 57),(R Z4877 u114 114),(R Z5711 u114 114)⟩,⟨(R u7 Z1141 7),Z3596,Z5197,(R Z7043 u28 28)⟩,⟨Z1580,(R (R u69 Z4080 69) u78 78),Z5341,Z1580⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2318 u46 46) u61 61),(R Z4741 u78 78),Z5557⟩,⟨Z779,(R u126 Z3303 126),(R Z4942 u78 78),(R (R Z5778 u114 114) u127 127)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3756,Z5227,(R (R Z7295 u77 77) u85 85)⟩,⟨Z1712,(R u69 Z4264 69),Z5371,Z1712⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z2413,Z4791,Z5606⟩,⟨(R (R (R (R Z969 u67 67) u81 81) u87 87) u115 115),Z3413,(R (R Z4973 u78 78) u114 114),(R (R Z6769 u28 28) u77 77)⟩,⟨Z1432,Z3861,Z5259,(R (R Z7447 u28 28) u101 101)⟩,⟨(R u44 Z1833 44),(R (R u69 Z4368 69) u127 127),Z5423,(R u44 Z1833 44)⟩⟩,⟨⟨(R u44 Z559 44),(R u62 (R u54 Z2790 54) 62),Z4828,Z5661⟩,⟨Z1079,Z3505,(R (R Z5011 u78 78) u127 127),(R (R Z6901 u70 70) u77 77)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u89 89) u125 125),(R u69 Z3988 69),(R Z5305 u115 115),(R (R (R (R Z1498 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2030,(R u69 Z4464 69),(R Z5463 u127 127),Z2030⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u48 (R u44 Z2248 44) 48),(R (R u69 Z4628 69) u114 114),(R Z5531 u127 127)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R (R Z3119 u116 116) u122 122) u123 123),(R Z4921 u78 78),(R Z5726 u114 114)⟩,⟨(R u84 Z1219 84),Z3618,(R Z5207 u127 127),(R Z7057 u77 77)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R u69 Z4116 69) u78 78),(R Z5346 u114 114),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2344 u77 77) u105 105) u125 125),Z4770,(R (R Z5576 u114 114) u127 127)⟩,⟨(R u1 Z814 1),Z3326,(R (R Z4951 u78 78) u127 127),(R (R Z5806 u114 114) u127 127)⟩,⟨Z1341,Z3776,Z5237,(R (R Z7301 u77 77) u101 101)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R u69 Z4292 69) u114 114),(R Z5384 u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z503,(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),Z4800,(R Z5612 u115 115)⟩,⟨(R u84 Z1008 84),Z3427,(R Z4981 u78 78),(R Z6845 u28 28)⟩,⟨(R u84 Z1438 84),Z3866,(R Z5267 u127 127),(R (R Z7502 u28 28) u85 85)⟩,⟨(R Z1867 u116 116),(R u69 Z4384 69),Z5431,(R Z1867 u116 116)⟩⟩,⟨⟨Z575,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4839,(R Z5666 u114 114)⟩,⟨(R u54 Z1086 54),Z3550,(R Z5019 u78 78),(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨(R u126 Z1539 126),(R u69 Z4012 69),Z5314,(R u126 Z1539 126)⟩,⟨(R u57 Z2095 57),(R (R u69 Z4492 69) u114 114),(R Z5475 u114 114),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u48 (R u44 Z2255 44) 48),(R (R u69 Z4688 69) u114 114),Z5540⟩,⟨Z758,(R u126 Z3203 126),(R Z4929 u78 78),(R (R Z5746 u115 115) u127 127)⟩,⟨(R u57 Z1242 57),Z3651,Z5211,(R Z7072 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u69 Z4212 69),Z5353,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z440,(R u126 Z2380 126),Z4776,(R Z5592 u114 114)⟩,⟨Z864,Z3351,(R Z4956 u78 78),(R (R Z5827 u114 114) u127 127)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3830,(R Z5246 u127 127),(R (R Z7359 u28 28) u77 77)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u69 Z4316 69),(R Z5396 u127 127),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u54 Z2579 54),Z4815,(R Z5619 u114 114)⟩,⟨(R (R u84 Z1020 84) u116 116),Z3452,(R Z4989 u78 78),(R Z6861 u116 116)⟩,⟨Z1461,Z3881,(R Z5276 u127 127),(R (R Z7643 u28 28) u85 85)⟩,⟨(R u54 Z1927 54),(R u69 Z4416 69),(R Z5437 u114 114),(R u54 Z1927 54)⟩⟩,⟨⟨Z586,(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u61 61),(R Z4848 u127 127),(R Z5679 u127 127)⟩,⟨(R u54 Z1095 54),Z3569,(R Z5034 u78 78),(R (R Z6936 u28 28) u70 70)⟩,⟨Z1554,(R u69 Z4044 69),Z5327,Z1554⟩,⟨(R (R Z2161 u46 46) u58 58),(R u69 Z4516 69),(R Z5487 u127 127),(R (R Z2161 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z2188 u108 108) u122 122),(R u69 Z4560 69),Z5510⟩,⟨Z603,(R u57 Z3029 57),(R Z4862 u114 114),(R (R Z5697 u114 114) u127 127)⟩,⟨(R (R Z1128 u70 70) u118 118),Z3589,Z5194,(R (R Z6982 u28 28) u70 70)⟩,⟨Z1562,(R (R u69 Z4068 69) u78 78),Z5338,Z1562⟩⟩,⟨⟨(R Z270 u5 5),Z2295,(R Z4734 u78 78),(R Z5550 u127 127)⟩,⟨(R u48 Z773 48),(R (R Z3234 u61 61) u64 64),(R Z4939 u78 78),Z5766⟩,⟨(R (R Z1312 u28 28) u58 58),Z3735,Z5222,(R Z7192 u28 28)⟩,⟨Z1658,(R u69 Z4248 69),Z5365,Z1658⟩⟩,⟨⟨Z459,(R u48 Z2403 48),Z4786,Z5599⟩,⟨Z917,Z3382,(R Z4967 u78 78),(R Z6738 u28 28)⟩,⟨Z1427,Z3858,Z5256,(R Z7442 u116 116)⟩,⟨(R u44 Z1826 44),(R u69 Z4340 69),Z5419,(R u44 Z1826 44)⟩⟩,⟨⟨Z551,Z2674,(R Z4825 u127 127),(R (R Z5642 u114 114) u127 127)⟩,⟨(R (R Z1046 u5 5) u53 53),Z3500,(R (R Z5001 u78 78) u127 127),(R (R Z6889 u70 70) u85 85)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R u69 Z3918 69),Z5290,(R (R Z7766 u28 28) u116 116)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R u69 Z4440 69),(R Z5453 u127 127),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R u69 Z4600 69) u114 114),Z5522⟩,⟨Z654,Z3071,Z4881,(R Z5716 u127 127)⟩,⟨(R u7 Z1146 7),Z3614,Z5200,(R Z7053 u77 77)⟩,⟨(R (R Z1600 u79 79) u87 87),(R (R u69 Z4084 69) u78 78),Z5342,(R (R Z1600 u79 79) u87 87)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z2319 u46 46) u61 61),(R (R Z4745 u78 78) u114 114),(R Z5560 u114 114)⟩,⟨(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112),(R u126 (R u120 Z3305 120) 126),(R Z4944 u78 78),(R Z5788 u127 127)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3762,(R Z5229 u114 114),(R Z7296 u77 77)⟩,⟨Z1735,(R u69 Z4272 69),(R Z5372 u127 127),Z1735⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z2415,Z4797,(R Z5607 u127 127)⟩,⟨(R u84 Z998 84),Z3415,(R Z4977 u78 78),(R Z6783 u28 28)⟩,⟨(R u84 Z1434 84),Z3862,Z5260,(R Z7450 u28 28)⟩,⟨(R u44 Z1838 44),(R u69 Z4372 69),(R Z5425 u114 114),(R u44 Z1838 44)⟩⟩,⟨⟨(R u44 Z564 44),(R u62 (R u54 Z2792 54) 62),(R Z4832 u114 114),(R Z5662 u127 127)⟩,⟨(R u54 Z1080 54),Z3519,(R Z5013 u78 78),(R (R Z6917 u70 70) u77 77)⟩,⟨(R u126 Z1530 126),(R u69 Z3992 69),(R (R Z5306 u115 115) u127 127),(R u126 Z1530 126)⟩,⟨(R u120 Z2068 120),(R (R u69 Z4468 69) u127 127),Z5465,(R u120 Z2068 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u48 (R u44 Z2249 44) 48),(R (R u69 Z4632 69) u115 115),Z5532⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z4923 u78 78),Z5730⟩,⟨(R u120 (R u84 Z1221 84) 120),Z3619,Z5208,(R Z7059 u77 77)⟩,⟨Z1606,(R u69 Z4196 69),Z5350,Z1606⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2345 u77 77) u101 101) u125 125),Z4772,(R Z5586 u127 127)⟩,⟨(R u1 Z817 1),Z3328,(R Z4952 u78 78),(R Z5816 u127 127)⟩,⟨(R Z1363 u28 28),Z3784,Z5239,(R (R (R Z7333 u28 28) u77 77) u85 85)⟩,⟨Z1765,Z4305,Z5388,Z1765⟩⟩,⟨⟨Z515,(R u48 (R u44 Z2461 44) 48),(R Z4812 u127 127),Z5615⟩,⟨(R u84 Z1010 84),Z3428,(R Z4982 u78 78),(R (R Z6846 u28 28) u116 116)⟩,⟨Z1439,Z3868,Z5269,(R Z7512 u28 28)⟩,⟨Z1873,(R u69 Z4392 69),Z5432,Z1873⟩⟩,⟨⟨Z578,(R u57 Z2940 57),(R Z4843 u114 114),Z5670⟩,⟨Z1088,Z3563,(R (R Z5020 u78 78) u127 127),(R (R Z6923 u70 70) u77 77)⟩,⟨(R u126 Z1541 126),(R u69 Z4020 69),Z5316,(R u126 Z1541 126)⟩,⟨(R u57 Z2100 57),(R (R u69 Z4496 69) u115 115),Z5479,(R u57 Z2100 57)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u48 (R u44 Z2259 44) 48),(R (R (R u69 Z4692 69) u114 114) u127 127),(R Z5541 u127 127)⟩,⟨Z761,(R u126 Z3209 126),(R (R Z4931 u78 78) u114 114),(R Z5752 u127 127)⟩,⟨(R u57 Z1248 57),Z3665,Z5212,Z7073⟩,⟨Z1640,(R u69 Z4216 69),Z5355,Z1640⟩⟩,⟨⟨Z452,(R u126 Z2382 126),(R Z4778 u114 114),(R Z5593 u115 115)⟩,⟨Z882,Z3353,(R (R Z4960 u78 78) u114 114),(R Z5830 u115 115)⟩,⟨Z1421,Z3833,Z5247,(R (R (R Z7360 u28 28) u77 77) u116 116)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R u69 Z4320 69),(R (R Z5403 u114 114) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z546,(R (R Z2584 u49 49) u58 58),Z4816,Z5623⟩,⟨(R (R u84 Z1021 84) u116 116),Z3454,(R (R Z4990 u78 78) u127 127),(R Z6867 u116 116)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3882,(R Z5279 u114 114),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨(R u54 Z1930 54),(R (R u69 Z4420 69) u127 127),Z5441,(R u54 Z1930 54)⟩⟩,⟨⟨(R Z594 u108 108),(R u57 Z3019 57),Z4849,(R Z5681 u114 114)⟩,⟨(R (R Z1124 u85 85) u118 118),Z3570,(R (R Z5045 u78 78) u114 114),(R Z6937 u70 70)⟩,⟨Z1557,(R (R u69 Z4048 69) u127 127),Z5328,Z1557⟩,⟨(R (R (R Z2183 u105 105) u108 108) u122 122),(R (R u69 Z4532 69) u114 114),(R Z5497 u114 114),(R (R (R Z2183 u105 105) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2189,(R (R u69 Z4568 69) u114 114),Z5511⟩,⟨Z609,(R u57 Z3030 57),Z4866,(R (R Z5701 u115 115) u127 127)⟩,⟨(R u7 Z1132 7),Z3591,Z5195,(R (R Z6992 u28 28) u70 70)⟩,⟨Z1565,(R (R u69 Z4072 69) u78 78),(R Z5339 u127 127),Z1565⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2310,(R Z4737 u78 78),Z5551⟩,⟨(R u48 Z774 48),(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z4940 u78 78),(R Z5767 u127 127)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3739,Z5224,(R Z7254 u28 28)⟩,⟨(R u1 Z1666 1),(R u69 Z4256 69),(R Z5367 u114 114),(R u1 Z1666 1)⟩⟩,⟨⟨Z462,(R u48 Z2404 48),Z4788,Z5600⟩,⟨(R Z938 u20 20),Z3384,(R Z4968 u78 78),(R Z6754 u28 28)⟩,⟨(R u84 Z1428 84),Z3859,(R Z5257 u127 127),(R Z7444 u28 28)⟩,⟨(R u44 Z1827 44),(R (R u69 Z4348 69) u114 114),Z5420,(R u44 Z1827 44)⟩⟩,⟨⟨(R u44 Z553 44),Z2680,Z4826,(R Z5652 u127 127)⟩,⟨Z1076,Z3501,(R (R Z5006 u78 78) u114 114),(R Z6892 u70 70)⟩,⟨(R (R (R Z1496 u77 77) u89 89) u125 125),(R (R u69 Z3976 69) u78 78),(R Z5291 u127 127),(R Z7780 u116 116)⟩,⟨(R (R Z1976 u70 70) u118 118),(R (R u69 Z4448 69) u114 114),(R Z5458 u114 114),(R (R Z1976 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u48 (R u44 Z2243 44) 48),(R u69 Z4616 69),Z5524⟩,⟨Z657,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4892 u114 114),Z5723⟩,⟨Z1182,Z3615,(R Z5202 u114 114),(R Z7054 u77 77)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R u69 Z4092 69) u78 78),Z5343,(R (R Z1602 u79 79) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2320 u46 46) u61 61),(R Z4749 u78 78),Z5564⟩,⟨(R (R (R Z807 u78 78) u79 79) u112 112),Z3319,(R (R Z4946 u78 78) u114 114),(R Z5790 u114 114)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3763,(R Z5234 u127 127),(R (R Z7297 u28 28) u77 77)⟩,⟨Z1749,(R u69 Z4276 69),Z5374,Z1749⟩⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z4798 u127 127),Z5609⟩,⟨(R u84 Z999 84),Z3424,(R (R Z4978 u78 78) u127 127),(R Z6791 u116 116)⟩,⟨(R u84 Z1435 84),Z3863,(R Z5262 u114 114),(R (R Z7451 u28 28) u116 116)⟩,⟨Z1848,(R u69 Z4376 69),Z5429,Z1848⟩⟩,⟨⟨Z573,(R u120 (R u119 Z2912 119) 120),Z4836,Z5663⟩,⟨Z1082,Z3546,(R (R Z5015 u78 78) u114 114),(R (R Z6918 u70 70) u77 77)⟩,⟨(R u126 Z1533 126),(R u69 Z3996 69),(R Z5312 u127 127),(R u126 Z1533 126)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R u69 Z4480 69),Z5471,(R (R (R Z2078 u72 72) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u48 (R u44 Z2253 44) 48),(R u69 Z4644 69),Z5533⟩,⟨(R u7 Z710 7),(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z4924 u78 78),(R Z5731 u127 127)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z3620,Z5209,Z7068⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u69 Z4200 69),(R Z5351 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),Z4773,Z5588⟩,⟨(R u1 Z823 1),Z3333,(R Z4953 u78 78),(R (R Z5823 u114 114) u115 115)⟩,⟨(R Z1364 u28 28),Z3789,(R Z5241 u114 114),(R (R Z7353 u28 28) u77 77)⟩,⟨Z1773,(R u69 Z4308 69),(R Z5391 u114 114),Z1773⟩⟩,⟨⟨Z529,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z4813,(R Z5616 u127 127)⟩,⟨(R (R u84 Z1018 84) u116 116),Z3445,(R Z4983 u78 78),(R Z6854 u116 116)⟩,⟨(R u84 Z1440 84),Z3875,(R Z5271 u114 114),(R (R Z7595 u28 28) u116 116)⟩,⟨Z1876,(R (R u69 Z4400 69) u114 114),Z5433,Z1876⟩⟩,⟨⟨Z580,(R u57 Z2941 57),(R Z4844 u115 115),(R Z5671 u127 127)⟩,⟨(R u54 Z1089 54),Z3564,(R (R Z5023 u78 78) u114 114),(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨(R u126 Z1544 126),(R (R u69 Z4028 69) u114 114),Z5317,(R u126 Z1544 126)⟩,⟨Z2136,(R u69 Z4508 69),(R Z5482 u114 114),Z2136⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u48 (R u44 Z2260 44) 48),(R (R u69 Z4704 69) u115 115),(R Z5545 u114 114)⟩,⟨Z770,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4935 u78 78),(R Z5755 u114 114)⟩,⟨Z1296,Z3708,(R Z5216 u114 114),(R Z7076 u101 101)⟩,⟨Z1654,(R u69 Z4224 69),Z5361,Z1654⟩⟩,⟨⟨Z453,(R u126 Z2391 126),Z4782,Z5596⟩,⟨Z884,Z3357,(R Z4964 u78 78),(R Z5837 u127 127)⟩,⟨(R u84 Z1422 84),Z3835,Z5248,(R Z7367 u77 77)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R u69 Z4324 69),(R (R Z5407 u114 114) u127 127),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨Z547,(R Z2637 u49 49),(R Z4820 u114 114),(R Z5626 u114 114)⟩,⟨(R (R u84 Z1022 84) u116 116),Z3456,(R Z4992 u78 78),(R (R Z6885 u70 70) u77 77)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3883,Z5283,(R (R Z7695 u28 28) u116 116)⟩,⟨(R u54 Z1934 54),(R u69 Z4424 69),(R Z5442 u127 127),(R u54 Z1934 54)⟩⟩,⟨⟨(R Z596 u108 108),(R u57 Z3020 57),(R Z4853 u114 114),Z5685⟩,⟨(R (R (R Z1125 u70 70) u85 85) u118 118),Z3572,(R (R (R Z5046 u78 78) u114 114) u127 127),(R (R Z6940 u70 70) u101 101)⟩,⟨Z1558,(R (R u69 Z4056 69) u78 78),Z5329,Z1558⟩,⟨(R (R (R Z2185 u105 105) u108 108) u122 122),(R (R u69 Z4536 69) u115 115),(R (R Z5498 u114 114) u127 127),(R (R (R Z2185 u105 105) u108 108) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12158 ok12158)
