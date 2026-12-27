import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848891969896476) (lf 909828290939273254) (lf 90117)) (node (lf 14966841503) (lf 954857686116761644) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1035940072937799756) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 1130534361910591562) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 16644104312) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 8412670159695316156468) (lf 11879637157) (lf 11879637157)) (node (lf 50033081294923) (lf 1103472077786349576) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523800631) (lf 8781397851398063046664) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 7379472334386467536924) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1130496975025029142) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 7305658327697637818380) (lf 3260687) (lf 3260687))) (node (node (lf 12416458889) (lf 9150611967044938924060) (lf 12416458889) (lf 12416458889)) (node (lf 12416639157) (lf 918839884214009920) (lf 12416639157) (lf 12416639157)) (node (lf 123710025162911) (lf 1103486373450989606) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 7305604289999667413014) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 909828291207708714) (lf 1204359)) (node (lf 8265006124671624773776) (lf 8486529189186280128556) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 999876092217098248) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 109958276907015) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1130514566271811592) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153058410315284664) (lf 1071957875511640072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931262867980292) (lf 8264961085922410414108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450157) (lf 13422805064) (lf 1450157) (lf 1450157)) (node (lf 12618104419007622332438) (lf 1130493676758532122) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3473693) (lf 999903580276637708) (lf 3473693) (lf 3473693))) (node (node (lf 8043492070650799079562) (lf 7084369473998944649260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 1026926276613275712) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1130534359763107882) (lf 17248821471) (lf 17248821471)) (node (lf 3440993) (lf 1071939182069088278) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 104465953521726) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 117656200757334) (lf 47833655337027) (lf 47833655337027)) (node (lf 974899) (lf 7231799291609604079624) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 3288702989) (lf 864791191127326774) (lf 3288702989) (lf 3288702989)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 122054918340616) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 7379562406379015110684) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 14362165334) (lf 169328347856932) (lf 169328347856932)) (node (lf 1745097) (lf 1130493677161185312) (lf 1745097) (lf 1745097)) (node (lf 3260715) (lf 7305604288900155785236) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 123156845821996) (lf 103914386186389) (lf 103914386186389)) (node (lf 105565935550622) (lf 9150566955237920948296) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258149) (lf 134703463465030) (lf 7047258149) (lf 7047258149)) (node (lf 3359091) (lf 7453376403172240179226) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 13690830859) (lf 999910180701945918) (lf 188423)) (node (lf 8412526040113556504708) (lf 864790092957876276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1035953265735155812) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 7453205256490795139080) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 1035953267949748324) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 963870382929657910) (lf 3288719403) (lf 3288719403)) (node (lf 1679505) (lf 1130494775867523092) (lf 1679505) (lf 1679505)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 9150503880653881835548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957927) (lf 136354877866086) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 891813891221798932) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 8486403088396713525292) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 8412679180088710447180) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 1130534361105285182) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359103) (lf 7305766425083811184672) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 1116978478555529244) (lf 999903582021468198) (lf 155659)) (node (lf 10625612834976808796176) (lf 8265105209906579554348) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 8412679184486756958292) (lf 15235375299) (lf 15235375299)) (node (lf 1621361843598295112) (lf 138004682096744) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 614411) (lf 1138814) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 8412679166894570913844) (lf 11879637129) (lf 11879637129)) (node (lf 58829174300739) (lf 1130496974085505032) (lf 58829174300739) (lf 58829174300739)) (node (lf 16712130791) (lf 999892584891760648) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 774704904928591900) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 1130507970141470742) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227925) (lf 828755799320117260) (lf 3227925) (lf 3227925))) (node (node (lf 828750302433935496) (lf 6715425585324827770924) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 8486457142587358347328) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265145767599913156766) (lf 134705073930278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 94566456066059) (lf 882798992432857130) (lf 1335435)) (node (lf 2886000675) (lf 1035922479409578028) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1117009263874359380) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324303) (lf 5903624711100845686792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7526974222789667537028) (lf 109960223506504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994736874783047434250) (lf 117659958689846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5167947789) (lf 137997836943368) (lf 5167947789) (lf 5167947789)) (node (lf 2056381) (lf 855758702970912776) (lf 2056381) (lf 2056381))) (node (node (lf 14295408787) (lf 9150404801462079504412) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 125358016593996) (lf 12953460881) (lf 12953460881)) (node (lf 16577716439) (lf 138001058578458) (lf 16577716439) (lf 16577716439)) (node (lf 3244321) (lf 7453376395475658784780) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 7896026213243641315372) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8265060189303468556360) (lf 12685058205) (lf 12685058205)) (node (lf 1843361) (lf 1103490772168654896) (lf 1843361) (lf 1843361)) (node (lf 3424615) (lf 7453205266386399789082) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630814725) (lf 963870384875814966) (lf 909835988728627270) (lf 4630814725)) (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 9150612001129799385178) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 675614717875765256) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 1008923973335646294) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 900819988146356278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1958095) (lf 1103490769752735756) (lf 1958095) (lf 1958095)) (node (lf 3162371) (lf 5903624713299868942348) (lf 3162371) (lf 3162371))) (node (node (lf 10256777044239291965458) (lf 8043645193033766928412) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 103915996881045) (lf 14630600794) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040009) (lf 134702523744288) (lf 2040009) (lf 2040009)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 103914654638229) (lf 11543756844) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 16846143672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506547) (lf 738678306798600224) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1237127) (lf 14630469643) (lf 1071961172301643838) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8486403092794760036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1117018060370149476) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056518695862450) (lf 828752500516749320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 125353654730852) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 981884781439172662) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 138001058529300) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3227913) (lf 7010456379322219577356) (lf 3227913) (lf 3227913))) (node (node (lf 10805764233) (lf 8265105201110486532124) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 16644030584) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1130507971080994852) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 999903580813508628) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 8265123241897275113548) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941383) (lf 138003609059396) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506559) (lf 882793494874718240) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 882796793409601574) (lf 548883)) (node (lf 10805829789) (lf 8265123224305089069100) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 8412697198885266473044) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 5903588682303826657288) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 954868679756480523) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 9150566944242804670516) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 138001058430984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879504) (lf 12885770304) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832804037) (lf 1130512368188047382) (lf 14832804037) (lf 14832804037)) (node (lf 3277079) (lf 7305703363693911605260) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 7527082324569524437036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 8043744292016778559552) (lf 12953526453) (lf 12953526453)) (node (lf 1004422578034032798) (lf 1130500274902138922) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359063) (lf 122058139942934) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 918833289358835764) (lf 909828291610361904) (lf 1597603)) (node (lf 11476967587) (lf 7084369478396991160372) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 981902374967394390) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 7453151213295266594824) (lf 16040911023) (lf 16040911023))) (node (node (lf 385041) (lf 1026932871938015243) (lf 385041) (lf 385041)) (node (lf 94569476931722) (lf 126456051843126) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 1130484879725854732) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007261) (lf 999906878543134728) (lf 2007261) (lf 2007261))) (node (node (lf 14295474325) (lf 116558702215196) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 125358553464916) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1103490770692259866) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211559) (lf 999910177346502668) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 8486322023603420708908) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 918844283602698312) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 138003608895536) (lf 15504023779) (lf 15504023779)) (node (lf 3441003) (lf 999890387076431898) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 100064887128118) (lf 111063023288394) (lf 10000375941)) (node (lf 15369347237) (lf 7379562419573154644020) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 119855224012890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007251) (lf 7453178234893030866952) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 1035947770123173978) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 918834387998048310) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 138003608600588) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 6493920523659648335884) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 7527172387765978988572) (lf 12282159251) (lf 12282159251)) (node (lf 9002857884217955877012) (lf 126458870415456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 190221619183642) (lf 1130511269347491872) (lf 190221619183642) (lf 190221619183642)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797))) (node (node (lf 103914386137229) (lf 7896071249239915102252) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 1117002666804592712) (lf 175926222913568) (lf 175926222913568)) (node (lf 134155788124324) (lf 1130511271360757822) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424633) (lf 828755800662294560) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1188959098322862084) (lf 15301959780) (lf 122058944872516) (lf 1188959098322862084)) (node (lf 12282290339) (lf 7822338320538517733428) (lf 12282290339) (lf 12282290339)) (node (lf 1646791) (lf 1103458883646619656) (lf 1646791) (lf 1646791)) (node (lf 2007221) (lf 738665112659066888) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 1117019160754192486) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1008906379203444790) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1130514567077117972) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 999883789067042828) (lf 3178765) (lf 3178765))) (node (node (lf 1237129) (lf 963856090620674076) (lf 1237129) (lf 1237129)) (node (lf 135802505322647) (lf 8043681241621995257920) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 1130514568150859812) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 999907978860085268) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 8412634126500250615852) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1008918473831350348) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 134705074192454) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 123154362793995) (lf 7305658340891777351716) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1138821) (lf 900814492802809900) (lf 8781541983078813581350) (lf 1138821)) (node (lf 15100813469) (lf 981879285223211052) (lf 15100813469) (lf 15100813469)) (node (lf 97926090784102505085681668) (lf 8412724220483030745172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876589) (lf 828739306377019400) (lf 876589) (lf 876589))) (node (node (lf 80999653353768227677749252) (lf 1116998270033264704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 1026919678201331764) (lf 96768164659336) (lf 96768164659336)) (node (lf 8043708269824413548682) (lf 1130511267736879112) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 891813890416492552) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7748434236364146507923) (lf 7379517370382741323804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 123158724870216) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 134700241584150) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 122058139861004) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 810742498040643628) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581241) (lf 8486511185782886891584) (lf 1581241) (lf 1581241)) (node (lf 23623114784) (lf 1130512369530224682) (lf 23623114784) (lf 23623114784)) (node (lf 3440987) (lf 882787997316579350) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 98965375500340) (lf 891809490222497840) (lf 1409359877)) (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1026938371241181270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105521) (lf 5903633718300100444168) (lf 2105521) (lf 2105521))) (node (node (lf 647199) (lf 963886874261880843) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 7822284278442500816950) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 1130493675819008012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 210015244697710) (lf 999907978054778888) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 14228111444) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 138003608715290) (lf 16711868617) (lf 16711868617)) (node (lf 3326247) (lf 7305586274501646270484) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 109962706092076) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 9150539933640156676168) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 909828290133966874) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 882809987549134910) (lf 13221666949)) (node (lf 99517413499013) (lf 8043645206227906461748) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 9150612004428334268512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 828750301493461000) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 846773498580123788) (lf 954863183674900534) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695945) (lf 1130485979774369812) (lf 1695945) (lf 1695945)) (node (lf 3293443) (lf 7305577262904345001996) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 9150485866255372320796) (lf 14429905047) (lf 14429905047)) (node (lf 34638307581975) (lf 15301689444) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 134705073881120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 828759098391920660) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939732) (lf 7527172396562072010796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389089) (lf 954875278302806092) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 134705074126910) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539321) (lf 855785095008075808) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1188989885118226438) (lf 868359) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15503646887) (lf 9150503893848021368884) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 1130485978969063432) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 7231871349203642138632) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 136348771008632) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 1035927976967716918) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 7305631306099873546252) (lf 3293453) (lf 3293453))) (node (node (lf 1319061) (lf 9150566931048665137180) (lf 1319061) (lf 1319061)) (node (lf 9076626847213796245654) (lf 7822338327135587500096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997)) (node (lf 3457353) (lf 122055723646996) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 7896161321232462676012) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 1026932872340865100) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720617126) (lf 1130534361642156102) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 810733704162213916) (lf 828759099599880230) (lf 810733704162213916) (lf 810733704162213916)))))) (node (node (node (node (node (lf 155653) (lf 1026906486007955484) (lf 122058140074022) (lf 155653)) (node (lf 8191210140627843104918) (lf 9150539918246993887276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 16443490408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 9150539922645040398388) (lf 12416508069) (lf 12416508069)) (node (lf 58829174317131) (lf 1130493675550572552) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986798679) (lf 828755799051681800) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 7895981168451274506268) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 112163071557696) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1130500273559961622) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 1319049) (lf 1026906485403975708) (lf 1319049) (lf 1319049)) (node (lf 12416639157) (lf 9150503900445091135552) (lf 12416639157) (lf 12416639157)) (node (lf 122610245099727) (lf 1130507971215212582) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342667) (lf 7010483406417541988374) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 94567328989228) (lf 101166479114282) (lf 1335431)) (node (lf 1335331) (lf 1026915280154820652) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1026937271729553492) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 630578721601978376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 109960223342664) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 109963377180726) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 134705073684488) (lf 1679437) (lf 1679437)) (node (lf 2056411) (lf 7231979435594699227144) (lf 2056411) (lf 2056411))) (node (node (lf 10182981046450943836164) (lf 8412535038512355262492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 117661435084876) (lf 106114751766673) (lf 106114751766673)) (node (lf 1540295949585793046) (lf 1130494776270176282) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3490077) (lf 855760901994168332) (lf 3490077) (lf 3490077))) (node (node (lf 981871590655615114) (lf 7379517379178834346028) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559213) (lf 1035933474525855808) (lf 12953559213) (lf 12953559213)) (node (lf 15101321377) (lf 138001058758704) (lf 15101321377) (lf 15101321377)) (node (lf 3490145) (lf 7010483408616565243930) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 891820490707484740) (lf 4630618117)) (node (lf 11611185315) (lf 119858847760436) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 8412724223781565628506) (lf 56629748359235) (lf 56629748359235)) (node (lf 811091) (lf 7305586267904576503816) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 116557561544788) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 7527172402059630149686) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 134702523580428) (lf 1695947) (lf 1695947)) (node (lf 2105569) (lf 1071931485487693832) (lf 2105569) (lf 2105569))) (node (node (lf 47832446984211) (lf 7527136358968959959068) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856916) (lf 14362329174) (lf 169328347856916) (lf 169328347856916)) (node (lf 2040021) (lf 1130494776672829472) (lf 2040021) (lf 2040021)) (node (lf 3309867) (lf 7453178241490100633620) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186381) (lf 125355869110316) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565935485086) (lf 981894678385999944) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 138001998348358) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391859) (lf 999907979262738458) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 14227767307) (lf 909831585313407038) (lf 319495)) (node (lf 1368103) (lf 7896107282434980642868) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1035953267077333092) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 999887087333539848) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150548930943806783542) (lf 3288719399) (lf 3288719399)) (node (lf 1843401) (lf 1130496974890811412) (lf 1843401) (lf 1843401)) (node (lf 3383707) (lf 7305586270103599759372) (lf 3383707) (lf 3383707))) (node (node (lf 10805764245) (lf 918820094346887196) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 1130496975964553252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440961) (lf 909828289731313684) (lf 3440961) (lf 3440961))) (node (node (lf 2214846491) (lf 900814490588217388) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 8486466156383682871372) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143526599) (lf 1103490773510832196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 999903581618815008) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 1116978478823964700) (lf 855775195645329446) (lf 286731)) (node (lf 10625756950164884652048) (lf 8486466138791496826924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 963886875604074580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960523) (lf 5460866824533992112136) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155211) (lf 900825487650652224) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 9150548929844295155764) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 1103478674856214536) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 828759097586614280) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 123158187999296) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647124) (lf 1103489670912180246) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162391) (lf 7305676342096147333132) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 954868681233039424) (lf 1515703) (lf 1515703)) (node (lf 1008928926708973726) (lf 138003608813606) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3473749) (lf 7305658333195195957270) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 12080021515) (lf 891806191687614506) (lf 1597579)) (node (lf 3422871587) (lf 1116987273641803820) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 116556689129556) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 6124985639985762959368) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046280383705464964) (lf 954875280248963148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 119858981978166) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980293) (lf 1103512759717183496) (lf 13758980293) (lf 13758980293)) (node (lf 2105589) (lf 8781505937789120135176) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581233) (lf 13691076684) (lf 1581233) (lf 1581233)) (node (lf 14967038103) (lf 1103486372645683226) (lf 14967038103) (lf 14967038103)) (node (lf 3277089) (lf 999907978323214348) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 8043600165833586163756) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 8412634141893413404744) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1130512369932877872) (lf 1859683) (lf 1859683)) (node (lf 3457383) (lf 7305649328194964455450) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9463472261) (lf 1008906381149601846) (lf 122059079745606) (lf 9463472261)) (node (lf 125906229436579) (lf 12080463924) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1026940570264436826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 5903651732698609958920) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 1035945571099918422) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 9150485880549023481910) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1130512367516958732) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 8412580074508629049372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424759972) (lf 136354072559706) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117015867253227720) (lf 138001058627616) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3260721) (lf 7305631310497920057364) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682645) (lf 7379562415175108132908) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738356162593) (lf 1026930673317609544) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370116) (lf 16443179112) (lf 134155788370116) (lf 134155788370116)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 14630871130) (lf 7453376426261984362564) (lf 1368199)) (node (lf 10847144912192639614982) (lf 900818888634728500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1477237857281687620) (lf 126452293779558) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 2040053) (lf 7010501413119470108680) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 126452897759334) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 981884782781349942) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103486372243030036) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 7231817308207136849932) (lf 3260681) (lf 3260681))) (node (node (lf 12416458903) (lf 8412679153700431380508) (lf 12416458903) (lf 12416458903)) (node (lf 135802102669479) (lf 7527172407557188288576) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1103489671851704356) (lf 14832853205) (lf 14832853205)) (node (lf 3195205) (lf 7305793440084505690132) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 7896125292435443646508) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 981896876067078220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805726941351) (lf 134703328591940) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539327) (lf 999907979665391648) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 7453376409769309945894) (lf 548899)) (node (lf 12953329823) (lf 8412697176895033917484) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 981901274113589332) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164155175485482) (lf 6124949611188743929864) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 1035933476472012864) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 981883683269722164) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1103486371437723656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577650871) (lf 792708308187611144) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 810733703289798684) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 136352327729216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295802005) (lf 1130514567211335702) (lf 14295802005) (lf 14295802005)) (node (lf 3293463) (lf 855785093665898508) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033204142090) (lf 8043591158634331406380) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515701) (lf 8412679173491640680512) (lf 1515701) (lf 1515701)) (node (lf 1843297) (lf 138001058709546) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 101165136936982) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 954862082686615563) (lf 101166881767472) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 7896026217641687826484) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 8412724221582542372950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407076245678) (lf 999880490263674888) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 112159515033676) (lf 647185) (lf 647185)) (node (lf 95668988559498) (lf 12214681654) (lf 95668988559498) (lf 95668988559498)) (node (lf 14832738501) (lf 1130485979237498892) (lf 14832738501) (lf 14832738501)) (node (lf 2007229) (lf 882780300735184904) (lf 2007229) (lf 2007229))) (node (node (lf 12147925125) (lf 119857237147676) (lf 12147925125) (lf 12147925125)) (node (lf 3691405347) (lf 126458065109076) (lf 3691405347) (lf 3691405347)) (node (lf 1761493) (lf 1130512368456482842) (lf 1761493) (lf 1761493)) (node (lf 3227943) (lf 909804097522712588) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635340) (lf 819749697295401004) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956087) (lf 8412670170690432434248) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 3457387) (lf 7305676349792728727578) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 1116992772475125814) (lf 14899675240) (lf 11074117765)) (node (lf 12148056197) (lf 7527136372163099492404) (lf 12148056197) (lf 12148056197)) (node (lf 127008023044291) (lf 1117012562812010586) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007219) (lf 999883788798607368) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 119853881704459) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 8265096208204882935862) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 134699570495500) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 828743704692031500) (lf 3252619) (lf 3252619))) (node (node (lf 14429642899) (lf 8412616103305648078876) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 15033253984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 190221619118106) (lf 1103490771094913056) (lf 190221619118106) (lf 190221619118106)) (node (lf 3424565) (lf 7305658332095684329492) (lf 3424565) (lf 3424565))) (node (node (lf 121506572181645) (lf 8412580083304722071596) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421881) (lf 109959619362888) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 1103490773108179006) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 765699904562872352) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 15436144742) (lf 1071964470836527172) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 8043699249423435006004) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 1130480481410842632) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 126452897923174) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 8486529194683838267446) (lf 7449600047) (lf 7449600047)) (node (lf 5839151171) (lf 134705073782804) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 6493974566855176880140) (lf 3195149) (lf 3195149))) (node (node (lf 1515671) (lf 8412697168098940895260) (lf 1515671) (lf 1515671)) (node (lf 7010591510958326464662) (lf 8412616123096857378880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 134705073913892) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 891794097059708948) (lf 3260743) (lf 3260743))) (node (node (lf 12819112095) (lf 918828889097732140) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9150593979034708475980) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 138003609075782) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 126452897726475) (lf 101166076461092) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1204357) (lf 918828891312324652) (lf 909818391173873702) (lf 1204357)) (node (lf 106113677893777) (lf 8412724198492798189612) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 1008922871877861460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827469) (lf 7231754255613330292744) (lf 827469) (lf 827469))) (node (node (lf 81000833945388945089052676) (lf 918844284206678088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166211170440) (lf 1026919679543509044) (lf 101166211170440) (lf 101166211170440)) (node (lf 927853687049044106) (lf 1103490769484300296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 206716307161192) (lf 909828288926007304) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 1450159) (lf 125357748158536) (lf 1450159) (lf 1450159)) (node (lf 47834326425623) (lf 137998776467478) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 101164465848332) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 9150395803058917769260) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1008911876761583680) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 1130514568553513002) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 999907978994302998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 1116991672695062580) (lf 882809992917844030) (lf 2483101701)) (node (lf 55528894275619) (lf 105565196386356) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 1035945569153761366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17181819056) (lf 6124994647185017716744) (lf 17181819056) (lf 17181819056))) (node (node (lf 647215) (lf 981901273039798283) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 8043645207327418089526) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1130494775330652172) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640382) (lf 8781541966586139164680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136348821) (lf 10469851164) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 1761481) (lf 134700510019610) (lf 1761481) (lf 1761481)) (node (lf 3162411) (lf 675621314945531924) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397517) (lf 112161729380396) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 954873080621727816) (lf 106115691372703) (lf 106115691372703)) (node (lf 1035953273856082082) (lf 138001461477438) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309935) (lf 122058139975706) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 13422878792) (lf 999907981678657598) (lf 13221798021)) (node (lf 125906229502117) (lf 8265006135112823734324) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1026943868799320160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2023603) (lf 7010483398720960593928) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 1117015861950873696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846771849111306380) (lf 954863185017077814) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843407) (lf 1130488178797658132) (lf 1843407) (lf 1843407)) (node (lf 3318163) (lf 7453151215494289850380) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 900805695837372444) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 138003608764448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 7305703368091958116372) (lf 3424567) (lf 3424567))) (node (node (lf 8117414157133615939724) (lf 7822320301741961707564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744825) (lf 9150539935839179931724) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 138003609010238) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 891813892027105312) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122437) (lf 1106026) (lf 1122437) (lf 1122437)) (node (lf 127005875298467) (lf 918833288486420532) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490495625) (lf 1130488177992351752) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 7305658325498614562824) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 6715389547731715719196) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 9150620988537844842550) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1130491477466808342) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 7453205258689818394636) (lf 3162383) (lf 3162383))) (node (node (lf 12416360585) (lf 981870489130188828) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (node (lf 3162443) (lf 1071938082557460500) (lf 3162443) (lf 3162443))) (node (node (lf 14966579355) (lf 8043735273822407524396) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 138003609108554) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 10469212171) (lf 855785095410728998) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 286725) (lf 1035913685262712860) (lf 101166210678822) (lf 286725)) (node (lf 1318945) (lf 954857687458938924) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 112158642618444) (lf 14161600707) (lf 14161600707)) (node (lf 1621353597059760200) (lf 16846143592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 954862085505450036) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 1130494775062216712) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798647) (lf 7305676339897124077576) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 8043555121041219354652) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 116561118134336) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 134702523662358) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 999890386136907788) (lf 3326223) (lf 3326223))) (node (node (lf 1515681) (lf 1035913684658733084) (lf 1515681) (lf 1515681)) (node (lf 12953526455) (lf 7896161332227578953792) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099679) (lf 1130512369261789222) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375445) (lf 7305631311597431685142) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 999903582289903658) (lf 1597575)) (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 9150621005030519259220) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076833871) (lf 8781280757807751200776) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552966797) (lf 109960491778120) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 112162400469046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 138003608567816) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105595) (lf 7305766411889671651336) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 8486322014807327686684) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 119860458373196) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 1130496975293464602) (lf 14430134423) (lf 14430134423)) (node (lf 3178785) (lf 7305793435686459179020) (lf 3178785) (lf 3178785))) (node (node (lf 981870491076804746) (lf 7527091331768779194412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 1035933475868033088) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 1103486374122078256) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 7231844337501482516506) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 122058945527876) (lf 2483200005)) (node (lf 12148056227) (lf 123157382692916) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1008926171754922074) (lf 47834058006599) (lf 47834058006599)) (node (lf 811059) (lf 7453160220494521352200) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1117009265149542484) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 7822320307239519846454) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695943) (lf 138001058463756) (lf 1695943) (lf 1695943)) (node (lf 2105537) (lf 5534689831825006821388) (lf 2105537) (lf 2105537))) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347742228) (lf 125358956118106) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843401) (lf 1130496975696117792) (lf 1843401) (lf 1843401)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 11543593004) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144030826654) (lf 1008916274808094792) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 138002266783818) (lf 6778560549) (lf 6778560549)) (node (lf 3424627) (lf 1071978767440527386) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 14228217940) (lf 122058542219326) (lf 581639)) (node (lf 30239724199971) (lf 8265042163909842763828) (lf 30239724199971) (lf 30239724199971)) (node (lf 40136939708425) (lf 1117018059967381604) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 720650714149552136) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 963870384271835190) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 1130500273425743892) (lf 1646737) (lf 1646737)) (node (lf 3178761) (lf 675616916899020812) (lf 3178761) (lf 3178761))) (node (node (lf 10134659209) (lf 9150539909450900865052) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 16643981418) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 1130500274499485732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506497) (lf 101165002719252) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 9150485875051465343020) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 963882477557563468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143526567) (lf 1130512371275055172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408255) (lf 855771897110446112) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 85770362912779) (lf 7305793449980110340134) (lf 548875)) (node (lf 87046201075363972919820304) (lf 963864885371519020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 9150548947436481200212) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 5534653800828964536328) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269899) (lf 918839882200645643) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 8412697181293080428596) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 1130500272620437512) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 6715425576528734748700) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 125357211287616) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 1130511268676403222) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 999892585160196108) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 7084360466799689891884) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 9150539929242110165056) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 137999850209318) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490133) (lf 747680008495218710) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 12080734260) (lf 8781541985277836836906) (lf 1335443)) (node (lf 6644097059) (lf 94566456573996) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 8412697199984778100822) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538181550126) (lf 7231790284410349322248) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046286980976582794) (lf 981896874993221643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 123157516910646) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 1130534357481406472) (lf 14832738507) (lf 14832738507)) (node (lf 2105565) (lf 7305793433487435923464) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 109961632350236) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450129) (lf 119860995244116) (lf 1450129) (lf 1450129)) (node (lf 14430036119) (lf 1130507970409906202) (lf 14430036119) (lf 14430036119)) (node (lf 3178789) (lf 891789699013197836) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 8264961094718503436332) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 918844282260521032) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483)) (node (lf 3309929) (lf 828753601236353050) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074084997) (lf 1026920777309929483) (lf 108864000032838) (lf 11074084997)) (node (lf 12148121765) (lf 136351522422836) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1035947769519194202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 828747002958528520) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 117656804900950) (lf 1695883) (lf 1695883)) (node (lf 103915460059277) (lf 8412634131997808754742) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1130514566540247052) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 8486367050803601473564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 14630764634) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 1103486373048336416) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873))) (node (node (lf 103914654638221) (lf 7527136367765052981292) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 9150611991234194735176) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788370084) (lf 16845832296) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375481) (lf 7305658338692754096160) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 15033491552) (lf 8781541999571487998020) (lf 1630343)) (node (lf 10847144912193109417990) (lf 9150485879449511854132) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490512069) (lf 1117019159881777254) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 7231862342004387381256) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 126453166194790) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8412724203990356328502) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1130507970007253012) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 7305604284502109274124) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 963856089278496796) (lf 1319063) (lf 1319063)) (node (lf 105015642841239) (lf 7822320312737077985344) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 882786897804951572) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 981896877409255500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143297191) (lf 1130534361507938372) (lf 131407143297191) (lf 131407143297191)) (node (lf 112159246352395) (lf 891800694129475616) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 999907980068044838) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 981879283881033772) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 9150566961834990714964) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 6272523563778688778248) (lf 876645) (lf 876645))) (node (node (lf 24740152582149) (lf 105560230330375) (lf 24740152582149) (lf 24740152582149)) (node (lf 828759099600830600) (lf 8412724202890844700724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 1130507969201946632) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117028512710705334) (lf 855785093397463048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381430800) (lf 116561655005256) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 134705073799190) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162395) (lf 891813890684928012) (lf 3162395) (lf 3162395))) (node (node (lf 10404368998033136959498) (lf 8412526040109193527340) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622837) (lf 8412697187890150195264) (lf 16711622837) (lf 16711622837)) (node (lf 2883681) (lf 1130507971483648042) (lf 2883681) (lf 2883681)) (node (lf 3359067) (lf 7305766419586253045782) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 981883680853491723) (lf 999903582692556848) (lf 1089541)) (node (lf 12013887651) (lf 8043600170231632674868) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8486529212276024311894) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105583) (lf 666607518621007880) (lf 2105583) (lf 2105583))) (node (node (lf 253963) (lf 1117004867103031372) (lf 253963) (lf 253963)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 1130488178260787212) (lf 13758931085) (lf 13758931085)) (node (lf 1810621) (lf 8781532959386884407304) (lf 1810621) (lf 1810621))) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 14227947604) (lf 12282405043) (lf 12282405043)) (node (lf 16711950551) (lf 1130514567479771162) (lf 16711950551) (lf 16711950551)) (node (lf 3260711) (lf 122055186776076) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 819749698637578284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 8486457146985404858440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 138000521297968) (lf 15369789603) (lf 15369789603)) (node (lf 3211631) (lf 855785094605422618) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13221601413) (lf 12885426183) (lf 130854232637544) (lf 13221601413)) (node (lf 15369412773) (lf 7822284277342989189172) (lf 15369412773) (lf 15369412773)) (node (lf 127008023109831) (lf 8486529217773582450784) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056439) (lf 6125039683181291503624) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 8412670160794827784246) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 137998105378828) (lf 16040845519) (lf 16040845519)) (node (lf 3260675) (lf 7010429357724455305228) (lf 3260675) (lf 3260675))) (node (node (lf 12282224791) (lf 8486403079600620503068) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130512368859136032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 747678908983590932) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 8486367059599694495788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421857) (lf 8265096220299510841420) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616135) (lf 1130512370872401982) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473785) (lf 7305703374689027883040) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205138888510980100) (lf 15435874315) (lf 909835983359918150) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 8412634130898297126964) (lf 12282355879) (lf 12282355879)) (node (lf 13490512009) (lf 1130484879457419272) (lf 13490512009) (lf 13490512009)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 136348770959466) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 1026920777712959542) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 138003608666132) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 7010483400919983849484) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 8486484144393913319452) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 900825485704495168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 138003608797220) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 8781541973183208931348) (lf 3293511) (lf 3293511))) (node (node (lf 14966595743) (lf 9150503889449974857772) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1008918475173527628) (lf 5033746499) (lf 5033746499)) (node (lf 1071983720075411622) (lf 134703462809670) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 774704907143184412) (lf 828755801064947750) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1335429) (lf 954857688331354156) (lf 8781559997477323096102) (lf 1335429)) (node (lf 12953329809) (lf 1008900881645305900) (lf 12953329809) (lf 12953329809)) (node (lf 125907571876035) (lf 8486529211176512684116) (lf 125907571876035) (lf 125907571876035)) (node (lf 827437) (lf 7305541231908302716936) (lf 827437) (lf 827437))) (node (node (lf 81000834017446539126980612) (lf 1026930675263766600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 1035926878798266420) (lf 101166882275464) (lf 101166882275464)) (node (lf 981897982156300426) (lf 1130512367248523272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924214) (lf 122058139828232) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465171) (lf 7822239228152575868956) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 126457259802696) (lf 12953460909) (lf 12953460909)) (node (lf 1540295949585891398) (lf 1130534358420930582) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3375389) (lf 7305766414088694906892) (lf 3375389) (lf 3375389))) (node (node (lf 120407194820755) (lf 810742499382820908) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 8486529200181396406336) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 138003608846378) (lf 1843423) (lf 1843423)) (node (lf 3375457) (lf 891795196571336726) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 1116991672963498036) (lf 891817192172601406) (lf 4630585349)) (node (lf 55528894341157) (lf 109963242962996) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 9150621006130030886998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 6272568599774962565128) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 1008922873824018516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 210015244697662) (lf 999910177078067208) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 117110136283269) (lf 136349911810076) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 137999044902938) (lf 2040023) (lf 2040023)) (node (lf 3195179) (lf 7010456383720266088468) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638235) (lf 116559775957036) (lf 103914654638235) (lf 103914654638235)) (node (lf 864796144030826654) (lf 8486466154184659615816) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (node (lf 3342703) (lf 7453340374375221149722) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 13422362635) (lf 891817186803892286) (lf 1105927)) (node (lf 125905692565637) (lf 8412580087702768582708) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489772093574) (lf 1035951068054077536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056419) (lf 7231844327605877866504) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 123153758814219) (lf 1187857) (lf 1187857)) (node (lf 846773498580074636) (lf 8265105215404137693238) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679561) (lf 1130491477332590612) (lf 1679561) (lf 1679561)) (node (lf 3350935) (lf 999880490532110348) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 8412634117704157593628) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 15301853284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 137999447556128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 792714905257377812) (lf 3244351) (lf 3244351))) (node (node (lf 8117414155484147122316) (lf 8265042159511796252716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 954875279644983372) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798918) (lf 134702925938750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3219847) (lf 122058140024864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1187977) (lf 868363) (lf 1187977) (lf 1187977)) (node (lf 127005875364007) (lf 7896161325630509187124) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646729) (lf 1103469878763061256) (lf 1646729) (lf 1646729)) (node (lf 8523800679) (lf 7453232278088559411208) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1035927978309894198) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1130493676490096662) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 720652913172807692) (lf 3211535) (lf 3211535))) (node (node (lf 1220745) (lf 8486529180390187106332) (lf 1220745) (lf 1220745)) (node (lf 9076653868811560468630) (lf 8412634137495366893632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195735) (lf 134702523793446) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195211) (lf 5903651740395191353366) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 8265096202707324796972) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1026932873683042380) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 134703731245130) (lf 66527500755045) (lf 66527500755045)) (node (lf 10470121500) (lf 882806693175001126) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 548869) (lf 85771235967004) (lf 1071957877524906022) (lf 548869)) (node (lf 53330676293661) (lf 8043744281021662281772) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1117004866230616140) (lf 15235342531) (lf 15235342531)) (node (lf 1621361843598311496) (lf 138004683014254) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 352267) (lf 1032203) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 8043744285419708792884) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1103475376321282056) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 8412490002516081475612) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 138001058545686) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 747674510937079820) (lf 3195157) (lf 3195157))) (node (node (lf 1515657) (lf 1116978477548781596) (lf 1515657) (lf 1515657)) (node (lf 12953526455) (lf 8412670166292385923136) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973774) (lf 1130514568285077542) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391829) (lf 720658410730946582) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 855777394668585002) (lf 1204363)) (node (lf 2885984291) (lf 1026915281496997932) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1035944470984310868) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076833839) (lf 5682263782215928414216) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 6346382602072256233604) (lf 1117002668079775816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736874783114616842) (lf 116560447045686) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5167996941) (lf 134699302060040) (lf 5167996941) (lf 5167996941)) (node (lf 2056413) (lf 999903580008202248) (lf 2056413) (lf 2056413))) (node (node (lf 12147925139) (lf 819740901202378780) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 123158993305676) (lf 11879686289) (lf 11879686289)) (node (lf 14967038151) (lf 1130500273828397082) (lf 14967038151) (lf 14967038151)) (node (lf 3211553) (lf 882782499758440460) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 7822239236948668891180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685058221) (lf 105561572851776) (lf 12685058221) (lf 12685058221)) (node (lf 2105569) (lf 1130507971886301232) (lf 2105569) (lf 2105569)) (node (lf 3391845) (lf 7305631313796454940698) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 954863185621057590) (lf 107764488405060) (lf 4630683653)) (node (lf 15369281699) (lf 125356405981236) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 1026940568922259546) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 999881589775319048) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 116557561708628) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8265042165009354391606) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777031044682629126) (lf 7896071240443822080028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103915996995733) (lf 126458467762266) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 1130500274231050272) (lf 2040033) (lf 2040033)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015575691422) (lf 1008916276150272072) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134550210374361710628) (lf 16443490488) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473779) (lf 7305649331493499338784) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122439) (lf 14630838362) (lf 1071978769856446526) (lf 1122439)) (node (lf 10846928735012479320070) (lf 8412616116499787612212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 125352782151780) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 8781370829800298774536) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 125352782102539) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8412697182392592056374) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 134702523645972) (lf 1843345) (lf 1843345)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 1237141) (lf 8043744272225569259548) (lf 1237141) (lf 1237141)) (node (lf 135802505339063) (lf 1032298) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956382669815962) (lf 138001058660388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522881) (lf 7305766418486741418004) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 900814491930394668) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 963882478899740748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 127008828350631) (lf 134705074176068) (lf 127008828350631) (lf 127008828350631)) (node (lf 3441023) (lf 7305793446681575456800) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 810742500255236140) (lf 999906880556400678) (lf 286739)) (node (lf 10625756967207516225552) (lf 963864886713696300) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 963886876946251860) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181262891) (lf 5682227753418909384712) (lf 7181262891) (lf 7181262891))) (node (node (lf 1400971) (lf 918839886428602432) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 8486484157588052852788) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781975) (lf 7305703361494888349704) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 1103490770423824406) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227927) (lf 765688909446594572) (lf 3227927) (lf 3227927))) (node (node (lf 10404098780955983101962) (lf 7379508371979579588652) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526453) (lf 954868682575216704) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926440472734) (lf 1130534359494672422) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539285) (lf 891813891356016662) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 864790088797028363) (lf 909820590197129258) (lf 1597587)) (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 9150566962934502342742) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 7305577260705321746440) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 1026932874287022156) (lf 253969) (lf 253969)) (node (lf 95669055742090) (lf 125356540198966) (lf 95669055742090) (lf 95669055742090)) (node (lf 13758980237) (lf 1103463281961631756) (lf 13758980237) (lf 13758980237)) (node (lf 2105533) (lf 7453367386077380771848) (lf 2105533) (lf 2105533))) (node (node (lf 12147990677) (lf 112160655638556) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1130511268944838682) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162407) (lf 8781541968785162420236) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 8412535047308448284716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 134705074012208) (lf 7181492323) (lf 7181492323)) (node (lf 3342697) (lf 7305658335394219212826) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 1035927978913873974) (lf 1071965575314260038) (lf 13221568645)) (node (lf 11611185285) (lf 12080627764) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1117012562409242714) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007267) (lf 7305604282303086018568) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 1008926172627337306) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 918834386655871030) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 134705073717260) (lf 16040714443) (lf 16040714443)) (node (lf 3219847) (lf 6272559594774731063308) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 864776898818342940) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 125359358771296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 190221619183690) (lf 1130507970812559392) (lf 190221619183690) (lf 190221619183690)) (node (lf 3375413) (lf 720657311219318804) (lf 3375413) (lf 3375413))) (node (node (lf 121506840682637) (lf 7822284272944942678060) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028256) (lf 1035937872572366920) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 138004682702958) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408249) (lf 747685506053357600) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 15301640203) (lf 909834883848290372) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 900818889976905780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 136347898544234) (lf 13490512069) (lf 13490512069)) (node (lf 2007253) (lf 7453223270889304653832) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 8486511180285328752694) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1130512368053829652) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 9150548916650155622428) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 7896107289032050409536) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1130512369127571492) (lf 14832853149) (lf 14832853149)) (node (lf 3211591) (lf 7453376399873705295892) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 8265060173910305767468) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1130514570432561222) (lf 135805189808295) (lf 135805189808295)) (node (lf 116557292929035) (lf 828753601907441700) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1106053) (lf 900814492534374444) (lf 891803992664358950) (lf 1106053)) (node (lf 12953329821) (lf 9150566939844758159404) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 981901275455766612) (lf 55531042086981) (lf 55531042086981)) (node (lf 876621) (lf 6493884492663606050824) (lf 876621) (lf 876621))) (node (node (lf 42334217805837) (lf 1116998269764829248) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275492) (lf 8486529193584326639668) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 1103489669972656136) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 138003608682518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 909828289194442764) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 8486313016404165951532) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 8412724209487914467392) (lf 16711622837) (lf 16711622837)) (node (lf 23623114784) (lf 1130511270018580522) (lf 23623114784) (lf 23623114784)) (node (lf 3391835) (lf 7305793441184017317910) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 981883684142137396) (lf 882802290967740464) (lf 872488965)) (node (lf 15235113123) (lf 8264961099116549947444) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 1026938369899003990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958065) (lf 5682272789415183171592) (lf 1958065) (lf 1958065))) (node (node (lf 385055) (lf 112158642372619) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 12214845494) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 1130491476795719692) (lf 14832738445) (lf 14832738445)) (node (lf 1153058959936684220) (lf 7453376393276635529224) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14295670933) (lf 125354795368476) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 134705073831962) (lf 1843415) (lf 1843415)) (node (lf 3309863) (lf 1071978766501003276) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 105564659515436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732696719620923834398) (lf 954873079279550536) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 3244399) (lf 891813891624452122) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 15369281669) (lf 7896071253637961613364) (lf 15369281669) (lf 15369281669)) (node (lf 7896134315035445444742) (lf 1026943867457142880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023651) (lf 6493974564656153624584) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 1026943869403299936) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 8486457137089800208438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695949) (lf 1130534357749841932) (lf 1695949) (lf 1695949)) (node (lf 3285391) (lf 7231790286609372577804) (lf 3285391) (lf 3285391))) (node (node (lf 14429708439) (lf 900805694495195164) (lf 14429708439) (lf 14429708439)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 1130514567882424352) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 828755799856988180) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 864785693569187884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389105) (lf 8412670172889455689804) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 1130514569895690302) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506553) (lf 792721502327144480) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188989884648439812) (lf 15436177510) (lf 1071965570348154950) (lf 1188989884648439812)) (node (lf 15503581351) (lf 918833287144243252) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 1103464381204840456) (lf 1646789) (lf 1646789)) (node (lf 8121147495) (lf 7010510420318724866056) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 8456585227) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1026920779055136822) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130534358286712852) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 7231844329804901122060) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 981870487788011548) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 900825487046672448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 909808495569223700) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 918828890439909420) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 8486529206778466173004) (lf 5570617411) (lf 5570617411)) (node (lf 1108012517094375590) (lf 138001997692998) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 810733698323546123) (lf 7305676356389798494246) (lf 810733698323546123) (lf 810733698323546123))))) (node (node (node (node (lf 1597573) (lf 1035922481355735084) (lf 122056931606566) (lf 1597573)) (node (lf 15101075617) (lf 1008900882987483180) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 1026937270387376212) (lf 117111747289283) (lf 117111747289283)) (node (lf 630829) (lf 7453115184498247565320) (lf 630829) (lf 630829))) (node (node (lf 95118293082253) (lf 1035937874518523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882259080) (lf 98964503085108) (lf 101166882259080) (lf 101166882259080)) (node (lf 981896882577490058) (lf 1103492968507588616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 25233924200) (lf 101164197412872) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801187861) (lf 8043600157037493141532) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 13422641224) (lf 11879686289) (lf 11879686289)) (node (lf 1540295949585891350) (lf 1130491477735243802) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 711654513434574986) (lf 100067101294636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 2039993) (lf 1026926275271098432) (lf 2039993) (lf 2039993)) (node (lf 15101321377) (lf 138000118644778) (lf 15101321377) (lf 15101321377)) (node (lf 3408225) (lf 122055857864726) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 12214255623) (lf 122058542874686) (lf 1409392645)) (node (lf 55528894275589) (lf 112162266251316) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1035945570495938646) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 828744803935240200) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 1026937272333533268) (lf 1187979) (lf 1187979)) (node (lf 3288703013) (lf 8412580088802280210486) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 1103478675124649996) (lf 7449731147) (lf 7449731147)) (node (lf 2105593) (lf 909801898499457032) (lf 2105593) (lf 2105593))) (node (node (lf 7822230220957683957892) (lf 10470015004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 1843413) (lf 1130534358689366042) (lf 1843413) (lf 1843413)) (node (lf 3244331) (lf 7231817312605183361044) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 119858310889516) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 8486484168583169130568) (lf 105565935550638) (lf 105565935550638)) (node (lf 7047258181) (lf 138001864130628) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 13422911560) (lf 8781541996272953114686) (lf 73735)) (node (lf 125906229436549) (lf 8486367063997741006900) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 123153758896224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056403) (lf 7305631303900850290696) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 1035953267681312868) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8412679167994082541622) (lf 1433647) (lf 1433647)) (node (lf 1843405) (lf 1130493676355878932) (lf 1843405) (lf 1843405)) (node (lf 3449251) (lf 666609717644263436) (lf 3449251) (lf 3449251))) (node (node (lf 118209782210711) (lf 918820093004709916) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091763) (lf 15435907174) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029675210) (lf 1130534359092019232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 855785094202769428) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 8412616112101741101100) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744801) (lf 8265105227498765598796) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214782563847118798886) (lf 138001460822078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 101165808025632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646729) (lf 1138794) (lf 1646729) (lf 1646729)) (node (lf 8486322024707295297670) (lf 8043735278220454035508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1130491476527284232) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 747672311913824264) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 7084324429206577840156) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 100064014712886) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1130494776001740822) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 828753600296828940) (lf 3244303) (lf 3244303))) (node (node (lf 1515669) (lf 1026906484061798428) (lf 1515669) (lf 1515669)) (node (lf 106115288719541) (lf 8486421113790339317824) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195679) (lf 138001058676774) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244363) (lf 7010456384819777716246) (lf 3244363) (lf 3244363))) (node (node (lf 14966579351) (lf 8412670155297269645356) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1035940071595622476) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 138002266128458) (lf 57731273498697) (lf 57731273498697)) (node (lf 900805696709787676) (lf 891813892429758502) (lf 900805696709787676) (lf 900805696709787676)))))))
set_option maxRecDepth 524288 in
private def p32459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ec05e43c18372456c6db83dd1abe0394656915f03fa45841e083bea2c3198432a829306f1457e17c831d0785456e88f8d771b1e08948aa808b03720ad4354830905aa0bfc159802d227e34fc042915b224e03a46af86d71b9d456e17f915501160acc01183230976446406d512785c6018c05e911d0dfe0f2436983bf0e660d54133511fa232447a891c3c906aa0efa88fd15503720b3c35486a522460c0c1e383c306c6447c1f651239b9e448c0c28d5ea24745540dc82cf1b6e456c65680e7059636846c7822905c2021c15a912722460efa89bd1370e5d447e351911ea2bb07a40a2514786060de20ddc1bb229133de038803919ed449e8aa81b9059e36dc1658da104520b841aa9147224d456e1488dcea1670c3c8598266a2b31f6c39751578fba1c5a8aac1b922aa0be48ab91190785455e0dc83c122ab1aa416c82dd011e0bfc8a8432383721aa405f80c3018a0f0c19180f105b2454e16e915184620aca8a7c7db0ed90f760f982f907ba0f0a0dcc1b91b9d45361e180db079212ec8a5c209017a446c39251498d46445e04681a2a223445c0d6808b19ad1d2e330865500d201ac1bc9110837308346d0874b0dae357c0dc8db707ae0efc1aa836506c634746c7806104520ba4146829304ce35dc656872f007603948a2c6cb0dca01c236bc1f307b20f0a0dcc20d1b4206e415b8d770572335c029808b05c21d2c3518d5f22561b5c0d480a70186443c0d1835506ca0d8c69f8d1d1b1e041411491448daf446417083c307921b5a89fc1f922111d2e0dc820d1b42031406582df05f236dc15b82b91aee335c02980a7035244fc1df83c907b2357c36bc0e92256082439586d70e960c5289fc0c5019608346d081b905f236dc15b8d770572335c02980a70606363c11482df06aa0d9468e8291195a451c6af81bb038e44fa8a3c06304ce1cbc36586e501ce44ac8a2800300e1451603181452287099c8a0c7110f721cd289fcd3f020a07a40318cf7052232b401c80e7227b051403891398e1644de3ed86e4a24b1f74383510b86560fb20dcc20d037236821e0c3d71b9d0836047912483730f041e4910b223206e43518e07041a0f2403483c706aa0d941b78d8f00c608a417482670e5e1b2c3a291391b6e44dc187513986520f7489c913b898e036a89ccd5f0d521a9c045808d19ae076c69f81ad0fe944de35486a51b6e0fb40738169195944d6257849c87830f04885d11903721a8c68e8e07226e0f0c06c82ff0b22368428c913501fa041488551379c0e44640dc86a3079244dc106c0c50196036416f82f91b6e083484f8d5ea26f44641e383851b9d44d603083bf07860d5416f8303029a363c899c7130452099c898c6db0e6d44be39b912d817a1b6c38143c187820efa890c6a32241449617f82ae837344ac6af81b91a7e07a468e8dcf0d9f0d941ec83be837344ac6af81e1016a02bc351808d034606e40d481bb19ee335c01f80990de61b3c3a3912b1abe078405b80af224a0f0c1e483dd061e36da895c1e10d46078c0f28d3f1a3a023489051298452099a892c1e10d46032c06c830305f20bfc6c78db71b42381c114858d224a0efc8948d3f034e044c68e81e50b3e357a894c1e9224f0f0468e5125816e02d4057912387920c3c3a286cb0e760a8a890c113034d447e84f8e06a23b0c3c05e874522371f6c37d420d8d4603a4187874b0dae1cac703858d0b2608340d49117034634fa88cc2011c0d445e0d481ab035a33dc66b911580a2029a889cdf921723802888c0cf01a20f1a887c0c3018a0f1a886c65d0caa09e42f9510b9a7e44263519107811a069a1e0c3651b9d0efe1e080d5077d4416183863301ae0f0a881c6a507720cac880c63b21ff132431950fd8a1643ee3c6869d0dc31b843eb50f98cea43d4371c6e30fc143de0ac8378a1eb19d435e50f3868643c63e787518fbe1d42877c7cf0d3943a633890e88dc71b8c3e6869ca1db13b428550eb8d06112428e50e9866a0d32873c66b0d7e1a82872c6470685438e33a869ca1c3081c2cb50df8f12142a86ec6e10f46165a86dc4ef0aa1436634086bc8eb31f8c3ac50d78b2a43563c387df0f3d1d4e27885508dbf1d4c1e786df0ec5434e3f087e30e9d434619883428f8b15b435b47958f8a19223c4c7d30f111c763ca87e30e39433e3f18794a19b14743c287918fc61e42865c02d005e16ea848c65d0c9e4242864c3a50d6d0aae17f82aaa18f0bf415650c58d32430e2ca90c18fa21f4c3d050bf8cda172a85ec4ed0a1142ee00d802f08690b2611882c90555168620185a0a17302442658403094142de338838f07420d2a85ac31121671cbc3ed8744a1631dcc857c7b90e2142b606680d3006542ae03684cb08ad42a626a80daa14f07d42c450a58a9a427c65245a18122132c24c459b8b42166c35b50a38ce209542e8509981220ff484c50a1898a162e036846d07f611622c3c58b01ae161a84fc1f50b464276263858ca137019c262847308b1426625584c30931425e262847308ad425612f824b0065424e2bd83ab0d6d42461d2857b0d6d423e18082aea11b08cc15547a78fbe1e9a845c5ed20f5422635d90878f9a42163f187e0a10719e434e5081822e068283fc67b0d3941f627b84f90065419e34e864106814026833905b0bb6402283dc23305fa09fa83cc4f10a9d) (ReplayFast.packedGroup 6 0xdf4559812106562c42090c2b5248244841d983cd1a1236546c1876105d20d5c3a8812086172d9c32686610cba19548818707224248c41858da70da62c441d98ab306fa0e041418a4b1aca173411e8b588da70ad49208d912242340c6d392310d521a941c283e9156607bc91c8359050635ea185d231056a490435486a506162c441c2839b071e0fa45598b65149607bc19881bb23a208e491b430da1e20d02185d23122422d9c33086550d4a0c2c1d98ab306fa09e413a910086170c3418582b5248221f443c8d9524920adc6c18d6904520a441548c950e7e48bc3695231a2422d9c35486610caa1a941f2837716222acc8d8c3b31b751c1e6948d27220634b443f82b50d4648c406280d501b21c1c69082b7057a349465a82b1003a02ac8d88d388e0f440c693887f056a0a0c1488c7b01ce1c1c6918d2d1a4e0b9443e887916ce4954692523185ca21f443f887916ce0ad41578d25056e48c46908c7b0506039c69192558452494e154873f0e7a1f2c3ee87330e8e494689483b30629440e922922b03f2440c8f48da2a49b0cac1e146bd8cfe1af2924c283050e35a415b8da682430d5492482b5248236540438dbb02420adc15d8da7198e0a4c64a924d249f07ec6ed524d81de4484684808d0d46069c0dd8021005e353c0f291550976036c25082fb2497375c25f8de0a483023492041219b76023415a8d6906820a441468c951b4e048466382b91b2a1c1e11882b08243039c91791211a1248b467680ff23ee1c1c0905249a456491e0fc83c6a48b4734694524387320f92920c2b1055e00b406a9108a47f44a4365c6cb0e5d48f6234803d00e948ee1c58d28a4730a841f081bb23a2330415d8d64a46f0d043ab87690fb241fa91ac32b07c948ce3ab87690fb21a72918c2930522349c15b8d20a24307dc8904121811a1a8c9168ced024206a40d181a50186006c053522d811a1a8c916522f811a1a8c01b8039198e33b4916c10d037e0692915c30705f2447a914d1e907d9440e0fc91210cc21954184911f060e47a41e383c322060de2913c4b501551f863f187e121e91c1e38387dd0dcd489669286111a69488e351909ea20b473418486a90d4a447c1839105077e0f1c0f983eca20b47348828309223e0c1c35486610caa1a941bc81fd07860fb40b4829ca443197432a921f8bee18ca90ec4c901b5486e17082e31af14416184911f060e1aa4352910507da07cc1e3910384f2440a882c3bf04f2441290cc0611912367c6cc846700f1485e0fe8365078d485607591a8a427043489f51158186032488a521181d232da907cd5703ca344a8eed1dd19f2078c67d51ff83c235140f181e51a4a44846804cdb828a041407f8cdaa3a347fc8e88cbca41b4794905c03700e148263518d9b21723662893c08f05fe0abc15982b50446449a903c0370135481611485db04dd480e3e58732a403051468051ff857a0ae46b151fd8e5247ee3e586e8a3f306ac10451f780c6473a8fac6a3097e13046c390b91b0947ce03080bd22e205328f8c6a30a3216446c551ef817a47b637d86cb8d961d1418a51eb8bae176c6fb51e987860e141e351e78e921b4e36986e900e11ede39986d30f6e18aa8f2c6a3012242e424e84af1995478e07480e718fd47361cc91cca3c30d048efd0f10d35475e8eb86f2a3bb07940f48d1ea3b70a948ecc73d23af45e418851d58d46474e84f8dc8a3a30adc65c51cf807201c28e6c38b077d43ce879869aa39703a48c051c98cc219540f986d706f20f1a8e3cd870bb637ba8e2c7dd0de5470e1aa9128a3831a8c6918d350bb642e469951bf9b0a17546c651bd8d4603a484f8d42a37703c48dcc053014d46de8d391a8a2df45bc39951b580c646528d9d0b91bf5462e268918aa363137c2c651af83c606b48d6c0bd013646ae37d87db0de146a6045804b014d469e35486a702d205940ec5135898644d28d2c4bf098237ba36ec777017a1b7438246db8e5e1cdc36586db0dca1dd48b251a38dfe02f28d0c0bd0df61bfc36586d30dca1dc48b2d16500e9467e3e58770a33b1cdc3cd8774a33745a4188519980c601946c2519784460aca367cd5b0d9e37228cac22904d144d604586a32269464e082916ba2d61cd28c8c2011b61462e351918aa31f00b4159518d8376351a8c5c52f0b2146168c28d46a3131a8c25f84c1230f36b485c8daaa30b1a8c84f8db0a243023489051838b3e16328c0c0bd0df61b2c3a28310a2ff12fc260917d9bf642e46f9517b80e2000c0a251798fba1d1a8bbc09122eb130c06d516da2da02f28b9c7cb0e1d45c6387916f8f961bfa8b6c70122d742bc0a251698db61d328b3c1e91a2d4596003844ca2c718446895161810a021c6924d679ace0adc6c9515f8fb61c2a66fc08b035206ac053805119bd4556030803b01ca446e03880bd22361b92895c6111bf51c6e3dc871aa23f1a9431d41b98d5206e48aa808b223e0c8c181912b05aa456e11982b2a2570c8c88c8dce9bdb089c04384b5095e37b4700804907e6005288cc3d721670d8c1df4323a23e35dc6c7822500c606e415a86a9064602bc05b81e12256357c1ee8db705aa0bfc1e383c307830d541e490b28647447c6bb8d8f044a018c8aa808b064606e48ad8db705f20b1c6d0808705d20f0488c83c707860d541eb82670e661f2c3a586ff01b6)) (q (ReplayFast.packedGroup 6 0x481c66352af818603240d581ad19da331c02892ad896a02a2955c6a325554a9e0a18355077e0d646968105040a050410180e503c2017c35181a9254e082c39487cb0e1e051c955c519255316742c352a78d521a9c102814303b60d541df83591a5a04140a0820303c2035c061805f0d46164c2c38519028e1c2c3ed86e5254e11842938dd508ca374425a84e8a54f0394951c05f00f14a8635187190e2e1f2c3ee870f0e4e051c10585190b26161a94dc3c922d60d541df820502861aa43538d83076635fc94d817f03b14a6e0a18d23127e47d60d5817f19c145ae07281410286078402f916b2416348c042925d0e161c443ed87b90dca1c048fa80bd2536358494ec03b00e14a6e07280c30192017c0388035006e32ec8dc80a71af60b2c90d526f806e4a828fac0d701aa1a8c330865d0caa47d46c78d8b0c6608041be8d83250a1b4c2458d87217217da905c0e502860784952920b1a4e49bc690926325363492937c0e50286078406b80d500be089489e917b05e21e6c69f87372545482e0f092a524de039402f925d0e161f6c372929d24163302952c0e505c644f294ec05f03c2497438887b90e6a1c2c3ed86e501ca035c06a929d227a01c4178800500764a7c951c26b0ba618ca950c1ad01314a7e6d092631aed4a760f080e525370ba489e52738c6636da8b5d16b0d521a9c102814303b649be02f81e124e6497438587db0dca1c443dc873501ca078406b80d500be44f403882e305d20bc4002803b24de09ac93585d30c663682939c0e50286078406a913d05c60ba4693926b1a4945ae0a181a903c2017c6918085020a49ca0a1c1fb22d6050c6c55299810e020c0448cbd226a366a93fc05f223549ee17582e11b4d451602f91448edb32dc9168cdc8287499c0a1927f03de07ec0fc81e100be376c6ad8d9d01ca021c175876d017a1bec37f87db0f961c94387927b079637241438db08edb499c0fd8d9d010e035c06486a3252e37ec85c84a11be600bc1fe84c1034a37a470381a9007a119489a8cd10c6e498415c8db0828749fc8b581ef03f607e40f080d701aa033c064805f0d460d546c58ddb1ab6499c0728d9d1b92021c17582831aea00ec113915500e21b943ed876d0d924a5c6fd90b9094237cc01883ef07fa09fc00a8de90ba6050c232844ea52f035c06a84bd097e37cc70392958bda18ca949d12b1c0d4a4602f923ca51f0bcc6d0528da4ce1a9431d85ed1b3236ac6aa8dd505d6039c945c3cb062949f68aa8d629b9f35dc1418dcea4f31194226516b83f644848b58d16a32f0354064912904ce465c680516b83de01bc8b5927901ca478c6a35279a4fa078493c928985de44f2943c0d5019244a413391971a8944f602f917b0f361cdc133800f000a44f28b5d27d03f6078406a80c900be49e4177916b22f61e6c39b912904ce465c6ce517b80be1bb4389917aa2d749e4177927d03de078406a805f01ca037c65b922d24d633746a280ff22d644a28b7d16f04d94a163518aaaa507355c85c8d54a4f70784064805f0d46051410480fd24f549f693e927ea50318dc68e5145a28a1bea93fd12103f6345a93ec35924f149ee0d481a4a4f307e492752779b4e0d64681524785f2491a93ac10503d2021c1ac9273831e4974938d1730e3149be6b28d9122a3023c8a852638462498a936c4a11b591dde3af8776a4d7022c16382aea35746ac05e52698dfa02f266dc6a319b6051404680fd0349499e04791daa4cb48c41e85263811e0b0c15851fda3fa0822930c05f01be0264039925fa3f61bd292ec1050289496e0fc925985f20f0a92bc0870545495617a82b2a493448433086550312484c1bb524580be03940f28209028a45cc39451b9811603bc16791b8a4730f7469352318fa21d8a8edc23305fa0aca3a1c743002a472e3cd86d88dc31b843c650c1a182165a8d8c3d7077d440633a869a8f2f1f7c3cb47d18fa61f4285bc70301791e1e69691211a111cee68386f3a24234a2185c7930f4a1fa20d1c7df0f0d0486090830b220246c485b924f224242dc68486f31a9e07940308da724621aa435386a3034e068c0168021005e04340ef92391b2a1cec8ed8de1239612ec25f923b8942375a8e5c2e1010e472a8edc4c901e2036a39dcda71b2a0b8404380e924621a8c06c84a11bae1cec1828d830452476a39dcda71b2a0b8404380e90e76378291cd1211a12079407480610d46490415980a501b20b7c180849d1bc2375c044873b897e4602379d231216e369c35181ef034e068c0dd802d021a06a46638ced0106038c01f80990de61bc43ee87db0e8e1cec91c82b305be0c4291cccc70106369c6ca82e1054a08a41138d831ad20a0c6dd52378566365285bd12124621aa435186a5216e271458883e903de069c0dd802d05b20acc8adc3010c7542de91886a90cc219544e286d306fa0ddc13a915b216d1b4e3698b66a3630c2c88086a90d4a490c8d852318d52023c04582d9104546c68808d2d16ce2c441d9923b1565440e1c58374a2030c2c88150b785060b52383c3d71a510c2e090832113890486185812124561c1c0fc924c8e0f4914090c30b16ce1934330865d024234b4694828d1a4217345ac823d149642dc1c08b110da70ecc559412196ce198432a912102420ddc559832b23622c42090d12106122d9c3308655050e) (ReplayFast.packedGroup 6 0x44d46eb40798186032402f8079252201c42338de5006a489c6655219876a035c06a86330bda499c0378d9d040207fc3ae8d951a024a2c95892188e8f0ed406b80d50c6617b40a1926722c2078402f86a924de0b6489a87471b3a36646cd8201097a1d748c04747876a1aa4933926f05b244d4170923704021d1a91bc3b501ae035431985ed0286499c8b081e100be37cc6fd84bd23011d1e17086a5076a1aa4933926f05b244d406b80d50c6617b4102814322c2078402f86a307d248dc1e5911d06262c2458887490e8e122c3e587dd1bfe37bc374873d08ce0a8c0028074a4df0ed410292670d521a9488283e90eba465c91bc3b501ae035431985ed00be377c6ea846706221d3403c879b0dd9465e1e589b68ebb49ec1728d9487c3499c6cf82e1017a1bec3ed874525160c546ef83c9216637321dac3b51b1603543ae83e103e20ed4064805f232e356c07286371b620f2c95f822304520acc6ce520d84521892905c0e70c6e351a8f7c0d50192088c11492b2a3db02f41e591eca32f0f840fe83b51bb544be85c8dd48ebb0f840fe875d19c3338417882f31b0533866c782ef1bc11d761da8e070eba0ed43518d8b22fe33846ce8229028634e404281e101ae032402f86a3017a1bf437f87dd0f961cf43b882a90c2237ec85c84a11be60fbc1fe85db24f237a2670c1431a7202140f080d701aa033c064805f0d460acc0188223046212846ba8dfb007612fc31280bd0ba6176c37d8df30fb6338268dc2b50621338637292ba8ebb0f840f883b501ca356a1f0c3b507c2345a312d12f04d10ede3118ab2876b0f840ff8cff040234240fa8cfb0cc219541be83b507961b4c8fa8d0325020edc0a18cf9010a0bbc07281e101ae017c31287370f361c0c37680bd091613049068d128c4b0bbc13485d71a350ed61f081ff19fe0edc0a18cf9010a080468482ef03ea33ec07281e101ae035402f86a3076a09a42e986250c66340c68e85db1a2242e468984bf017a1bec37e87db0fba1bc439e8ce11a0218441544625876e050c67c808519f603940f0805f0d521a9418483e916224afc68e862523dd0ede06a80c9044608a41598d00876b017c1f081ff0402342467f81f519f603941da82ef0e5e1f6c3a283b7062a49da1dbc1ff07c207d467d80e5028633e40428cff0402342417781e100be1cdc3cd8703017a1ccc3e5875d0e7e1be46708d0104520edc1548629250133860a181ff19f202140fa8cfb01ca035406482af24d60ad49378cb2876b0bbc0f091970e661f2c3ae83b487c3198432a814119c2482c94e92af075e0df491b835902824a141f052838d4612fc260928287c30ebc0a182031b9236c41f08aa0a46f338490592af06b205043308655075e0df491b805f01ce4aa4942d285246d4aa604282ef0d462aac55b92a915651b2e06b80d50c66174c365826ca46f050c91b52af99c2050406a92bd255d47be178805f01ce47ba95fc2e301ae035431985d30d9609a2959c2b31a894a7667081410286035494e92b31a5a472468f52bd83ea08046a752b399c24a741e492b325714aee22c846100e94ae66a792b7830a36ea3e1c7df0f86192295ac321055d4ace9058ce1028203548e483bf06aa4acc17182e91a8e3514190820ca567017c0f09193250d4abe6ed91c91ab54a769058ce10282050c3308655075e0df43699237250a4a72954c1e101ae035435192a904da1cdc3cd8703017a122c3148dfb1c0e42e491052a981ae0354954529d86b20bbc0f080d701aa017c55b929d0f361cdc13692a98ba6188c3198e06a53b017c389925ca50b0d641779284a5130ad4151528583ea04140f0805f0d4616742c38519029a1c443dc8735250d48de69c81f51a3d482e6708d4303ea362a8fac6a3250a0ecc5a651e78d462c22670cce123ce08046c551e78d4a482c1aa83bf0d5208148f391cd07d9479e9058355040246c46e4516b80be4a72670d16b01ca050c0f0805f23ea338495291e71a5a369c082925d248a1c2c0d481ad0fb6481c66386e500e646e401d8d68a3cf07848fa8ce101ca4a22670d1f5040a05040a1820322d603940f080d500be348c6c1810524ba4aa4922870f197606a40d587cb19c21d7488a91e71af20bac1da51f5840a05040a1820322d648dc6918d7f23ea4aba8f3c2b500be49ac1658d7b1ac20b9401d91e7061d4ac68fd8748a55f050c69180e503c24aae02f929aa553050c69180e503c2017c953c1ad2537041404292a1031d48de102814301ca078406b80d5019e017c35486a70d4a0d646968dbb246e0214082929b0352076c953820907d21ca4395926b0f961ee46ca86d10dd21c3c38082e9028e02f428c92a900e60054230844507de115c6ea52a980760a346b4529b86b24aa28b5c3c922d60d541df929b06b24a9c954d237240e050c6968105010a08140a0820301ca078406b80c900be1a8c95580730dca1f6c364870b002a051c1f785190942161c6eb859325514aae06180c9006a00dc01e8cc7255a3742954c1431a5a021407281e100be01cc37286e90fb61f2c3648729002a082c1f992af1ba148de06a80c9044608a491b5207840a05040a182030d4611849038dd108ca375429392a8a40f050c6968105010a08140a0820301ca078406b80c300be4aac0a3870b0fb61bc439292af0416164c27484a3096a))) (q (q (ReplayFast.packedGroup 6 0x195410181b90c4617c45a34df787c2102c0f0805f1bee48ec10092bd2536342291dcdb507c249b48c88143076a499c8b081e100be49bc91d80bca4df37dc6da926e9bef36d40c68df69b6b102c6da52739b2a0bb46f0523b876a499c0a18203247606e2937c6ff0f961c3c37d87db0e4a0f8403c83b50286078402f82032232352c93791238412448c92e526f9a2e0f86205814103fa0f828d2c143076a499c8b0926d03c2017c20591911bc2365417680bd01ae032435184a124e60ff46e84db5840a36d26fbcdf70402469291dc2ed1b3946966fb80791aba0ed26fbc1a9081649b48c8807902860ed4933916103c2017c6ca8de11a9e0bb40d581ad017a33b466386fd237244543ee8d69056a1b3439e8df69b2f46440a180d701921a8c95484a124e60ff46974d0d8946127266fcd01196633f488a8cc5844e4a2265cc05f028d102e0a183b524ce458493681e100be464493c80bd1a1a4aa420591a51a8a4a0c94286fb0fb61b9403c83b524ce017c0d481ab2372338c6b1805100764a3c9378d96881746440a183b524ce458493681e100be49e405e86fd0fba1cf465c82a3056a102a65cd19102860ed4933916124da078402f9279017a1bec3ed86e500f20014662846700e9102e20591911a1a4aa41da80791972119c662c2871b9932e60a183b524ce458493681e100be464493c80bd0dfa1f7438b86fb0fb61b9403c80c3050201d400180370076063c6a08cdf1971102e8c88d0d2552050c1da926722c249b40f0805f24f202f437e87dd0efa1cf438b80c3019207c40fa840b1bd2345c7038dfb07e60414308818f054e12440d482b50946025c0568cd0881707d40f891911a1a4aa40a183b524ce458493681e100be49e405e86fd0fba1c5c205805900aa345c67a8cd1020a06bc0c7440b83ea46446868143076a499c8b0926d03c2017c93c80bd0dfa1f7439e840b04464a4c154440b83ea464468692a903c2050c1da926722c249b402f9279017a1bf43ee8717019e102c064803301fa063c0d4928f0efa1cf49568dfb19a20fd4957440ba32234349548143076a499c8b0926d03c2017c93c80bd0dfa1f743be873d087e197432f801f07de102c94692ad198a07d491d4cc582860ed4933916103c2017c05e86fd0fba1df439e8cc503fe48ee91d8dfa998b050c1da926722c2078402f80bd0dfa1f743be873d075e080c662923b1a2533160a183b524ce45840f0805f017a1bf43ee877d0e7a1c5c082818f03524a3c6628cb71aae4abe30882a7012e1242662c079076a078402f8cc4a55b01e41da81e100be381c0fa81ff1abe3474662929b03524a3a954c3b524ce050c953c121244a34fa94ec61109254a3e06180c925594a3632e843f1a1a197c205801f076a499c06180c9234a351494184b5015206a4942cd9d2503050c1da92671a4a078402f9280a5070ed49338d45028634940f0805f197a06b46ce928183fe4a6c680527985d64a3a686d26d2322050c1da926722c2078406b80c900be1a8c24e84ab226a128c6868da11b2e0bcc05e92738df61f6c372805f24e534360a183b524ce458493681e100be0bac05e86fb0fb61b9468681f524e637a2686c143076a499c8b0926d03c2017c17580bd0df61f6c3728d0d24e63542686c2eb24da050c1da926722c2017c68681ff1a7237a49408cd09a1b0bac1d7926d02860ed4933916100be080c93c8d0d196633e4940c03d235d49e60a183b524ce458493681e100be0bac05e86fb0fb61b9403c8cc51a5e49ce01e926f88ca01ca662d29b035a0a1c662526da32210fc0a181e100be13043a38d3f1c0e44d40fa81ff19ae357c9538d1ca32318dc03c4db5a57a376c0f98d5a9abb44646e4407980f235748c88da69abb0ed403c81431a4e035c06a80c90d521a9c3518d5d231236dc94a8db51b56119c25e8db11b5a07d424e91351a8e13740ed8cc1035a24b26aec3b524ce01e46c882eb0286349c8b081e101ae035402f86a3017a1bf43ee87170e7a1df46ae8dab217236b490c92951b6e48ee3089237854e187c248521985d600440098195091a0aa26aec143076a499c8b080791b220bac0f0805f017a1bfc3e5877101ae03243518db508ce357422683ef07ea49b26aec0d701aa174c2ea927280f3050c1da926722c2078406b80d5223e18cc2e985ed24320b9403c81f51aba37cc702922788ce46826aecdf3076a499c06b80c90d521a8c25e8d9d1c0a37ec233849d226a137466882d9244d01e690c82e501ae035488f83b50c6617b42e980790286499c8b081e101921aa43518d451aba355423391a1097a355c24e913509ba0b6465b9227857226e28d0c05f2341486603c92bd1ab601e495e81f31bb537fe25f86a31bfd46960fa8d9c9bff4a0c26081f522f937de1da92671b2a050c8b080d70192017c351803b044e005415283ef0c2248ea03cc6a500f218ea3a3d1a51bf212f470043e19bb607fc684407982860ed4933916103c2035c06a805f0c6617b43a382b524320b8415c83e1040238146688079226a1b946fd87db252e379637d80bc87c31d1c90c82b9056a0ed406b80d50c6617b40a1926722c2078402f8de500f237dc1f08cd5097a44d46ff4de58e8e486415c82e1076a035c06a8633040a050c933916103c2017c37286e90fb61f2c37d8749017a4a3494584bd198e) (ReplayFast.packedGroup 6 0x8a40f591151be64464245925316cd446602f80bd0c4a1bec2e987db21421b946f4923d1c09445625e86250bb23812889c4c91bf6021403c806f0c6e36c46628e051b3a444c0f591671bb6485c1e3836f0539444e17080e70c66174c02f8dff1be64a546c58229232a1894399848b0f961cfc1544dff81ce12f49134ded87ae37226e7c0e701be33026dac3dd1b59337e250802519bd365e03c84c90c6e33146cb8db501b601ac03692209b6b36b43548db4998b023c1598023198936d60458ccd05b20ae440a4d979b5a366c1d786a90d4a03e40788d5707d235de66682d91aa30ae48cb4cdf8d46024466f849c998b1aa404782af0566036c1188cc499eb009406d4cdf89c2036a662c0f105b91d0e0478301056600c435184cf09410a9e2e986248287132432e8655011e476c180921e80f3050c03c80e701be0a9c6938cb5226a18dc95443e1a4ce36721dad2950c6e36aa153c3e1054e07d406b807901be47946fd83e1054e07d41da807901ce183470392671b3a18446f9807903ea037c66880d7018611c42d48b1f09d212d46f484691c090f8615381f500f2037c07387051bf60f846d84705a26a33421f0c3b524ce01e415381f51b3a07c468b81050e0a02c40a1916107ea381c30883e1050235d2382c07901ce0a9c0fa860d8c6e36c2153c07901ca037c65b91351aae0ed49338d45054e357c30886a30c1a0fcc5a48d51090a12d4595460d80f2039406f8cb7226a355c1da92671a8a0a9c6af861101ce351c058814322c2356c0ff8cfb020a0f841408d4087c3017c01d82270e860aa2153c07901ca482a03cc3b50286035c06a86a307c201e469990b9252a4aa203cc3e102860ed4933916103c2035c06a805f054e01e40f881f303ea35dc6da80bd0dfa1f7438b873d0efa183494a86a30c1a42e46ce8dff22263472306d1131a2101e615383e102860ed4933916103c2035c06a805f0d4633d410081ff1aee464403c860d2172064c38b87dd0dfa02f46cb8b4d16924aac3148d5e80f3464467a81ff054e0f840a183b524ce45840f080d700be1a8c0d48cdf00f21c1485c8d97020a2d345a481950c521c646af840b0f9606b424186d119ae2c946f68dce8e0b355488c874680f306a466f919101aa035c1da83e119ea08046bb81ff054e01e40a1926722c20784061805f0d4602f437e87dd0e2e1cf43be8705198a42e46ffcdff222704140ca5111800e01ca6ffcd091a26486494e4cdfa322035406b83b507c233d41008d7703fe499c66f91129bef37dc5a447059abe444415a8195001e0a8a240c70501790a9e1f0807902860ed4933916103c2035c06a805f0d460a9c0f981f51bb635dc6ce8db5017a1bf43ee87170e7a1df48c884812172381c6fd8d6f8c22486491b4481850e370a153c3e1076a078406b80d50d4633d410081ff054e35dc6b7860d21724a546cb92ab0901365e68e84bf1a2518360ff83e102860ed4933916103c2017c6aa8d110c1a04149504d779aee0bac1768dd5252a37826bbd2671b2a366494a92789adf0a9c67a81ff07c2050c1da926722c2078406b80d500be1a8c05e86fd0fba1c5c39e860d21724a546b7818f001e041415491631a3935be1da926725023512306cd11020a063a153ccf503fe18348c882a7090337fc6af42a7876a499c1f08cdf017606340d48079028645840f080d70186033c02f81ab035a0a9c25f91e51a2633c46668def237244546b882b50076089c151873f0f961b44374870f002a01cc65c83ef08c2146422b42a7835a02ec0c6840b2222335c2458481056a0b3c59582a71aee37b439f8cef8f961b4266fd209097e3682306ccf503fe08041da92671b2e1834369d27924e5183667a820103fe365c0d483e100f2050c1da926722c2078406180c900be1a8c05e86fb0dfa1bfc3ed87dd0f961b9439287170e7a1df43879113198a42e43068d5f257a355c90c861109220a9c2518097056a02b465b460d831a06a40ff820107c201e40a183b524ce45840f0805f0d4606ac0d68cdf1972497428c83550b0e164c1078cef0c1a050c1da926722c2017c15486d3000a481c0394cef86aa3784205860f0da5337e66c8cb32372337a662c1a91aaa06ac0d68cef199646e488a8cc51add444e0a183b524ce45840f080791a8a340494191b924f9365e0d483e100f2050c1da926722c2078406b80d5252a35546888d991baa06b41758ccb237245546b74cf587c2050c1da926722c2078402f8d9d1b6a365c101911303720bb405e86fb0dfe1f6c3e587250e1e33d468b91231ab533d60a183b524ce45841f08db503c2017c6ce8d970406444c0dc82ed017a1bf43ee873d0d4606a467a8df2a23306b48f2511380f20ed40a1820322320f8406b80d5252a370a6cbc3b507c236d49338d9d028645840f0805f0d4607f46ed82eb017a365c37e87dd0e2e1cf48c8818f001e0aa46f98e071bef42e48954db58d4637cc94b91b29b2f06a41da926707c236740fe8ddb05d6050c8b081e100be1a8c05e86fd0fba1cf48c88df31c0e33d66ad90b9035606b46fd8cf519a2184488a82b5054d102e351911287c3050c1da926722c2078402f919124da0f8469f8d251b2e0bb405e43e1881646441da92670d4637dc5a483e1040236546f091a50c22375a1f0c6a31b6a37dc5a48b4d07c2464421f81430cba)) (q (ReplayFast.packedGroup 6 0x3c0d482a3056a0ae415b91bb997646ec6b051758dfe1f2c39986fb0fb61d1402f9129232a0d542ec831523ea377a0a1c43f0992050c90f8d9503d645d42338d9e998b0bfc66251db8816476c6d851878d46461a90dc2af1b29482603c9164a2eb021402f80bd0dfa1f7438b86fb0fb61b940c6807500060652191cce1252a0c8a3bed21b05d235ea205c0790612102c93382f70efa12ec8ba83b5031a49b46fb517585ee10fc67a86370e8d1df620582f700f21df40f592a907ba488c8d0477d8efa102c17b92670612063490483b522e9482626384c91bed357626484c51bf121ee2628d988efb102c93380790efa21ec31b92171ab921ee3be840b24ce13242638d5c8efb102c17b9267031a021403c805f0c6e1b4c05e86fd0fba1df443d9208a4d703ec06d52099b2a378467a92191bad45d6933818d00f21a8c6fb859124d645d49408b490c2248246f752818a4e36626fbc6a31be636746fb8e0690f71bf43ee877d0816499c8ed818d010a381c6ce887b1bf648661fa929c9abb35746ce51a183d6376a205c40b05f201e4926517f80f20be41e183d707ba352a8b7d16f017944be174912888170634351840b234218dc925917f225d4686205818d010a01e402f86a31bb64ab426381e30c6e1644670917f0a3202f46ea86ff23161f2c684870f256545fe6f08d830d46197432a843f0bb617ec5a3440b881649b4351863722fe381a205d1db1b1607ac042805f259e18dc67080bd031a1a8c940843f2172102c8d0912b1691468603680792585102e0f5808500be02f437e87dd0efa1cf438b818d0d46468420580fb04524864247886b03260a8c251809703520ad40568cd6a50333840c686a30cba19542fd8df3259a4a02961d2c31b394a0637e87dd0e7a063404286a3234208a49408b48a59f132496784c51be54b3e32e8655087e17ec6c5818d0d46381c966c5db168d4b2e3b792c98fba1df2963c08f05ea036a24ec09109394b0e17a92c2a58b017c05e86fb0fb61b9403a80050c494b0e04782af25830c9c06d52bd82d60dd295dcd79090a32ea663ccc7090a3652959c105197148a66f0830700f20f0c35186a90d4a427c91452af817a45c40a352ad8d464aaa910c43f2441487e32e865505be487a888c0bd0df61bfc3ed87cb0dca1dc4888844aa557427c6a752a98316078c8ee8d4f06de0f1a950c2f919e94a7e351929b812212823a5c74b01b54a5617382f11af54a3e1ac928d8c222aca944c06b05ee036a942c6a3213e35142428cb6a50736842428cd6a477197432a923a9adf1c5c39e877d1add4a0630c82a2a4fb0c1466f5273860a4a526aac3af0d521a8c3528dab213e35541f4926f87962c42936c6a300f212ec6f4526b8d4601e492985910a4e37e2153c05f054d1b3e0f580850d9d494e26884d51bf148368e3920c9adf0bac0f580851add48ee17d921ea46f133403c92178d4637a2905cd1b0561482635184d1240f149c2c84d0d80be34328f2c4c70b2106360c691db80f246ce35191a5898e37a28d0c6fb0fb61b948b5929ea3230d6489e47058e0a050c6cc4705887e12f4382516785ca0bbc6bd516586023312891c6a300f2444e26a8de98b3a1632382c1431b351b3e08282bf86b247ca0c6c6a32226063485c8df3057e1c1443d8ddb1aba459c0f186ce9abb381c6ae82ed0982021402f82291a1b176c312487b8e0a02140f5887a8e0b037c382487b9c0e0bb435190b91be61304048805f017a1bec3ed86f110f636c489a84c31a1a334243dc6a3217221ec7038df309820bb402f80bd0df61f6c37286ff0f961dc48c88e071be6130402f8d8b0bb6459215fd1131c0e1a8c0c690b91be6130404880851b3a476c6c582f10bb6448c15f8ddb03d637a2891cd9d031a039c89182f51b6137a643d86a3217246846f9487b8d4642e46f98465213237a20c6d1131c0e021403c865d0caa37ec0c680dd01ce037c6d88cd1011612146ce861110f6469417b80db098a37cc2f88e0516bf17545af51a581ce36c406f8cd1090a36740588e071b1608a4154873f0f961ccc8d285d71c094696058805f2329465e6c58e070cba19546f985fb1bdb176c5af448585ea49aa0c6cdfb031a12146ed4d5d9b16357488f4485a226447c03c82f91bda0f0a15fc08500f2017c04791db05fe08346c582b3078e0f0c15a82f104460d541e482670e6e1cbc3cd87db0e061d1405e830f03c636c41ee8d5a831b444c70384bf010a017c0f582f3017a1bf43ee87170e7a1df40c692671ade36720c6d1131c0e12fc04281eb00be0bcc05e86fd0fba1cf46c5818d1b3a184411482a8831b444c70384bf010a07ac02f82f3017a06346d8808f05e6460415a82b104620afc6ba418d811e1bf43ee86cd0df61f6c378808500be0bd493582af0566334415a8223006e445404c8485031a0052686c2b91a19464603c917585ee33d2686cd0d222933d604886a3098603ec67a84a0a2c717647044de183723782891c09100f203746ce82b3004645d288cc4c30941445601b809c9b6b03940738db51aad444e042807900be1a8c88980912172133c3a184a11be636741fe8de9007a119489a8cd101be337c16f82fb060a36c46c582b904520a8c03a91fb0e7d337e04884cf0d46337a889c08500be37ec88982df05f60c1418383011b62362c6ed8d9d01ce) (ReplayFast.packedGroup 6 0x34d40a1807922ca3494307812090f7132403c86a90d4e1a8c43d808d2292069c010810d226a0c1406d916381f203c40ef5135899221ec8908e05076a373c8b3922106023364899cd872322344a702c14300f21a8c0f681e7031a460c67d4dcf80f20394073918d1b9d33661fa84bd0112459c351808d00f2069c07e912100be02f437d86fd0dfe1f6c3ee87cb0dca1b3438787331c0a3364895ccff23e2051a66cc6a3011a01e40d3810d01fa448402f8229002a00e466c835922513816351808d00f2069c0868ce323ee35e243dc4c910f532d60f3818d213e347a43dc0790d4637a465a475da4f61d746c843b58286048403c86a30c6e21ec6968de1011a069c01783b50c2237de88c8dd6876b21ec1da82f51b29337e02f8d1d1b42363c0f683592266337a6d5c7352251365e351808d00f2069c07e91210286048402f8089097e18446bc8d0106b2051438887b90e0202f407280df1a8a06ec65e487b90f61a8c03c8de910f6050c03c86a31b2e0244250802f221234e26cbc63710f6050c0908079196a1b5c17a8d5da526367265ac1431a711b5e35486a70d461b5a5a3c143254d21ee0a1812100f203645a39267196a21ec6ae4cb581b2034c31b9267196a448435180cd00f2069c016874b0cba195421f85f09a1b021c8f94cf59a0249146a24cb58286048403c8d3f19ea48925a3c143098e0364066812100f21a8c5a38d5d196a069c01682b310f721ec3088cf5098a37ba65ac4c51a652d1e06c807919ea050c0c6863719c20364066812100f21a8c65a9121034e00b407e82b319aa039406f8d9d168e18446ab81bb199932d625d80d9019a050c0908d3f1a4634d49128089090a0acc65a822301be34326afc35922d9335625d81430242017c66a8087017a1bfc3e5870f19be18446c38b4d1a25337e02f8d1d169a363a66ac4bb01b2033402f840b1af234040448359017a45c49004ccb83da34746898bbf8c2234025a6c35902892d1e6af81bb19ad23466d085db1af1219e19692888e97198432a827f050e0dda38bc2ef1af11b5e0469149034e008408680db01de03dc0ef4483a29e1b921dac14300f21a8c6968d95011a0ed2205c14300f21a8c69a8d9b076b463c0d3418d83da345c8908d38828701e40a180dd01ca039c0c683b51b9e351c045911f07c30c1c26486d70e950ed60c6814301ca45fa0c6c14301ce03948c28079031a050c20582f719ea0f8406e86a3169221ac94484c7225601e40c68143076a037420586a310d64a24262864d0cba19543528281050e173470485f10d422d145a385fd1695102e1f082a1031a050c1da80e50d462d24205843f2172120c3088df7213e355a241c6a3081642e40c683e1076a2d243078e0088171a8c0c683b5169a2d2432e86550bf62d1c3118d8f22c637e21f0c14301ce03948c2814301be039494283e10286037c95d80e5250a0ed49418079031a102c2418df300da4b0a314c31b01b5120e351865d0caa10fc2ed85fb11a24b0a205c18d076a197432a84c50bf637cc2ed840b08ce3812205c6a309b22efa1dac6370286039c0c68da70d521a9489a8079099218dc0a180e7031a1a8c06e8dcf0116219c06d830501ca351c3308655243d050e205911f076a050c25d840b00f2188418383c3078e18cc1e48355090609e41d780bb245236c438b8d8a890718841d78079032648a46ce43b58286102c0c686a90d461a941da8cd509062d245a686291c0e427c1f48d5f07962c22241c14324da376a1dacccb028612ec03c83b500d649cc1828cdf0906375425e8dd6890712ec03c8cdf031a1a8c6cb8b4910d6120c06d84e116490ed60a184bb00f21a8c1da8dab1bb6481c6ea4dab831a102c35486a51b5644d6921917c9b57198432a9102876b0ed46658143097a102c0c6926d05421aa43518dfb226a0b6466882b9137d0ed60a184bb081601e46d58305076a337c25e8dac9b57102c6d3818d00f21aa435186610caa1a948ba8dab1b62427c8c583e906fa45f68fa91e6a2eb050c20584bd1b5a48dc6d84ccb828612ec6658d9f098212fc9368db6a2470f2c8f34db78d4645f26cfc0790d4637a47034cd5a31236da665c143081601e40c991231b39064e25d91648287102c88f814300f20c1c1e384c90c6609e40a1840b032618841d792291b15064e8ed819305c201e40a18cc5860e0f1c1aa83c307921c5e02f923e832701e40a1840b0992331490b8d9c8287064c8ba808500be476c205814324ce1d7405e86fd0fba1cf438b83051b3e332c264863324e6174c6ea92271bbd332e182806b031a021403c86a310d6065400782a30572132466f863301b6365c2e980f119aa49cc6ff8cca9b3f0c1493384c90c6649cc2e98d99244e367a8ddc0031ba3017c03841438286064e205911e828745d4205808500be050c904927b017a1bec3ed86e5032637546c18229054e42846e8923d1bbd064e042805f017a1bf43ee873d0e2e476c0c686a3169a21ac0ca8193001e06a415182b505720adc8dd805f017a1bfc3e587330df61f6c3a29250a41313242058079241245946ca5209a2ea13248ed840b031a021402f86610caa0b9405e86fb0fb61d149048315251647d46a2921fa57a0df28bac1eb03c64ab48d041438286102c93d91db031a021402f86a3017a1bf43ee87170e7a45d443581950326)))) (q (q (q (ReplayFast.packedGroup 6 0xc8a205c2a700f21c1c9508dce86470f8404880790d460ed420581a7005e128406c84bb099e0c8c385440b87c201d61da81431a46349c1718075223d0f861538143024201e435186f324ce0c0c1e183c707920d541b783e11b6a1c1c0469149034e373c0d480fd07ba18dc67a861103710f8615386f300f20c0c1e383630786499c35486a508161bfc04691490e76447c1f6821b07c11cee37f8079054e0f1c03783dd24911bfe0a18b471a4a0b8431b8d2688170a9c379807906060f1c1b183c300d6017c35486a30d4a21ec0469149034e03f45a683ed0436036c25d86ff017a021c044840a8dff0a9c03c8303078e0d5402f86ff0f961c3c0a282a700f20c0c1e3836302861cea5a6c6a3011a01e40d380fd229206a4153921306060f1c1b7835507860f24933806b00be0f7436b8cf5018e12ec043914d017a337401c914490f70a9c379877d80f21dc618183c706c6050c69446f3854e198432a86f30e0e44846e7925b248e0f5c1bc470781ce039415381432472347a379c2a700f21a8c33086550de60b7c1e183c707920d54383808d224245240d391c906f206a401680fd07ae0acc3be8cf48e0f0a9c03c82df0786050c69182e30e0e349a379c3b5223e1dc425d86a30de6023403c81a7004245241539213060e45d23b8c2a70de648ac385c6a3011a01e40d380fd005a45240d49121054e017c1e183c723920acc1e4835519ea021c05e86fb0dfe1f6c3e587250e1e08240a28cfa8de70ed415383af0286349c69a8d230de612fc9148d388de7050c69a8089054e01e402f80bd224e1bfc5a38d250f960c1c39991c3078d0ed6153814300f2198432a82f907860f1c1eb86f306f10a9e0a180790d460a9c696808d034e00bc6fb8143054e1e1c69686a3076a373c917812101121c2c6c192671b2a1d743088de10ee249fc0f292ab1bb51dc625d84bd24e63752385c143054e1e1c38581e525711c2e1da82a71b4e050c3c38d2d0d46023403c81a7021a33b46e791f70dca1f6c38586fb05c6022407e805f017a051c25d85190b22376a153c3b5028601e435182a710f6499c3ae927d196a1a8c85c8091028601e43b88b4d1a651dc6351809100f22d340a1807900be1a8c69391611a7e039c26080bd0dfe1f2c3b884c3253e0fbc1fe8d2f08ca112c28c85911a7121ee35182a7028601e443d8cb5831a13342c8852b1c0921ee1da91670d460a9c85c847f028621ec8c38d331b0a039c890917090f70ed415386a3012201e443d8b4d834e00bc88c487ba2ce01d423f814300be34fc6938d232382130407384c3253e0ff46978465258a1b6c005826880eb1a8c85c814300f2017c2678743253e00bc1fe91091a5e349c6998d231a4a00f423280e700ea1b943ed872f232a176469e42a7828604841538b4d24ce2d1c8908ccb054e2d349338b470d46023403c81a7021a0ed46e7927910f6017c65a8def19e2366c01c8087228a02f425d92071bf532d61538b4d24ce2d1c351808d00f2069c08683b51b9e49e402f8089196a02f425d8747097e481c7034cb582860484933805f0df61f6c3728cb50c22473c6714cb58df61f6c372805f19ed2d3643d82a7076a050c3518ce11a4244845a681ed03ce063484f8cfa969b0ed4153887b19c234846e7912122660a9c67083b510f6348404691211b9e1a8c03c81a7005a03f465a8cdf169a12fc6cf4b4da4820224351808d00f2069c07e8dcf2242017c05e86ff0f961c3c5a6808919b12d3602f8d03169a35ea66fc6a3011a01e40d380fd2242365c66f4d21828601e469f8b471a4e34d46998089097e34840f6818d231633e2690c0e700be02f437d87db0dca1d14073808f1a4200b49054d2180da023c0a1805f22d601c46908035007a08c401983fb1a5d21ee153887b24ce1a8c03c91a51ab937a61e582089abb050c6ae812099ab18447034bbf977e347243dc2a7076a050c670887b224233540c684c71c0933561da82a719c221ec351808d00f2069c07e802d2242373c65a8de9054e33841da887b011a44846e786a300f2069c01680fd196a10fc3a3805f226a02f437f87cb0e1e44ac15383b519c221ec89a8dcf087e1d1c66a8db12482336615a8cd8a26b02246fd4cd980be460266ac87b011a44846e786a300f2069c01680fd196a10fc3a3805f19b236747038087241932d606c82b319a921ee21f874702861a8c69f8d351a4632d42ed80890286349c07392271a790a9e0a180790d46132443d82a700d60c149398d33011a45240d380db021a458a153c4c9076a44d48908e05076a132489a808d224201e48a48dcf0d46069c010810d22fe0c0407e916700be45ec2c88519054e35e467f8d87010e051c38887b90e02460c05e42a789921a8c03c917b0b1a0ed443d9135011a44846e781a7004200bc8b382a722e2138c22c42a789921a8c03c917b0b2214641da9135011a44848a48dcf034e0084086917f060203f48b3805f0ba645948ca808704521cdc153879b0e26460c68983590299460e330865506fa0ed40a181210d521a8c352848b22fa427c1f4517b9b160ed4264887b226a023489080792292373c35181a7004204348bf8301005e459c8b2917122f611c422c517b80be174c8ca87371a2e1e6c1ac917aa2ff01e48bad16301b545c68c88d10a2c71aa43539162a2cb464468051358286) (ReplayFast.packedGroup 6 0x18c8ca822900c61cdc399879b0f961c0c39f82a90546122c15c921101791286330865506fa35ec6a3927709423302242d1671b2235e46a28d0100c60f2c07483590d9505be35482d900ea32240b78c8c80f301e46c541b983721a8c8898dfa87c3366c6d686a91aed06e60dc83dd83060c8e351909f043506e6264809522ce07ac04286a90d461a941f481b91af6350c1e580e910aa2c44584848b017a362c37d858d0fb6164c392820e837301e4351911282df01d463f8d5118e5050e38080bc80f3018c35286a9012a0fa48b381eb010a086c6ce8db10286356c1e580e91622122c05e86fd0fba1cf403c82b71aea0a446e441438d4a1aa41f486610caa050c8be816f06f9063635482d91b3a36c46ad8d5119a1050e35486610caa1a941ba83e522f9025604a80c901aa050c31b92b5254d050e0dc814300ea32841498dc4828718dc670818d012a035406486a90d4e198432e865507ba0df419181f50286498c24282b303b600c41f0808500ea1a8c6428c79195a31fc6418c7300c60d6425f8041035a038449391af090e247a0a1c0950646198432a83dd06fa18dc0c680d7019e19740a184730be6149c22e44a1835a2452191c6610caa0f741be8637031a025406a80c90cba0c8c159803104360f862f9909a86473674367832287bb18dc0c6809503fe086c23980d7019e197432a81570be61172191ccd515650a863518ab31556121c552418d831a06e603a82a6831b195404a80d7247619742fd8661031a361c70091c707ba07fc6fd418d812a035c91d8ce10caa19742fd8747233202140f080d5019219841f0837d064607d425081b90542498c24282af05660ad411186d70de6361467f8d43257635841fa8105035a01040708015031a0262379c3591a2233ec65985db01c2189236bcab1237e47ac55841b98caa19742fd81b90de636146bc8d8d0c222d7a250c6550cba17ec6c78d1d1bf20d6470485d915610c8e330865507c20df404a80d724760c8a1f0c09503fe086c1498dc887bb0df43838d1283734a341ee414380ea1b5c6444095812a01d40a14095812a023c17a82b300460f0404a82a10372331c9318d690082360c03186372496375c0428ce1011e0bd415982231baa0fd41f08d09020a07a400a86cd0fba1bf405e80e125710f8603a8171192906e604a808f05ea0acc01181b9078303ec1dac4c501b506e604a808f05ea0acc011820d1bf618dc32a81b90cc20df4191c6cf0caa19742fd8d8b1c0e47ac1e041b9812a023c17a82b3004606e4106c0fb227506e60b8821a831b33bc37a40f3a356027204ac65d0caa025407992a703d607a48d08dd71b0636546f08d09231618442fd8ded1ba903ce0dc8d2d03da06340798cf8837307ac0f491a11a1203ce8c583e0812b458403a820d0c6e4a9c2508323054e198432a837d03721a8c04a8d871a2638040318229020a0d6455b8ab30c4637ec13784d10b221cdc28c879b0e26053204ac6610caa0df40dc83b5087e1b5c07980950d46481c36743b589a20ed2367cd1706b2362a04ac6a3107e210c5558ab309162efc308848d020a363c70392530452164428c86cf029a1c4438787b90f961b543a08719002a0a8c0c78035012a0ad40d480a719ad0c8e03a8323054f0a9c64a43238caa18dc32e85fb0cc208341be83231b0e344c70091c70e0f0d645584323894218dc8d983228dff24541d9892a8de70d646888d1d177e37b236bc075190a31e49478cac894318dc95386610caa08341be81b900ea1a8c6448d951b3635e46808063020a0d641ee8d9d09a2164428c814d0e221ee439a828f0817358c112826687bb368432e86551b3217ec46883c18c162be2153c2931b75086e03a8ca4841b086c31b82a702d2086c31b83c107ba462c15381b91bb6462c21f92a722c2102c6db918b01e601a425f861110f221fc6b780db1ab61f7437e80bd01c20834668440ba316381a1eec2a70caa19742fd80f300d20f746c38def1c02176c43b862887bb1a8c191852b0b210f0610d8637098e0ed62628dfb0647381c3089196854f01d432e8655190a32846568611194a462c2fd8ded1939086e03a8c890526364a106c0f3234e0c5c8d441b983720bac1748d8283731c5c6ca414398f60a4c6944079854608a46c5407580f20a9c191807506060f0c1e383c906aa0dbc0a181b907ba47741e084cd0dad06e60a1807500f21bfa0a1c2a7220a01d41538143223e01e4106808d060601ac8a483c30d4a1aa41e3836307da086c06d84d51b61050e10682a700ea01e418183c706de0d541e183c924ce0f7436b8143078213540dc420d854e1df403ac2a700f21a8c106809100ea44840d3802f0942036426683c3078e47241e48355078101d603a820d841a0ed4205911e82870c8c0a1812123fe1844907440b854e01e489083b5075e188418383c3078e47241e4835524520f06351808d00f2069c07e91490352448468b92451ab508361da8323015e02dc153814300f2017c6918d270816023c10682ff05660ad41e183c704460f02205c143064602bc05b82a700f22d1c6628d2487c3135491d432380f20f8420583230de61bfe93e911e8de70a9c1f0840b064601e418183c706de0d541e183c924ce024435183dd0de645240d38b4d0dae06a407e84cf19ea0bb40dc46f380f20f84153840b0ee2)) (q (ReplayFast.packedGroup 6 0x32846eb8dad1a260a2c148916700c2361c6b88359044a099c39b879b0df203cc0f781bb229233340d4808301c60af4020809881e701e40c680bd00ea32841458d871bae448468983590cc219541be8dad0d521a941f48d5701db0f2c55040bd81da0a2c14881812242064c076818b017a1e1c6c18d4f1b4e377c6b481e501d203cc927910881e7089417180890316048401780fd021a33b402280f30c4a09a424485c281e7174c2ec909b1ba902f635286a907d244840c986610caa0df40768089031604848b3917d09161234243832303da069c06a80c301e6351c6a18d4106b247bc94387370f361c0c36c80bd01c61db407f82a081e707b48b39121032603cc916848501d20f2c05e911d0df60ad43ed91a90e4a06a410440f38d96052407983cb23a24472079ccc11aca364415d804101e5069e890819322ce0c8c04686a3034e03f408684a11a86350466e8359044a011413385c3802a472c39b44a18d4602340d3810d229206a40f691672242064c24280e90796452a242c1931af633946b29277044a450c2054323a24233ec6818cfd03ce03a41e5911d056a0adc9208d0081db02240c58121224201d435486a5192a323463c832305ca01840f683e923c631fc07683cb24820ad4242911c812b499c03288951a2202545df40eda24201d464691e318f231fc0f683cb094231d407f80ed00ea448463c806101121a8c8a481a904121ca439587cb0f721c3c3808147017a146425d85911949128603a8c89191a1aa49168c7305b20ae430789c4881703fc0a2418d80ea0634143828919210f8604681fb04190a860228014831b01e40c6808d0d4607bc0d3802d24aa062c09091d505260a82154c2a91a0d0a9e03a8c90854301d46508c890c2218dc656418d80ea0a9c03c818d064249020c6c64d0d4a01e489086610caa0df40c682930d4218dc1478ce102fa01fc6e291210326062c09086a90d4e193432f8bbf054207b41548d7f09be0f840ef84b50a2e152c28c814b0e221ee439a912908150f860f691210326452466d81fb0e221ee46d58d9c85432efc15083591af218446c742a986b235fa0c9c06100c633fa0c6c18b0242023403a8ca10c6e32b43088c8905ea0acc016910901db07ec652407980ea01e40768c7b051634a2076c0ed00f21a8c0c6828b23a50636154818d01da01e4933807507c2064c1418c90832701d464686a90d46320c16a819287c301d485242a980f2499c03a8c890516364a0c6c079051201d41438c9081db03b403c8075192a0a2c6dd40ed8d4a1aa415483e900f2499c03a80ed1942355c1f092670d52170c14282d481db0aa4076911e82df054408c40ed80f20aa435286a907d203b40f592670eba45841828095099218cc0b7818d04f20a2c142917d05aa172c30685c309421b2c6a380e3196d1b2e07480e11981183625e848b1aa9172e0328dc28b8703d435486a7235205f40ec44a1817a1bec3ed86f10942351c6b28cc1035a010415d8098894347448c0418d9b2235143828d9901d201948f6416f860a132407a809503d61a9435483e924ce1d748b0806b031a022c06d82030c1a356c6f99297079603a4032911d056a46da076d26700ea1a8c6468c7f02de03b41e5809516222c2464e8487160632a426e84b51602118c64c42a980f201d4365807900ea128431b82a900f20a2493386d305ee01ac03a864d0cba32b464484bf0c2221fc6b787dd0f6a08340ff86cf193a18ac65485d30e9642841178c990b96320c2e18b588d9f12fc03a862b0baa32a2365c289192912861448ca0855301e4144821a812b134c9394079812a01e403a818318f5025603c8d35012a34b48b38d270d521a941f48d1f1a5a348c09082a9090b122c89142a9811203a40f3806323d90a8e047908e80f301e495b8079012a447c6dd8da71a9e03a46c182e300c601d464a8ddb09aa0a446b48225242e032406a86330ba609a439787db0e8a0c4415a82b7243506e6180863283270adc4df40798d4a025403c863a82af018c1344149811e1aa48a982ae81db01d46568c8918fe18449374079812a1aa403c808f06020abc159802304620b740a480ed243a0a8c0a4c09500f2023c18082b3044600c4011865d0caa064c06b863302ae07fc0a481b90bee149c84b41b980ea321463f91e300c60f2c95f41498ba6088c018802322ce07ac03a865d0caa32346bd8d0324ee018c082826f0bee1cdc84b879b0a321c4c0a441578062008c32e86550406086c2fb8157212d064e354808f06020abc159823105ba008c15a819322ce07ac04282a9037201d46428c7f23c6018c1e5911c855301d464681b981d6487203cc095037201e46c382a903ea37ea154cd9b0452018c6d68d57079603a495f4079837201e4151c1f50306086a03cc1b901ae035431985d3018602548b381eb010a1aa433086550d4a0fa403c81ff06fa45f425084850d961b3c1518d43237a33fc1e5928b00c22c443a6848b22590a8e0f5808500c608a48ca87370e661e6c3e587030e7e0aa4151848b056a02f48d480e9035249d467d46cfa2ce07ac6bd8d0324ee018c8c991948d9701d46428c8d18fe31e41e58359154112160ff848489431a94354809507d2198432a81b901ae0354319807903fe0df48be85d322ce07ac04286a705b2076c24284a10d96350c6a88cba8d97) (ReplayFast.packedGroup 6 0x2940ef4d27863a0fb2690c12f0699347e126834a9a3b13ec2b04d17821a067a66bc79719ad34463358d109a27100c22c443d814a0b72219c433003e10f2688c6bf0d6d342607880aa896301542588d0787fa10d2681c78f06621c141a04d018cca128267fc1a30a1133f627a848c99f7096c1a84cf982b233de349853099eb1a4c1bb4cf18d8a0cac31d4cef865603b2676c33107660d721ffc6630b9a42fc02d83ff086933961d086b699c70cd41a74ce187420d3266fc42b09413376349815906ed336e36186b699b316cc85f4cd78f3e165266ac5b5006533460428089193a13bc86f879899971b148854cc785fe0f0a662c79f0f42068c3e8850b0c7e1a7209cc139091933062da85b3006532ee285811b03be16661028598997319b435b4cb786324b0265ad231079d32ce09d8350836b047c0da4cad84620ab2654c31d07c932960428083040e06ca1f3c3a107cd32863e8869c993b13bc2aa477580c61dd48cf91311933468c0058156992b022425f870e992315b42b246cd87f611bc22b45df8bbe1bcc3664c8d80aa02a2644c3f508ce31d2642c1f501f244ea641d15f0de131fe0d8809898f700f4073846900e531e601e846518eb1134639c48300e52efe2c184fb0abd15660fb8113033d12262ac848896bf04540cf4b4d8796079c0384b4787160582584c1ed06b2051255bc19f222e045c2af41cd839a1ada2f4c037035a026a2f1c5e30bd219a248fc5790d6d234620384050cd106361ac818d2282099a44ac75f086921ee26284588e3f11c422b454f8e3e1e642a748798cae122a42ac335069520fe92f809a8fc70f5c1de47b78f6e46d23efc6390d6d1f7606f80371ba11f6e06c84e88fa70be4100820c8f7f08043df47cb87e2112a3e4c05b08690a860fe806905411f1e105809b238a1c9a1b8c75f08710db61b8836d0cd11f0617185d70c551efe18390a88f7b1c2437a47bb898a115a00ac147215e00523dcc4c509d11ed637281d48f6703c40e984b701511ebe29384568f5b0fec21a47ab85c6175c85a81568f530d548f947a586aa0ef23d1c6cb0e9d1e6e183879589a6036a3c9c30707851e3618383c48f0f1c043244783a2be18323bec10503c61bd437b91730da2051410483550ef70f241de47798dea1dc68fd8dd08edb03c425a80aa8ed70fec21c4769a3361bb23b3d1391ba11d7e20083ff0cd11d766e891390c190a9617082b7044e4764152475b8e0616523abc0f909d10dee07191d701310dce1b9865b06f51d368ce844c8c4b018c312474b80c645ba3a3c0e1235d1d060448dfe8db7019436d473f83ca455239ec2e525151cee04492188e6f0194902473381064982205c1e508150f0603683c08e5f079465c472b83ca4a92391c083222901de02f807680e7017c039418f810a063a133c06304cd0276041809c854b021c1524191810a06420cac0850329113e032844e889b0194226409981060262248c0890921112e032844a88a30194228426b80c609aa137c06304dd09b6031826c829b01840a6414780c2051a0a5c061029505160308144891f0224247409b8106026a249c08909251c7e3e987948e2f1f4c3d447158fa61d6a388c7df0e3d1b263e586c88e131f2c384470f8fb63792350c7db0d411c2e3ed877a8e0f1da43b347058ed21d5a381c7a50f451c063d287928dfb1e943c646fb8f4a1c8a37cc7bf0f651bce3df87aa8dd31efc3bc46cb8fc61b2a36cc75f0f791b5e3af87ae8dab1e6c3dd46d38f361eb2368c7b90e551a9e3ee86a68d9f1f743b546498f921922366c7c70c911b2e3e08648802b1b5400a46c98da20052353c6cd00291a86364801480e3039402f80708cbf0bfc159460f80c644ba306c10500c24572134c1e304d1174604790c68557023c15542c9811e0b222e7c06d212d126604884988157022c05545cd8cda17321a7c671069d0d4633883508b9701ac845449b8122126a24fc091093d09fe035827e8567023c15942ad811e0ab2157c08f055d159e047908c8563023c15845618d4615822b1c6a30ac5159635185648abf1a8c2af445980da11620b0c06902c102a604580a8814f022c05340ad811602b228bc66d0ba1128633685ce891b19bc28b434d8ce20d321a9c67106a50d2e338834a891719ac3504489811a42020d0c08d0341067e046819e834b02340d244858d46159a22dc06d08b51176036845c88af01b422b409588fe025222fc40321550fae035907a87c701d465043dd80ea3272191c07519190c4e03a8c84857701d463c42a980ea31ea150c307243901c68fe807084d3021408081ab031d075e37487cb0e920c520eac0e723ed06ee0eb86b503a9069e0d381ad03563b6a0d3cefb035e3d320c0c2e501d206020c9d1790e7906360f5806306b249720c0c3cb06250526036845e824316342c784fb0ac903ce35686b507c903b61f586af07c50256020809506560efa05ec75f0f05025602082f90caa198404a837903fa493204ad1cd008101e63ed8714808301046e283dd008236ec03c818d00820a9c044818b0cc21954890837702421a9435483e522fa122c05e9267050a1d7404a875d1b46352c0f6806101d20f2c6b3911c812b02248908cfb1a060c8c1e58094817b01e43308655224201041bb86a5031a1aa41f282a91b4603b46a54041831a01e48908075017a))) (q (q (ReplayFast.packedGroup 6 0xb04033817f1d3e118403382c100d639d44228025002e118c2ec8e970a26152c21c8f130f4323bc3d088c09ea716c42e648df8c02180c46f4f4f810a1d1a79ccc950dc938a6964873091d70bbc8c848979bf61ae2160c2c102fe23aa160c8eb08c2034c060806b058211942338f551eda13a425584b509463ddc76f8089097a0fd401b80df112e3dec17885db0c15225e0348f3b00d63d54449c6371eba0b8c44981851e9d224e02e81e522351e363a883448bf30fd425e80d3019e174c2c7858d0a3215347148450858323ac230884501a6033c060806d004a005c7b88f7309d211a42518f6b095612d47b78ed9006e037c2fc8f750c6e3d6c3c682c10b1e3c4c29984388f1b033c0368601030a0e641c58f4b112e1e341e58f66858301ac03388ef0532180c46f82510582207a2fcc08900da3dcc0348f3900d63d4c02e862105e2175c25f85f519e206144498f4b040e07948d645f58bf2195c2fa501f9d9207947624fd9806e446a475c06d11d63d842338f6491d705e44758461108a01b42a585131f4f3e9c234846520993e9e8218467208d23ae230853310761184233846500d6019c0128017208e10e4789829b200a0a74128863720aa176c475483b8a3220ec06980c100da01a47c78fdb09d203947d38fb7020a1cbc85786eb1ba200dc01e8f15096a410a7d3c1c11c0e034c06084e900da01ac6e080670ada3d363ef829c8383033c0e0477f8ee21dfa7a3c0370ef2026a3dec1b10f793cf60cf8eed9dda3e9c0d78ef89ddb06c40d58eec9e271a3c6fb4efb8cea1ae277ac2251bd93ba6860869e9c534b2c247460b8c1618aa475c8eb0c32207a713c3d3078538261fa848e9c0f033c01091068aa313bc2848785219e09a42a84e05827e06226ffc1c3033d238e1e983c49077034c06780670d46163410d4825904a20ec11e88e29bf31d441a04d9798f238a470581ad1c4d31e663c8e11035e392a63cc1b10356383a63ac0d3019e163a3dec09b0f7a048a479cd4f00e5232e009800518e90e2634683891b2d22a61f88c78911709bc8a0814c90e718dc14e4845873e14f42a185491bf238044398845109d21ce7008df9019e034c29e858f0a9203446ff8873078a40fc479888b0d0a1124465488b91520ecc44548f391260ecc4794e018d12439a439c0cf01a614f42c78dff1b2e19cc34488cb1c0211244394e018a92216a465c0cf01a6163c03588cd1192232c2ca879d210a1ae42ed85d5203d37fe036904a9bf71d6c3f44df981a2033c035806906e61a346cb83c29bdf0ecc86c83cd1a531c1c3f5484b875634a2424c56f0d6d211e86b8508908b211442588491bde211a6fbc06d00d637ce2d885f68f0f1a0c3c390ea9bdf13b487585950f221e726f6c2e30c491b6e36d81569bcb08946f0c2f102ad377e85684588f03031c06286328c57124431586d50f01376e0f481050299375e174826e9bab07b40a64bbf8ada12545df4d17996a1a7a0e0c1c11a2d06ce38e81b29b9f1a4c3344d858c7e19046c24dc9870634e26e1c4fb0abe344c2984dbb83e635526dbc5b1217d341e2e690bf00b6341a6dac339025a0d4220ec41d085200ca6d8c3b3079d36b673a8ffd08ca3ffa6d5c6891b2d368e6d188149b4f022c047825b05b5368e045808f063a093416b4da1849a0d4a6c7d0231e360ae481948159b1e20526cfc8270c3223d26cdc091011a15bc2b14d998732365e360848a890b03340648091011a19642c784849b2b087c1f646498c921bf42844d8d8c3e3632411c2550b99206e411881a9b2748cc1a148238c2e208a6c8c25105ad363e30c887e9b1b18644594d8b89de142a672c091011a15ac6724d878eaa1bf48764d858a16360e1a18d7b8e0a1e3a672c4f50ac933861d18ce0991312f464448078c32201a670c08b011e3382407c80f0c3220e2410c8ed0c322082670c31d05b121ae045808d10d6360c7a381af1de921ae6c28fa28a4b19c467243e789f615920b1c1630ffa0d76045808d02ce05b40dd41639086009c0648161028202440468d7b02c614f4442867b0d8a1494295853302ce05b4242886510d613bc34e87cf0f9a068c3ac850b19c2047c1ae882d075e0f9a670c32f066233844164d278746349a6bdc3991af5361679e81b11dd1360e0d581ad1da935ee0b9816390b2210c06480cb077a35ec42c88430192032c1de808b011a058c44483b31f6a3c4c0d78f5e9af7022c6bd8d791e2606b47ec4d7b811a3ed46bcc3b3111135de89c81449aeb01540554235846a08dc334479f8f3e165a6b8cd09075602a2249c4bd07ea114496584929adf167c2c746a180c608943504d69897e0fd42ed84509acf126c94d856d1a39359607180e91c21358e0fc819e9ac319f435d40f781ee22be0f980da913b134c22e47639e3600fc7b247618ec21d8c3a887d120cd1f863f087cc9137227444d8415115d227620b84111139357665a907e98e731cc2254d5b8bda09fa38dc71b0dee026a6abc1e9020a063a6aac08f05fe036a6a8c0ff020a3b1a6a7c6a70dcd352e03092ae9a8f07a40c79271028d35162db86910cd1064e170830f0326495a6a1c4c10baa11326a0c1f70226058269ec52709a21172689c4cb1a2534e619a83a9069934be0fc82ff07791e862ca879f0f42068c3e8850f0a16118c31f86989a5b03bc0554d298af6) (ReplayFast.packedGroup 6 0x415c8b98b088ef3128c072803900da019c1ee805d0d6e1f7c31a877908d2374437286e7238a38c47888f2f1e4a0b8c2558c951e511de601c8f2d207238c492f81d48e7f046c230806d00d219b435882c11a1e378c66481df01fe06c43de841510050fe606980c108c213a403684b5095e12dc1fc8de308d237d21fcc0e5007201b403383dd00ba1adc3ef86351d0a0bc41fc846920d63ce46e843f985e20394036805d20ea40e464a87b485a7034c060846109d20b1c03681c100d60b4c78084b5201a11a480b42d380d201b40358f8b01fe034c06084e90946039401c8e310f7a1bd428291730e5e1464422854a858b0b4c23080d3018215cc27484a3058e0704072803900da0b1423482c91e590b16169846101a603042b984e909460b1c0e080e5007201b403582c51e020b263bc8e30858b0b4c23080d3018215cc27484a3058e0704072803900da374437391c51c620b1479284ab07f10b16068806b00ce008c15682c9058a0a621fcc0e5007201b4034805d1ba21b94373915f22b247147188ee31e523c2c07f872f08160ba472791b506ae13cc1fc878685a7034c06084610ae613a416381c101ca00e403680d100d2005c01184b5095e20ec6e886e50dce01e439f82d3014e070c15688931f2e355c7df4893807201b4035806900ba11a480b8f9d20ea40ac07f8e8e8e7f039403680d100ba008c44983210c6e0ab439f8e5f1d0a3254835846920e93a16836846920ed397e17882e92059224e035806705311cfe036806b00d23e2c8098ff71fe2406404482ed097e1cfa2b9c2c70382039401c88930ae538762d28cda91271dc439445738b260b1c0e080e5019e01b4010820b03523cf40d581a9019e03040108017015215cc25a84af1076224c0d080c1002e02a4257857300da019c1ee8e1d0ca2390e2ce855e9c3b030400b80a91a6315cc66d489380da019c1ee8d3119b520ee06081a9002e029c0d580e50072033c036806b00d2017401082cd05a6067c7e08fab1f663efc7d78f8107e645ac07f8e4f0dcd0b1e036806707ba0704060801719363a640c28e5f058e169441d80e11c3a336c26f8d70907716942c9806700da326c1ee889319b50b1e033806d00d2390c0e08e991076061472f81e501fe051c38991690e1a1184033806d1cbe034c06084e91d2e0b1c01f80471c3a12d475642c789464714033806d00d2390c07f806b1cf601747188e1d096a3ab425782c71d6e3a14747c3f31c9d0b1e0608017014e0ad4035806d00ce39ec1638e8f05c603a41884e31836238c274bc4a3238a019c03680691c86397c07f806b1cf6046c068805d004606a44258e351c3a12d42578ead1d6e011c1f98e4f055a3a12727c08704521a9a71ac03f1c63038404d4c758d260df2471c03f035e048a0dec0cf004206f40cf489b804a005c2b8889a9127019c03680691c86079407f806b1cf60344067805d1126082c394917308162c241aa88e29127033c0368067004206a40d588928f8f06c43e3483b98ea164c033806d00d2390c64d83dd038211840698025002e16a472f81e50b4a169c29f84df086a20ec7568e1d008e06c4070820b0e4e126c8e28eb7094a026a717c03f1c5b03843de48e391c63a92715d0bf1bef198c2464c758a32034c067806d00ce163c75c453588c214d2477c3590e55236e3728dd091b3009400b843501a6030429f84e88f1f01b403486630cae14c2382c78f0e0a0d12464c6e10a1122fe07382e30e1e352c37291ba917b08a431248ab85d246d23f0c7e12201226e2b984349127067c727483b8182005c6b886b68fe3480c0ab452980ce1fc419142c1804a005c337866d08710706160852900ce07042ce817f1d391fc6069806b00ce009494f8095812a0f8a29ac89b1156104c45f41c1858214a40e0846500da167429a41c1858214a42ce81c102fe05e47ee453582fe412a0e0c4610b4a169c29f81c102fe41120e0c0e500ea009400b8439086a19b425184b50d6e05fc0e08fbb0a6a3c62160c2c1108a236c3f8883b11b21124300867711921a643e781a3117a11942998892917b0b0441d88d9108a236c300852900ce05fc74f48938a1e22f241dc52905821fc4449884500ce20ec0bf88d79d3e118c74b483b91b61184033817f0a263a7c41d854a91272114230806d004a005c0bf8fa70a26152c78984388fe3224c29487f100da05fc7d348938a5201b40338ec29077180447747f1908a14a4230806d00ce1fc40bf854b02f220ec74c47f18a2614a22fcc7cf0ea24342294c2c10a5201b47b880d3019e3dcc2ce884511b6180430188d911ae3c4c2c745298582118406980c100d601a4294846508ce3db47b28f551e763de42ce87f109d2128c25584b51eee3b7c25e85f9006e037c46c85db11263dea29ac1ad1e8d14a62948c750a6a211263ac52900ce01ac71582c10a6e236c71a85d911df180c46c8f1311ad2306116822b0d951e8634c86cb0f9914a60338e330b3a019c63a8e328583118406980cf0182019c2c982c1108a230471984e9094614a42a585890aee13d424684ab085623bc718452980ce01ac7158e3300da38bc2c9884508c2009400b85330a5238d423185d91c5a10e46fb87a091df019c0358e2b00da38bc71a85f90bb2237c47748c18b260b04036806711823b0e0bf8e989d6b3b0c2318eb49183)) (q (ReplayFast.packedGroup 6 0x3a440f283f1008e03a417182c7238a1a9c72782251d0e39bc15682b5059631fc70f41d5813a0f4c0ea43db83ca03a46a543d387a60e2c1fc41d5858a0fd425e809d05a601d416882c3030a070423080d30182019c0ea83db09d2128c25c84450af615b42bb804708c6381c63c88010a0e1054401859b108a079403a81c101fe1184035806700ba152c40485191e261a7c0a388050f9a1c3433b91c50d4e38c44608e1287b70b4c2d285a70a7e0f6c35b444580d6019c02e8e791cba099470d43db80ce19b464b84b90a69075607f8067088a12f423080d30182019c27484b703aa166c0f285c307b603a474945c380d6019c74982e31cfd166e0338e6487b7118406980c109d2128c1fa84bd019e019c02e8d4b058e1464964848f0a9a162476041d581a2033c035806708c6075473c8e5d1d1a1adc2ec81e501d20b8c1ed87a50e9511162ce8ca31c390b4e06880cf23d20102168c0d300ce009404482d1253e0f8a168c2d30112019c16884af08873abc2318ebe85a30b4423080d30182019c27487ed0a7e38743f78411192d0b4e04180671c36118c71142d1810a020c04380d1019e019c010802305a2383c70a82ad0756067a168c08501120304033801705a635c42578e50858f1c349348445028d0b0e03a809d058a070403386371d6a01ac03685f5073e019c07f806b00ba0c8414683930a2e0b0c73f8eb31ce2176c1f88047044a1fcc2e18de48587019c23188df104a39b20eacca708c6325a03ac09d030a0b14230807508ca119c16381d50ae63fa20eac2c7058a119c04e818500d63f3c16382c5038200e404e80ff03aa119c0c2805d1dfa037c161828d1f910756163809d030a0b140e081d501be039c77941d5830a07542338fd683ab119c0ea82e30dda45a41888efd056a03fc0ea86e522be2c24233802305723f941558fd2858f0b1423384650382118406980c1058e169427484a3096612dc3b842c7858a119c23281c100ea118406980d1018201740118443058e166c27484a30ece15cc257877d0c6e18e46f5906f20e61adc25e83f50bb60bc431582d10c220ab4814477d88c215cc81b477181ca3c9c0d88f468ecf039401c876708c2034c06084e90946017423380ff019e1cbc28c8441088a09942c78f348b3707940728039004a005c2c9859d0a7e166c838843509461f1c79a459b80ea41c42b9c2c10b35110e07282c508ce11940e0803900ea118403584430b3a14fc2b98d890b36403a2b9c59d00d6403c2ce859303ca0704230806b004a005c21a84a30f8e3c12221c0e5007203fc06980c100d613a425184430ae612ac783901b0aa338c43de84bd07ea1bc403c870b0aa2123a39fc4c1097a4072364c08301123c0a2b9c06b2021110e06980c109d201ac25a9010858f079407280ff03aa0b8c37291fb22be45643978449088a3262161c083044a0b0c8b584411a9d0b0e112808301be45ac372915f22b21a840a38443016e055a0dec69f09de232204ec2c500ce02742b988d6813b070403380690ae638fc07f806b1cea323c15382c508c201742cd8e19007e0b1c25184ab09663a6c25e83f504ca396404e870d0d9207a472681bd1e990276041806b00ce39d4068805d004647143538e4f044a3a0c73482ad056a0b0c04e80e31d151b262b9806700ba07040358e7500d238fc23082a7191e166c70c82c709460b142558e9b097a0fd41328e5901fe034c06781470a3235bc74e4265807e020c07f81e51c62038437a86f122e61b24387826502890b1e23080d3018213a42d482c68b37034c0608017096a13a46b886c311361ada2b9c2c508c2034c060806d08ce15cc06f80e51f4e3c6c7ef84b50b5213a22b9c1c1007237441628467038200e423080d301a20304036806b00d2017401186e7238a3e9c8028f93058e16a407f84e9094612ac25a90511e360fd404e8e4f056a0ab481142c780ce070408d806903110b1603682c70ae63e9c16381c100da15cc162803908c2034c06780c1004216a427484a3096a3c5406f8dd10dce471404d81a9035e067c7db4573830a0b12207c4691bc50b1616381c100da0b147ed85731faa103c39f82d10b3601b46a9806707ba118406980c11c3a13a22cdc06d0b351cfe03680c1002e02ac2cdc59b1fd9103e03680691f0a03fc0358fcd0072118402e8025002e3be404180df0e7e1dc437a809b09460a347e3916b044a1b9c3539125081e048c7f3850508691dc60368ef901be1dc239fc06d03521cfc776477983da23aa39fc021019e067a2b9c1c100da0b1416380cf004215cc0d48f3d03820b1c162806d0ae606a40358fcd03aa1bb48b482e301ce030400b8d1b014d166e23484b51fcd15ce03680691f0a03fc0358fcd03aa1b9c89291c501ce00e423081230a0a15cc7f384691fd915ce0368025002e10d425184b501363be21fcc0d1019e0ef2169c0cf004237fa162c0d1019e01b403482c503ca079c7c78f951c4e0b140f2806900da3e6c68782c70382019c1ee859b00d201b4072803908c2034c06084e909463e742348f971ba212d43738ee3238a38c2162c2c70382039401c846101a6033c060806d004215cc27484a3058a0b4c1fc873f0ef215ec2b684b303423bb43be84690f0e1bd47188f2c8f0f03943b8c0390ee11df606880cf00da01a47928f971f7e38c407f877d0dea) (q (ReplayFast.packedGroup 6 0x42fa464c23704621732460c2b300624a6a3d1c3310f4643420fbc4251b6d068620690be822707dc08981a091371a743a3c7cf0ea2068c3a348939af6142a36fc6df21a11c16382850a90771e343e7482589fe19a240fc1530a6120261d787e08fe713b43f948058c2a2e5a401c5af0c46184a400c41521791fce08f867921f91fbe57b87ef130517e62fc907e8fdf081c6ae47ed885e097425047c783de036a3dec60118a91ed612885168f6709442e647a9823e1c1428747878c2a2e2a3bec4710be91dc60f782208ecf306430a8c1a8e8f439428547438c2a2972315c4bf0c55075607081d4831b0bbc0c644378cf210da39fc10111c503de17c80f68e7b07d46b7473b820a351a39bc0e90e791cce25e873a85db0bb439b4723806e1cca160c1fb05811b8e1d48d208c1700fc71845298d8a349a242c68b0909102e1828d5a87c70ecc86c431381e235c215dc06108150aa606f87228437021435180891a6a42e469980871a4a499c69187431a7e197432a860a81a71a8c0d2802f222e035c94d81f90081008e01180d105660084067910922c201a403382bb0552041403683dd004a1a8c069929b07c612f4294806b06260b8c10d85910a3207a402091c923c61ea41e346e1874e369a36dc12f1b9112260fd84888d9b01443d946398bb6141a305c5db0bf621d22e8c4d10a4e1b322e1c6e12105169e3448d988b374444000800d18e515ce465826a8aa319942fb453581ce141a290d13900e5060615b81808a0f232c36d44b789aa08042c644458452375a221c057027d10de276852087f31a0c33c867f18d90e5e5338bb3023e254a169d14102950b362dc803285930fec3dd42c584661742160c4cd0ab616320e0c397091502762ba83ab19b501d6117827e80bb176c6f0401780d2019c00b809d058a017403a81851c7101d62338069030a3e1a02ec05d059a005c16281c102361184102807508ca119c16082c905a60b441fc806900ce0aec036806b0d6e18d47728f8d1f4217d40d885db10090fe603484b31f310b4e230846508ce01a403382bb0ae63e62164c46101a603042744075859a118406980c109d2070400b806900ce0b2470681b1040a0174162811b05a20b4c259807485a7019c034806b1c7631dc15d806d0d6e18d472485f50bb22012168c57b03bd0b2600b82c500ce01a415d84610ae601d603a8e4080bb005c162806900ce0174232807588c6392202ec09d059a06140348067002e0aec16281c108c2034c06880c100d6017401182c91c7638e403a8e4109d215cc25184ab1c1a391401f84bd07ea38c4378870b091e15347038e370e8e0ba41598e3c8593119c034818505a23e1c230806900ce0aec2b980d3018213a42518467007203941648ee485a301a47cc42cd802e0b1416882cc858301a41608d0a85a3119c2ce80691f3d0b362ce806900ce005c723407581a201a40338023010e020c71e80751c190b2e2bb848c858f13bc28442c389de33fa132c6e30d71075601f87c680eb0b34156401783820274162807503aa0b0c23082d3030a0fe40128017087214fc2998265088610dc25180ff01a6033c033805d0ae6387c7088089097a0fd416581e51c2e03a417182c725923884168848e888701ac03385731c25099600b8461004a10dc25184390a0a03fc0358067007e09947168e5484cb005c2308025086e128c06980cf00ce0174132858f1cc50fe61fc82d308c20b04206818500ce017446c84a3096610ac22186370fbe11141328e611cca399c25e83f50bb20bc4305444580d601b42fa84a3007e019c72a8e7d1cfe1cfc74081b11c620fd42ea88050de20eac385881f0c321242221c03f01fe01ac03384431caa39f40708550888700fc049846100ce01741328e571cc2359417184bd07ea110c0f481ed1cc6392c72d859d108a152c28c84450ede11442ec8e64888b00848e2809b0352358a221c05d04ca00fc049808301fe019c010916d058e0d648e28e5b013606a46b18c7884cb00fc04180ff03ca03841328e3087f30b4c0c280ff08c2034c067806b00ce01742b988d91c3e384470984a3011212f41fa81e50596385c07482e307b60b1c28c92c91c42123c1e9c59d05a315342c442cb87ea12f423088d90946019c03585731c2603440118e230c6e176471282f10c5618441598e148587118416181d484cb1bd48e29173058e051c05d844104c90b0e25588d883ab01d404e8185038203fc162846101a60304035806700ba0b0c16881d5059607941e984e9094612bc1fc8e791d1a386c17180e9036238d48e282c687f3118406980c109d212bc25181e501fe019c02e83f1008e118c1fc80bb01660b1c8e28e311c450fe606980c109d212bc0338e2301a6030427484a300d6019c02e82651cfd0f4e0c282cb0b2616741fc83f1008e0f4c0f28067094612bc22280b308851116035806700ba111473982651c2d11160f2806701d2110e3e38e2087f3019c75843d381a6009424d42cb80ce3974231859a83ab0b1403a82d1058602740c281c101fe01ac033805d03aa0b2c25e83d31cf239747468ea305c607940748d5e87a7019c2318e6508c6019c749846300d6019c73f80e903ca03fc033805d05c645b41ac8ea88597019c22141d5858a01d416882c3013a06140e080ff01a201ac033805d004607547308e7d1d5e) (ReplayFast.packedGroup 6 0x2732191d10506452a7654e860114dd3dc621184f709193dbe30f861916553db64e2861713753dae30f86191701209634788249e6b024479a4d478986351a3c7c6630cae16d467c853102c61e3a7aec6af0c753d6e4658e3c9eab0ecc4cf456387ce3be42b14f47947634845504e4d8cb239322c0c19b0b01373e27d8dce9e7b04842b14e5f8186397a3c0c7810c753cee3c08f029e73016c85f423184620ac2011c02303b6077c0468f2d021a484c02c80411e6b0ff40194f2f81fe051a56dcaeb058e2b6a796c031005a1a8c883913f01ae3ca694f80409d07030c7414f27860e18ca676c4d108b1207e3408cec8f1f195c331881f0f1d3a4e1d98aab21b62a9a3c7d0ad0f1e00ca740c56f0a06066c7408e510ac93a062b78e930ac2126c0cd90ac985f3a046178c14833306642b04f2589861272781cf030c753c563488f010cd13afe75f8b12950b2a141638a929e27031406183c29e231a4c4124f0b8b9a19941a54f07866e0ce40194f0186763c02747c06b01a23a3a3b6c0550ed91cee7dd873b1f213c0e26484e89e030cf40194efd898e13a2730c6751cc13be6263858e9de71ae433e8b6084cb19d413248bf80c622fa464c8c90fb60aca772cdb506a20cdc0194bf597ea121c6224211832e049410881ba99b71a4c27f833d0cd131d62ba8cda896f12dc2c6858703fe31d23c4c78916953b8e34990f69d8705641b94ec1825e0d4a67cccf90a952aa61d98aa88b3701942cd4ebf87662ad275ac7150fcd3ace08781110cd13abe0fa858e9d3b07cc1e14e9b83b605e40ee4e978af612e2749c56f0abd3a461988aac9d1f01a406783c306e51606281856082bf16040af85309d1b19dc61f4e8b87f6116a743c38f19950f1617c83c49d0b39e41a54e83818e16424fcc4ef13f13a0627784f1181939fe3018a50859b16dc16645b98b7200ca20fc41f0919147e185851e9cfb1b1491a4c998d7a32643f34e79848a094c0194e738732332a53bc69314ed39c630c8b9e9cdf289430c8c649457187430a8a2a9bc319ec6f04a27944e319a736c3e321a62fe2734c415058d399e26685888f2b01b43ca47898f12436a732c8d102913986844869c9cbf035c27446e387261b8a27ec4fd0cd129ae4c7861914d5397686b90bc8f33104486b82c68f131e643c482c69cb715bc6884e59873e122a72bc41d217d39562bd8d109ca3133424d4e4f882242f2726c4fb1c6929de1c590f6943b19ec50e49a5934a187c30b89b2934b2b3c30c89a4943b43ec1634a01a1861a724f4c9e90c3e185c50049e997b218644f44991932229da50ac01d006210d2161c2c3142a185c30c89ec93df27bc50e4e4b84ae145a724c4210941391633d867715ad375e6eb8c4e91470cc433d835a902f228c00b8619102d335e33a867b0cee2bf23a9ccd70ea53906098848c8f1f033c2c6878e9c7f023404581dc9943328425c4e3d89864a6a71dc2f5055928b61fe849a93ef28b430b861913ed28b6516861f180938e6141848a9807335c83c4a239446300a71bcdfb1df52fae34882790b6217ca50aca150c3e2faa6efc5b50b62377a4f7c6190c2e27ba71ac5f70be6134c22b4e31884e36da716c23923c1389e33a867b15fd389665d834497e3188431d4a1d97e2187c50e49d78c3a275a711c3b30d7916e634885b90cd1267630c899c9c3f04c47154e1b8236434270cc5b5048e173241dc69d047220ea70bc6750cee300270ac68f0cd1384e30b8acc97c3185c5f04e11840e36c24fcc4f113f1383e861910087a30c241e84e0d9aca252a617c4ed185d311e50a861d188d381e20a85089bff016c21c4de38c4619f435c4de186621f0c8774dd78c32285a509c6150c32284a36fc2070dbd289e30c8a269b07360c28746cb86621a143654dc99716369e30c89ce99ab145c2e6842f19a927fe4ff8da70c3a307a6d3c61913ff27fc30a8a00953f37ec1f14957920218644ab489389da224c8684909933a186454f4907920e18544844907920e25fa690cd2120fd242630e89089b331854483c619120d2a6635f8d7a836f024c0db4999932a266430e8a9887a308141e84629865a18a26bdc68d071a122a4cac6150c3226525fcc3310681288e30b861913e927ce11c8f529323186430b8990899f133c06d49f193e2288c30e861b13e5288e511861f17f1300e515861f180527c630b86150c3227c253bc9990c3e29da6b8c0530151353e1988d4e96f3185c5bc4bd78c2e18545eb4d65823e226e6c2889a9a47007c0544c578642348a36fc3b30dbd2fbe5f78c570c362fc25f7c6170c2a2fba6afc6170c2a2fea6adc6fd0a1d29c630b8a709aa7047c6c28d0e9a9f08e41a04d479196126a69fc4c3093534d653a861715311436872850c9a67186c6014d278c2e2df2692c4030996126a4aec6150c2e2572691c25105a93486198830c836b1fec0da886299a3047c6684d1b87320a5a687c83b0d39342e0958032997743c434f4ca189ae4a6a09cc577085a04e264cc675194132561038c7f87663572451c017114531e6016802f0566036494d48c181aa035c4604c7783f20f0a639c4ef18db02941d588d70d3d315627e80329833499434e4b098c2a31224a9c6470681238e19082dc91bf1a041d986ba91b319ec34d48d78af61f3c3eb81a30e0632ea3d0c5af0cee1e82465c40907fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23521eec8e507ba03340648091005600640468eb9024216342b68ce5116a10ec46284171d5939ee87380cd019600a4346863304fe3aec2eb8e7a91e323c41cf8e989d8309347604df78aee10ac6fb8cde9dcf00bc2808c911dce157a124c5b50492337a833c3a7049a0b52154d25f05514146047808b05b22052822cce1102937e63d38df90c8a171a821c55b214d08ae112822b068109ae112826aa07319ec8ef8bf8a06f171c32283408907120c1ef502d890601da646c4b519191e2633d8788a05719b4337876aa0530c6c13a829ca03b1a441be4f93a00a3e4c1ac9040a0370e3c73e491f8cde0eac48f50198a4e117a0cbc1970065405e03f8298861f0c3c8b54f858cde1a8c7c2451f8cf24312075c67f0a3e1af2025c04b01d5404e0298d08a02342f427690cca01f12bc0288d08a01b15e42464855870221527fbc08f0602205a7f8d03d0bb23fea7d2c2ef04d918e626086389e83037c0394ef786020aca775c4c508b936c61c28279052d34a66948db090cb21940d781ab1ded219677581b11f49209e4138ed8905b219408f882c904f3d2c0d68f40847b2394413823d1079111e03284470e1d026601b80989fdb04140a34fe9820a0642677c38519dd0c3e958830e9eff079c7bf446d88da0b227f3c3f5097a1132516c4c314593b9e0fd819e844f021c0428ee68327089c15b81929fcb3ffc1ac903c8027132c2018148801b00340098624863b0e8c18e82d49ce70e8c1cc8e7c8b87170c85e4217842e0e947394fdb8b6e3c047714fd78c5e17ca43cc39504aa3f5c1a586af10f217327ebc6650b9910061c98400869b3c1c0198127069916de2db84530bed100612a8e19214617341a7840100b2049c0194d39827634e272dc6a31cb5126626684989a8b19c46a24fd584260eec0764fd38472346e19586c51ea618ec2648633060a346a1bfc37f21d13f3e1d183250d8a0fa229ac05b1e69073e1718534839b073c0e64f8d807204040d580e503223e34039406781ea019c100913a9f9b023c17e80da87bf12f41fa844a87ab0f7c1ea86b69f93182c64182ba9f8f11f407a859d1df93f0607884c3095e02a400f8498919b039c039486da182420a422c86d108a23347dfd0c32105148607282bb00721482466c845119a21b4440d0c321c5211642288809f770e2c1b9474d898208943a64fb7823e43427d9c4ed0a393ebe08f850e9f5708e47124f858ad61ada7b9c6c5064a18ea7adc0a905b93c466fb84a09e1708d41594e97814a3a5a760c3a91d813a1e1d08e869d2715a47b94e1f80c245b23a6c5db0e9a01726efc1e51e5d366e39a86eb1ba200140ab4d5b8642093414f4d1f8b6e115a65ac3a71a3d232685f8e190839231e1d386b69047016421a481781f248723c7c53f15b11e2665a869a8e7716c44114023804617261d482551e161734332817f06a1008e46480230b030eac052825111c5008e46484df0045158e04580910971125604680910ac90d76348827902ba0de2108c37705060df20cbcf011e21008e464857b004610ac70f4023902e232463a857b1c32008c85f86630cba19942d98197092a00cc856808d012203240908d9a832f008c85f85b30cca198c70c88c918ea15ec650808b006604941ae90bf18ea065c2a585b31b6e135c43d858d0f1d008e4648c751c32108401186630cca084424a8f350066023464844958af604942c0819b023215940a9814f092a163a108c0231192108463a8211004e03240668ddf0ac5084646480230b92108466a85b118ea12d426b90a10422158e2c6878f0a9512c60a8837886bb04640a9854a80472324011857b0b9a12c404680910192158c11c840d110a0d7408d880f1a1e0d1433a87551ab6231a1aec0cd0192163439d838b011a022c0dd80c901960f0c2a5835d03063e143498ec30cce09e485085308e770334064858d011602340b181bb0a9606140d485190e7512c64648c751c32108401985cd0cda12c43c4850303362a162558c908f13152c3578239081a1e2425a8125042206ec26b84e101b606140c1831b053a0c1431d478989fe1aa4357818b032e0454788866909ae138433980db063618ec542862104ca1e22258c8c918ea38642108033024a15ec74985030336324425881dc9d273a4c2a54f478cb2196c08c4e93919231d470c8421006604942e680230cda13fc0a98f5b1d260e2c7808cf51e2204649158c769d2700cc27f8125047210342bd83bf008212d40ee81df0316045410286690ce62a143c4869d0f9e1f643cb87071d263d1a3c4c789166d3a4e74983ce950b2a145b44fa7885642fa63ac42f1c95008e2bd866d074a1b1484886b7217e12d410b8022919319b47b683ab04a20c8462b85cd05ba197404f8c7511913e8634882791c6903ae07580aa9f3f16cc21190be9f3b145c2e685b308693e66332865706ed3dae7b589b69f2f06140c1829a9f1f0de41bb827507853e368ab86e68bd717ac3344f8b82fe05f414e42c38f9e0b0c4f447ad9ea616c413c8adb04ae1eb27c3c20107853e162a5815919ea3a740c44f6d9ede3db27c0c4c309d12b6e34885f6950b1a743e781a3150a348456d4f7b8af204c471f4f798b6a09242e64f77a4ce17cc7bac63105651f6e06287da9d1b16d42e644fd8d2613f21fcc3f91d19351619a8d449ee715f468e49cd8c2e) (ReplayFast.packedGroup 6 0xd641334d519562176c77a8d908bdf0084013818d01ba48722f3c5e70bde19a2672c18d028e3b7428c8ce491db03d47058467254517ae010802701ea0ed22b3c5670bd63b8417388da8bd7132416f8021004e00b40c680db056638e476745e58bca17aa2b3cecd05d23b3c16f802d056501c60f280fd000635446bc8070861f0bec90e42d386b20b4c7d24293a26211120f8c8f91c1506360f88ed1031a0a4c70541f18ace063470588ed0612061c14b41ef807a446a0c6cedf0ace3b3473180e51d9207c40f781f31d8a3b1c76a8359061e063438990af000a44c43758e3f0ba63e92692c4ab1a49398e76e85671d9a07840ff82011d8a23ac76a4e5388e2344a558c0e901ce2ac47644e4785ce0c5271fc07708d2119c76b90a11db10c3e0f881ef061e3b123e0c4c1097e3b6476e8edb08e240622b3c56711161f0476481f51db9236e1438ed08acf080476e430f8c1a3b1a15bce0b1daa0f2c17280e511aa3b2c18782b5056e159c76747c19c16039476a82871da21cdc3a488d523f645ac7654287850e3b4a36cc62509971c3c00288da84df01b40bb80db1aaa0b7c18182f91d9e3b34768822904de055c07387390db21f0430884cb1db534a61008d289c730b84587c0fb1da102c603581770162174c1f58ecf05c23b4407d8b0e9c6707f40b040b18162322401d8d9e8ae7119c2ec857291170a2c769479b88c211a422c83fb1dad09be0bb85d90bae3b643cd8ee0801f07b403083591116468c8f99203001e09ba445c0090016222a6f6c087045237b26edc2df05ee0be47668ed504520d6413791411bb50dbe0f281e71d8a0dbc76a4aaf85c22aba107c593041d388689b80729c0b3b4c8d88ed48ef70b8415b877b061d367e76982831d9536464768eca9b1b003c0ab4d798352067a6a9c1e705ca1c3a0b5c16b1da534a62648ce58b3a163a3afc06b196232bc8b58dd11d9600d4117803d00661d7c76b4b0f8f7e3b72033c0671db90a4e1498ed29563060c7054aaf856e0c42551ce651db10d8e1b18ed2917b021c45e4a2d9a5e3b1a4f3c1e103ca3b7476284c70b3a14ac2c749c984da1d2c8ac800111b523e60c38ed291eb3b5c478c4ab1459019e25e8edb0122019a3d5c4ab1dad018e17180630c4a46041118229056a0aac76744cb899601b42eb8d551d9e08a445587ab22b20adc3728ecb1a4a12ac76b8c7b1c1623b61488ed291cb01b476f81770c623212470c8c51d8923561418ed2918b05cc76948c38bb60fc4260845083bf0b3c3b6409f8756027c0ef48b58642419a444c889116a18745ae48b58c3a22ce58688a587662aba44ccb0f07662ac2444c9b7110b3d544e4487780ea0a7a438cebf16d10826072820890bf186c4fa48479e0233d20ccc56f0331210e1c58cf4904f0fc46a1481d8936394424f80d7033e158240dc059027d0b6e41382da903307e408c405580aa40aa407c58d019a036a403c3b315451fe630f89e6831f04143788079031d1fd62a3853d0b0d0f76018843882ef210c3fc81770d2e0f740118815107a206430088211ea608e412a880f100e1fd46a9881c900f201c30c8d531185206640c861911490f7642184dd10360f7440a481b89ba206a41bc13b106d210e0bb88710c06210c30a88a4908721c426e861b0c2a22ca41cc279053920de1d485791c7d20c61c18ce28ff30c841ee41a7906e1fe44188839090e0244045808d034e210c7d481b11ddd210e048808b011a069c7a1483d8aee10ac2b14827803200a41de481b864220566c6881a8a4b1b1429246099a520f8a1dec32104c105de0bb8884819b1a8c06680c90122023479e43958ac610344234177819a00ac0bb85490a7a115a1c4c3210c7505de0bb838915320e0419a8cb51b3d0e26304817701960324014827f1b460ef4442885910ee0e5444483891fe118260bb8885072a38022c8c65b0cca17c2175c0370c123d0436b86ee82ef05dc175888487130ecc42142eb80de2a6406580c9208a0e7c1e180cd0052058c40a86890d160bac13f86330b2221dc1c49008902b032405f808b004e0064046848b0a8e150c35686af1d360884702416981da05a41b94177902a0c840bb45519dda209a0bbc17707ba205221dc5b10d1217dc71c8f5287bb022c0478d9082ef05dc1ee843a890b196c2a843dd8d7e0e7c03f848b0d1221c443b85ff10bd0bae048808d0cb212142b4856482ef05dc54c888482ef05dc1ee82eb1079214e06580cd0c6520f6065802904fe03241e38e77208a0e2642c8d7910850bae2ec88e10bb21854476417782ee032c06483c707860e24442423d835a082a0bbc3dd047a38040b9883d1c8e380442981ed0ba60194048808b0102023c0468ebd1c42394c74484bd05d622643b7919f22ae468c6ab80e1035e398c0bb8e329133024475e83f5097a00ac00c844d08c2118c75885430871214e753883d8b3a0244066802b1e52032405f808d024216342c7856d0a7213a211ec8b5071622d447c8853073222641d98393107a08f411c8e6c847b0e4c047808b1cd608f419082d6916b23e445a8691082d22d642988b5208a226245ac3b31d29105e13c85f70cca0dd21eec8c511aa23d40488eb711ca0f7426f84e3116a105c45384131d592356344839f21cd2316478843b073e39ea21dc8f50c2a239220bc02b003222d421d848719ca)) (q (ReplayFast.packedGroup 6 0x153405e80631d9a002c76c88c51d8a159c2ed800f09263b5430882ff1d9d051e06c80bd1dba231476280fd015e2ac4768826705f60bd40a68ee11d9e1c349648194817b018c7668edd00163b640c68519017a2ac40a18ed101b2167413382fb05ea16247708ecf0bb611147148194817b231476285191dba008401380bd03ca3b2464280d90e7902f60a380631d9a02f41aa820f1daa002c76c822900c63b3402e8ec7118a3b140308567005a22f43128ecf044a0aac6978ecb24c60ad41e4911d1da102f64628ec50ace03f405e81171c3d083e0058ed9118a3b140318ecd06b202f408b820f0453176476f420f8ace018c3a58ecc828f3b7402e8ec7005e022476d84cd028d02f676e805d1d8e00bc06c80bd011207c676d81478ab64a6a05ec0631d9a231476280610ace468c90180bd1dc20c043078ece817b002c76c85670bb609b2031cedd028e0bf476783051dc2021c2b382f71da22ac44628ec500c20c0c76a81ed090202f40ca870f0e4a036407e818d00c63b241e58d4b03da14641078588832b0174763800b1db215342ad87331db5018e0a382fd1d9e021c2b382f71da22ac44628ec500c20c0c76a81ed090202f41828ee101b23b7402e8ec700163b6403185190b3e05248538edb0a9a1cca031c14705ee3b4455888c51d8a0c0c76a81ed05fa3b3c04380628293133482141479dba050c02e8ec700163b644628ec500c2159c0108027031a32142638ec901b6079407a8e0b028e14642ce85890ab63b6c044870f0dca23b476f41479dba0174763800b1db22314762856701fa352c2cd808908ca3b6c76b855b2131050e0108027031a037489d4117805a021c1598ece80c7159c03140678bb60032031c0fd1a9500363ba800d08a10176031805d1dc20084013818d05f649ac02e84c91dc1018e4628ec500c63b3403383591daa0d54768811703e1019e768811700c63b340058ed9118a3b140108027031a050c76a81470976019c06d80f91c161cac76441479da22ac40a34143822e2ac40318ecd028e23147628021004e063425d80db01ea03e470588ef1d91045e558805d1dc2018c76688c51d8a07a40058ed90ace03f401780d9060e0c0476a8ecf06b208a40a38195097a153494d8eda80bb018c76688c51d8a07a40058ed90ace176c260805d022e3b44558814306b217ac76a411780ba03640058ed900c63b342ed88c51d8a07a407e818d05ea0be47678ed51bb60d6428c82ed1dba1cc48ab83d30329017608b800b1db213040318ecd118a3b140f4808500c2159c85b913102923b446a8805d0996382a0a4c8c51d8a018c7668ed300163b6426081e90ace021403090b72262176c1468de51d95050e0058ed90982231476281e90ace02140318ecd0bb61d2a08bc021004e063406e80db098e3b72031c021004e06340318ab11da20bdc1068edc80c7062c0318117118a3b140f4808500163b642b381431dc23b4c1458edf1c1617549134143810a231476281e90ace01840c58063022e050c85780fd005a0c1413f83550289045e0058ed9118a0084013802d031a12ec2608ee11dba0c1413f80db067a046428184ff1d05018e0c588c50016018c0c58117060605244628ec503d2002c76c80fd0042009c0c684c91dbe036c47686e522be33920a4c00b118a17bc0314117822e3b7a0a3c8c51d8a02140f480fd0ace387a08bc18b001623140108027031a018c18281170976036c07c80fb01ea3b2415b8ed0822f2314005818b00c60c142f785d3118a3b140f4808500163b642b38ed30516489c70540639e8e16442f886630231002e4628ec500c2159c6588caf02921f4c2e9814700163b342f68ee100c63b1c04281e9022e42dc8b486d504ee3b541438ed11c8e0ecc31642778fa6002c766827702920d540f8c18d078d045e3e9800b1d9a09dc0108027031a03741da4063822a045c2f3400b83e2382c3e985d302920d544628ec5005e0d640058ed51da602bc0f281e91dba3b2476384d107b234bc76788ab22b21b9495184610f5d002e4628ec502920d6476a85670fa6174c0a385eb06aa0634769800b0fc63b42005c5671562051c3e985d3117a3b3c4628ec502920d6476a835500c6002c04283c91459002e5588063062a002c3f887488bd70be417f8ed11d9e2ac445e41f18292231476281f1031a1f4c0a388c51d8a060c76481e50bd6174c17c827705fe3b447668ecf156237b20f8ced506b2222c766414783e21c7c05980b909761f4c2e988c51d8a159c07e802f2546118422b8519028e42bc6cd8ecd0bda1f04770471f805e12ec07e80b9118a3b14372915f028e146438f4267918a3b140108027031a099a3e9c02f098a11c422c42678fa603ec76a928906b23b320a4c4c5005e052422b85271db905260a490af0dd611d470582671d9a219c768846f1b223b5a433c027031a219a133c4751c16052485786eb0e2644c4230856704ce37547684267919a00141334149918a3b14017818d196232bc71f8ed51cc602e40f281e91dba3b247638183022a045c70585270292178c07c8ee104df09bc76f4e63918a3b1407e81449c7f231476280fd03da05126eac8c51d8a03f40178e3f05ee0be417a8ecd1daa3b3c238845708b214642e98dd52282111271fc027078306341e04e39850e3b326c8cc7b1dbd08a638c92030452) (ReplayFast.packedGroup 6 0x3b643a08ede80db23147628ed503da23e4705805f000e037402e911a80d323e4705803d000e037447c8dd11c15017676a800700ba018e07c8ec880bb23e470580851d8e0004005818d1af22d32006c00d1da900962cf8148801b001c587800d010a3b1c0048355118a3b1400388f91c16002c0c680f91d920f2c6bc9244801f0c4415a82c4801b0d544628ec503da001c06e88f91c16017c38791a30e4a45cc4628ec503da001c47c8e0b0016063407c80fb1d923b4430683cb1d8e35e41044007801a001c76c806d00c6017476682e311f2382c558805f031a13140078edf02ee036c1808ecf010e00948d188bd23f6174c63d90a11dad009600780071db201b4262818d1dbe05dc06d830701663b52007c0071db223e470580631562050c2e990a11dae00f43bf8025000e3b6426281430ba611641f78eeb001e3b6c770818d00da03440348d551d9e1844006849109461ee476e852f0b46407a0a1c00f1db63b840038ed9098a063403680d100d23554767861100ba3b34006806305c61eda068c00f1db60224068806300ba3b341718ab1001e3b6c04488f91c16017c00680071db2174c85081ef1dad0346006806300ba3b3417188f91c162ac402f86d880d33b54262818d03da079c7628edd1d9214bc6b74025800e11c476c400f800e3b64729805d0ba61df402e80071db2018c77080251daa003476682e31562117c28c800f0a5a3b12012c0071db2131400688f91c160634137400d9dba1f0477088c51d8a001c76c88f90a4e11c401088e51139001e00380b9118a0092003c00b031a001c1aa800d1d8a05842958edc801b00340f28142800f0174766822911f2382c03182e304da456437287390eee00345588dd1000e279c2288ec90a323b74033c4c70e79003602e8ecd0452018c17188f91c162ac4005818d004a003428c816106aa2722006c02500d2003425e8edb00ce3b72006c06300ba3b341718ab104520032033c4c711f2382c0c6917700ce1184232859d0f5613a2033c06300ba3b3417188f91c162ac431c8ee11dbe0c042ec8ecf11561ce48ac87770dca113c00388cc804b018c02e8ecd05c623e47058ab11d8a3b4c01285d300ce3b8476f81951dba0614010406780c6017476682e31562063426080670a323b742ce8ef8804b018c02e8ecd05c623e47058ab100be009477085db098221d436c40259d8a018c02e8ecd05c623e4705818d1dbe13242ec8467039e1d0476d8edd0042168c0128ecf115645643728c7b1dae11dc25584e8804b3fdc012889f09ba3942059c1ed11c1017602e82fd1d9e0c147708063156223e47058edf11aa3b2c1528aaf0c221d2476d91fb11e231ec76b405d80d6063476e84c700ba036a031ced11dbe38e40318177031a175c2ec8ee11db20bec3ca406380c601a40358ec51d9a02cc068884f06b23812068c06311f2382c0368ed908ce01ac766814706aa0344765828d1da502ce47c8e0b00c601b476c846700d63b340348147090a02cc1aa869106f20a3476580d184d600ec71040b39da6018c05980d1031a1f8a059c8f91c1601ac7668069028e3b143bc8ed480c7018c770817711f2382c0c681f1041a3b342fa816b258e036c76780b31156456437292a311f2382c2348ed70ba23b72106c17711f2382c0c69289041e3b641408ecb028e0832107c2f702ee0f020f8c1f11c71083647c8e0b0076322476d84cd1db907c60318ee102ee23e4705818d05e205ac96380db1d9e02cc45591590dca07c476c84c1032907c647c8e0b0f3623e47058073007a162c76b416b85e223e470584bb02d606542628ed8832b119c283416b91f2051c705406382ee0634031407186de08141aa8ed11562002c0c683631daa0f2c0b58ed306d20dac1b08ec50ebe01c46bb416b90b205361c580ec828f03940a1cec9022f061476940b39c1603947648ab11da2037406c82fb05ee0bd47708ecd1d9e175c45587390eee045c76c80b307ea0fc476d8ed7095616a423b84e8822f382c0728ec902d63b145588ed105ee3b3417c8ed506b20bec77085d705ea3b3c45591590dca1cd485780af05a6051428c800300ee118423482c91dad02ce2338d4280c703ec18740219d92382c05980b90176018c03580211d9a3b4476981171daa46c41aa913c822f02cc05c806b017b23ac766406380ba063403182fb041901760bb8ede804300840c6806b00ba3b32031cec91c163b440318ecd017a382c01082b6817b3b2470580631d9a06340108363078d018e010818d00bb1cac4778355078e3b52010c305060e3b344778ed4801700bc0058ed900ba3b1c01084bb097a07c476e402180ba3b1c4628ec50ace03f40108027031a3b7405e814700c63b8408b84d501b603e41f08ec907b63b42031c00b1db2018c76685db1dba051c0a180bd118a3b142b38021004e00340f28c851d91051e05e80631d9a002c76c88c51d8a159c0a3814d032a3b842ed800f1daa0bfc76788ab0e721ddc6b488c31db6426476b414d81b202f40318ecd1dba002c76c88c51d8a03f40578ab11da2099c17d82f5029a3b8476787130bb60a4a0cac0bd00c63b344628ec50ace03f418383011daa3b3c0f683591a19051e05e80631d9a3b7402e8ec7118a3b142b380fd0ab63b6c0448147032a3b841838ed503da0afa0cac14700ba3b1c76e855b1db6))) (q (q (ReplayFast.packedGroup 6 0x14cc22287b508f6128c27d83ab0d6a42ec0cf83fd103911ee22284a30d5e3de4128851708520c8418982bb0c751116299861b0c2e0eac1d3853d0889117686a8fae88b714ac2ac8d1c889f22cc5ae444592fe292c6328d65183d10965238b31126e35945ad44238cb6194c33086671e150696332865b0cc2199c11a8f76833f067c2b24115822a069220fc4f10a3910265848c4e880719ec33a8ae487f32f9c30d8c38847b04a409a803281f3078c11e400b81f2002a1f0c1e31f190f7633f86b887b7125c77343d981ce4a8a1b4c02d06d10d9e331836687ab12f4704435988e20d62112c64f044908a63628228806b0e9c01a43d38aee107a1e5c3931d810f0601b8f40876b1a3c2db406b80d63f321c1c3871fa90d8634b8360844f020c113437f81e232321b8cefb1de50dbe26a84b686d71a242f9436980363a021b3c5011c990d8e3518dce86c319d41fc415f8d26057a1afc3fb080a12321acc4c505550ca643b829c817b156c05e423d81c208f218ac1e91fd90c463bb86ef1ba1026615c809886030c04656430f88e2168420184571d261ee2181c463104d089632b86650cba089209cc42b1f3e42fc33185b5201a04e468542b7856e3dca17fc6891ea60a0c6f942fd8756344217cc2070c110bd6310889685e316647e7400b8992002a177c7ad1b6d0bb6182829c85c310ac6db42d387461b14654426180b60f7413042c98106017c06f8fd8857f18544eb41998b0a066215dcef705ad06e61288f530372315a15bc4c9074639f466580f900150aae2d4875685271a8c424426384c60c2414b421d843a0a4a0ebc06503ad003e00785f2854b11ec219429386520fb2145c1e504150a1e332833d0676395a13bc6bf071109be2128516833f067c0d281fb0abd09b6468845684d700b40188a1519aa10e2110c05906e1064e07483cb032502fe05f80c90441099e0888c5484b30cd46a285b88467186c30b8c6684530e8c7c2420f9982096c250405180a202a2106c20d0aee083c2a18c06841f185c107422591a2116a107c20d0a8631ba106c20d0ae2317c28885410a662f4c620851f0c0618046338db718d508362b585110aee15c41078bf50c2e15042998bb117ce147c301820d17f9083e2bb820f0c2e15045d8420f8ad614442bb861717da18545fe8db7041a385c34c87cf0f2e41e42998be6841b180485f85b1180102de12d86b5016e0826680835083e3140c280909483df19c47838f290cd1075e41384c10db9073e02180e1035a1c6c0c841958812127a0c6c24f11c506064648e1919821074725416b97f2434c46f4157874e3c1c1a84149885a0b2a0a3c335070604cc1a74143866a0e0c66e411784f217d206ec33507063b8a068c3a719f5031e1d3824d10a90306048806b060a133a05ec1fb1ccd02ee04182e10572460205bc4230862145477240b58ce2231a059d22b078502c61c98d5a815b0ea4659409f8c2a2d4a038c3af1cc101b62bc8e4080d308e466f406383ee008a02ec2010b1d00d612c813d06a1008607880a6801f199432b8374801b09447a9400b860e22ba004c359057645047d24007895e342400f8d3e800b0e841bf4003895e02b2000c001000a3b340018ed505ca236a001c0051d9a0a1c0048355000a3b3447c8e0b000202ec00380dd1da20b9c17080031dc23b3c76c8edf07d602c42e98edb115223d2004c0051d9a231476288f91c16045c000800701ba002c0c6805d1da20b8417280031d9e3b5476c8edf0466119c95180090dca1e0c76340099ac60aac883856f013d0016769800105de3b541718ed12362000476f88c51d8a23e4705800701ba0014765916b0dca45648af82ef1daa02ec05b80c7196232bc1aa836706be052c13585730a32174c551400580020b8c1468ed0800700041728ed505c23b3c1738ee105c63b341b185ca8003001c07c800111f2001476d8ec900123b644628ec51c16003476680030dca457c8ac847108be344c28c85d31b1a1cba002c8c51d8a23e425f800480073b240068ecd118a3b1447c8e0b000e00040048ed901ba3744034847100063b5c85082c90ba614646cd90af0e5d00366cf88f91c160174768800d000e0374062818d22d61bb48b4800f1d9e06043bd8ed4801f1bb48b4805d1da2001c06e800e801b000405c88c51d8a001c06e88f91c160d54006913d1d99003600388f91c1603e407d80711d9100264628ec5000e23e426080f9000b3b840108edc8003018c00680051d9a000402e8ed1118a3b1400380dd11f2382c02f911b006a000c01e803b1c3e3b5c7658355016500064628ec5000e037406288f91c16002c0c68cb1195e021c0448085016a00040048ecf1db63b1c6e882331ac61b94155910722be155c0a2809f07aa1e92002c00701ba0174768806d0792075c00380dd11f2382c6e8806300020012036c00d000e03140c683c280c7001c4628ec503ca018a002c05d1da22314762800701ba031c47c8e0b00be1c3c8d1911b117e1b9490180050a324a8c0ab84610892174c22e8ed880bb03ec003400d918a3b1400380dd11f2382c76a81ed017a236c00380dd11f2382c4628ec51daa07b405e800d118a3b1476a81ed11f2382c02f800701ba017438786e500d23b5c036803500763b2c059c22f000e031406080bf11f2382c005827f0ba600cc79a83fb1db6) (ReplayFast.packedGroup 6 0x8d611a82b0856f0e6415b46d58daa2f320d9c1b30aa90f4611c83d08ebf2fe4868823902360f4642583d108790e5e1cb8a668b4308e4190843c802f005c2d04503802e140a280c0170a01065e00b8196847b005c11e4493802e124a18fc017063d002e00b800a8273005c09c42b7802e0ada314c0170c5102de00b80b6850f005c1434157802e055a0f8c01703e1083e00b820e84d7005c1354267802e099a166c01705991d5600b8fda83df005c0f74259802e09623a5c01722ed1d2600b8f148e83005c660473d802e203a39cc017102d100600b8400869b005c1a64181802e060239ac0171e691cce00b8f068e63005c780472d802e39e2395c01719a9107600b841c8e4b005c6dd40f7802e03da38fc017196d1c6e00b87be8e27005c84a40db802e036a019c01700651bfe00b907c8dfb13b434185ad0c911b7e097884a8dbb279430c8bd08c1f17bc3074397872e226a36ccb1b0c2a2c7a320c641175618545d646d58c2a2f42320c61b0c2e2f2a31cc0171d0917461cc80ec863300f407288f283bb005c052843d06320c9c2bd884b03ba135c2e8462d87e21062056c13b015a199c806456b89da1922189c56b19f907660ec8313037510f61d5843c815f02bc0394017802e151429d8844816b1b0c05a4625840e21b200bc01710b518467f28f94843b0e6410e460f979618644ef460998b2186c5f945ef8c3a26e22f6c42b0aee38aa2f5d06920c618448134343867a0d0a117c5b5045e17322f3d26705a9174604687c68b973c6c0d88fde8b731b1431d45b78106022477745a381920f0a201c6790805168683e848c89fb4b2c399419789fa065a281c6a30cd214062818501006507a62d081e903ca07b47d145a18b42078c0f58f828b433dfc7be459f874e36822cdc0e70ed231ea2cbcac715de112456e45918dfe24fa2c5d07f210e237a08ac1250375033e5af8115019e15b41ed8f068b1300e40728dd08b0711943e5803d2059124e2498f79083915ce32d86650be515662ac8bfb0c3e28922acc61d10bd14d65158e6e87131abc1c443e7867a05ba051c53d07560b5c05183e705771abc15d40a38a6e0b5c29e8b550a6a0b5c29e80a30d5e313c30a82bb189114d62b982070ab2160c29a811f1b15160e16b853d0a662cda15dc321057618ea2b9c2d7074614f458945358a7a0e9c16b8a4c85770eac12882bb0f690f9e4c08615130d0d0e0ac884285af14cc29b83e70ae60b5c44d8b2e85af15cc1f3853305ae0eac44d834312610b5e299857307ce0e8c16b4343840e430434e86410a6a0d0a2bec807164115ce1f38537074e0e8c2b98a45147615f42998a408afb081c66285968ae70e9c1d5890e8ae31e1c5c3456792e618544bb42418e5a090229ad0dd0ea914be10390c087cf14cc1d183a7075614bc051853707ce29144878a431482081c2778535081a14242acc1a30f3d14d61d383ab0d2e14d41d383e71482028c52184ef0a7628f470386030dfa1f5c8808a4e87cf0f9c05183ab023e24cc27786970a7624b42ac86fd0fae438c49f455987560e9c2848e07081a14d63da842487cf0eac49883a3074e14bc29b8b2f040e0f9c22d81590d2e14ec58a85350c02180c599800d084914d61d5838b0d2e0e9c68b83af088a3e6430a87b308490f9e29a850507460e9c1d5852f0a6e156408f83e71489156628280a307561a5c1d38933121e28742778d21081a17146f08239084a155e2d584a08a6b0eac29a8533126114d61d183a7075614bc29b8533165e0f9e1038c7f07cd14be4958a3b023e14cc582451f801a2e1a28ac2510642145c31d82bb9ef20dfc15d451190d6202a249c493217d04fe017801f027d141e1f38344899f18545ba44cb96e2180c5ca44b78c2a292a249ccc104ba145a22ecaa11f6e28ea18fc0cb1e020c7a22dca2f122a047c55343e7949e24fc08f8b38867742ec40d431f8d26451c423431792b6180c4c142d791362c120cfc0e50ef1028e29d83ab0d6a116c0cf84b70b0a160c2be84930d2613ec35a849507460e2c7478f8f062e028a0cfc2d7067612dc1d5857d092614cc0cf83a707462a645fd8bf312c22f6c5c18a79175e105422e90e085af1ad41d5845b096e16142c1857d09261a4c0cf84fb092a0e9c1d184cb07163a3c7c78317065e2d7c1f380a31c2e28fc34e87cf0ea20d0411c83a3063e394416b801f0625028e1d18e8f07561ad41ed8f01063e028c12782d689970e8c27d86b5092a124c34983ab096e116c293838b04f23a3c1b983791e261efc33285fa8677124c1c5833a89772e243118b8a867712dc35a83ab08b61614249869307463a3c7c7866516be0cec19e83e7097614d42e644bf92c635945ee44bb8cca42fa25bc4fb0d6a124c1d58d1d0ab233dc23884bb09261a4c1d586b51a3a156425b837304f2370a25dc38b092512de35a8d1d07461abc92d8c77060e18ea249c53307560e9c1d18492893f20145cd449389262c1451d892b023e14f444d8b12892714dc2498a4f121e291451783b3040e357429e8a4c892714f424f84b7023e124a25bc89b16aa12dc5b4449f893e2a9a249c9310926245225bc4b706621a0436f8d93127912de553889b1569127e59c8b37126232545974493823e24fc49e8481876643e223dca4b088b24ec08f8b34863f331c9338372862f0c5c18f880e833f)) (q (ReplayFast.packedGroup 6 0x55410a415b8cca195c3a0815b06f10bbe007801f09be013417783b888a7185c30c89ba87731a5c0118517081a0ee44fb42ef8a6e007a0afc6911b6e16c413c82ef0842057c71a4215842a06221dcc27b077226444f484ed023e240c30c896c882f137c26d83ff0b3a33dc22c90a119b1057e2d8827d0d26105c0bb84df09ce0ffc3aa80db08a6057a1dcc3b90f9e438c4fb401f803e003c03f838b0eae0c84128829e8eaf007c29d801f09ba1d5c1b084be8eaf007c0078db70d2209e42378df28e570d8450045f386c21a743e690851496378c52444bf940227ba1dcc1a30a1e27a2197c69d0f9e068c2878d0f14e2292a13ec6910c6209f42f9427ba1c61f3c67f89e88337066c08c404d9c3205dc1c0833504aa428c2e6834f0b6604b4411401f801e09ec026869700460e2c356801f0a660d84395832f07721a743eb8703097e1fe45d844bf8c0226148708c5c865f003c026827b0d5a1a5c011838b0e560cbc25f87568e570c8415d825105aa499c14b44bf8e5612fc5d4861f13b91cae480861f12a112fe29790e2865f0134007827b0d5a1a5c0118601097e1caa00fc00f065e007a3b0c955176a3594534432f82ee0cd4200401f8d2e003c026827b0046007c54e832f0c022eec6b2895a865f309c6b28984803f1a5c2a581590716003c3b086750d3a1f3c3a886970a960e2c00f85b31f3a1ecc11c90f9075e3374197834113211d863aa8f99075e43e23abcb6b0c2e2dd23aad0bf0f921732395cb7f0c2e2e8a356c6c506563cec678462f9ae20b621ebc6c5075e0f5c5f88e608be305dc2bfc0330e8213fe21090be879b145c210872a84f71a5c007827b079a152a27dc52902ee0b4e7b9800b05a50f360bb823d9f3e10ac2f690bf0b6a08f213dc533001e013413d869702ee0f34210842f0e62386453b838b006609d466e84ff21423e1c67c43cd82b21a4c026800f0d2e05dc28b90bf0cc619942d98a77042209d443d8cf904020eee27084d701b50ee65d2860116ed09ee13d842f0842135c1dd427b870e056485f8f99077243fc678404d8d2e003c0118db71ea6013402d85b10d2205dc2a58f9f1c6a1cc413d83cd00661bfc11e80d302dd0eee0bb8731070e056466e831f0776138406d44b189be1592007c00f0a7e12c2007c4b10a8a15fc00786011635003e27d800f0afe12c45e48c1d186a420c3e781a31c9e137c5fb458f973a18045b9457f801e17f43018bb509f61e1c5de45738c061ef22b2c61717ed1586510861918c1132e8658cda896312c42658b4e8abf270c28ec61916b1132e3b084ca89f7132c30084b10a762c6a265c4b1001e2d5a258c4b10a76132c00785fd09f6150461344fb8bfa003c3c38c3e899712c429d800f21c61f3c0d185fd167e14742a08b32897f438c3eb870316a2438449c44b1801e180c2fe8b1c890b136c06d419989f6066222ac4e90eae03ec07644178c5e11542f843dd87760ee41064095812a0c8a1e6c66f0dfe1d22106c4d909ca036a09ec233027907661198bfc827b12fc53d412d827a04b208bc58f03f61592075c5f50be6134468f400f809a003a03dcb6d0c062e1a02bc6ad0c75013613c869102ee05641c58a770eaa3b0c026857300f618c414d8e9d00ae0622038ce7f14b9003e026800f022e01c426d820c80e303ac08b804d09620504038841681d7013408b81d907ba12140078279071603ac265856906ce0f342fa820d08be13442af43cd8c6218bc20b838b04f205dc2b48367079a15fc3ca871a879b31dc2b043178c061dd2106c2790d2244342b985f30bea193c13641d9822e013400782790d220e2c20b83af079a14fc0c1817102fa01ec1bc85730c4218c47308c7709be11d444d811f062e15d40ec4117809a1514007404d870a0cac41c8db1009a09e43488177067a105c1c1807d059a0ee47eb80da801f045c1068279071612c40a0879b001e29943018a948f37298c3018a88828329bc3018a9a822f08340a081171496148e30a8a8880e318840384141828208342918117096d148e54d81178702045a1eecb930c062dba0a0c27921c61f343c890850cea32641ee83af0c4215cc0a085f4899f316c3018bc688eb2eec3018c22828310fc80e81410a4508361068475090a1e6c30184ce8f37105c1d78b971726134e6fd86bc890b2ddc3018ba088eb0e2c03f883906420afe15f8474841b134c20b83af07161a5c348827902ee0f342a5817d02e201ec1bc8573090a1cc4310835f1cc20832269c417075e0e2c03f83cc882f0e2c13c869102ee440c20b83730ae6134c0aa863101b61e56314807d107112c61c582790d220cf40bb84b0879b09e441c829b061208e41e647838402036a258c671066a051c8818379059a05543c140eb89e21a44075866509611e1e84187cf034614762df90bc896319d43488adb0be610fc310851d06163bea096c12d00650966348827907160cf4338814704b103ae278837506f20ebc0a080ea867b0cf425847618cee2802007c691193238dc31083af001d04ae0958016879b1d841e644759ce2274a1e1cba119322e4a08bc2790d220cd41ba837903fa0f0c92c8307107211d408b478381662b6c4688fa0828f094c0a3477f983a2a5c6b2897c8efb099c70a477ba1a2292a3bcc3a12035174610f85d08eeb18545e947698d8e36522bec57d1601) (q (ReplayFast.packedGroup 6 0x2f6408f8a4a871309ec1c48621009a01fc058826502790a662f382988a3b0c841d18f7309ba147477b8243803a090c7ad451d874618bc18e447589260e9c23a44b194c235945c7447584b60ce4093835088db22645b143b78a76013219dcc1f1aca25fa13dc27b052e27da13dc33b08ea172413d43398cca0cdc19c841d217d09ee2368297001e09ec66b869d0f9a3dac0ad90850eb21ae425883b688eb01342a284748a2b003c57b85fd15f912c61d988df0c46175c4518a4a88eb0a5c4fb829708da09ec7b589ef02b611d42c583b31aba188c103893a88eb003c4d2446d809a003c13d839900fe1006195829f053a01d418285b884f7013413d8e3106750e5e6908a5a84f70a5c19d8db71ea6103411c825504f627da19dc29713e1027e04f8b4e852f13740264213834642f44f440f389ba27c2036c06d135e18544d9406d8c32187457a405780ae03cc00583ec809b0134036817700e309542e68665080101b636c806d009a01c4007817b916a093419083eb07260a5a038c06d00e218040ad40718a3a01340bb8c751c3217c419c8400809b084c036804d14d217f45338071072e0dfa038c21314d6013610986970a5e01341bf82130db10136109817b0676013433b80708677084c307404d842601b4026421380da1a5c301860104262a5c01186030c022a5c1bf860108d9084e300860300da1a5c109833b004631843008603001e1a5c0118af30cf61a743e787510aca1804301800f15e60c846a7843c84270cec10986c30a2a12c4109c06d06fe1804301800f15e625f42b9814104250cee28e806d0c0211d433d815b00e301c421585ed02360cea23ac60108e90c5e1d585ee80e301c42b08316872f1a5c53485fd0046299a18bc31700e201b40078397176a2b142fe8bb30a2a1b145dd848116d9133e31782d4872f0c5c038806d001e1d842fe8321072e0aec267458f823e360a258c6010c0601b42588c6086ff0aec19087b504a20dfc16e4071862e1804301806d00e20eac352858f0c522a5a352c3ab0c02180c60e8629864209442f7c43d05ba02847ce458f8d2e008c1d586010c0601b40078af318c219ec34e87cf0ea2226c5fc8617023608e40ee8bf68427084c2c74071862e01b4007807105760c84267c25118ae0fac14b8187053111d600784ce862f0c5c535831708ea158634b852f80461b6225fcac90c32268a23ac317097e17e44ab811f08e912fe0078ac51aca246218bc06d062e12fc280c697004513ee5d1861913a9133e57c8619136112fe30086030ac10c5e300806d062e11b65258619132d0c5e0368601001e0c5c23685f9023e24e2236c06d16650c5e56b8d65124901c630086030efd01b6038800d00d909b65648617158501b603686d8849f092c37f41d989f21c4a038c5ef00da01c4170817b82f6276430b89e282f7186430f8bac828314bc83f406d862e076400681d9056e076425f800f0c0601c40bb844f077e13ec201869d0f9e1d440bd82390486093c37f826d00da11b43108e6115ee2fe40a0446d88da17d41418285207a119c74a426d801e113c87c84ce834b03c46b8417b801e113c038817b0c4239845ae417b864219bc1c4863b05aa0b7435280f1034a499c2fa82970532131413684570f7205ec32c83d2899f003c5d087ef099d13ee2998070897f084c0ecc1d9062f14fc03841d9897e0c5c0ec44bf83b201c42d88fa7001e13ec33a85b11f4e12fa18bcf53047201c412a85b11f4e0c5a27dcad10c3e26d2186c207169d0766301855e80e301c400681d884f70c34323827a861b438c186899089b7186452543d78c760a041eb4475976e18644ed43d788da17d21e3c9a70c322b6218bcd2113210676280819d192107660388f530472003c12a81d9062e348452543178c3234844c541d9956618644cf407b823e361a038c6d907ae0c5c038800f0426076456a8475181201ec1d98c9883b30c5c1e381d9056e05021e3c071062e0f5c10983c7001e100c34e87cf0f9a1f5c0d1908509b61d6c72783e3172e137c5be44db87c62e4a1e3c00f15be0f1c84142b7874e0ada1e3c7cf0fae068c3ad8e4f15da137c566431780e2136c20b8b5909be114a16bc3c70ef101c62f782d700e20ade338824d072622d40d2834a80e317bc038847502820766007831715ee0c846b289831a4208e421e81d8842705dc15b407187ae17bc27d90e30f9a42141f185ef06420f5c10984fb170e01c45cf90e30f9e1d447db894b1a4208e421e8d2689f70b5c0078a3915aa2bd46b290e312461f3c3a8861711362b3408d81dd09be029411c8aed12a6235a109c2d704250f5e30186d8842705dc7b984fb064a1b1431883d707d2084c39c43c7877e3a1c10983c70c6233c22f7c6d90a3b180c4e186d90c0614722bac2cd0ef9136e30185ee88b30aec62b44178d2e152a1dcc5b11be60fec71a433b9076145a177c5750d8e43220d0c5ab0341091e12a8854842b095c123803282bf16cc2da812c803f057467a400f803e151400f853f001d056e2298bff0c3e28a2026cbcf0c322782007c697001e008c00f86c30a2a003c00f86970046057c26f82ef0d86013431d815b09b63c9c31980d504ea085485d8fbb168e05c414e4215a17e199432b910282b7056420b404d89b6003c12b804d02ee0a04147828d0c52056c85f833b02ab) (ReplayFast.packedGroup 6 0x114a096c0ad008a04b411582ca825b02b409b883702b606e409686e286eb19ec026869b0f9a42147118b5c82b727c41e580ad815a137c0ad42138a8a008a0adc0ad06ea137420b40ad82b602b4109837f1321084e0ad8375015a19ec026869b0f9e40e411c86190c2e145c1bf840d042627aa0adc0ad0d2e0b540ad435784a202820adc3b7015a0dd4026903904723d4c1ab86b50ade186430b83d302b602860508f9c87a708e42e685ab1bc20a5c1ed4357815a0dd4026903904723a3428085cd0b5637841ab86190c2e0f4c1edc9f913d90f4e1d5829686af00bc1e9415b8cf6013434d87cd0f221f5437986190c2e27a44ec815b06ae27aa1e9c5cd0a2e198c24a841c86eb14fc1ba80ad008a01341e9813907b619ec34d87d70e06438452243db8cf61a6c3e690851222388c48943d386ea0ede30b8a3e86eb14fc33d8045009a40e411c80ad06ea1a6c3e7875121a2046c6fb8617125e05045934375815a150428040ad815a137c16ec6170c2a2ca2056c2dd015a185434b842486d32f5c6b2895c85bb1854056804d05ba2a545448a8109da185c4ca8c6d14e90b7630a867b008a013434d87d90e0e1f3c3a886191386185c3af8b28815b14fc05642cb8c2a18646cc8141143502b60568045034318540d0896b028230ca0d0c04d0cf61a6c3e690850c2a2d3c30a8e230282260a056c045009a02b408ec6150c32270a056c131023a02b40ee8374823b047411c90390c2a120454d411d826219ec34d87cd210a077430a861707b502b611c90390a45011608e80450342096405640d1a1da103408d80d10941096612a80710a8a090628b80190056137c21a40ad834202b433d804d0d361f3c3a8837f023a031630c898d11fe3edc4e740a98ce20e9c2cf824d064232d4698813305ba031405441a18c2a2e4c08e8b87009a19ec34c87cf034643b408d824103420afa120c11d015a01340bdc67b0d361f3c3a8861514ba252c7db8b86823b14fc022c11d008a19ec02686990faa1f34379879104b20f4c0bd83690c32273c4e585c306ae10346db84fa82f70964022825b1ea605ea068c66501a107662158312816f10ac0af81b903b20b2a01ac0b70dc2096c01a80d11ee210c4399422b826e06861c9859e823b0e5c022811d09ba0eda08ec6e108e901160d080ad009a0964120867b0d321f343c887d50de61f3c0d1804514ae294452a90bd06ae10346db8a5e808b16f433d86990f9a1e443ea86f30f9e1d448688bf90472011430c8f5307d63edc08e8b6d170a22445c485af089208ac36543eb9282251c4a283571299090612c82410c2e294c30c842b0f6a2632120c5bd009a19ec34c87d50de61f3c3a887cd21a22fe408d82391bee3d4c86880450c32185c5b5888d16f62dfc4a185af08921b2c08e822b8bc213cc350822b0481096633d8a01093d0686056804d07d6150426e867b0d321f3c12c87510cf60cc45bc81a11f6e251a1f5c0ad0a821d0c30a8e0d170d02b605683970787151428041a1834613b485e81a10f850e5e30a8b0c815b2c2c026867b015a1a643eb87030f9e068c1e1839707d6101630c89b687d7166442543c38c2e3efc5bd4397823604bc2fc8a5521da295a056c3c3026210141f5842b1bee02b411c8396880b013433d90c487d71a5c30b83b7111e04aa1e1c615089e0f0a193c6151c2502d6351856901690b5626e8022825715e401180b10926109c7bc825d02550316062832708460b521edce2317f90f4e002817b04aa057c1dbc61913990e264f98bf886af13b433d835686f3095413742f785ee09fa1abc5af0f4211242f08357086d0dd630a8be086d318644e8434d8856145a19ec61f1365057e66f883d02bd0ce67b789c482bf057c6fb4035874e36d410784a10cca00d2096c667025907761d581dc813319fc20f402981be026200ec029003902b641b80ac866f15b41ed402f805e0da2187c5b309fd0aee04285b6837313dc1e940e3857606e205dc0e30175063e0f5818e84d71314187401d803a09aa197c0e91aa504e641e8138816f1b8405b420f8dc2083a16bcaf50c3a26ca15bc9f31a41096630b8a52800b0adc00241fda0ba3aa42329058800b1cec0fe8e8704b200141c0832b02ea20e20fec1fd04b30b5c1c982588613199c27c84f70e5a0d3a12cc3bf009a222482041fd866a1a441c0816584f20dd41bc81fd04b220c492c8165052909661c0869104f20cd41ba8259059b032c2d1425987020cd4348827906ea0de40fe80b3067a051c12c872d059a10143c985fa8293199c1e9812d866e04b40a48732849f0e4c399824e859f01bc14d424f869a00b431c413b84aa0ce41c9834f024e0602056c13b015a403412f824e84f70b3c69641b78d3a30643e783090e2206dc16e413d95aa28e46b289228163109c28b404d809a150413d80b107560134007813d052f0c840068251031b405c1f582d4827b0edc0078403009a138c500809e81430eac050818c81630134272804d09b209ec1bf827b009a01fc05884e30a3a0c841db8297065e04f414c8239071214546908a4e8713003c201869d0f9e1d442f9872b1d220d0209ec04d04f6003c201807f01620c847ae86210c660c1409e9016865f09ec14b83210712090c2678f7524ce17d4238804c827b08e41978e6102790cbe0078591089e186c2df8615065e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c01a407d80fa3c0a02bcc690c36301a005c38f1d0e015c1d0817500160d4a02bc38f054e0e3c1d08525065603143628056818b0e8482840b58c76138426b83070542206406d40018aa2365c2328865000202d40d68f3e816b3d242328f4a815302a429440ad815a175c2ec904e815b3ffc2ea900680170e4436283a1051e0fb41f28da3001633c2054cce105a5028e2568f8080d300e401b8000808b0a0c71a40218d12070200bcdf7107a10ac2bb8f711942014c00b8249004100d60348045006a2b3c26f80ac806b03140518045015a01a457f804d22021f3c30f81a3136600d41d3825b016a2b640bd8ae88147011406280ad014602a403640c5808a01a405680a3124e292c6b2878e815b01140348af11582028c4938207009a3ba2051c0ad09be028a056c0a30a6e01a40228acf01462bfc0268ae10a7e2b6488087cf0346393c2a28ac8814701140348af10d2e028c0568acf01a22b240118069008a14cc56c804d15ea031420a812f15fe44043e787a70346187470389b30c86077411c85c681a301a402280ad09ba2b3a062c04500d214cc56c804d14960b5c44d8c6d0236389c3238e2d03b902b602280690d2e186c57a802301460114034861b15ea04b419e40a380d201145708fbf15e101a6034853700d202b40518259008a028c062861901a223ec4d389890fe626a2068c0c506fe02b2062c069078602b60628069008a0c9c03680ad0151031602280a3018a185409e40c5808a01a405183270432185451c8ad51136046c425806c814714fc034c045009a028c03480c501a21864408807081a302dc1d3815704b6046c09781270266083c206869f0f9e068c2878ab915a6247410381b71ea63912062c04500da01a40518045009a1a7c3eb86150e062afc57680d1157e1f64383812f1096081457b88a5079d01a60628069014601140948a3715a61a5c6b28130825301a406280a3008a013434f87d70e0604d40d08129009a01140518069018a06840a0845b1135050609a81a10d3e1f5c38190e1123904d634b8a311572359416a891682630b544904129a1c22432062c06901460114026869f0f9e1f643a887070c2a01b455f8aed147204f456a8c6d1136191c08d83d1068101a602280a3018a20f42158577009a18640988a37135a09240ad811b025204d4712874100d104c602680450d3e1f5c38180a3018a186409889a10272438447d4131809a0114051883d085614cc2bb8249026205040ad811b025204d40a9874114663eac66f415b84123c420a9c679107a046c09481350e82337c11c8d0f0c4a24320a0c045154104c6215857702623a5c7b883131c7903160518045009a18540368abf15da1a7c3eb8703018a03468708922818b029409883ab0b320b42051c0450c2e2a92022c0450146050443f8070816f20f409b80b6814701140a080d10cf60134525869b066243cc3e7811b0ea22fe411c80a308f637dc19c40a3808a0344525867b009a1a6c3e7875117f208e40d1833121e6046c0a0887f067237dc59a8c750b9a031405186630cca1d045a48b4102a6066a0a0c04516b20114068812b8c3a2712068c0d1028202a4068804502b604ac49d415b808a2c420a0c04501a22c440a08a4b066219ec026844521e5050649d853f025705045a940d1808a19ec026818d0d361f3c3a8823301a2212c102878907662d9a068c12b01a214cc022804d07560f2c525903904723d4c0ad412b808a2cac022861b16b10346115812b008a19ec026869b0f9e068c0688a4b207208e45a080a389da028c85e40d18cf6013434d87cf034603445a04233823604bc3bd412b8cf60634026869b0f9a4214022822b0256302c7118c2a82570eac34b8f7b025508ae33d818d009a1a6c3e69085008a08ac6028e2317c908ae30d82331c4630da104c25d002d06360228697031a084c5cf861b09be2e020c6c045009a2e6c7078ba6818b13bc50e80a39bc210342ab4045814601340228209018a14dc30c88850f12270410388fc818b06340d080c4841306340628697023b0b541bf40c5823a011429b804d031a028c0628615089e1e240ccc30d126d031633d869b0fb21c1c3e787510ebe18541e58a4681471014022818d018a028c1cb86e102ae04cc093820f0842093a0abc25b06a2055c3328e4882af096c370835102ae19943f6417b9b160b1c08d840d04110316022804d02f614cc0cc867b0d321f3c3a880c4833306340cc81a18d2e0b520ccc2bf02f71a5c0bd8045031a013433d82d50a661a6c3e787cd0ea242140d081990d762c1422e8590833306643118a3b17f23edc11c8f5312990686258894e833329545c78389097505ee0d0804d008a06340cc817a834314cc02241998a6614dc0cc8615172e2e546398b868333028c0d0867b03322efc38f843d04721a6c3e787510c2a2fe452e41a1811e022c16d82d8831b114c0c6837f05b9063602282dd0a6604b41ab415b84a20d5c190818c825b028c14b40ad84321b7a01ac137006901160ad8045025a096405640a9872602a43308cb4808b02b4022804d04560684125867b0d361f5c381825f21c218644e0425f8c3223f2068c25b01a1092e3708070845702b42e4815b808a18541ba8b3c81a3034485e412d8a7e02b409b812d02b6057c41e85770856092c12f801682b702b40968137006a) (ReplayFast.packedGroup 6 0x73e70c8c750afd070612b81c082770cac67884c90c663c9c13a813b2051070613c83b50e620d7410a415d9a3633c4264815d061e1ab20aec2570d260854398815d1e4e08420dcc6911b6e09e41dc41b7869a00ba0d0c2251d1642fa0cec421085e1cc20cdc3ab1cb5066627686830c91065e33e84492021006600c802b0872158a06ac0d501ae18ca0c6c165006905ee0be81831095059610b81498c2a2d9c30a814911022d4a0a4c4df000a013425b861b01ba08e430a9039159d0376017817b16520014017816502f605240c680dd169e21b459e418d805e05ec30b81491a6a30dc4bf87f30a7e307a0a4c0050a6605ec01781491a6905ee0c6817b0c3605944978b03164e081c299886d1645063629f817b800a186c0bd84b70c2a35945ec417b8c2a257a0bac11f068a1714286416f8866411a0b2c02f06561b144f8831d074639cc10e816482d3001425b41658486197a0abc01b02ad02ce05980d7077e09e4793911f051242cc153415f80be0c620acc46303ad055e064819c819f0234067415183c6073a0a4c3690675032e18383e881630e94149402f8292055c017851707560c8423c8298805f055c058851702a2055c214840d029201342e68e8d0cca195c0ac866d005e15bc06680ca82b30b0c34f41578a0205220a8c3c3029105361bf83ac82930dfc7b64147870e1da20a1c21f029904ee1c38168826f047c6c287470d3104d665d8fb68263346c01a412d85521f72094c1410afa1124236412783f6036a07ec20716d503ce48089a31f6e263a068cbdb012e280a065c7410a05031e0938133006502fe029827a802f046c00b40b7816e2b8c3418afa816f1a143438c3c802f076400b401d81f613a2002c01d000a002c05f83350d22059200ec381017d00160028a99017d001605f8381000a034405f8381003a095412385cd18ea066c35485b30195001605f80c7000a14d405b801d06f2137c2a540b7817e007405b80c7000a14d2062cc0d184a11245dc401d8726007454c8393003a031c0628393003a031c0028879144503760cc8b0c818b1564002c005018e0312002c0052146001412a80f302be0de406282470d520e0467180590842032c26f84168197049c1c0815901ba0c7c13880ca81e70014851800504aa03141c08ce3026e03cc02c8f9c81e7205409d4005800a03cc062839301a30374138827501a2338c42a81270d52032a079c0f30a7e03141c980f313e2003c1b086990f9a421407e812b10422d646f188e881fb04dc671824521d21abc0dc81471a720cd400586ff0e5a05440b784e10ee20624142828f016a0dca079c9f109be1a5c079854a81a309140058671028603740ac827505020a1474e83230312132c065c693066a002c3388147028605641668f87032e099c01984070a6102ee140863a80e302ec03840bf8726007205dcd5f1a6501c66af8c6480431874502401d803a01fc01082551ea604c2010c12900160e9c00e854902590076065801d0042095412080708043002c09483a7003a151c096401d82520e9c06888790c1e04a406890e70cb600741a783a70462094c00583a90d5e008443c80cb0a7a22241df86b5017e48540d0828f050a060c0b884a30c76227426480fd0c66019406a8ef920ca118c81d843907fa2adc0f4902520c23c8481a84bd017502fe09480d121ce196c00e834f074e08c4129800b07521abc0108879019614f444483bf0d6a02fc0c6831b065a0a048dc8149026a3a2c21c83370fea18dc1dd815703c205d482d84671d4d05d682e90271d523c8c80584c105d20b2209ac1351a2612e20a4c4330f7204d60bd81fc81fb3d9c7f08f951e3a18447e4401d801604a41d386af01a2008443c80cb0a7a22241df834902fa04d4018801d0f7641040bd860e81a304a41d3800b01a2066c09640d182fa04a41a480d101fa04c670c813481fb002c09483a70259034609480cb069204cc093834701a21ad435486710e760a6c139854b0d1e08842b1857481a304a41d380d1033627c2068c12901960d240998f9d036d032e2a1853f038204a409b800b07521abc0988149069e0a3c31d84c901a203f4065863281fb04dc09486b50a66034434a86af0262002c1d481c102920d3c147863b099209140ba819b085a06e41df83090b7607ba068c1290d6a04dc0e081750d5e04c400583a902920d3c14784ab0c7609141d39215085a06e425185330a0a0efc318803510e2034439683bb01fa06740c185871ed23f8c7178f2082930efc0a4803510e20342098c00b025204dc0cd81c1037214cc1d486a90ce204c434a80bf061205241a78669048a16ea05fc163017e0622098c1290d6a04dc0e08175037214cc00583bf07521aa435786710f7600d443880d1061205241a783d70bca04c20bac56302e9070609b819b036f04a41d389f083430a3c03e419b84aa1734332834e831b18ec176832882f705ec751846720ad05ee23484631d4905d6184848c82b700d45114157a0d2417c2338eaa82a71854627414196862aa4583413190e617d2094c1290b3e093419088b524ce05f414a412f825e04c4610413d96722c141d98aa6825304a443c855f025718540954135853e0bdc14d4129801604a412a812c8263104420a8bfa825f104c20a8bda825b00d429a4129869619942e680c50a69034605f8510818b)) (q (ReplayFast.packedGroup 6 0x1e60c18fca80ef11dc69284c30956010c1558fca805300447a88fad035e39d408080fb04d636b41e086e50dce01e48e2802903221534792402980223d440d780fb03d6400c7fd84cd0e4a03dc014405980223d440d8803f1f1203fc0f280590a3201dc38481230a0a03ac251860b03aa1bc42c9870b08fa152c3a983d51ffe3804775407780223d440d880e101f61bd4394860b0516128c25285931ffa11e412c405980223d446ef870d238a129c3054051894611fc25584af019e3ff477f86f50dee45cc368805900a23eb202cc0111ea2040407c815118060c54124405180223d4480181fb0ab6479428c852b1bbe3e22021c04301d639d2021c0591ffe00447a880c70dca1bac8a786d1008606a40d88eff1f82156c801404381f603f47fe90050606401c31b81e700ee3fe43a58051008503f61fe822b2005031e00885891ea101660088f511f5a04040d581e301d639d401c80e5018e1ca439391fb22ae01cc0c880591b59031e0758e7501ca00447a880391f5a078c0d584c301f6082c2c984e908c201cc8fd80c681d73f1c80140cf80223d4425184af019b182c77f40c780223d4438c826880ef0bec1838ff900a23fea02cc54d213101460748de8808707e47fd40299fea00a47fc401180221674801401b8782037c41f4011803635f46bf80111f96072c0e4817d1e99004680280511dfe006c0d480591ffa004423080431ffe0fc40be8e7507821c8c37282b5229e350c803863704623fe2021ceff01c2010c0d4846108e639d41e086e7238a12a404d4051803601dc02c8ffd002235f46bf86cd201e071c0e881bf056a3f2c35b87df1f5a078c80286351ff2021480380e905ce166c0ac8256803701dc07d801b095e014200dc011003601fc73a401b9dfe01bc03b8059018e00b400d810d1f5a0b3c002829d019a07641de40cd802211841e086e7238a037c02c8ffd0086128c04d81ad0211031e12682cf000a110a03bc1671f12400402c8ffd002205f42388e751ffe12f42c180610a3201dc80140bd898e05dc03080fb01ca079494886e500f21c3c16f80db03f6355c7d64077802211c47ff84bd00b23ff40be8e75007a4014044846100ee1b948a78fe7015a34a47fd81791f960cbc31b8ff880ef01dc73a405988ee0046084817d1cea01647fe810f017a093c00840bd80b23ff407d84a300a2042c77f4011821e044400581671f12004429e8b17017a2ea407e8950817b01647fe8519017a0fc412d40bd82221464099817d1cea01647fe803d01ca01cc37386cf0dca043c08d841909da142c3c28791017a031c7d680cf1ffe14646be8d7f20063ecc69e84890ce6178c07540c7a2be18343438fb2817b05f473a80591ffa00f407280730dca1c2c088801120061fd42a6856d07aa033480080bd092e3eb40638085020a088c0af4111821e03ec0be8e7501ca01647fe803d0022093409f853d02ce3e240f287bb1ffe36b403986e500f21c2c8018efd09463be43fa81fb0a9a3eb47f483d5035a40042578efe821f00446bf817d1cea039408781d103a63442087c0591ffa05f473a803d03523bfc085809b0dea47ec9489004821703ec25184a51cbe1f6c3a590008023004436c824d02fa152c02c8dad020f149c8014011849a059c7c4817d1cea05e47e5854b00b23ff42de824f007a039428c80fb00e61b94373915f0d9e1cbc008841b0946096202cc059049a152c08384ab20061afc24586590fea3be40fd8c90820f03ec12c4059821609340be8059086614f4011825c80b3146402c8fff02ce3e24083810982f23f2a083ce75096a3bfc255900104a6119c25e83f501be1b24251810f08a21f740f286e5088e457c385872f0296124408381090d0a16bc31385de821f39d406f80370621042e0858f89021a3eb40878519062a1c348e2824d2176128c0bc817d1f9639d407284b50bd23bfa087c24d217604340889003150a161a02cc059049a35f46bf876b024a097408782630b62209475986890a95098e1fd8ced20050976002881a824b04940bb9004824b049412680590ed60fec0e7843484b73ffc1f9845f2001093607d824d0a82096677e900284af3ffc2398e7484ab0af4096425389060f02126c4a30a263ff40be8e750a0a05e47e5824d049f11a4802424d81ca093401e80730dca1b9c8af86cf0c5a10647ff83ef0022131422b85190a5a1cbc7c4424d807a118423880731ffe1b9c367862c84630ae415e8ff504623fba125c1e5049305c47c440fb81ea03ec14e41e783ce07948018ffb1f1214ac69442478a563e22122c251005d08be00787e083ef1a3433586a31b6e07dc2d8842f033a19a4281822f06cd090e2c0837e84832304884413b89de047c3d1401f870a137c00f813a846721c40c6844e8457156c24c4221898e1e0a10fc4770a2d087621f821d05120a3c0568ff3200a1d3482a421d9d42175474f42158a9a161a107c23904c508265f5803483fb1a2424541ef8d020d6c75a90d8808b16c4344804482eb068c3a8817483d30e6c054406980d201ca0ecd0bf0b6634fa0ebc065011212f48d141c19c76456a0dcc3bf00810606137802e82bb37dc01740a7977200044b24053814e006c02983cc8287051c0a186a906d9007e0e0815d050e06041ee801e827704ec195807f070640a4106413b837204ea0e0c1c11ea5) (ReplayFast.packedGroup 6 0x29145568bf90e9e2a645568005148a01a429e804680e701cc11c807500ef270430c8b5280eb027c0348581014101ce02d8069004a24d408f823900e62d5435f8069004a027c28b840d1b0635ec748407380d20094002804d026e2912034c54316aa027c58c8005148a01a4556867b00e62d4430086990f9e1d446a78e1b02b901ce00282b7148901a604f806905c2027c00689ee80d3150c5aa800f013e2c645a8853316760684224838b2099016e0028a44808b1a2435f848b1b6e0bfc23783fb0a7a07f40228f5280970dfc190821f062d011e59d802509da1b2c2d78b52807f0e2c6e540339bea11946f5402b8b621a242e68db70d7e0ee414181fc8003138c000856909be00cc72188cb005500ce27a83fe8057137c69f401b9af6006a000c00109be195c0158399007d00ae0008657217e137c29f8545009e10d401590bb0b9a151c02580330046001481484e70886055424240338a6e14fc26f854507fe000432a86570b9a42fc85d8033006a151c1288a228067012c2d4866d00160bbc22180468003137c2a2853f07fe14dc2a3804b0b5219b400085cd217e42ec019800b0426110c1cc804783120cac2e881431c6500fe2e68547007d00ce00084df0a7e1514683804b006601040598094806719b42a3821300d23872000c5470a8a008c29f84df0a8a016c7ce8547009616a40198001022606241cc803f84a20e2c0ad403382fe197426f866d0cca14fc2a2805b112a16c429b8225032a1674019804d20a500ce0bf811b0a7e137c2a28f9d047214dc2a38c2f00661c1460a8c2917b603142439048806714fc26f854716c215147ce80790a7e14dc2a3854509be19b42d280470692292c5488a7915062a2c2438411089241aa000c53f09be151402d8f9d047219743368665112a16c429b8225032a16d42d985ab07fe151c02585a900e601d401983e7006a2d8405b807700f2069400080a7130e25e44b0803f090e10448354079800a29b203bc07717722f044ac813b159501de0d28001014e2584494896f08220cc40cc40758b6208940bb80750d3e1f3c3a88005034e0cfc1a2882d0ff901d604588a70002202a039c6650b6216d42d983ff00e600cc670881480e704641f381730801016e72585470a8a008c02d8d1b0a8a14fc29b865d0cda16940238069800a0532027cf390b99012e2a284df0cda012c2e685170cba199432b804f0a7e2252025c4df04720a3c142829104a2151c0258f8b0a7e1b0c2ce85a91c32016400284df1e4a1514008802300d201d4039804d0b963d9203acfd11e1206c47ab40739e3203440398097057229e408f8f5880e727944fa899b08221ea2034c069009a261c4bc89611216121c78b9021057240c2034d02320663c6c6c7876305d20dea033c089097a010a02cc1c1055901462c08244807f25bc2248958807311bc17f4025804a27f460d87670c2e090c5ea40258c32306a00dc075060a02ea008c01b002203ec0129002803700fc7e5816d00a23e247ff801b200200447a88e750072019c034805907bd01a673a80691ffd019e28c9003007e019c7e540598ee61ddc85786ef015e3cba028c03f00f1011e70e86b70d7e152a021c737065e1d1201fc0472006010c7ff803f1ffa118c802403fa006131c028859d01f613a42518047003640040218fff097a00447a884b3096a3bfc07081b10c161bd4384917300e6092c0b881d51f1201646ef851b007e0e5439f40739cea01a62339004808f400c02880111ea203ec02380691cea00e407280730dce4714263859d09d2128c25a80cc80d303ec02381711f12014400d900100863ffc25e820500223d44263859d09d2128c25a8eff01c206c402c803f031606ec3ff4047803640040218fff07ea12f4049844d008e03940748ff90c6e0872023c4c7003640040218fff097a0fd402880691ffa167403b87270e1a1b9c0088f51008e019404480fb00e639d4125926905be05c47c480ff028a026c04580db044207ec7fd8fad076247e204dc0fb00d2131c0088f511ffa011c00d900100863ffc25e83f500a2167403b86e700e639d40b88f8909d2128c77f84b9036201642bd87ff007d024e0348051003640040218fff07ea12f43b7859d00ef4b2400d900101f6131c27484a3042a123a034c0431ffe006c800801100d23d42028c47700a101a628c852b07be01a47c44051803640040218fff097a019404480111ea203ec7fe84c708fa39d480280e511524a440bb80ad0dca079c38782df01b607ec0ff8fad1f1206ac05e4043802203ec0124029822e161a012c52709a2167423884e908ae34f42c3856d06be38042a5401b803611c480c9002803700a477f80251f9600447a881b100ee3ff402380430946014473a8dad003500a6257802880d342c46ef4029804a3f2c07d804308e2117c29b87b8804b00447a880771ffa011c07d8d7d1afe009477f84c3095e0d641558fff08c211f48028069200e00a41814069895e130c31a81cd1a46126a014d02d1ce900960c18025012639d406f81071cea146403b8ffd00223d447ff8dad00d21b948a7915f0f9602e48018f2f048d009603b8183004a118422f8dac804b004403b8f51004a3eb40d781831cea3ff402380910036128c0144025804a400a030c53f086500fe03080111ea200fc07d809b1e9e063c16f87831ff5))) (q (q (ReplayFast.packedGroup 6 0xc6c35f848b0cae173414783bb029e080c086818880131afc000863b017211f407a817d1e0614f41cf8e59030605c4187802b0b9e214c32c865b0cae073c2e690bf012a006c255904b00ca0044033903f1fba3e44009800880cf3d7c7ac8f451ec6019c7b040b981721afc70c863b1532102c1cf829c81731afc21d839f0d7e0a7400d829e816b3c8475382eb20c902ce22c832104a20dfc9339017004502c61a6854a815f02bc0588be2815f02d461a8243015e282a058c617187502be30c8c3a815b02c45c680ad17122e3c33e80af14020092058c0ad17122e3c33e80af004a372417a8276815f00042b840ad9716369c30a851e808702fc0778d750a2d000e0018042802b000c00a40a5800649fa051c0030d4d026e26a805c81131864574407b80f63eda043c9fb1aca2412031c063182102165fc8aaa810725dc6b28c12802f1a6c3e78751010a0d1400b8082810b24cc6b28b2c81072d24040c6171649018e6b2897280b3016462980730a922f0a02cc06300b2020450c405980b2312c0418c17010a16046b2897a810b01641228c4a80b31a5c02c8c17010701cc2a08bc280e701cc62980850106312a042c07318a60e7c0028a930a862a6429e8e01182e2bac6188c4d082a0cc437e40838a7a30c41cf80051526150c54c90e7182e2bac32b84ed217e17342068239016501ce04080731431020630c8c5080e70014549808312f6359460b808100e5020e34b8461004601ca040c251036d01ce625861518a1016662980590c362fb202cc5050d2e01cc002805880e7063400784df188a187450c869f075602943e788d70f4e1d440d1863f0c8e01cc54980af0b8a4782039c6db0319018e0028a9280b3305c4bd8a93023e226c62940418ba601343034031948a3a4405c4013a0a617648254007898e049a001c03110fa001c02680030f621f4434f4003800e000c1e48035002621d402c8041000e000c1e480350b623d4c13e8007009a022404391511a8e40ba02cc00700060f2401a801310ea1a5c0408085011201642d5863d0c86191405687cf0ea21e5c437866d00c63d4c0638239009e0c3c2aa8749068201cc0f8882a80e7001441a4059800e000c1e48035002621d404480870c261884437800700060f241044013800e000c04480870cee200c05688e70f9e186430b80010e2220a445b88dd0b0232944064003800e004c001804d00e6016446c884c80e7001c009885702ca185403988f680b3001c009807311ce000e003804d10ae001c03c809b19e2020c043800320260c04787400390ae33c42648e19000e1b1403c80030112021c187929b00b240ba04dc0070112020c026802f0a2e12ac3b68f328007001c009800300e6221a001c85701361b1433680b1000e0224041808700f2386405180591e1e000c81740a3809a001a04dc00710ae0594009907f1099004e42b8013006221ba020c617116100c630a887c802719b43e787970e22021404480830d8a001441580130746154c43480b11f0a06d2009c8130c3221f2003c8830a8601040028031000e02f404280890106004c41a882f0fee291404d84ef040e06ca009c0130082220c01880bd0a7a028c6688868814722ec0128891018a1c7465240318062221a04dc005106501062a38882806321f4018861510dd00c644180bd10ae004c0408089010e00040238ca50e421bec30b86f90eca21844018e1110ea07dc42040138ff6001e44180bd0a8e004c003838d010a02240418dc51e2e026c7dc4013800e01040428089010606e41df8857110e21041d98fbd1e3e070c0e286bf197239544f8400790ae001c4438a99077e0b04042884107660e7c7da4007810e004c00380831e1a07146ce8030813707140184013800e0104335808324820b14151809b0aba08d43458689002621d40668041013615bc920803183863442003c041000e0a8c0208007058a021415782b101b200c411b8d6706d621d40098fc51f62176c7e140078082001c11340418082020c04480c301463cc2061c0c30106010404380a31e19030e0cd809b0146010404280831de1028e0cd80410756034406181fb03ea0aec0ed85870a72028a068c19b213901061d58e5b0082086c35f891f014a011c06888ad0c2e234a068c86110c61e642a4885c819f080439e40418d7e07141d5866b00821ada066cf051e6e176c795409b918231e488340418112020c04386a30436010465e809b1999010610d8f2d0d46029494c865f0566010406c849c813731e404d40c781a6086a062c0850112327483c88b8817b220c43e839d0152186440940bb888218aa05cc341148902de6738ce90d6d02d630a8c3a8167340c28440af8a1a046c0ee8239206d02b6007869a814f003c34f40a18c2a2c6a01cc6bf1b6e07f401c802a81371a8c120400381e2000a04bc83d047900b60168156812b009c05a409380022c6a03bc077163501e61288243005d01de54c802306fe01d64dc8619163d012e58d804b06fe12fa025c075097e09440254075827209b2039c00f220101a67bc82771dee116202dcf730992038a023c09f008e016c2a48b5480b7011c0c0825100ed011e04f804700d22d540128b1900b62d443008005148a04dc011893480b701a40238073004a027c6db8023081a24d43d4805a808f027c023804516a1011e03980051532) (ReplayFast.packedGroup 6 0x545438a7f001236ac5468a8f082a065c03940158012005400c853d185a2b9c03d89728033150c0048c10802b150c00a861d03d227ea00ac0590a7a0e742a4800d082a00542c78331155500564b381971b5625d2003c0051535000e00381870005001e001807f1b96001c335800d00061ac433686b30d5619bc00a8dc108c636f40be854b030605c415280b70a32352468284a30076377c641860a802b001c0198dc6800f19b4335866f09c6137c0068dcb086636f4026812e8007001c001803d003a1ac435584e309ca131c00c863a800f000c015864f0c96001c2fb8461003a19ac00a8c931b4a374c6c08ddd0bb22d84007818d008a181200ac6530d660054001864b000e00f400e86b10cda1aac328863b09c613743108029092a1614106852b06fa00dc00d8205005a099402681651dd2316a016c66d0cd601c2014c01d0006138c355863b0ca61acc003803d213e0dbc1f48036802b194c35980290006138c01e84c7000e007432586ab1df23abc0ff83e906fa00dc00a8c92805300f400184e3003a1aac04d863a800f00ac0018461007a131c27284e3005a326c01f802903f6001c160806b1df216341828c9f190e14642a68cab09fa0f7a014c00309ca007435580290072030431d4039805a0074645803d0c96194c35986ab040207fc0fa8c9318fa0fa401b837704e20a0c31d8ef700723202014c02b005a326c00e8c8b0006138c01e84c708c21ac43268651193e048401484bd07ea078410081f50a32112c6498c7d233e0b9407481d6807f1ac4326808d0122032409040398326321a016c02d002a14ec00140158006138c01e84c708c2007435986ab1df2161c757805d03f615341f480371a9a34ac1f08ceb02fe005201bc66d0cd608ca016c00309c6139401e84c7003a1ac432586530d5609e413a863b00321cf40ff8211007a07ec0ff801d0d5618ec3108355000613742718477007200b40078db31a3234ec073875c805b19ac336802d0b2a1e74842837100ad00b6336866b0c1100ae238800280330c1c0674003805600dc0068003005a329a001c02b0cde19b43588433003200dc64d8065003a322c01e86ab0c7612ac2708c9f0e3612f46498003191e061463e402b805600de01e866b0cde149c2ce854a806719ac33785270a9500ae015800d0cda19bc21980328057003401984a3003a19b43378671005636a425a8cc9025a0ad415e82611ad900ae26f866b0cde19b43588019001a119c01e854b0a56007435584e1095612d401f863b1b6600ac68c8dfd0e3600dc25e8ddd05ca07b4052403d807a328c701801d1b5e0034336866f08ce11a46f88de700aa0fec2198ccf1bfe128c024403d9b8e328c02f801d0d561184272847108ee18ec6d78de71be2380c073803d07e231ec0bb86e50dce1bb48fd915f22d21b4c020804b1a2a05fc0c28cf31ab203fc29081e50e6e377c05183551bb21a1c28d822306660c1c13f820d1b1207e4171822d1a6e075c2a783e0809700746d7804b1bb21cdc0b68d5880970d940b182a0809309546b940458dae1bbc1ec403f803a039c06f8cbe807300e464b8049190100ee6de84b5198500ce037802d006500e601e803b1ad500b6016840f193500b62318467192d00ae6698cc908ce31c200ec32b003a00d4026803e802b19b43358014803b0c84335866d0a6900561198db8801b01d400a800d0db100560158b1b002a18545e7401580ea00540f4801c802b00740048b1b02d200b401c8075003a002413b8b1b0c42185456488a1002a2dd201ccbd300560282016ca99003900561d983310cfa16b46b0816b0fca1f9c3f5823f047617043a887c30e2a1c5c38385dd21a2040c40f83cf07ee146c0f280148057002400ec01d012616f426f8640803b00b40158077003a2c6c02680350046002c025867b0d361f3c3a880390c32292c021cfd3207100e64c780f317f243444ed823902360572016c02b01662c6a015c01d031a029c3eb87030c2a16545e24027864a051a00ec6dd01661b5200dc2fb0195004e026899900da241c09a89fe8023097c49d4009800a002400080110a7a3be2008c0450a92004406a8cf0802300240fa820103f6035c064804500d21afc000866d00220c3c0e78f290a7a161c3e2802d075a12bc08a40118d7e0004274801d0f01002629e854900120cac54c83bf0d7e2a6401c8eeb00223864004831b04fe004c72c86570b9a0a3c00d8eb920b63e6c7f5819f2029006e54c8d410d7e00240b38e590cae42fc2e6801300723bac008832b03be416c0dd85510b21004e35f80090656386418d8a99007209fc7cb828d0916195c85f840d0ce63bac008854320b604f4808814080233864004831b153200e413f80111f2e1524004832b15321afc008828d0056122c32a828f00720cb403486970b7a006c0138012805707cc1e240278cda022c0e68052803700241478a9900720cac03486970b7a010c1df801280230044004832b15320efa008c39f0021004e094801280233864004831b153200e413f832b0d7e122c32b804f217e150c00887350a92006c0e785f1011e0324429816102523e4c2f588508037002435f848b0cae013c2e6828f065a01a434b85bd0156006c009c0130169006e004832b1532152401c812880273a9c23390648023152435f848b0cae42fc85d80270012)) (q (ReplayFast.packedGroup 6 0x64014800f00563974057800702de008400b8009003200a472e86150c3a000c32a802d141a2b8400d83310b1e25b2010c009005600540148013002e003c0108adf15e600748088fb30e021fa402286bc8043002401580150052004c00b800500422a5c544801d1c460c2c7d9402180920052004c0290002003c00a8025001200f400283b3005e012401e4015809a005c02580150042001c01680030086003c6078ae500320cc430e8dcd141e0fe400d858f12e100860148c38802b003c00a8af70c2a2bfa00ac0170042013400080171126047c198804b003a00ac00186550046260c0278015008e289a027c519042a3bac825404d800a12dc54d404b8056318c30a8c6a80930cc41d98e6d1bde083c0f74045808a00640084003a1ce000a023c2fd00050046008844e808b004409e40438d16000a020c011173100fe0088b06807b0044056403b80222e5a01cc01114bd00de0088a5c806b00445ce403380222af2004c00300122b5430a8ad880630e7c001402f89a629f2016c6bf000500ae70080028043308c01080030a3209dc700889d184e0074003904c805314f4001402786621a1400c85ad0ad5007e54c8002802719f433f80ae8023000c2a480130006151c360832b00fa004200bc5490005004e001839d1c020044195818319e203b426b8f268023000c54c80030b4e007a007c5430005002e00480038006002c00180170025000e001811d001e1864008402380321bf200fc39b08010036235800c803b112400640158ade005200bc009016500062a380010007003c30a800316b5004e00180708023000c4e3400f80062d92005c0031445001e2ff800c8007001c0058f6d012e000a005c079000f000c29f800f008e22045ae4003802201e40098011000e007408d80030016212a001c003002e029c3eb875b17dd000e0038017003e00441c582a70005007e003801700260e2c2a2800d0022003c0bd8061003e1044594401f9b7e000a00bc035042e001e0098007001e359449b4013802201e40078b308023007c0088355026208e469080068023013400980a70f9e1d4400380170472007c0148697068a047c0118010802f007c28b801f030200bc01386970162007c0178029081a06f400a856d014e1f3c0d1850909d612540ce842f0056005c3a08809068500ae01380a70fae1c0c01586190b2a287a015c027014e1f5c381859518bd00a64de86191669004e1e3801f00261a5c011c02309ba3db2009c0071aca23ec30f80131235009e000801f801e157a00ec89b000f0014007801d000e013469a84df000a383c522401d803e0dfc002801c800f0014525899d003e003c1bf8006803f00140078a47000a014400eca4b0c32262a009c4dd0025003e30d8615165613740068169031a029c3e7800f0256007430a801f168214cc2d08b35082a37e200fc01f0c2a24ea00fc61502d2063405387cf003e14cc0ba8b34803f18545a0801d803e063405387cf034613740068801003a05a4007812b0052046c30a8b35004e0c4c2068df88053007c0c680a70f9e05a4095878d0c2a009e2d0893a803f063405387cf0346137400688010c2a2cd40c680a7003a18543eb8703025616f4114853f1622438404f401d831a029c00f8533002a137400684a30c2a2d0400e8b66803f063405387cf0346137400680151cd2007a00ec7cd0f2242143e787971df6007417990f4803b13c404c90eb017641e2005c00b003a0864023401d840a007200fc6151669007686080a68007000c04e401b8006424a00bc00306c5004e00580351a36002c00980050d2e02cc11c8023002e013434f87cf0ea2141c48440178472002c000804d0d3e1f3c3a880051c1e00c2009c0350016025c0058399000233c4362832b09923c0c8878454801700d4005853f0026100c5008046802714cc005c00b002e085c0094017873202a200acb490c322d2400a89bf002e2d142c08080802f18545a44015802e006c00a801f002e054a00dc5470029006620a800c802f00a400e80270056005c00d80a700321f3a015c0170acd007600a80010039009e00a8005004e001400a861b09be29ca014c53f0029009e0008a8c803f0004624401982ea2cb200bc001002b001400b8019146a01645228a9f0029005e00a80170012007c4b98c4315322b9c17c8058803f005c54c801f0e9e421402c801507c62aaa00fc017010a17041cf87f520a5005600b8543002a02b400a8019157600544a4800514b2047c00b88930a7a2e4200cca99002f011c00b8409189e18640598a16802f01347078058802b005c01380150032284430f8be90c3a310c467801e804f006401380011425009e00c8001188d006600c83a3004e005200cc047002f00540148b4b014e1f5c3818059002e08bc1d782f0802f00b40028019002e00aa016c02d00522d2c02c80150066281c117886d075e081467740338c3a2d12016c005005a292c30a8619151a016c4c9402d8a6600aa00bc0291696016433a8015001e005c11c834d01b900ae0148b4b0106185430c802b00b6021a015c02900c62d2a014ca990029006e6b28c10802b006c00a801d82922d1200ac01b002a312400a81528037006c00a805b1bad006e00d805b009a010c04489aa8037001400a8a9102922a3402d801989b6264a00ac549001a00142a1839d0a7a) (q (ReplayFast.packedGroup 2 0xec0138032800f397400c8035003a3ecc38087e900221af2002c005007200dc00e80192021000e0028021096e005c0048021003200540018655005a00a4000802b001e006c85e878b0f0a1ba40118aef0b2e001c0064023a10a0f8a00dc01915ba1874198861b1412163c5ef801b12d1003e00b80090042) (ReplayFast.packedGroup 0 0x18801f0016002401580150052004c00b8001000600fc00280070082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32459 : (runProg 6 (evenMask 217) (s32459,get4 s32459 0) p32459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h47 h54 h64 h76 h84 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R Z5273 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5746 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6672,Z2674,Z2674⟩⟩,⟨⟨Z194,(R (R Z4414 u29 29) u93 93),Z194,Z194⟩,⟨(R u84 Z997 84),Z5376,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1873,Z5974,Z1873,Z1873⟩,⟨(R u57 Z3031 57),Z6817,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4925,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R Z5509 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6188,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z6964,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z589 76),Z5045,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u84 Z1422 84),(R Z5604 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2434,Z6414,Z2434,Z2434⟩,⟨Z3668,Z7181,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4236,(R Z7646 u28 28),(R u65 Z25 65)⟩,⟨Z808,Z5298,Z808,Z808⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2825,(R Z6728 u47 47),Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4497 u117 117),Z290,Z290⟩,⟨Z1023,(R (R Z5418 u29 29) u93 93),Z1023,Z1023⟩,⟨(R Z1923 u117 117),Z6008,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3119 u116 116),(R Z6847 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),Z4959,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2213 u44 44),Z6240,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3455,(R Z7006 u47 47),Z3455,Z3455⟩⟩,⟨⟨Z647,Z5209,Z647,Z647⟩,⟨(R u126 Z1539 126),(R Z5642 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u104 Z2488 104),Z6492,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3760,(R Z7292 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4315 u29 29) u93 93),(R (R Z7739 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z5330 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R (R Z5813 u117 117) u127 127),Z1767,Z1767⟩,⟨(R u57 Z2941 57),Z6756,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1092 54),(R Z5439 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),(R (R Z6881 u47 47) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,Z4979,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5555 u29 29) u93 93) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6296,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3522,Z7061,Z3522,Z3522⟩⟩,⟨⟨Z684,(R (R Z5228 u29 29) u93 93),Z684,Z684⟩,⟨(R (R Z1602 u93 93) u127 127),Z5685,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u54 Z2573 54),(R Z6542 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3833,Z7377,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4379 u29 29) u93 93),(R Z7784 u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R Z5351 u127 127),Z915,Z915⟩,⟨Z1818,(R Z5853 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2960 121),Z6787,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4676,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5477 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6120,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨Z545,Z5010,Z545,Z545⟩,⟨Z1369,(R (R Z5579 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3615,(R Z7130 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z705,Z5253,Z705,Z705⟩,⟨Z1649,Z5719,Z1649,Z1649⟩,⟨Z2637,Z6600,Z2637,Z2637⟩,⟨Z3880,Z7454,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4114,(R Z7602 u47 47),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),Z5278,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z5755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6712 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4420 u29 29) u93 93) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z5384,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1883,Z5984,Z1883,Z1883⟩,⟨(R u121 Z3046 121),(R Z6826 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4933 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R (R Z5513 u29 29) u93 93),Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6200,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3415,(R Z6972 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z593 76),Z5193,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1427,Z5612,Z1427,Z1427⟩,⟨Z2449,(R Z6438 u47 47),Z2449,Z2449⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4251 u127 127),(R Z7665 u116 116),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5303 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5784 u117 117),Z1754,Z1754⟩,⟨Z2839,Z6733,Z2839,Z2839⟩⟩,⟨⟨Z295,(R Z4510 u127 127),Z295,Z295⟩,⟨(R Z1049 u29 29),(R (R Z5422 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u54 Z1943 54),(R Z6024 u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 Z3199 126),(R Z6854 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4964,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),(R (R Z5536 u29 29) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2221 108),(R Z6256 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3471,Z7016,Z3471,Z3471⟩⟩,⟨⟨Z652,Z5213,Z652,Z652⟩,⟨(R u126 Z1545 126),Z5656,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6506,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3787,Z7301,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R Z7748 u28 28),(R u1 Z45 1)⟩,⟨Z897,(R (R Z5335 u29 29) u93 93),Z897,Z897⟩,⟨Z1773,Z5826,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6762 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4594,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,(R Z5450 u117 117),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6074,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3317,Z6886,Z3317,Z3317⟩⟩,⟨⟨(R Z516 u12 12),Z4983,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1331,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1331,Z1331⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6310 u28 28),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨Z690,(R (R (R Z5234 u29 29) u93 93) u127 127),Z690,Z690⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2596,(R (R Z6560 u28 28) u47 47),Z2596,Z2596⟩,⟨Z3840,(R Z7409 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4391 u29 29) u93 93),(R Z7796 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5358,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,(R Z5862 u127 127),Z1834,Z1834⟩,⟨(R u121 Z2964 121),(R Z6796 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4692 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5484 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),(R Z6132 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3353,Z6923,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z577 76),Z5022,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1375,Z1375⟩,⟨(R u126 Z2377 126),Z6368,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3620,(R Z7142 u47 47),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,Z5725,Z1656,Z1656⟩,⟨Z2656,(R Z6620 u47 47),Z2656,Z2656⟩,⟨Z3885,(R Z7466 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R Z7610 u116 116),(R u1 Z16 1)⟩,⟨(R u76 Z785 76),Z5285,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,Z5762,Z1723,Z1723⟩,⟨Z2735,Z6716,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4431,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),Z5395,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z5992 u28 28),Z1894,Z1894⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2173 108),Z6208,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3427,Z6985,Z3427,Z3427⟩⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨(R u76 Z1432 76),Z5617,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2453 u127 127),Z6452,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3716,(R (R Z7254 u28 28) u47 47),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5314,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5795 u127 127),Z1758,Z1758⟩,⟨(R u120 Z2858 120),Z6742,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4531,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5426 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,Z6032,Z1957,Z1957⟩,⟨(R u126 Z3205 126),(R Z6860 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4969 u29 29) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R (R Z5545 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6266,Z2241,Z2241⟩,⟨Z3500,(R Z7024 u47 47),Z3500,Z3500⟩⟩,⟨⟨Z663,Z5217,Z663,Z663⟩,⟨Z1558,(R Z5662 u127 127),Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z6524 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3805,(R Z7329 u47 47),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u117 117),(R (R Z7757 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5340,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,(R (R Z5834 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u121 Z2952 121),Z6773,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4630,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R Z5463 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R Z6092 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z6890,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),Z4991,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1339,(R (R Z5567 u29 29) u93 93),Z1339,Z1339⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6320,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3564,(R Z7097 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z695,Z5238,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5703 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6572,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3860,(R Z7424 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4400 u29 29) u93 93),(R (R Z7815 u47 47) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z945 84),Z5363,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5954,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4704,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5490 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6148,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z6929 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5028 u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1386,Z5590,Z1386,Z1386⟩,⟨(R u126 Z2386 126),Z6380,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,(R Z7155 u47 47),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),Z5262,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R Z5734 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),(R Z6642 u47 47),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3947,Z7494,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,Z7617,(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R Z5291 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1734,Z5768,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6721 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z268,Z4464,Z268,Z268⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5404 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1919,Z6000,Z1919,Z1919⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4954,Z436,Z436⟩,⟨(R u120 Z1212 120),(R (R Z5525 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2189,(R Z6226 u116 116),Z2189,Z2189⟩,⟨Z3445,(R (R Z6998 u28 28) u47 47),Z3445,Z3445⟩⟩,⟨⟨Z629,(R Z5204 u117 117),Z629,Z629⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5633,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6468,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3737,(R Z7270 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4300 u117 117),(R Z7716 u116 116),(R u1 Z37 1)⟩,⟨Z864,Z5321,Z864,Z864⟩,⟨Z1762,(R Z5806 u127 127),Z1762,Z1762⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6749,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4555,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5433,Z1079,Z1079⟩,⟨(R Z1975 u118 118),Z6048,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6866 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4974 u29 29) u93 93),Z484,Z484⟩,⟨(R u121 Z1271 121),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2276 108),(R Z6284 u47 47),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3506,Z7046,Z3506,Z3506⟩⟩,⟨⟨Z679,(R (R Z5223 u29 29) u93 93),Z679,Z679⟩,⟨Z1584,Z5670,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R Z7356 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4372 u29 29) u93 93),(R Z7774 u116 116),(R u65 Z70 65)⟩,⟨Z907,Z5344,Z907,Z907⟩,⟨Z1814,Z5841,Z1814,Z1814⟩,⟨(R u121 Z2956 121),(R Z6783 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R Z5469 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6104,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3325,Z6894,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z529 76),Z5000,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1358,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1358,Z1358⟩,⟨Z2334,(R Z6338 u47 47),Z2334,Z2334⟩,⟨Z3572,(R Z7118 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z701,Z5247,Z701,Z701⟩,⟨Z1638,(R Z5713 u117 117),Z1638,Z1638⟩,⟨Z2623,(R Z6590 u47 47),Z2623,Z2623⟩,⟨Z3864,(R Z7444 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4405 u29 29) u93 93) u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z952 84),Z5371,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1857 104),Z5964,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3021 57),Z6810,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4732 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5499 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z6939,Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5034,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1391,Z5598,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3656,(R (R Z7170 u47 47) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),Z5268,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R Z5739 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2664 u116 116),Z6652,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4060,(R Z7578 u28 28),Z4060,Z4060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4098,(R (R Z7594 u28 28) u47 47),(R u1 Z5 1)⟩,⟨Z754,Z5275,Z754,Z754⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R (R Z6702 u47 47) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4415 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5380,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1874,Z5976,Z1874,Z1874⟩,⟨(R u57 Z3032 57),(R Z6819 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4928,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),(R (R Z5510 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6192,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5046 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u76 Z1423 76),Z5606,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2438,Z6416,Z2438,Z2438⟩,⟨Z3670,Z7193,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4240 u117 117),(R (R Z7650 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z811,(R Z5299 u117 117),Z811,Z811⟩,⟨Z1746,(R Z5778 u127 127),Z1746,Z1746⟩,⟨Z2836,(R Z6729 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z292,(R Z4498 u117 117),Z292,Z292⟩,⟨(R Z1044 u29 29),(R (R Z5419 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1924,(R Z6018 u47 47),Z1924,Z1924⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6848,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4960,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R (R Z5533 u29 29) u93 93),Z1222,Z1222⟩,⟨(R (R Z2214 u44 44) u47 47),Z6244,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3456,(R Z7007 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z649 u93 93),Z5210,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1541 126),(R Z5643 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2489 104),(R Z6496 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3762,Z7298,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4316 u29 29) u93 93),(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R (R Z5332 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1768,Z5817,Z1768,Z1768⟩,⟨(R u57 Z2945 57),Z6757,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4576 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5443,Z1103,Z1103⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6062 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6883 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z509,Z4980,Z509,Z509⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5558 u29 29) u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6300,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3524,Z7062,Z3524,Z3524⟩⟩,⟨⟨Z686,(R (R Z5229 u29 29) u93 93),Z686,Z686⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5686 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2576,(R Z6544 u28 28),Z2576,Z2576⟩,⟨Z3835,(R Z7380 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4383 u29 29) u93 93),(R Z7785 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5354,Z917,Z917⟩,⟨Z1821,(R Z5856 u127 127),Z1821,Z1821⟩,⟨(R u121 Z2961 121),(R Z6790 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5479,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6124,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3341,Z6910,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z573 76),(R Z5011 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1372,Z1372⟩,⟨Z2345,Z6356,Z2345,Z2345⟩,⟨Z3616,(R Z7131 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z707 7),(R Z5254 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,Z5720,Z1653,Z1653⟩,⟨Z2651,Z6602,Z2651,Z2651⟩,⟨Z3881,(R Z7458 u47 47),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4116,(R Z7603 u116 116),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z5280,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5757 u117 117),Z1706,Z1706⟩,⟨(R u54 Z2722 54),Z6713,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4422,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z5388,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,Z5986,Z1885,Z1885⟩,⟨(R u121 Z3047 121),(R Z6829 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R (R Z5514 u29 29) u93 93),Z1184,Z1184⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6202,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3422,Z6975,Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z5194 u29 29) u93 93),Z599,Z599⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5613 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2450 u127 127),(R Z6440 u47 47),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3712,Z7220,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4259 u29 29) u93 93),(R Z7671 u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),(R Z5308 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,(R (R Z5785 u117 117) u127 127),Z1755,Z1755⟩,⟨(R Z2848 u56 56),Z6735,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z296,Z4514,Z296,Z296⟩,⟨(R Z1070 u93 93),(R (R Z5423 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1951 104),Z6026,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3200 126),Z6855,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,(R (R Z4966 u29 29) u93 93),Z473,Z473⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2222 108),Z6258,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3472,(R Z7019 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z653,Z5214,Z653,Z653⟩,⟨(R u126 Z1546 126),Z5657,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6508,Z2507,Z2507⟩,⟨Z3789,Z7313,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4342,(R (R Z7751 u28 28) u47 47),(R u65 Z62 65)⟩,⟨Z899,(R (R (R Z5336 u29 29) u93 93) u117 117),Z899,Z899⟩,⟨Z1787,(R Z5827 u127 127),Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z6764,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4602,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5452,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z6076,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),Z4985,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1336,(R (R Z5564 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u108 Z2289 108),(R Z6312 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3548,Z7075,Z3548,Z3548⟩⟩,⟨⟨Z691,Z5235,Z691,Z691⟩,⟨Z1614,(R Z5694 u117 117),Z1614,Z1614⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z6562 u28 28) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3854,(R Z7413 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4392 u29 29) u93 93),Z7797,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R Z5359 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5865 u117 117) u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6797,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4694 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5487 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z578 76),Z5023,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1376,Z5587,Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z6370,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3633,Z7145,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),Z5259,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,(R Z5728 u117 117),Z1657,Z1657⟩,⟨Z2657,(R Z6622 u116 116),Z2657,Z2657⟩,⟨Z3886,(R Z7471 u47 47),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4199 u29 29) u93 93),Z7612,(R u1 Z17 1)⟩,⟨(R u76 Z790 76),Z5286,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,(R Z5764 u117 117),Z1724,Z1724⟩,⟨(R Z2745 u61 61),Z6718,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,Z4450,Z247,Z247⟩,⟨(R u84 Z1013 84),(R Z5396 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨(R u121 Z3060 121),(R Z6837 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4951 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u56 56),(R (R Z5519 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2177 108),Z6212,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3428,(R Z6992 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z623 u29 29),Z5200,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5619,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2454,(R Z6456 u28 28),Z2454,Z2454⟩,⟨Z3722,(R (R Z7255 u28 28) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4275,(R (R Z7695 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5318,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,Z5796,Z1759,Z1759⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6745 u47 47),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4540 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5427 u29 29) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z1961 104),Z6036,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3206 126),(R Z6861 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4971 u29 29) u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1250 57),(R (R Z5546 u29 29) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6268,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3501,(R Z7025 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5218 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1560,Z5666,Z1560,Z1560⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3806,Z7336,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4364,(R (R (R Z7766 u28 28) u47 47) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5341,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1805,(R Z5837 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2953 121),(R Z6776 u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4635 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,Z5466,Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z6094 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z6891 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z523 76),Z4996,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1340,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1340,Z1340⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6322,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3566,Z7100,Z3566,Z3566⟩⟩,⟨⟨Z696,Z5241,Z696,Z696⟩,⟨Z1633,(R (R Z5704 u117 117) u127 127),Z1633,Z1633⟩,⟨Z2613,Z6574,Z2613,Z2613⟩,⟨Z3861,(R Z7432 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4402 u29 29) u93 93),(R Z7817 u116 116),(R Z163 u12 12)⟩,⟨(R u84 Z947 84),Z5365,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1851 104),Z5956,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4706 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5494,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2097 57),(R Z6158 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,Z6935,Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5030,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1388,Z5592,Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R Z6390 u47 47),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,(R Z7156 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z739 71),(R Z5264 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5736,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z6644 u47 47),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3955,(R (R Z7529 u28 28) u116 116),Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R Z7621 u116 116),(R u65 Z21 65)⟩,⟨Z798,Z5292,Z798,Z798⟩,⟨Z1735,(R Z5770 u117 117),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6723,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z269,Z4470,Z269,Z269⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5407 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1920 u117 117),Z6002,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6842 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4955,Z440,Z440⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5526 u29 29) u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2204,(R Z6228 u116 116),Z2204,Z2204⟩,⟨Z3446,(R (R Z6999 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z632,Z5206,Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z5634 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2482 104),Z6472,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3756,(R Z7275 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R Z7733 u28 28),(R u1 Z38 1)⟩,⟨Z873,(R (R Z5327 u29 29) u93 93),Z873,Z873⟩,⟨Z1763,(R Z5807 u117 117),Z1763,Z1763⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6751,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4559,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z5435,Z1082,Z1082⟩,⟨Z1977,Z6052,Z1977,Z1977⟩,⟨(R (R Z3233 u61 61) u64 64),Z6868,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z485,(R (R (R Z4975 u29 29) u93 93) u117 117),Z485,Z485⟩,⟨(R u121 Z1276 121),(R (R Z5552 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6286 u116 116),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3517,(R Z7051 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z680,(R (R Z5224 u29 29) u93 93),Z680,Z680⟩,⟨Z1585,(R Z5671 u127 127),Z1585,Z1585⟩,⟨(R Z2556 u117 117),(R Z6536 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3824,(R (R Z7359 u28 28) u47 47),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4374 u29 29) u93 93),(R Z7779 u47 47),(R u65 Z71 65)⟩,⟨Z908,Z5345,Z908,Z908⟩,⟨Z1815,(R Z5842 u127 127),Z1815,Z1815⟩,⟨(R u121 Z2957 121),Z6784,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4666,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u118 118),(R Z5472 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6108,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3326,Z6895,Z3326,Z3326⟩⟩,⟨⟨Z531,(R Z5001 u127 127),Z531,Z531⟩,⟨(R Z1363 u28 28),(R (R Z5575 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,(R Z6340 u47 47),Z2336,Z2336⟩,⟨Z3575,Z7121,Z3575,Z3575⟩⟩,⟨⟨Z702,Z5248,Z702,Z702⟩,⟨Z1639,Z5715,Z1639,Z1639⟩,⟨Z2632,(R Z6592 u47 47),Z2632,Z2632⟩,⟨Z3866,(R Z7446 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z958,(R Z5372 u127 127),Z958,Z958⟩,⟨(R u108 Z1859 108),Z5968,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3022 57),Z6811,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4922,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1165 71),Z5501,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z6176,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,Z6940,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z586 76),(R Z5035 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1392,Z5599,Z1392,Z1392⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3661,(R Z7172 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z746 71),Z5269,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6664 u47 47),Z2665,Z2665⟩,⟨(R (R Z4067 u29 29) u93 93),(R Z7588 u28 28),(R (R Z4067 u29 29) u93 93),(R (R Z4067 u29 29) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R (R Z7595 u28 28) u116 116),(R u1 Z6 1)⟩,⟨Z758,(R Z5276 u127 127),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z6704 u47 47) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4416 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z5381 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,Z5980,Z1876,Z1876⟩,⟨(R u57 Z3033 57),Z6822,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4929,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R (R Z5511 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z6194 u28 28),Z2136,Z2136⟩,⟨Z3390,(R Z6968 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5050 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 Z1425 84),Z5608,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2440,Z6424,Z2440,Z2440⟩,⟨Z3707,Z7195,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,(R Z7657 u47 47),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5781,Z1750,Z1750⟩,⟨Z2837,Z6730,Z2837,Z2837⟩⟩,⟨⟨Z293,(R Z4500 u117 117),Z293,Z293⟩,⟨Z1046,(R (R Z5420 u29 29) u93 93),Z1046,Z1046⟩,⟨Z1931,(R Z6020 u47 47),Z1931,Z1931⟩,⟨(R u126 Z3195 126),Z6849,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4961,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),(R (R Z5534 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2219 108),Z6248,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3469,Z7009,Z3469,Z3469⟩⟩,⟨⟨(R Z650 u93 93),Z5211,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5646 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6498,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3763,Z7299,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R (R Z7745 u28 28) u47 47),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R (R Z5333 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,(R Z5822 u127 127),Z1770,Z1770⟩,⟨(R u57 Z2946 57),Z6758,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4584,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,Z5444,Z1104,Z1104⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6064 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6884,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4981,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5560 u29 29) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6304,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z687,(R (R (R Z5231 u29 29) u93 93) u117 117),Z687,Z687⟩,⟨(R Z1604 u127 127),(R Z5689 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u54 Z2579 54),(R Z6548 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3837,(R Z7396 u47 47),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4384 u29 29) u93 93),(R (R Z7794 u47 47) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z5356,Z928,Z928⟩,⟨Z1822,(R Z5858 u117 117),Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z6791 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5480 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6128,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3351,(R Z6915 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z574 76),Z5019,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1373,Z1373⟩,⟨Z2346,Z6360,Z2346,Z2346⟩,⟨Z3618,(R (R Z7135 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),Z5256,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,(R Z5721 u117 117),Z1654,Z1654⟩,⟨Z2652,Z6604,Z2652,Z2652⟩,⟨Z3882,(R Z7459 u116 116),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4119 u127 127),Z7605,(R u1 Z14 1)⟩,⟨Z782,(R Z5281 u117 117),Z782,Z782⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,⟨(R u54 Z2723 54),Z6714,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5391,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,Z5988,Z1888,Z1888⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4937,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R (R Z5515 u29 29) u93 93),Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),Z6204,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,(R Z6979 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z606,Z5195,Z606,Z606⟩,⟨(R u84 Z1429 84),Z5615,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2451 u127 127),(R Z6444 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3713,(R Z7225 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4260 u29 29) u93 93),Z7672,(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R (R Z5309 u117 117) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z5790,Z1756,Z1756⟩,⟨(R Z2850 u56 56),Z6740,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z297,Z4523,Z297,Z297⟩,⟨(R Z1072 u117 117),(R (R Z5424 u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),Z6028,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z3202 126),Z6856,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,(R (R Z4967 u29 29) u93 93),Z476,Z476⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5543 u29 29) u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 Z2224 108),Z6260,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3488,(R Z7020 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z654,Z5215,Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z5659 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3799,(R Z7322 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4347,(R (R Z7752 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R (R Z5338 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1788,(R Z5831 u127 127),Z1788,Z1788⟩,⟨(R u121 Z2950 121),(R Z6769 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4618 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1110,Z5458,Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z6080,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z519,Z4986,Z519,Z519⟩,⟨Z1337,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1337,Z1337⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨Z692,Z5236,Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6564 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3858,Z7416,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4394 u29 29) u93 93),Z7802,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z5361,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5868 u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6798,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4696 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5488,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z6136,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5025 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1379,Z5588,Z1379,Z1379⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,(R Z7150 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5731 u127 127),Z1658,Z1658⟩,⟨Z2658,Z6628,Z2658,Z2658⟩,⟨Z3931,(R Z7472 u116 116),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4200 u29 29) u93 93),(R Z7615 u47 47),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R Z5288 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1726,Z5766,Z1726,Z1726⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6719,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z259,(R Z4453 u117 117),Z259,Z259⟩,⟨(R u84 Z1017 84),Z5397,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,Z5996,Z1899,Z1899⟩,⟨(R Z3069 u127 127),(R Z6839 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4952 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5522 u29 29) u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,(R Z6222 u47 47),Z2180,Z2180⟩,⟨Z3441,(R Z6994 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z625 u29 29),Z5202,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1435 84),Z5626,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),Z6460,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3733,Z7258,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,Z4283,(R Z7702 u47 47),Z35⟩,⟨(R u65 Z854 65),Z5319,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5802,Z1760,Z1760⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6746 u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4548,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1076,(R (R Z5429 u29 29) u93 93),Z1076,Z1076⟩,⟨(R u104 Z1963 104),Z6040,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3209 126),Z6862,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4972 u29 29) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2274 108),Z6272,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3503,(R (R Z7034 u47 47) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5221 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),Z5667,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2542 121),(R Z6528 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3820,(R Z7353 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4369 u29 29) u93 93),(R (R Z7768 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5342,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1808,Z5838,Z1808,Z1808⟩,⟨(R u121 Z2954 121),Z6780,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),Z5467,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),(R Z6096 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3323,Z6892,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z525 76),Z4997,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R (R Z5570 u29 29) u93 93),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6324,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z7105 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z699,Z5242,Z699,Z699⟩,⟨Z1635,Z5710,Z1635,Z1635⟩,⟨Z2619,Z6576,Z2619,Z2619⟩,⟨Z3862,Z7437,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4403 u29 29) u93 93),(R Z7821 u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z5367,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1853 108),Z5960,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4716 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5495 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z6160 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),Z5031,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1389,(R Z5594 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2390 126),(R Z6392 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,Z7157,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z740 71),Z5266,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5737 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2662 u116 116),(R Z6646 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4056,(R Z7568 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4216,Z7622,(R u65 Z22 65)⟩,⟨(R u76 Z801 76),(R Z5294 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1741,Z5774,Z1741,Z1741⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6724,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z270,Z4490,Z270,Z270⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5411 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1921 u117 117),Z6004,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6845 u28 28) u47 47),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z446,Z4956,Z446,Z446⟩,⟨(R u84 Z1219 84),(R (R Z5527 u29 29) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6232,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3451,Z7002,Z3451,Z3451⟩⟩,⟨⟨Z638,(R Z5207 u127 127),Z638,Z638⟩,⟨(R u76 Z1439 76),Z5638,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6484 u47 47),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3758,(R Z7276 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨Z882,(R (R Z5328 u29 29) u93 93),Z882,Z882⟩,⟨Z1764,Z5809,Z1764,Z1764⟩,⟨(R u57 Z2939 57),Z6752,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4562,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z5436,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6871 u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4977 u29 29) u93 93),Z486,Z486⟩,⟨(R u121 Z1277 121),(R (R Z5553 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6288 u116 116),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3519,Z7059,Z3519,Z3519⟩⟩,⟨⟨Z681,(R (R Z5225 u29 29) u93 93),Z681,Z681⟩,⟨(R Z1600 u93 93),Z5675,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,⟨Z3825,Z7364,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4375 u29 29) u93 93),(R Z7780 u116 116),Z88⟩,⟨Z909,Z5346,Z909,Z909⟩,⟨Z1816,(R Z5846 u127 127),Z1816,Z1816⟩,⟨(R u121 Z2958 121),Z6785,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4671 u127 127),Z334,Z334⟩,⟨(R Z1128 u118 118),Z5474,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6112,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3328,(R Z6898 u47 47),Z3328,Z3328⟩⟩,⟨⟨Z535,Z5006,Z535,Z535⟩,⟨(R Z1364 u28 28),(R (R (R Z5576 u29 29) u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,(R Z6344 u116 116),Z2339,Z2339⟩,⟨Z3609,(R Z7126 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z703,Z5251,Z703,Z703⟩,⟨Z1640,(R Z5716 u127 127),Z1640,Z1640⟩,⟨Z2634,(R Z6594 u116 116),Z2634,Z2634⟩,⟨Z3868,(R (R Z7450 u28 28) u47 47),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z961,Z5373,Z961,Z961⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5970,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z3029 57),Z6812,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,(R (R Z4923 u29 29) u93 93),Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5502 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6180,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z6944 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5042,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1393,Z5602,Z1393,Z1393⟩,⟨Z2428,(R Z6410 u28 28),Z2428,Z2428⟩,⟨Z3663,Z7173,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z5270,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5742 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z6666 u116 116),Z2668,Z2668⟩,⟨(R (R Z4068 u29 29) u93 93),(R Z7589 u28 28),(R (R Z4068 u29 29) u93 93),(R (R Z4068 u29 29) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4108 u117 117),(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨Z774,Z5277,Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5752 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z6708 u47 47),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z5382,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5982,Z1879,Z1879⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4931,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),(R (R Z5512 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z6196 u28 28),Z2145,Z2145⟩,⟨Z3413,(R Z6969 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5052 u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u76 Z1426 76),Z5611,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2448 u127 127),Z6428,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3708,(R Z7200 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4248,(R Z7658 u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5302 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5782 u127 127),Z1752,Z1752⟩,⟨Z2838,Z6732,Z2838,Z2838⟩⟩,⟨⟨Z294,Z4508,Z294,Z294⟩,⟨(R Z1047 u29 29),(R (R Z5421 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u54 Z1934 54),(R Z6022 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3198 126),(R Z6853 u47 47),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4962 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1224 120),(R (R Z5535 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2220 108),Z6252,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3470,(R Z7014 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),Z5212,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1544 126),(R (R Z5649 u117 117) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6500,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3776,Z7300,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R (R Z7746 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R (R Z5334 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,(R Z5824 u117 117),Z1771,Z1771⟩,⟨(R u57 Z2947 57),(R Z6761 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4588 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5447,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6068,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4982,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1320,(R (R Z5561 u29 29) u93 93),Z1320,Z1320⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6308,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨Z689,(R (R Z5233 u29 29) u93 93),Z689,Z689⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5692 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2584 u58 58),(R (R Z6558 u28 28) u47 47),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3839,Z7404,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4390 u29 29) u93 93),(R Z7795 u47 47),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z5357,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1828,(R (R Z5859 u117 117) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2963 121),Z6792,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4691 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5482,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6130 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5021,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1374,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1374,Z1374⟩,⟨Z2347,(R Z6364 u28 28),Z2347,Z2347⟩,⟨Z3619,Z7138,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R Z5257 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R Z5724 u127 127),Z1655,Z1655⟩,⟨Z2655,(R Z6618 u47 47),Z2655,Z2655⟩,⟨Z3883,Z7461,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4192,(R Z7609 u47 47),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),(R Z5284 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,(R Z5760 u127 127),Z1713,Z1713⟩,⟨(R u54 Z2729 54),Z6715,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4428,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),Z5392,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u121 Z3058 121),Z6832,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4938 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R Z5516 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6206,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R Z6980 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z620 u29 29),Z5196,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1431 84),(R Z5616 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2452 u127 127),Z6448,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3715,(R Z7250 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4263,(R Z7676 u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5313 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5794,Z1757,Z1757⟩,⟨(R u120 Z2857 120),Z6741,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4530,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5425 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1954 104),Z6030,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3203 126),Z6857,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4968 u29 29) u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1235,(R (R Z5544 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2233,Z6264,Z2233,Z2233⟩,⟨Z3498,Z7021,Z3498,Z3498⟩⟩,⟨⟨Z657,Z5216,Z657,Z657⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6522 u47 47),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3800,Z7325,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R Z7753 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5339 u29 29) u93 93) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1789,(R Z5833 u117 117),Z1789,Z1789⟩,⟨(R u121 Z2951 121),Z6772,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4624,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R Z5460 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6090 u47 47),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3320,Z6889,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z520 76),(R Z4990 u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1338,(R (R Z5566 u29 29) u93 93),Z1338,Z1338⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6316,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3563,(R Z7080 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z693,Z5237,Z693,Z693⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),(R Z6568 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3859,(R Z7421 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4399 u29 29) u93 93),(R Z7806 u116 116),Z141⟩,⟨Z943,(R Z5362 u127 127),Z943,Z943⟩,⟨(R u108 Z1846 108),(R (R Z5871 u117 117) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6800,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4702,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5489,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6144,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z580 76),Z5027,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,Z5589,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6376,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3644,Z7152,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),Z5261,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨Z2659,Z6632,Z2659,Z2659⟩,⟨Z3935,(R Z7491 u28 28),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4206,(R Z7616 u116 116),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),Z5290,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R Z5767 u127 127),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6720,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z267,Z4462,Z267,Z267⟩,⟨(R (R u84 Z1018 84) u116 116),Z5403,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,Z5998,Z1902,Z1902⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4953,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R Z5523 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,(R Z6224 u47 47),Z2187,Z2187⟩,⟨Z3443,(R Z6995 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z626,Z5203,Z626,Z626⟩,⟨(R u76 Z1436 76),Z5632,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z6464,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3735,Z7265,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4284,(R Z7710 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5320,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,(R Z5803 u117 117),Z1761,Z1761⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6748,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4551 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R (R Z5430 u29 29) u93 93) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1965 104),Z6044,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6863,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4973 u29 29) u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),(R (R Z5549 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6282 u47 47),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3505,(R Z7035 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5222 u29 29) u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1577 u29 29),(R Z5668 u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3821,(R Z7355 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4371 u29 29) u93 93),Z7769,(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5343,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1813,(R Z5839 u117 117),Z1813,Z1813⟩,⟨(R u121 Z2955 121),Z6782,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4650,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),Z5468,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6100,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3324,Z6893,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z526 76),(R Z4998 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1355,(R (R Z5572 u29 29) u93 93),Z1355,Z1355⟩,⟨Z2330,Z6328,Z2330,Z2330⟩,⟨Z3570,(R Z7108 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z700,(R Z5243 u117 117),Z700,Z700⟩,⟨Z1637,Z5711,Z1637,Z1637⟩,⟨Z2620,Z6580,Z2620,Z2620⟩,⟨Z3863,(R Z7442 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4404 u29 29) u93 93),(R Z7832 u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z950 84),(R Z5369 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5962,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z3020 57),Z6809,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4719 u117 117) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5498 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,Z6938,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),(R Z5032 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1390,(R Z5597 u127 127),Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,(R Z7161 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R Z5267 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z5738,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2663 u116 116),(R Z6648 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4059,Z7571,Z4059,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4234,(R (R Z7630 u47 47) u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z5297 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1743,(R Z5775 u117 117),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6725,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z287,Z4494,Z287,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5414 u117 117) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1922 u117 117),Z6006,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4958,Z459,Z459⟩,⟨(R u84 Z1220 84),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6236,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5208 u29 29) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5639 u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2487 108),(R Z6488 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3759,(R (R Z7290 u47 47) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4313 u29 29) u93 93),(R (R Z7738 u28 28) u47 47),(R u1 Z40 1)⟩,⟨Z884,(R (R Z5329 u29 29) u93 93),Z884,Z884⟩,⟨Z1765,(R Z5810 u127 127),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z6754 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4566,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u54 Z1089 54),Z5437,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1993 7),Z6058,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z491,(R (R (R Z4978 u29 29) u93 93) u127 127),Z491,Z491⟩,⟨Z1288,(R (R Z5554 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6292,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3521,Z7060,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z5227 u29 29) u93 93),Z683,Z683⟩,⟨(R (R Z1601 u93 93) u127 127),Z5682,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u54 Z2572 54),(R Z6540 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3830,Z7370,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4376 u29 29) u93 93),Z7781,(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5347,Z910,Z910⟩,⟨Z1817,(R (R Z5849 u117 117) u127 127),Z1817,Z1817⟩,⟨(R u121 Z2959 121),Z6786,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5475,Z1129,Z1129⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6116,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3333,(R Z6899 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z538,(R Z5008 u117 117),Z538,Z538⟩,⟨Z1368,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1368,Z1368⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3613,(R Z7128 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z704,Z5252,Z704,Z704⟩,⟨Z1642,Z5718,Z1642,Z1642⟩,⟨Z2635,(R Z6596 u116 116),Z2635,Z2635⟩,⟨Z3875,(R (R Z7451 u28 28) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z969,Z5374,Z969,Z969⟩,⟨Z1871,Z5972,Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z6816 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4924,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5505 u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z6184,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,(R Z6961 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5043 u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1421,Z5603,Z1421,Z1421⟩,⟨Z2431,(R Z6412 u28 28),Z2431,Z2431⟩,⟨Z3665,Z7179,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z749 71),Z5271,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5743 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6668 u116 116),Z2669,Z2669⟩,⟨Z4076,(R Z7590 u28 28),Z4076,Z4076⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32459 ok32459)
