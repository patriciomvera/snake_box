import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855247886883911794712) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 1116991671688183860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436448843) (lf 1130484879457419272) (lf 5436448843) (lf 5436448843)) (node (lf 909407) (lf 828755801064947750) (lf 909407) (lf 909407))) (node (node (lf 95118293049477) (lf 8855464059666025971736) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1116992771199942710) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 137999044902938) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 118209782145171) (lf 1008892084881031196) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 1116998268757835840) (lf 106115288719513) (lf 106115288719513)) (node (lf 125909316706469) (lf 138003608223818) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 1826967) (lf 1026915279751970860) (lf 1826967) (lf 1826967)) (node (lf 125907571876035) (lf 1117010363385823308) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454063665) (lf 792710505197600780) (lf 62129454063665) (lf 62129454063665)) (lf 1026919677798285323))) (node (node (node (lf 1597587) (lf 83568923983896) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 100062672142390) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 101166479114282) (lf 3326211) (lf 3326211))) (node (node (lf 5435957257) (lf 810733699934355484) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 109958276907066) (lf 132504104607917) (lf 132504104607917)) (node (lf 745549) (lf 1130496975964553252) (lf 745549) (lf 745549)) (lf 3424565)) (node (node (lf 10330573015638421454856) (lf 1080949679992815644) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953559221) (lf 8486529200181396406336) (lf 12953559221) (lf 12953559221)) (node (lf 131407143526567) (lf 666607517547266056) (lf 131407143526567) (lf 131407143526567)) (lf 3482023)) (node (node (lf 12953329821) (lf 1116987273641803820) (lf 12953329821) (lf 12953329821)) (node (lf 127007083520195) (lf 126450951569484) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 693635711441780756) (lf 811091) (lf 811091)) (lf 963880277192015879))) (node (node (node (lf 11074084997) (lf 900803494398197784) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 8412616117599299239990) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 114361557975114) (lf 3211535) (lf 3211535))) (node (node (lf 1220629) (lf 819740901202378780) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1080981565829988410) (lf 1482805) (lf 1482805)) (node (lf 6510338129) (lf 137999850209318) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 10404224881745549475850) (lf 810742496966901804) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1432179869768663086) (lf 963880277460566088) (lf 1432179869768663086) (lf 1432179869768663086)) (node (lf 62129454227529) (lf 828753600028393480) (lf 62129454227529) (lf 62129454227529)) (lf 3359103)) (node (node (lf 11476967587) (lf 7379562419573154644020) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 8855464093750886432854) (lf 57730333745223) (lf 57730333745223)) (node (lf 991351) (lf 828753600967917590) (lf 991351) (lf 991351)) (lf 136347495645195))) (node (node (node (lf 9740205143286557491204) (lf 8265105198911463276568) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460059301) (lf 1008906378532306998) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775720983) (lf 1130517865746268182) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 114356189331536) (lf 3162395) (lf 3162395))) (node (node (lf 12147990677) (lf 8265006121918684200988) (lf 12147990677) (lf 12147990677)) (node (lf 30239992635415) (lf 131948912394298) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806339) (lf 1130534360165761072) (lf 6778806339) (lf 6778806339)) (lf 3244363)) (node (node (lf 88521223397517) (lf 1026915279751823404) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 8855446071655795523656) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929839) (lf 882780300735184904) (lf 62129856929839) (lf 62129856929839)) (lf 1080949679992307723)) (node (node (lf 99517413499043) (lf 9150485879449511854132) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455614601) (lf 131948912394330) (lf 114912455614601) (lf 114912455614601)) (node (lf 1693419988264484952) (lf 84668301525018) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 6641602569237720039448)))) (node (node (node (node (lf 155655) (lf 819738700165857304) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 8486529193584326639668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 1130493675550572552) (lf 5167996941) (lf 5167996941)) (node (lf 17249018049) (lf 891813892429758502) (lf 17249018049) (lf 17249018049))) (node (node (lf 11544002701) (lf 6715389547731715719196) (lf 11544002701) (lf 11544002701)) (node (lf 7449468967) (lf 105559156588602) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 1130496975696117792) (lf 66526426882073) (lf 66526426882073)) (lf 3375405)) (node (node (lf 18143619768341) (lf 1080949679992700956) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297241) (lf 8486466149786613104704) (lf 136901614297241) (lf 136901614297241)) (node (lf 125909249589412) (lf 138002668781648) (lf 125909249589412) (lf 125909249589412)) (lf 3457381)) (node (node (lf 35736342732825) (lf 963864884297777196) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 7114276940) (lf 125907571875973) (lf 125907571875973)) (node (lf 141303419363537) (lf 101164465602572) (lf 141303419363537) (lf 141303419363537)) (lf 109955995090955))) (node (node (node (lf 872488965) (lf 1080947480969297944) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 864791189114060854) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62128917192781) (lf 1130493675819008012) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 93465468289066) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 8412526031313100505116) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 6040420410) (lf 3691421747) (lf 3691421747)) (node (lf 630813) (lf 137999715745828) (lf 630813) (lf 630813)) (lf 3424567)) (node (node (lf 88520954929289) (lf 1008892085552283676) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685058205) (lf 1035933474525855808) (lf 12685058205) (lf 12685058205)) (node (lf 1108016365720846502) (lf 6272568599774962565128) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424627)) (node (node (lf 15101075617) (lf 8264961099116549947444) (lf 15101075617) (lf 15101075617)) (node (lf 126457260597442) (lf 1117024657037197388) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056439) (lf 828753600833699860) (lf 2056439) (lf 2056439)) (lf 123151745384459))) (node (node (node (lf 13221601413) (lf 900803495471939608) (lf 13221601413) (lf 13221601413)) (node (lf 11544125602) (lf 100061598548022) (lf 11544125602) (lf 11544125602)) (node (lf 1761491) (lf 1130512368053829652) (lf 1761491) (lf 1761491)) (node (lf 3326223) (lf 122058139484248) (lf 3326223) (lf 3326223))) (node (node (lf 10182728842672787832836) (lf 85767007715356) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347742228) (lf 7114276922) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287299617) (lf 1130512369530224682) (lf 53332287299617) (lf 53332287299617)) (lf 3227973)) (node (node (lf 10470252690) (lf 7379517379178834346028) (lf 10470252690) (lf 10470252690)) (node (lf 106115557171377) (lf 963880278534307912) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 765686708410073096) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539327)) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1026943867054456922) (lf 57729796874309) (lf 57729796874309)) (node (lf 974951) (lf 792716003695263766) (lf 974951) (lf 974951)) (lf 702645108646051864))) (node (node (node (lf 13490004101) (lf 9150548914451132366872) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 1080963973643976758) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 1130534358420930582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440925)) (node (node (lf 47832447000599) (lf 8855301932278463594524) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 8265042170506912530496) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789635) (lf 138003608961118) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 88521223348365) (lf 7896071249239915102252) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 9150611991234194735176) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 936823495189987336) (lf 61030076833871) (lf 61030076833871)) (lf 94561892663307)) (node (node (lf 11611185285) (lf 1026919677798481972) (lf 11611185285) (lf 11611185285)) (node (lf 114362699776136) (lf 9150612004428334268512) (lf 114362699776136) (lf 114362699776136)) (node (lf 17181909238) (lf 101165807894560) (lf 17181909238) (lf 17181909238)) (lf 8264916047727113371672)))) (node (node (node (node (lf 286739) (lf 8412535036313332006936) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 864791188308705334) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 138001058430984) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 385041) (lf 7895981168451274506268) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 105560230330426) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426767385) (lf 1130512368859136032) (lf 66526426767385) (lf 66526426767385)) (lf 3522861)) (node (node (lf 48930482233367) (lf 8412679153700431380508) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416622745) (lf 1026926274868363328) (lf 12416622745) (lf 12416622745)) (node (lf 61029942616135) (lf 138003608305758) (lf 61029942616135) (lf 61029942616135)) (lf 3359083)) (node (node (lf 53330676293657) (lf 1080958476085837868) (lf 53330676293657) (lf 53330676293657)) (node (lf 47833655337027) (lf 1035951066443415628) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153054011731837136) (lf 101164465848332) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 125351036928011))) (node (node (node (lf 1409392645) (lf 864774697379168280) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 8486367065097252634678) (lf 101166882275464) (lf 101166882275464)) (node (lf 101553901350691461298454544) (lf 138001058463756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 101166881767472) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 7084369465202851627036) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 7114162234) (lf 3691405347) (lf 3691405347)) (node (lf 6510338139) (lf 1130496976098770982) (lf 6510338139) (lf 6510338139)) (lf 3473723)) (node (node (lf 6789122479188201341064) (lf 1026906484061798428) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362559535) (lf 963880277192048712) (lf 4362559535) (lf 4362559535)) (node (lf 9076870067985174806694) (lf 675614717875765256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 123708011454617) (lf 864790088797077556) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 1080981565830021206) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 81369766641684) (lf 2056419) (lf 2056419)) (lf 131948912148491))) (node (node (node (lf 73735) (lf 83568924131352) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 100062672289846) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1130491477466808342) (lf 14430134419) (lf 14430134419)) (node (lf 3326229) (lf 891820484265033796) (lf 3326229) (lf 3326229))) (node (node (lf 12147925139) (lf 1026906483658801180) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 123152416636986) (lf 103915996881045) (lf 103915996881045)) (node (lf 140752589668560) (lf 138000118644778) (lf 140752589668560) (lf 140752589668560)) (lf 3211591)) (node (node (lf 2214830107) (lf 8264961094718503436332) (lf 2214830107) (lf 2214830107)) (node (lf 869298094524989600) (lf 1026930672914874440) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16175177957) (lf 792708306174345224) (lf 16175177957) (lf 16175177957)) (lf 83566776221707)) (node (node (lf 29140078338083) (lf 8855301945472603127860) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259970569) (lf 1117015860944044122) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 82470352125974) (lf 16712130791) (lf 16712130791)) (lf 7895909108658213191704))) (node (node (node (lf 221195) (lf 1080947480969560088) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 1008906379203444790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609976533143) (lf 1130496975293464602) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 10256777044238889312262) (lf 8265042150715703230492) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076626847213796245654) (lf 8855337980866691924032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1035953273856082082) (lf 1130534361507938372) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178841)) (node (node (lf 846764701413228684) (lf 900814488574951468) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 1080973869248757832) (lf 15235342531) (lf 15235342531)) (node (lf 16108085478) (lf 693631313395269644) (lf 16108085478) (lf 16108085478)) (lf 94564040146955)) (node (node (lf 15369281669) (lf 963869282344288308) (lf 15369281669) (lf 15369281669)) (node (lf 58829040083011) (lf 9150666047623862812768) (lf 58829040083011) (lf 58829040083011)) (node (lf 17181909176) (lf 765702102512386084) (lf 17181909176) (lf 17181909176)) (lf 810731499703140376)))) (node (node (node (node (lf 1204357) (lf 864774695634288664) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 100061598400566) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 137997836812296) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 792726998811541546) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 9150359765465805717532) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 963880277192015930) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107521051) (lf 1130525562998865952) (lf 6107521051) (lf 6107521051)) (lf 3260721)) (node (node (lf 48929945329673) (lf 1008892084881145884) (lf 48929945329673) (lf 48929945329673)) (node (lf 9150449853405433594008) (lf 8412724209487914467392) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 10625756967207516209168) (lf 8855446056262632734764) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 98530627489893313900199942) (lf 1035953265466703948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731607728) (lf 1071933684510949388) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 105560230330375))) (node (node (node (lf 4630683653) (lf 864774698452910104) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 900819986133090358) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107839688) (lf 1130534357749841932) (lf 16107839688) (lf 16107839688)) (node (lf 3244301) (lf 107764488405060) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 819740900128636956) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1008923970718318650) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756520526) (lf 137999849963558) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3350935)) (node (node (lf 828750302635262088) (lf 1080949679992946716) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959873583) (lf 1035937872303718472) (lf 3959873583) (lf 3959873583)) (node (lf 66528037642343) (lf 828750301493461000) (lf 66528037642343) (lf 66528037642343)) (lf 3539321)) (node (node (lf 2885984291) (lf 1026919677798334516) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 8855446079352376918102) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 693636811892932630) (lf 1859763) (lf 1859763)) (lf 125351037190155))) (node (node (node (lf 1122313) (lf 83569997873176) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 8412679167994082541622) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14094467220) (lf 1130500273559961622) (lf 14094467220) (lf 14094467220)) (node (lf 3277079) (lf 936857581124190278) (lf 3277079) (lf 3277079))) (node (node (lf 10268876933) (lf 7379562406379015110684) (lf 10268876933) (lf 10268876933)) (node (lf 846776247694688404) (lf 1080989262411497530) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140752589553824) (lf 1130512369932877872) (lf 140752589553824) (lf 140752589553824)) (lf 3342663)) (node (node (lf 2214830101) (lf 900814488306401324) (lf 2214830101) (lf 2214830101)) (node (lf 1153027619828400288) (lf 1117002666804461640) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1957999) (lf 101164197412872) (lf 1957999) (lf 1957999)) (lf 1080947480969019403)) (node (node (lf 10773348923200854310916) (lf 8265042163909842763828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 1117018059967332442) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781943) (lf 101165405126682) (lf 16577781943) (lf 16577781943)) (lf 8486204919017992585240))) (node (node (node (lf 42334217805837) (lf 1008889886529028120) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 8855464076158700388406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108003719927611542) (lf 1130512368456482842) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162407)) (node (node (lf 12282175639) (lf 8855337961075482624028) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 1026926274868248640) (lf 12416639157) (lf 12416639157)) (node (lf 1603338648727339076) (lf 138001997692998) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490139)) (node (node (lf 1319063) (lf 900814490588217388) (lf 1319063) (lf 1319063)) (node (lf 11953832472922519257092) (lf 1026938369496236108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385)) (lf 900818886352863239)) (node (node (lf 125906229436549) (lf 1008905279020679220) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 1117019159479009382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105581) (lf 999900283352629284) (lf 2105581) (lf 2105581)) (lf 7896017195049270280216))))) (node (node (node (node (node (lf 155653) (lf 9150395792063801491480) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1130485978969063432) (lf 44535388921869) (lf 44535388921869)) (node (lf 210014640652382) (lf 765703201084489766) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 94568470126724) (lf 1035911484293300248) (lf 94568470126724) (lf 94568470126724)) (node (lf 385067) (lf 900825483422728250) (lf 385067) (lf 385067)) (node (lf 53332287348761) (lf 1130534358689366042) (lf 53332287348761) (lf 53332287348761)) (lf 3195179)) (node (node (lf 14429905047) (lf 1026906483658948636) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 963875879414054976) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307497435301) (lf 16845176906) (lf 130307497435301) (lf 130307497435301)) (lf 3514795)) (node (node (lf 122056529363094) (lf 1035922479140929580) (lf 122056529363094) (lf 122056529363094)) (node (lf 15369543875) (lf 123151745499212) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792662138960) (lf 792710506137124876) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080962874132037643))) (node (node (node (lf 1597603) (lf 1008889885857628184) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 1080963973643714614) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 1130485979237498892) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 882798990419591210) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 7896017197248293535772) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 1080973869248479290) (lf 16174817457) (lf 16174817457)) (node (lf 745501) (lf 1130500274499485732) (lf 745501) (lf 745501)) (lf 3473717)) (node (node (lf 10330573015638421438472) (lf 1116978477548650524) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559213) (lf 1026926275271098432) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941351) (lf 8191020976244990836744) (lf 135805726941351) (lf 135805726941351)) (lf 3539313)) (node (node (lf 15100813469) (lf 7379517383576880857140) (lf 15100813469) (lf 15100813469)) (node (lf 127008023060679) (lf 1080990361923141708) (lf 127008023060679) (lf 127008023060679)) (node (lf 811059) (lf 693635712381304852) (lf 811059) (lf 811059)) (lf 963880277192015883))) (node (node (node (lf 13221568645) (lf 8265042148516679974936) (lf 13221568645) (lf 13221568645)) (node (lf 11544125602) (lf 900819988146356278) (lf 11544125602) (lf 11544125602)) (node (lf 5839151171) (lf 1130494775867523092) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 130854232637514) (lf 3244303) (lf 3244303))) (node (node (lf 29138736029715) (lf 8855256896282189807644) (lf 29138736029715) (lf 29138736029715)) (node (lf 169328347856932) (lf 123151745499194) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690018385) (lf 1130534359494672422) (lf 53332690018385) (lf 53332690018385)) (lf 3490115)) (node (node (lf 10404368996933625331722) (lf 8486313016404165951532) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1581121) (lf 8265105225299742343240) (lf 1581121) (lf 1581121)) (node (lf 66527500738633) (lf 6494019600652427411464) (lf 66527500738633) (lf 66527500738633)) (lf 3383707)) (node (node (lf 12013838499) (lf 864790089602433076) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1035945569153761366) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147495) (lf 765694404991467542) (lf 8121147495) (lf 8121147495)) (lf 125351439925259))) (node (node (node (lf 9740205143287027277830) (lf 8412679151501408124952) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 1026920777310224438) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 137998776336406) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 1071971067906293840) (lf 3195163) (lf 3195163))) (node (node (lf 12147925125) (lf 8412580074508629049372) (lf 12147925125) (lf 12147925125)) (node (lf 3691307031) (lf 136347495776314) (lf 3691307031) (lf 3691307031)) (node (lf 7181492323) (lf 138001998348358) (lf 7181492323) (lf 7181492323)) (lf 3178833)) (node (node (lf 86322065875085) (lf 94565114003500) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 9150593976835685220424) (lf 5570601027) (lf 5570601027)) (node (lf 7584211047) (lf 7674737322161552801800) (lf 7584211047) (lf 7584211047)) (lf 810742494416699403)) (node (node (lf 125905692565667) (lf 963869282075770932) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 8486529217773582450784) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307161192) (lf 828753601639006240) (lf 206716307161192) (lf 206716307161192)) (lf 7379472332187444281368)))) (node (node (node (node (lf 155659) (lf 7896026202248525037592) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 8855464075059188760628) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 1130494775062216712) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952545) (lf 101166210433062) (lf 17248952545) (lf 17248952545))) (node (node (lf 94568470126724) (lf 7084324429206577840156) (lf 94568470126724) (lf 94568470126724)) (node (lf 909359) (lf 1008911876090232890) (lf 909359) (lf 909359)) (node (lf 66526963769417) (lf 1130500274231050272) (lf 66526963769417) (lf 66526963769417)) (lf 3391789)) (node (node (lf 13745439023113) (lf 1116978477548535836) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 963875880487796800) (lf 12953526453) (lf 12953526453)) (node (lf 1062975421309026468) (lf 1130534362313244752) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539301)) (node (node (lf 53328528777241) (lf 8855401020266358947884) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543813) (lf 131948912263244) (lf 15369543813) (lf 15369543813)) (node (lf 132507191877809) (lf 936849886958714892) (lf 132507191877809) (lf 132507191877809)) (lf 5100748807))) (node (node (node (lf 1409359877) (lf 7379562404179991855128) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 864791190053584950) (lf 101166882275492) (lf 101166882275492)) (node (lf 62128917192777) (lf 1130494775330652172) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 93465468403754) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 8486313007608072929308) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 123151745384506) (lf 3959857203) (lf 3959857203)) (node (lf 1567305452923486236) (lf 1130525563267301412) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3359035)) (node (node (lf 101715094462601) (lf 8855446047466539712540) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 8855473088855513284672) (lf 12684992669) (lf 12684992669)) (node (lf 1071983720075411622) (lf 6493929528659879837704) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619)) (node (node (lf 106113677893785) (lf 8412535051706494795828) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035945575462789314) (lf 1008923970718351446) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023651) (lf 765693305479839764) (lf 2023651) (lf 2023651)) (lf 125351037075467))) (node (node (node (lf 11074183301) (lf 8855337958876459368472) (lf 11074183301) (lf 11074183301)) (node (lf 1400994) (lf 1008906378532192310) (lf 1400994) (lf 1400994)) (node (lf 1728707) (lf 1130525562193559572) (lf 1728707) (lf 1728707)) (node (lf 3195157) (lf 12348883032) (lf 3195157) (lf 3195157))) (node (node (lf 10268876947) (lf 963856087936090140) (lf 10268876947) (lf 10268876947)) (node (lf 101716973740181) (lf 131948912263226) (lf 101716973740181) (lf 101716973740181)) (node (lf 141302345490641) (lf 138000118399018) (lf 141302345490641) (lf 141302345490641)) (lf 3260741)) (node (node (lf 1286173) (lf 819749695282135084) (lf 1286173) (lf 1286173)) (node (lf 106115557171361) (lf 8855401035659521736776) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098538) (lf 765686709349597192) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774702701744422923)) (node (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1035951066443415642) (lf 44535120437257) (lf 44535120437257)) (node (lf 974935) (lf 101165136805910) (lf 974935) (lf 974935)) (lf 7084252369413516525592))) (node (node (node (lf 13490135177) (lf 1008889885857890328) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 1116992771199811638) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 1130491477735243802) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178785)) (node (node (lf 10256632912558071889926) (lf 900805692481929244) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 828762948696850582) (lf 8412616123096857378880) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15369789603) (lf 16845832296) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 103914386137229) (lf 864785692495446060) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 1035937872572366920) (lf 14161584323) (lf 14161584323)) (node (lf 61030076833839) (lf 936823496263729160) (lf 61030076833839) (lf 61030076833839)) (lf 94563100622855)) (node (node (lf 15369347237) (lf 1035926877187440692) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 1035951066711900256) (lf 50033081294923) (lf 50033081294923)) (node (lf 140754200477880) (lf 101165808025632) (lf 140754200477880) (lf 140754200477880)) (lf 8412490000317058220056)))) (node (node (node (node (lf 548883) (lf 8486322012608304431128) (lf 548883) (lf 548883)) (node (lf 126456052375714) (lf 900819985864540214) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465223) (lf 1130512367248523272) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 101166210678822) (lf 3187075) (lf 3187075))) (node (node (lf 9961593105863934033926) (lf 774704903854850076) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 62126769446929) (lf 1080969471201902650) (lf 62126769446929) (lf 62126769446929)) (node (lf 12691900407449987498056) (lf 137999447310368) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178801)) (node (node (lf 48929945346057) (lf 8486466129995403804700) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622837) (lf 105560230543424) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 10625612834976674545680) (lf 1116987273641672748) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 47834058006599) (lf 123152416637004) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731837104) (lf 891789697939456012) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7114014727))) (node (node (node (lf 2483134469) (lf 8265006119719660945432) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 864791191127326774) (lf 101166882259080) (lf 101166882259080)) (node (lf 132506252353737) (lf 1130512367516958732) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326217) (lf 96764003287088) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 7379517370382741323804) (lf 10134659219) (lf 10134659219)) (node (lf 3691405331) (lf 131948912148538) (lf 3691405331) (lf 3691405331)) (node (lf 6510338135) (lf 1130500274633703462) (lf 6510338135) (lf 6510338135)) (lf 3506491)) (node (node (lf 720660063086346376) (lf 8855464061865049227292) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532539) (lf 109957203198024) (lf 532539) (lf 532539)) (node (lf 62129454243941) (lf 6493947543058389352456) (lf 62129454243941) (lf 62129454243941)) (lf 3449251)) (node (node (lf 1008911880453062808) (lf 900818886352912436) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453701) (lf 1117010363385856086) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 81370840383508) (lf 2056403) (lf 2056403)) (lf 136347495530507))) (node (node (node (lf 188423) (lf 1008889885857775640) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1080963973643862070) (lf 24741897609229) (lf 24741897609229)) (node (lf 14161584277) (lf 1130493676490096662) (lf 14161584277) (lf 14161584277)) (node (lf 3162391) (lf 891820485338775620) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657349) (lf 1035913683047759900) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163571364) (lf 1080987063388209210) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709957996704) (lf 1130534359763107882) (lf 123709957996704) (lf 123709957996704)) (lf 3227975)) (node (node (lf 15944730714125) (lf 819749697295401004) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096901296) (lf 1035937872303833160) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175177901) (lf 792708307113869320) (lf 16175177901) (lf 16175177901)) (lf 864774695634010123)) (node (node (lf 55528894275619) (lf 900818886621462580) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333810761) (lf 1035953265466703962) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712130775) (lf 720660607740936218) (lf 16712130775) (lf 16712130775)) (lf 702645110793535512))) (node (node (node (lf 352267) (lf 1116976278525394968) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 8855446061760190873654) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568553951430) (lf 1130500273828397082) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293473)) (node (node (lf 10256777044238822162438) (lf 8412616103305648078876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986675685179542) (lf 963875879145537600) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1876069) (lf 138001997447238) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 846763051944411276) (lf 7896107278036934131756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 1966319) (lf 720652911159541772) (lf 1966319) (lf 1966319)) (lf 819754091852234763)) (node (node (lf 99517413499013) (lf 8265105214304626065460) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 8855473108646722584676) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105595) (lf 765702103586127908) (lf 2105595) (lf 2105595)) (lf 7084360455804573614104)))) (node (node (node (node (lf 1335429) (lf 900803493190123544) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 1008906378532044854) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 792726999885283370) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 6715425576528734748700) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 1008916274136809530) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 137999447556128) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 48930482233353) (lf 1026906483659063324) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959840811) (lf 8486511185782886891584) (lf 3959840811) (lf 3959840811)) (node (lf 108203214782563847118798918) (lf 828743704423596040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408241)) (node (node (lf 10625756967207516176400) (lf 1026915280154820652) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98531217785703672605851654) (lf 125351439925324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153054011597390000) (lf 828744804740546580) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 105560230330379))) (node (node (node (lf 4630814725) (lf 8855301930079440338968) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7896107283534492270646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16107962577) (lf 1130485979774369812) (lf 16107962577) (lf 16107962577)) (node (lf 3260685) (lf 108863999901766) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 8264961085922410414108) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1026938369496236090) (lf 12282388643) (lf 12282388643)) (node (lf 15101321431) (lf 1130517866820010022) (lf 15101321431) (lf 15101321431)) (lf 3440961)) (node (node (lf 1269787) (lf 810742494819418156) (lf 1269787) (lf 1269787)) (node (lf 483383) (lf 109958276939848) (lf 483383) (lf 483383)) (node (lf 62129454243913) (lf 720650713075810312) (lf 62129454243913) (lf 62129454243913)) (lf 3187075)) (node (node (lf 2886000675) (lf 1035926877187293236) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 9150593984532266614870) (lf 48933703852103) (lf 48933703852103)) (node (lf 1728691) (lf 828750302432985110) (lf 1728691) (lf 1728691)) (lf 126450683035659))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969445400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 8486466144289054965814) (lf 97318390292645) (lf 97318390292645)) (node (lf 1605780) (lf 138001058545686) (lf 1605780) (lf 1605780)) (node (lf 3293463) (lf 108858631192646) (lf 3293463) (lf 3293463))) (node (node (lf 12147957909) (lf 864776895462899740) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163456660) (lf 1117018059967332410) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1859683) (lf 138000521052208) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 2214830093) (lf 94563100737580) (lf 2214830093) (lf 2214830093)) (node (lf 9445602263833815416992) (lf 8412724213885960978504) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856929895) (lf 1071957875511640072) (lf 62129856929895) (lf 62129856929895)) (lf 85765799510027)) (node (node (lf 11611185315) (lf 8412616116499787612212) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485877828) (lf 126450951569498) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577650871) (lf 101165405241370) (lf 16577650871) (lf 16577650871)) (lf 702645111867277336))) (node (node (node (lf 80999653353768227677749252) (lf 8855446045267516456984) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1035927976967716918) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 137999044657178) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3211559)) (node (node (lf 14429659287) (lf 9150485866255372320796) (lf 14429659287) (lf 14429659287)) (node (lf 101717107974297) (lf 1035933474257207360) (lf 101717107974297) (lf 101717107974297)) (node (lf 1603338648727339044) (lf 1130534361642156102) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178845)) (node (node (lf 1826977) (lf 963864884029259820) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 1035945568885194828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856913489) (lf 765688907433328652) (lf 62129856913489) (lf 62129856913489)) (lf 900818886352863243)) (node (node (lf 8412526040113556504708) (lf 1026919677798596660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 9150666050922397696102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105533) (lf 101166076461092) (lf 2105533) (lf 2105533)) (lf 810731501850624024))))) (node (node (node (node (node (lf 286725) (lf 819738698957897752) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 8486511179185817124916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996997) (lf 1130488177992351752) (lf 5167996997) (lf 5167996997)) (node (lf 17249018097) (lf 828759099599880230) (lf 17249018097) (lf 17249018097))) (node (node (lf 10470137988) (lf 8855473066865280729112) (lf 10470137988) (lf 10470137988)) (node (lf 7449468971) (lf 105558217064506) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 1130493677161185312) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 963870386017198226) (lf 1035913683047907356) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416639129) (lf 8265105220901695832128) (lf 12416639129) (lf 12416639129)) (node (lf 129757741859012) (lf 138004682096714) (lf 129757741859012) (lf 129757741859012)) (lf 3391845)) (node (node (lf 1318945) (lf 1080958476085723180) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 125351037190220) (lf 15369576645) (lf 15369576645)) (node (lf 1657386792662138928) (lf 792710507210866700) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 864791188308672523))) (node (node (node (lf 106663500726404) (lf 1035911484024504344) (lf 106663500726404) (lf 106663500726404)) (node (lf 12416491657) (lf 1116992771199549494) (lf 12416491657) (lf 12416491657)) (node (lf 53331750395977) (lf 1130488178260787212) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 891806191687614506) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 810733700873879580) (lf 5436088337) (lf 5436088337)) (node (lf 131954281685164) (lf 1117002666804314170) (lf 131954281685164) (lf 131954281685164)) (node (lf 794701) (lf 138001058660388) (lf 794701) (lf 794701)) (lf 3522869)) (node (node (lf 84122774184073) (lf 8412724189696705167388) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 8855464081656258527296) (lf 12953559197) (lf 12953559197)) (node (lf 131407143297191) (lf 5682272789415183171592) (lf 131407143297191) (lf 131407143297191)) (lf 3359091)) (node (node (lf 12953329817) (lf 819754093328646196) (lf 12953329817) (lf 12953329817)) (node (lf 127008023044291) (lf 1117019159478976588) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987)) (lf 6040420359))) (node (node (node (lf 10000375941) (lf 8412616101106624823320) (lf 10000375941) (lf 10000375941)) (node (lf 11544125602) (lf 8855337975369133785142) (lf 11544125602) (lf 11544125602)) (node (lf 5839151123) (lf 1130496974890811412) (lf 5839151123) (lf 5839151123)) (node (lf 3260687) (lf 114361558171728) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 864776894657544220) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856916) (lf 125351037190202) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690018337) (lf 1130500274902138922) (lf 53332690018337) (lf 53332690018337)) (lf 3178821)) (node (node (lf 10404369013426366930954) (lf 819749694074175532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4362477601) (lf 8412679177889687191624) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642313) (lf 828755799051681800) (lf 66528037642313) (lf 66528037642313)) (lf 3408255)) (node (node (lf 15235063971) (lf 7896071253637961613364) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 8855473100950141190230) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 765694405930991638) (lf 8121147479) (lf 8121147479)) (lf 6346382606463792283672))) (node (node (node (lf 10268778629) (lf 963853890255241240) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 1035927976699183158) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 1130525562327777302) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 122052770775128) (lf 3244315) (lf 3244315))) (node (node (lf 6641530511650192507012) (lf 8486367050803601473564) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7986405399) (lf 900825483691229248) (lf 7986405399) (lf 7986405399)) (node (lf 7181459523) (lf 16845832266) (lf 7181459523) (lf 7181459523)) (lf 3211601)) (node (node (lf 103914386186389) (lf 1080958476085575724) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 8486529204579442917448) (lf 5033746499) (lf 5033746499)) (node (lf 7584211023) (lf 891787498916200456) (lf 7584211023) (lf 7584211023)) (lf 819749693805658123)) (node (node (lf 125906229436579) (lf 98962086920244) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514207752328) (lf 1026943867457142880) (lf 110514207752328) (lf 110514207752328)) (node (lf 206716307161176) (lf 747685504979615776) (lf 206716307161176) (lf 206716307161176)) (lf 774702703892070424)))) (node (node (node (node (lf 286731) (lf 819738701105381400) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 8855473082258443518004) (lf 15503515811) (lf 15503515811)) (node (lf 5436448781) (lf 1130496974085505032) (lf 5436448781) (lf 5436448781)) (node (lf 17248952513) (lf 936849888703545382) (lf 17248952513) (lf 17248952513))) (node (node (lf 139275) (lf 7379472334386467536924) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1026926274868150330) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 138001058627616) (lf 53332287234073) (lf 53332287234073)) (lf 3440941)) (node (node (lf 48929945346069) (lf 963856088204754972) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 8855401031261475225664) (lf 106115288703129) (lf 106115288703129)) (node (lf 129757741613220) (lf 138003608223832) (lf 129757741613220) (lf 129757741613220)) (lf 3359079)) (node (node (lf 53330676293661) (lf 1008900880974168108) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 136347495645260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057660081) (lf 101164465717260) (lf 132507057660081) (lf 132507057660081)) (lf 117653516009483))) (node (node (node (lf 2483101701) (lf 864774696439644184) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 8265006136212335362102) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553310987325458780586000) (lf 1130496974353940492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 1071950177185366058) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 8855247889082935050268) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 125351037075514) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 137999715991588) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 88520954912905) (lf 9150593952646429409308) (lf 88520954912905) (lf 88520954912905)) (node (lf 864795044384964764) (lf 1080969471202246720) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1108012517094375590) (lf 828744803935240200) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481)) (node (node (lf 123705863938201) (lf 819754095341912116) (lf 123705863938201) (lf 123705863938201)) (node (lf 126458200129735) (lf 1026938369496268886) (lf 126458200129735) (lf 126458200129735)) (node (lf 2023635) (lf 101165002588180) (lf 2023635) (lf 2023635)) (lf 126450682920971))) (node (node (node (lf 13221666949) (lf 9150485864056349065240) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1026920777310109750) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 1130534358286712852) (lf 1728659) (lf 1728659)) (node (lf 3227925) (lf 130854232637528) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626131) (lf 85767947239452) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 136347495645242) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025113761) (lf 1130517867088445482) (lf 123710025113761) (lf 123710025113761)) (lf 3342661)) (node (node (lf 18143888236565) (lf 7896026213243641315372) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 9150548940839411433544) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 765686710423339016) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 810731499300257799)) (node (node (lf 8338730055520019054755) (lf 8486367063997741006900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 123152416637018) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 101165136936982) (lf 7986798679) (lf 7986798679)) (lf 7379400274593406222360))) (node (node (node (lf 109961364447364) (lf 1026904284635807768) (lf 109961364447364) (lf 109961364447364)) (node (lf 130303739076749) (lf 8412724203990356328502) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215052822) (lf 1130493676758532122) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211553)) (node (node (lf 10256777027746147745798) (lf 7896107269240841109532) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107986675685277862) (lf 8486403099391829803072) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504007363) (lf 138004682702958) (lf 15504007363) (lf 15504007363)) (lf 3277139)) (node (node (lf 720662262378037388) (lf 8486367059599694495788) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 8855473093253559795784) (lf 15235326147) (lf 15235326147)) (node (lf 7449960527) (lf 74773770731528) (lf 7449960527) (lf 7449960527)) (lf 94563100622859)) (node (node (lf 12148056197) (lf 98963160662068) (lf 12148056197) (lf 12148056197)) (node (lf 58829174317131) (lf 8855473106447699329120) (lf 58829174317131) (lf 58829174317131)) (node (lf 140754200477880) (lf 87967910264864) (lf 140754200477880) (lf 140754200477880)) (lf 8486276976612030644248)))) (node (node (node (node (lf 548899) (lf 819738702179123224) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 100060658876470) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 137997836697608) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 1140957193) (lf 774704904928591900) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1116998268757737530) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210438467608) (lf 1130517866417356832) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211569)) (node (node (lf 18143619751945) (lf 963856089278496796) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 1080969471202115648) (lf 12953526425) (lf 12953526425)) (node (lf 57731273252903) (lf 138004682096744) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 10625756950164750401552) (lf 8486511174787770613804) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687899719) (lf 1080987063388209228) (lf 56630687899719) (lf 56630687899719)) (node (lf 1085498367919390896) (lf 891789699013197836) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 7114014731))) (node (node (node (lf 4630618117) (lf 8412580072309605793816) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8855301946572114755638) (lf 1400875) (lf 1400875)) (node (lf 131956429430984) (lf 137998105133068) (lf 131956429430984) (lf 131956429430984)) (node (lf 3178765) (lf 107764488159300) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 819740899189112860) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 136347495530554) (lf 12282405043) (lf 12282405043)) (node (lf 6376087639) (lf 138001058676774) (lf 6376087639) (lf 6376087639)) (lf 3244351)) (node (node (lf 828750302635278484) (lf 1035913683316555804) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362526767) (lf 1008916274136842312) (lf 4362526767) (lf 4362526767)) (node (lf 66527500755045) (lf 693629114372014088) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 1335331) (lf 98961147248692) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8412724221582542372950) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 81370840498196) (lf 2056371) (lf 2056371)) (lf 117653784674311))) (node (node (node (lf 319495) (lf 1026904284635693080) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 963870381855916086) (lf 26941055082509) (lf 26941055082509)) (node (lf 1720516) (lf 1130494776001740822) (lf 1720516) (lf 1720516)) (node (lf 3211543) (lf 107759119564868) (lf 3211543) (lf 3211543))) (node (node (lf 99516339658901) (lf 85769020981276) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163571348) (lf 1035953265466703930) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 140752589668512) (lf 138001058758704) (lf 140752589668512) (lf 140752589668512)) (lf 3260743)) (node (node (lf 1946378261) (lf 8855256905078282829868) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620096901280) (lf 109958277054536) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15906676909) (lf 891813890416492552) (lf 15906676909) (lf 15906676909)) (lf 83568923705351)) (node (node (lf 55528894341157) (lf 7896107282434980642868) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 125351439925338) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130743) (lf 828753601236353050) (lf 16712130743) (lf 16712130743)) (lf 8264843990133075312664))) (node (node (node (lf 614411) (lf 8412724187497681911832) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 8486529194683838267446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999917328870719638) (lf 138001058578458) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326241)) (node (node (lf 100615582834835) (lf 8486403079600620503068) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 105559156686912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731139264549) (lf 1130517868967493702) (lf 57731139264549) (lf 57731139264549)) (lf 3277145)) (node (node (lf 846764701413179532) (lf 8265042159511796252716) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 55530505150531) (lf 117653784674380) (lf 55530505150531) (lf 55530505150531)) (node (lf 16108085478) (lf 738667310608580620) (lf 16108085478) (lf 16108085478)) (lf 98959939239947)) (node (node (lf 125906229502117) (lf 8412679166894570913844) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 9150621013826612281444) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056429) (lf 792723700276658212) (lf 2056429) (lf 2056429)) (lf 7379508360984463310872)))) (node (node (node (node (lf 1597573) (lf 83567984459800) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 1026920777309962294) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 137997836943368) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 101166478983210) (lf 3293443) (lf 3293443))) (node (node (lf 2214731785) (lf 7084360458003596869660) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 1026930672914726970) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 1130534359092019232) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375413)) (node (node (lf 10330573015638421454868) (lf 1035913683048022044) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 3959775259) (lf 1008911876761583680) (lf 3959775259) (lf 3959775259)) (node (lf 108203214782563847118798886) (lf 7305577260705321746440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 87046201075363972785569808) (lf 1035922479409578028) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 98531217821735768226848774) (lf 1080989262411497548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 675621313871790100) (lf 974947) (lf 974947)) (lf 1080969471201902599))) (node (node (node (lf 9463472261) (lf 900803493458673688) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 900819987072614454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430984) (lf 1130488178797658132) (lf 131956429430984) (lf 131956429430984)) (node (lf 3293453) (lf 108864000032838) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 8412535038512355262492) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1035945568885194810) (lf 12282388627) (lf 12282388627)) (node (lf 15034212566) (lf 137999850078246) (lf 15034212566) (lf 15034212566)) (lf 3473729)) (node (node (lf 50031738724379) (lf 7379508371979579588652) (lf 50031738724379) (lf 50031738724379)) (node (lf 483375) (lf 1080973869248512072) (lf 483375) (lf 483375)) (node (lf 66527500755017) (lf 738665111585325064) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)) (node (node (lf 3422871587) (lf 98963160514612) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874311) (lf 8486529212276024311894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1126035161941164210) (lf 720658409657204758) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 7114276875))) (node (node (node (lf 79791760533807327459983364) (lf 1116976278525280280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 963870382929657910) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 1071965570348154950) (lf 3326231) (lf 3326231))) (node (node (lf 99516339626117) (lf 7896071240443822080028) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 126450951569466) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 10477894764999764770828) (lf 94564040261676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1597507) (lf 8486511190180933402696) (lf 1597507) (lf 1597507)) (node (lf 7584211051) (lf 7305793433487435923464) (lf 7584211051) (lf 7584211051)) (lf 864776894657298443)) (node (node (lf 12148056227) (lf 8486403092794760036404) (lf 12148056227) (lf 12148056227)) (node (lf 114912455614661) (lf 1080990361923141722) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117028512710705334) (lf 101165405372442) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 8855139800492854706200))) (node (node (node (lf 81000833945388945089052676) (lf 9150593950447406153752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 8855473083357955145782) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 1130517866014703642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 118209782161559) (lf 963856087936237596) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297269) (lf 105560230428736) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 138002668585034) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195229)) (node (node (lf 1269911) (lf 94564040409132) (lf 1269911) (lf 1269911)) (node (lf 11953940561512800755716) (lf 117654858416204) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129856913457) (lf 765688908372852748) (lf 62129856913457) (lf 62129856913457)) (lf 98961147199495)) (node (node (lf 1368103) (lf 98963160776756) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117024657037197418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941693) (lf 90166933520420) (lf 1941693) (lf 1941693)) (lf 8264952076524132401176))))) (node (node (node (node (node (lf 548869) (lf 7084369463003828371480) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 8855446060660679245876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 1130491476527284232) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018081) (lf 882806693175001126) (lf 17249018081) (lf 17249018081))) (node (node (lf 11543879812) (lf 1080947480969691160) (lf 11543879812) (lf 11543879812)) (node (lf 385063) (lf 963875879145439290) (lf 385063) (lf 385063)) (node (lf 48934106505241) (lf 1130494776672829472) (lf 48934106505241) (lf 48934106505241)) (lf 3309867)) (node (node (lf 1253401) (lf 85769021128732) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 129757741858980) (lf 1130525566220091472) (lf 129757741858980) (lf 129757741858980)) (lf 3424613)) (node (node (lf 18143888220177) (lf 1116987273641558060) (lf 18143888220177) (lf 18143888220177)) (node (lf 13490495621) (lf 126450683035724) (lf 13490495621) (lf 13490495621)) (node (lf 1657386792259289136) (lf 882806691430170636) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105557411708939))) (node (node (node (lf 1089541) (lf 83569997725720) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 7379562420672666271798) (lf 12416589961) (lf 12416589961)) (node (lf 62127843418185) (lf 1130491476795719692) (lf 62127843418185) (lf 62127843418185)) (node (lf 3383707) (lf 93464394547242) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 117653516156986) (lf 1466419) (lf 1466419)) (node (lf 794653) (lf 1130512369127571492) (lf 794653) (lf 794653)) (lf 3359031)) (node (node (lf 101715094462613) (lf 8486511165991677591580) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 9150611986836148224064) (lf 12685058221) (lf 12685058221)) (node (lf 1108016365720846534) (lf 6051207670890045292552) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391859)) (node (node (lf 15100813465) (lf 7896026217641687826484) (lf 15100813465) (lf 15100813465)) (node (lf 117661167575234) (lf 131948912394316) (lf 117661167575234) (lf 117661167575234)) (node (lf 1666396739890462770) (lf 720657310145576980) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6040420363))) (node (node (node (lf 11074117765) (lf 8486403077401597247512) (lf 11074117765) (lf 11074117765)) (node (lf 1409195) (lf 963870381587398710) (lf 1409195) (lf 1409195)) (node (lf 12470404365078690807826) (lf 1130500273425743892) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 900805692213379100) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 126450683035706) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332689952801) (lf 138001058709546) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 10404369013426299748362) (lf 7084369473998944649260) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 175926222913568) (lf 8486466154184659615816) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 7305676339897124077576) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 11476983971) (lf 864790090541957172) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 1080981565830152278) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147447) (lf 7305703369191469744150) (lf 8121147447) (lf 8121147447)) (lf 6641530511643681980440))) (node (node (node (lf 110511187370117) (lf 8855401009271242670104) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318390243469) (lf 100062672404534) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 137998776467478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 130849266532440) (lf 3293467) (lf 3293467))) (node (node (lf 1237015) (lf 864776897476165660) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 7896107289032050409536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504023779) (lf 138002669437008) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 103914386186381) (lf 864785691555921964) (lf 103914386186381) (lf 103914386186381)) (node (lf 97322144410151951708749891) (lf 8855464086054305038408) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449960551) (lf 891787499989942280) (lf 7449960551) (lf 7449960551)) (lf 94561892663303)) (node (node (lf 12148121765) (lf 1008905279020564532) (lf 12148121765) (lf 12148121765)) (node (lf 114362699792520) (lf 8855464099248444571744) (lf 114362699792520) (lf 114362699792520)) (node (lf 206716307046488) (lf 765699902549606432) (lf 206716307046488) (lf 206716307046488)) (lf 7895981166252251250712)))) (node (node (node (node (lf 548875) (lf 8264961083723387158552) (lf 548875) (lf 548875)) (node (lf 15503646887) (lf 9150666023434607001652) (lf 15503646887) (lf 15503646887)) (node (lf 5167947789) (lf 1130500272620437512) (lf 5167947789) (lf 5167947789)) (node (lf 17248821441) (lf 101166210547750) (lf 17248821441) (lf 17248821441))) (node (node (lf 139271) (lf 774704902915325980) (lf 139271) (lf 139271)) (node (lf 62126769446957) (lf 1035933474257109050) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 1130511269347491872) (lf 66526963769369) (lf 66526963769369)) (lf 3457325)) (node (node (lf 18143619768329) (lf 8265105201110486532124) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184565) (lf 1008911876090445888) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 138004682096728) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 35736342700049) (lf 1026915279752085548) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 1026943867054456908) (lf 1630279) (lf 1630279)) (node (lf 141303419117745) (lf 999900281742016524) (lf 141303419117745) (lf 141303419117745)) (lf 6040272903))) (node (node (node (lf 4630585349) (lf 7896071238244798824472) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 8412580088802280210486) (lf 101166211170440) (lf 101166211170440)) (node (lf 101553901283135817486237712) (lf 1130500272888872972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 101166881636400) (lf 3260681) (lf 3260681))) (node (node (lf 5570207763) (lf 819740897981153308) (lf 5570207763) (lf 5570207763)) (node (lf 3959873587) (lf 126450682921018) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 1130534359360454692) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 101715631349897) (lf 8486529180390187106332) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362559543) (lf 1116998268758081600) (lf 4362559543) (lf 4362559543)) (node (lf 1108016365720617126) (lf 675614716802023432) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249)) (node (node (lf 123708011454621) (lf 8855256909476329340980) (lf 123708011454621) (lf 123708011454621)) (node (lf 126458200121538) (lf 117654858448982) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023603) (lf 891794095046443028) (lf 2023603) (lf 2023603)) (lf 7114162187))) (node (node (node (lf 13221798021) (lf 963853888912982040) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1035927976699068470) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 3277077) (lf 130854232637544) (lf 3277077) (lf 3277077))) (node (node (lf 10537312403) (lf 1008892084880883740) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 1026943867054456890) (lf 101716973625493) (lf 101716973625493)) (node (lf 141302345375905) (lf 1130525563669954602) (lf 141302345375905) (lf 141302345375905)) (lf 3162439)) (node (node (lf 18143888236557) (lf 819749696221659180) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 1008916274136957000) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630361895557480490) (lf 7305703361494888349704) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810731499300257803)) (node (node (lf 1351717) (lf 864790091615698996) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1080987063388209242) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986667575) (lf 936831191771381782) (lf 7986667575) (lf 7986667575)) (lf 702645109854011416))) (node (node (node (lf 106507) (lf 83569997987864) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 8486511180285328752694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804653068487) (lf 1130494776270176282) (lf 135804653068487) (lf 135804653068487)) (lf 3244321)) (node (node (lf 10256777044238889312274) (lf 900805693421453340) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1107986675685277846) (lf 900825485704495168) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 846764701413228692) (lf 864785693569187884) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 9150620998433449492552) (lf 14161600707) (lf 14161600707)) (node (lf 16108085478) (lf 1071931485487693832) (lf 16108085478) (lf 16108085478)) (lf 963864884028997643)) (node (node (lf 15369412773) (lf 1080962874132234292) (lf 15369412773) (lf 15369412773)) (node (lf 50032947060803) (lf 1080987063388291168) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712122552) (lf 828753601907441700) (lf 16712122552) (lf 16712122552)) (lf 774702705905336344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855256894083166552088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 963870381587251254) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1130517864806744072) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 91266445148198) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 8855211860285916020764) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 109956263641146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087627) (lf 137999447425056) (lf 6376087627) (lf 6376087627)) (lf 3244337)) (node (node (lf 48930482233365) (lf 8855401011470265925660) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711688377) (lf 1116998268757950528) (lf 16711688377) (lf 16711688377)) (node (lf 56631493189671) (lf 5534689829625983565832) (lf 56631493189671) (lf 56631493189671)) (lf 3457387)) (node (node (lf 10625756967207516209176) (lf 1008900881645305900) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687948871) (lf 1117015860944044108) (lf 56630687948871) (lf 56630687948871)) (node (lf 9445818464107209818288) (lf 76972793987084) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 131948912001035))) (node (node (node (lf 2483200005) (lf 8486367048604578218008) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 9150449851752004452406) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097864) (lf 1130525561656688652) (lf 15034097864) (lf 15034097864)) (node (lf 3195149) (lf 936856486981271620) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 7896026204447548293148) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 117653784674362) (lf 12148170915) (lf 12148170915)) (node (lf 6376087631) (lf 1130512369261789222) (lf 6376087631) (lf 6376087631)) (lf 3277119)) (node (node (lf 828750302635278472) (lf 8855473069064303984668) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 532535) (lf 1026930672914759752) (lf 532535) (lf 532535)) (node (lf 57731273498697) (lf 693629115311538184) (lf 57731273498697) (lf 57731273498697)) (lf 3506553)) (node (node (lf 2617548835) (lf 1008905279020417076) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 1008923971389489238) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 999880488116797460) (lf 1859795) (lf 1859795)) (lf 123151745499147))) (node (node (node (lf 581639) (lf 1035911484024651800) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 8265105215404137693238) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1720468) (lf 1130496975025029142) (lf 1720468) (lf 1720468)) (node (lf 3227927) (lf 936857580050448454) (lf 3227927) (lf 3227927))) (node (node (lf 10537345173) (lf 1080949679992553500) (lf 10537345173) (lf 10537345173)) (node (lf 828761849185206420) (lf 125351439925306) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1153045214564843680) (lf 1130511270421233712) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3293511)) (node (node (lf 18143888187405) (lf 864785690750566444) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096835744) (lf 1080973869248626760) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131957302001836) (lf 101164197281800) (lf 131957302001836) (lf 131957302001836)) (lf 1026904284635267083)) (node (node (lf 55528894275589) (lf 900818887560986676) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874249) (lf 1080989262411497562) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781975) (lf 765696604014723098) (lf 16577781975) (lf 16577781975)) (lf 8412417942723020161048))) (node (node (node (lf 1155085) (lf 8486511163792654336024) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026920777712959542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951382) (lf 1130511268944838682) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227941)) (node (node (lf 118207768879251) (lf 900805694495195164) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 1008911876090331200) (lf 106115288719541) (lf 106115288719541)) (node (lf 57731139018789) (lf 1130525565549002822) (lf 57731139018789) (lf 57731139018789)) (lf 3342681)) (node (node (lf 1319067) (lf 8486403088396713525292) (lf 1319067) (lf 1319067)) (node (lf 55530505183301) (lf 1008923970718318668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958118) (lf 738667311682322444) (lf 1958118) (lf 1958118)) (lf 864790088797028363)) (node (node (lf 125905692565637) (lf 8855401024664405458996) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 9150666049822886068324) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056381) (lf 792723701350400036) (lf 2056381) (lf 2056381)) (lf 810731500911099928)))) (node (node (node (node (lf 1335443) (lf 963853888912834584) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 1035927976698921014) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 999900283755282474) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 7379508363183486566428) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 1035937872303685690) (lf 16174686381) (lf 16174686381)) (node (lf 794715) (lf 1130494776941264932) (lf 794715) (lf 794715)) (lf 3391797)) (node (node (lf 10330573011789929414664) (lf 85769021243420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414162721943142426) (lf 8855446067257749012544) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214755541699262988326) (lf 666607516607741960) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457393)) (node (node (lf 10805813401) (lf 1080958476085968940) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 1117018059967332428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 7305604288900155785236) (lf 974899) (lf 974899)) (lf 1080969471201902603))) (node (node (node (lf 10000343173) (lf 7896107267041817853976) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 8265042165009354391606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1130491477332590612) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 1071965575314260038) (lf 3162383) (lf 3162383))) (node (node (lf 7748434236364146507923) (lf 8486322014807327686684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 117654858416186) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 50031738707987) (lf 810742496027377708) (lf 50031738707987) (lf 50031738707987)) (node (lf 450607) (lf 1117002666804346952) (lf 450607) (lf 450607)) (node (lf 66528037642341) (lf 6494001586253917896712) (lf 66528037642341) (lf 66528037642341)) (lf 3416479)) (node (node (lf 11208532131) (lf 1080962874132086836) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 1026938369899003990) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 738672808166719510) (lf 2023543) (lf 2023543)) (lf 131948912263175))) (node (node (node (lf 9740205138888510980100) (lf 963853889181499416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 8855401025763917086774) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775721031) (lf 137998776221718) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490073) (lf 999913472794493008) (lf 3490073) (lf 3490073))) (node (node (lf 10537312389) (lf 864776896402423836) (lf 10537312389) (lf 10537312389)) (node (lf 3691405335) (lf 1080990361923141690) (lf 3691405335) (lf 3691405335)) (node (lf 7181475939) (lf 138000521297968) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 88521223397525) (lf 1008900880973905964) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 1008916274808094792) (lf 4765294659) (lf 4765294659)) (node (lf 62129856929871) (lf 882780299661443080) (lf 62129856929871) (lf 62129856929871)) (lf 1080949679992307719)) (node (node (lf 15369281699) (lf 8855337974269622157364) (lf 15369281699) (lf 15369281699)) (node (lf 110514274869385) (lf 1117019159478976602) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 891797394520850458) (lf 2039929) (lf 2039929)) (lf 9150287705672744402968))) (node (node (node (lf 81000834017446539126980612) (lf 1026904285038542872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401455) (lf 1080963973644107830) (lf 401455) (lf 401455)) (node (lf 53332287348809) (lf 1130525562596212762) (lf 53332287348809) (lf 53332287348809)) (lf 3260711)) (node (node (lf 12282159251) (lf 85767947386908) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 1080969471202000960) (lf 12953526455) (lf 12953526455)) (node (lf 1603338648727093284) (lf 16845045834) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3211615)) (node (node (lf 1826971) (lf 1008900880974053420) (lf 1826971) (lf 1826971)) (node (lf 13490495683) (lf 1080981565829988428) (lf 13490495683) (lf 13490495683)) (node (lf 62129856716849) (lf 765688909446594572) (lf 62129856716849) (lf 62129856716849)) (lf 98961147199499)) (node (node (lf 56628540203047) (lf 1080962874132348980) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 140754267504828) (lf 1071946878650482724) (lf 140754267504828) (lf 140754267504828)) (lf 8486313005409049673752))))))
set_option maxRecDepth 524288 in
private def p29797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef60be85b50b5217cc2fa828f15c20cdc51082f5041e1d027ddc17d0bee16d42d485f306a60bbc7dbca911f670cdc51049cf98ea273c6394fad835e0d5a4e7c27f06361e543c9824d048e31c41278fb318da301410b809f18de32040dd82410d0a1a0c395873d0cfa1a5477e8f53066e143c289829b190615e42b849ad85560b0a355c1c104910c6e19d831b1f6e1aac3a1869d049a26b419989cf048e331a4e7c5b10bea3eb417f82f9139e0b0c0e785071f813eb62d885f514663eb416181cf1f7926b618d85b50b5226b27dbc5b50b520c6c18f82af135b0aac7db817d066626b47dd82171f5a0bd451949ad8b6a16a47e18fad1d6e0bbc4d64fc38bee16d44e78a3305f20b4a7dbc24d048e31c218dc24d06360cec1998fb718da31d42d885f50a0e3f045198a7703aa3eb27e0c2ff05f2273c0ea8b229f6f31d41108c7304a23da4612431b86760c6a656c1d50a7e32b2540c5f70be63eda18dc17d063617dc2da85a90be60ccc5408fbb042e088417a8a331f7f05dc1ab4fbb82fa17dc2da85a90be63eea540c17d0bee16d42d485f315023eee1778a331f6f05dc1aa4a818b6a2a0417c8eb714652a060be85b10bea3edc4d68a33062e0c5454088150b823eec7dec1d50a0e29da7ddc5a90b66314c16186a50d821ce473a85e514ba044c24884791812290c7dcc3df08a93ede2da85b10b5217d417a82ff060e083c4e78b2f0a0e2ca42e08b2303aa13747dac5351cfd3ece113822518e6093c6364fb1816a058c0a44faf883231ea7d6c2ff061626b27d5cc710a8e31ea74bce9718093ea62cd85729f4f16c42d48fa58a5a15da7d1c27b04fa32c27d0cf5719623324103851519a13e7e14682309f3b014c6068cd11992043c1e280629f3710646794c3d883232e2610cf9b187a30840a68c24987b055c0a78c3c9f3730fc6358153184d3e560518c26988331040848c529f033e547c08c2c9f33043c02d4f978e5619f27cac25504a232827c9c66f1f231cac3164f8f883632e27c6c7430d553e2e1238cca9f13028c04f8c069f0f2ca42b18f449f0b0b0c7c1cedf0bc53e061278c289d4700fc7514f7f94fe158c53d4ee19dc2178a7beccb90a3233ca7bdc73d0c6d3be677c82969ef332dc2888cc09eef14642898cf89eeb028c0bd8c869ee73a4422a4f7186e611527b7c04701053db633d873d0d053cfe79f867c9ed706bc1ad4f69808e021a7b3c14f012601f47b2c63f0e7618d27b1c03d01053d862ae8adc825317dc7af806d025204940b74f5f8bee00f401f81729ebb106c20f8cf28c33190c0494613812618fc32186130c3218a43698f399e72017a7adc0930736190c7acc72b0da51b5e34087010dad3d5e02a8057196d3d560da824a9ea706ec101439f86ca11941cf4f518836336a7a7c65701d53d3602d800301d53cee79d80929e971cf434a4f499e82024a79ecf3d01253d1e39586569e8b2cb42b38b2a9e8717d42f985929e83195c79fc72b0c853cf63228ea101d53cee32382990c3f187c34d4f39800e0e6a79bc54718bd3cd6038807318e13cce652824f198d3cc639d86529e5f052c0a68083008a3102796c053005a02740878f2b80b63bd60498ef50c513ca613880869e4f09c40e3c1c704953c961ee838c9e473aac14a4eff9df63bb477f4f2185fe0d6a78fc73d0cc53c7613a8f1b84f23c660e0824a9e2f1cec3674f158cd60652789c6130c52016a788c2011e1f196438c867e9e1b03ac02d86530e7618a2785c66d1e131cf43254f07807a021a782c49b1a091c4e39f87129e071a04780c0930c3e191a77fc17b1a253bf60dd82009df70a5477cc0931def1a4c77ac73b0c7d3bce0b88ef182de01140434c4d829605340a78c4d18723bbe02280829ddb1064682471f860e17aa311c6230e3d39e673c85e09dd70e1422a4ee983de3ada3a0c5770b25189e31387409dcf03f41784ee585563b8e2f28ee1858a3b7e397869f8e7e1a7a313c6270e5a179276ec5cd072a119a76dc2b505a93b6606082c49daf175430483030bd93b5630285ea9da718142f44ed18b821792767ce9f00493b362248ecb81c2115a353c7430d4d3b262248ec781ae115a762c2a905891ca603583e68cbf1ca42d346258c4a197a761c1af09b11bbe3a186ee8cd319a4350c7330d413b0600f802109e13afe07484689d7b181c2f44ebb859a02dc0724eb98646256a75bc30b1d6b0c841694eb381660392757ceaf1d633ac4299853f17493ac65d4853517453abe5cf8b9d0a722e626b4caad156a14fc5594d639ac635a41de8d649d5b181c2f84d639d4e35ac1e08d629d5719e439d86929d530c8c2ff4ea787a60eec6b34ea58752175c1d34ea3825a01b2750c7190cb13a7e0e181c50b793a7630485f09d3717442f74e9982f63a5a23dc5a908ee2afa23ac47b0b5a11d2267c4cf0bfd132e26585fe9d2f305424d8c1a9d2b07bc2864e9388ee11d42eb8e9187ba3a3e1b483a89d1b0f841d44e8b87c601b2744c3e1074d3a1e0fc81e500493a1619585fe9d070c942ff4e81838e090a73fc5e309f639f639787058e7e1c1273dc5bb0b5a05f41774e798e5a39de3a187409ceb171424485e49ce7171c2f2456188961134012455f8abe15840494e71851e161a737c1c7042539b67358a3b0916295a735c481090a28fa734c42708562e5a1edc39507b5) (ReplayFast.packedGroup 6 0x403610d8c8aa013151c6568c9c99433eec369872b0c8605dc028900d042e3284642807305064022806c1c7198e3eec369872b0c8605dc6728075201701441418c8d201302740495007868a0a6a7ddcfbb200e32a410b8ce49943071c66382171941401e7dd81c7199601cc7dd8f3902ee0a0c7968c929f77071c79c813b063605dc03a8fbb0a8e32241458cc7042e3f467968ca09f770b7479c80511f763f44287839f1ff21494653821719c53fe6657821719d93f461098577037e32ba7ddc075038e3ce40bb8fd10aee01d40e380510a1e0e7c2928c911f7633227e8cc9d19a63eee1418f2c9e73003409d831b02ee05fc0be805118aa314463281c7013a3fd462b80730506024c31f86430e761cac31486d318be151c63480510aee14942878c5d18ce0f1479c4c3b898e10c2006c17702fe05f40288c3b001a3144632809d050e3fd47dd8ff90126190c395867d1eab3bf41008f5518ad3eee0be800d050e05dc628809d187616d42d481fd05ea01442fb85f306ae31641a287851f7500360bb8059001a3f44802c09d1f12322a7e8cc3b02ee05fc0be8051050e3c347e5810f187e32647d88c2700de3ff434087011fa13ff677e82011eaa3222786c0511e9a1c04340820100220014786400d987605dc0bf8051050e3ff40068c99021e3d3438086811dfa0804801cf55199d3d3602886310cb63d327fec287187605dc028809d012a309c7d88fe7187e322408580ab1dfa3c3c075400d850e30ec0288ffd0e32191433f8201040e003428780930aee40062108eec9ffb30ec7fe80f120013cfe79f8206a00330ec0be85b50b5207f417a817702fe16c42f98601096a12c464e85770ae6162c64d852d192a135c1eb8a57074628fa7fec6710cb230ec0be85b50b5207f417a81771ff618045158ff3054615cc64e4ffb86662862078c6710cb2014408780eb01e202a425781490296065235bc7190d6d3fce028810f01d6064c0548ff298770b8c0bb817d00a217dc2f98c51013a0a1c61d83571fe20d147dd833b0f0d3eee0be817718a20d140bf8c651fea024c31f873b0d260a6c2bc8fba987705f40bf8c651fea0a1c0bb8c51013a04ec18d80511ff2024c31f873b0c6a3fec61180291ffa3f2c61d80b50292052c03e807b049a091c62f8c570806151c7ffcc61195a31a27fec17d1ff6308c014817f18ca3fd4143817718a202740288ff91e553c4e789863e9ff705f40bf8c651fea0a1c0bb8c51013a01447fc80930c7e1cec3148fb1187600ac08a805a9ff301cc0378c571fef3f9c6114ff58832317a7f9c14b02913fc61718c589fdf02c4039831d05c605047ea8f470cc93fb6323823b0d0f1c043434feb99463c646624fe99fd2320a12dc1c104b53fa618e8cd28d931cac36446d98d721b627f3c25d048d3d967b280929fcb19040494fe3813a05dc6434fe1815a02ac637817d18a93f7e18e8cc48d771aec1a3425b84b609227e5c10b1f953ece7c98192992f3ecc64b4fdd867629f27edc31d02813f66028809500f601747ebcf910c713f5605880ea9fa701cc11d4fd18c8e024c7e7c41919251ab639f86ac9f9b014404e819301d63d1c3374fcb822a31427e4c7010c793f1e1338f6e9f8b06c426c46bb8e621aea7e1c687002e3efe380861c9f7705f40bf857318ca18046344fb39f66314408d8c029f67044c0888c06992f318c64b810f183132b62c58572937b17042f147318e661cc24d0c647012512de15582c486370c6c4d084b702fa17dc2f989bd195a3efc7de4cad8bee16d42d485f505ea0bbc0e3821705fe09c465649bd8bee16d42d485f5068632b475b82f505de071c4de4eb786863eec7d94cad92c60ccc4b744b793420c6c2fb85f3195a31bc25b835306ae0bfc75b4cad8bee17cc0e38cad1f86258c199896f05fe0d4a7e1c5f70bea3f0a656c5f70bea32b47e1c271042e31d27decfbb152132b665689629d6f05e40bd81a9189e31fc1718a67096229c2540c0551dfa08047aa8c70896f2a0425b817918d52a0663785b50b52313c17a82e30f373eec51044b798de01544d08c7304fe0c6c2da85a9068a028c548879b16263eec77d82f5096e060463f49bd842e09c24d0c31b137a0ccc4de8a811d6e0a747dd829f0b6a16a47de820f05da26846404fbd8ae23e1c6414eb7950226f42da85b10b5217d4199833b12de254c15182ff133e0bb410a820f1902141c4ce853313352a064de85b50b5205f4540821b05ea3adc7ddc33b066628ca4d0c5b1044217d428389a1043616a44b78b23053e2cb429989cf1651268614e83170546267c4cd853f13412a060be89bd0b6a16a41778a811d6f0a74656c33b12a52a062da85a905de26f4540833b14652a0619989bd8b6a16a44b1829f053a2b8454889bd02fa2a041778fb2950316d42d4821b05ea3eca4e7c5730a5126f62d885f5066e288463a8221060e32042838ae30a7e2b5a18dc9cf063616d42d885f5150231d41108c6d0a0e2b5c0ea89bd1d6e0be47db4a818b6a16a40be8cad05de28845408337152132b60be85b50b6216a42fa821b04420bd42838a2115ae0cdc548831706160a8c57189bd195a2b824e7c31b0b6a16c42d485f5139e05f47dd8fbd1f862a4419b8a2105ea0be410b89bd1946141c0ea8ad69f8717dc2f98fbe9f7b17dc2f98fbd1f7e2a427e0cedf0585)) (q (ReplayFast.packedGroup 6 0x15cc28785791d56081a000c287001a3e8c54086810cf21c0439d86470c621a4c3008c830ae615e40008c73013e0a6a000c573001a01442c58c7d1902028420a83d70126000402f4f139e262862802c28900a2027c049863f0c861cec39586930cfa0a6c10185790ab6143c7c34ffb84fa15dc2b9850f0af2080c755ceab05353fce1258c889fc70ea41d8805e8e4f1cfc39385a69f77014407380591f753e3e65e80f101ce00342da85a905ea3adc7c78fa31fc23f8a7f5cfeb040e1a04380864701260fd46804fe385c60a1c0288fe30e021a041038feb8a1e159c2bb8d129fc7014432d8fd5022634327e4c071050e014418e813d199e092c1238fe7036a093461b8201012a00a403d8fc90d013f86171828701ce014402c817b1f77325c7dd8fd49f97093411d4fbb8cb21c6433f8ffc9f4731fc0bd8c6a9f1f0b8c7fd83331e2712b407385a90b6612d423b8a16997b03c4073800d0b6a16a46378c8702f60bd465f8f13197a3d2619b8ffa9e2703c4643817b197e30f407385b50b520bd40068c6f00e201447898cc30ae615e47a48cb1048e093465c849b14560a84659809f04fe3cea515ca2b06762a227a4c0f1190e05ec65f800d18de0c747a48cbd15113d260788c8705063c4c66185730af205ec65f8c3d03423d246598f4d869a32d27a4c00d18de01c4028809f1e760934128824f18563dbc64f4f1381e2321c0bd8f0d8c0232fa65ec49b1971310e023808485bf014478940f185be03c4087809d050e3c32078c2df030a039c006818301e2043c04e805118de02c47ea8f491f9a195c615814b029a1cac62186b51dde3e8c658874985060b9618e834085bf0614073800d030612b4078810f013a01441718c6f00e202c417282df1e9230ac7a6814b029a310c777824d1f4632c4141831d0e923f1c64f802d037232f411d86850d061cac39e862d0cae19b402e80ed08fe066a3a4c00d18de32c418e8283049a310c65a807100a217dc2f985f519660d5c13882cf13620b1435286c10e923bec7c786029f4709340288fe704c632cc64f827f005a0a5402d8f4f9f221a5a7a6cf491856003463780f1021e027402881931e7219c419c831d0e3232c434c82471fce093414a8cb29e930034637807101e2043c04e8051029e064c79c8671063a1c64658863b048e0934014807a9e7302c4038865302813cae1b483a6987f0274332c05100c5194e33286630e561cf432b866d01da0654102c45d097e12f2078c33701e10526022808481e3043c04e80e7001a0144078814918de01c47ea86530cb21cec38c86290c8a08140498c3f193e3c4e016805a987f0274028805b004e00a46158fc7010632cc1318fa2866b00a479542058b6a16a417a8ffb1d6e0fd465c4149821e02740068f13029231cc1028c6d04b60cd46384205821e02740068051036e3c347a682890e02320c340820482933c4c0a4810f013a01447ea86530e7618a461f8c2f0052016a789c10f013a09f47864c3f80a2043c7ea86590e3219fc329873b0c52027461f8f0d00b60a24002802d1e2608161028f2d8a1e15da795c14f00f53c4e669825b195d30fe087809d066b0a0478643318aee3382078c0f10bee061400681710293014408781491faa194c39d86290cb21c6433f810f013a0144786805b04fa0a041448005005a3fac1028fe70a1e15dc6694149821e02740068f0d04fa0a046398fe718e103c6006814b021e0274073805118de01c40588fd50cb2195c38c872b0c8a19940a08143197201c42da85a905ea3adc19883f5012500362da85a902fa05fc0bb800d1e720cd461f82f51fc632fc6438fbb202232c4123824b049a007c0a4814b197201d478983451ff632cc0788fe70e3230ac31d807a9e27043c7dd8fe303263f343388fe10e32310c31d8fb100f630aa61fc1c71e5a3c4c6508c3e9e2701cc03a8cca987f3cb40e383351e7205dc0bf817d00a230fc644809d021e3cac04986431e261cac0018f4e9e57071c64485a90be616cc145827f19a633142bb85730b16149426b8ccd08fa33242638465067a2ae2789cf3902ee071c644810f013a3c4a61fcf3902ee05f40288ff31e563f2c0878c8d201230fc1418029016a024c0a4863f02961cec31a807b04a24032795cff3066a3ce40288f2b000603ac1418f489fe705dc02c809d1f123fcc6454f2b82ee0164805900505060144795500b80a23fcc8054f1380a23c4a804cc271f6230fa7f9c13b063605dc04e80a1192a40246494f2d838e0cd479c817702fe014464c8ccf013a01cc1418f2d012618fc321873b0e5619ac32b8ff3068a33a410d8cdc9e5b05fc80a43359e7200340bb817f066a32fc64c81c7199e33a40398283042e32ac79690159a02105c20d8cf71a26404e29285768d9f344c31bc5471a010cd679c800d02ee01443678fe3190e043c61e8fbb202232c4123824b049a007c0a4814b197201d419a873d0c6e01ec6158fe719660d1413f8efa866b19043368093066a064a808c00d1f7630f479c8177190e043c7f1805100e6402e1418f2a9f7700a40158c2b1f62310a7ccc051005e0f4402e46cf8d9e328620c8421083a3bb42bb852519e51b3e650802d1f761b3c39d8629038e3ce40bb80512016322404e8f98a01f0a2c669500b9f761b4c395864302ee014402c80730506402c049809d1f12) (ReplayFast.packedGroup 6 0x19040498fc90acb05ec68043418be617d411f828f0b262b8209fc499159103c61a280f1000215cc2f985f7030a0d5c09f8341038e09fc0068f3500a215947f48a8915223bec1fa8d048acb003400081c71e6a01442b28efa86830a3c2b98001038e00341a08a911f7a3fa41078f86868315cc00081c70aba334c1278ff8827f17cc2fb8185000203c42b98357038e00341a08345162a2a4c596823719a631c4300813f027a0cec667818118ae043c7e643418002071c078857304fe17cc2fb818506ae003402883451e6a3cec5498b2d0ada3fa2078c5f30bea03c42c942999eba33ec20b8d0481e30d0414c8695049e1a5c0784ca18c7e024a34bc0011dee0604655821719d103c614c869504a2093400085770a4a15e400681c71e6a014434b8ca119f203c420b8d028d2f1a5413d85790c5a1cac34b90069def043c629821718b53286028806300b60f14013808718651a5600085770a4a0d042bc81c700b2333c0c0827f18ae401c7a78f9c853300042bb85250af200340e38f3500a20a646648ccb082e09fc77c42998002071c2bb85250af2003479a805104f60a641a28c7918f6105c79d429984f617cc00085f7038e15dc2928579030a003479a805106ae0d1418e8f3b05322a2454886970d2a0fd4395873d1a0633cc3168683078a08ec002805e987b0d1418e8956868300046508579001a00040e38f3500a209fc14d40f1838e334413d829a8003003402880f1000205e41a085730af23c0c77b8c6f190e32fc61e8071013a024c31f873b0d263f3c8038cb29f9f00040bc8ef7190e02740068c6f00e23c0c02880f1197e30f4049863f0e761b8c1a085730af2162c6608cbb1f77131c1eb84309def3c0c1a085770a1e00040bc80f1001a014477b8c7f193201c404e8fcf1fe633741a28ffb036a06ec7dd4ff38ae6162c6838fe3882234027e7c0930c861cac33e863d1ea6400a7ddc24b199d3bde78183410aee143c0008179001a014477b8c6b013a3ebc7c7824b036a18f403a8c7a9f1f3cd463881bb0c793bde78183410aee143c2b9800102f201440388ef71e263d547e7863c9eab027c0508c8b0b163252789c1b503763fca77bc0711e060d042bb850f0ae6014404e8ef7036a00440dd824b1996106424d80930c82190c39e872b0cc619f40a3833b040d3bde2bc863d0406105420c867919fa1cec2c58693200e336a14dc093068a3bdc14d4f03850e0d042b9828304fe32c46598eab853e091a1a0c341197b0a2c1438cc286830d04000817901e200340288cbd1986320c64e8d131dda01c4049863f0e7618a47558cd30496070465782df0236343a755c00d190601c40288eed0126190439e86830cc60c740dd823b049a31347828144997b0d04078800d0c0232fc63f8cbd199e0c747558cbd199e06ec0068c7f00e2014404986410e7a1a0c31b8240997b003463f807100a2092c01181b5038232ac680802d083618f4049850f0a3218fc67b873b19793bfe24d8cda997b18a47f14c818a520eb2627c54715910d06000817901e2003404e809f012a31ac64c8c9d1916309c7f38c89066b324c18e854709362b22000c0f1000200340288c4f18aa319403883411fea0cd462b824b004632046348289197a18f404f80951fee316265ec5a90b66143c28c8c5d08ee0eba640c001001a313c0788c65066a315c62a82471fea0d0403880510aee15cc287855f0c7a09f414f8c588c7b3c0c1014335800203c46328ff518aa0d040068c4f00e20144140833518d215dc2b9850f04061a0438086470126157e04f80a118b2162c6304335800203c43008c6481e300040c08c55068200346278071050e05ec628809d0b6a16a417a805101e20d1475b8f4918b20cd463485770ae6143c2c5820318c21a043808c5f0c8e10440494335868200346278071050e027402883350d021c04323809307ea317a19ac2870406144c63340f18002060462a8341001a313c038828702f6314404e85b50b520bd402880f10406143c2af857718b231a462f841b012618fc320873b0e7a18d4341833518ae0c742a382408abf0d040068c4f00e2314404e80510bee17cc14683571f7a3fec634856920090d060da81bb0496315a078c051000206040068c4f18aa05ec628809d01e201c414385b50b520bd42fb85f30d0219e4380873b0c8e1a4c1a08ff106ae0a6c7de85790abe15cc6344341830200040bd8c51013a0034627807118aa0a1c02886810e02191c049867d0e561a1431e833518ae06ec18e82410ada31a42b9858b18c2104462f4335801a0604627807102f6314404e82471fce093419a8c2281e301c41438f550d0219e433e87010e761cac32386930d6a024c1a0831d18ae091c126829518be316420d84111ffd00062da85a901ce03c465e8f8f05c60bd40008c811f760b8c073800d03063bfc05882e3050e0144789831d1fc2081c100850f036a15dc1258feb8c02334a7f0c6810e02196c07984b3096a28ac0d48a609f93106c6494eff801a060c6748cdd069a28ac7e48a10990303c465e8f8f05c6039c2da85a905ea00041438051013e18c46408fbb1dfe344a7ddc2e31fc2000277fc071050e3bfc667831d14323fac5104eff848e093477d8eab88363402640c051050e0b8c04f8631000201c40068fbb1e26180477f8fe91503093412346318aee))) (q (q (ReplayFast.packedGroup 6 0x3479a8051063a0a0c049823f0c7e190439d873d0dc6198c3418695028200441208eed0d9d1a5e34b900120291a5e2b990130b1633dc20a8cf4847f052c00081c70c260a0c18e800d1e6a0144049863f0c821cec39e86e30d061a547768d13193205340a78d01189630dc2a38eef049a08fa34ac00501e200042b990130af2162c67b8c9119f23eec67a46138d2a333a2b2cc650936317a1fdc0930c7e1cec314805e868306e47e5402780a2043c0764005801a00040e38f350aca01441a086590126190c39586570c7e1cec3358f5d000a334c5498c8918ce1a5c00081c7029605340a48c44800b0d047ae800d0002071c79a856500a2196404986410e7a1a0c18e80050476093401340058682003400081c71e6a15940288659012618fc39d862901e2001430983c500bd009e01383411eba0c7400080f107f60f14309c21b19d50fee0068001038e3cd42b280510682196404986410e7a198c31f873b0c5203c410a805f000600a40168141190a3cbc614402786823d7418e800d0002071c79a856500a2196404986430e561b4c320873d0dbe1a0c331817902f6009c3098cef18ca344c68083610162151c0a0823f07f6052c1268079011230da309c0510c0233c46828c6907720d842328398804f05ec0bc83411eba0c740068001038e3cd42b280510cb2024c320873d0cc618543098027009a013c0248c710c0234146348caf06ca02c40dc801698e331946258c370162054c0a0461382f60d047ae831d001a00040e38f350aca014432c80930c821cf436f86830cc6184c0da82410d9e3bdc1b28d088c2705ec1a08f5d063a184c0068001038e3cd42b280510cb2024c320873d0cc6009405481471dda0d047ae831d001a00040e38f350aca014432c80930c821cf43318613004a02a40a0814b010a1b7c3418f391a0230dc1b28f868c270d047ae800d0002071c79a856500a2196404986410e7a1b7c331801d06ba31c418e8ef71e72184c0bc817b18ca02c40a084a3028d184e18e8613030204fc6804613863a00340c18613027e317a309c31d001a00040e38f3500a2024c320873d0dbe1a0c33180b10282052c0428613184e324c7c3c547047e01e41fd461381e20004028810f0c253ce618e80f100020144689817b03023274634810f0c263ce40a580849def0c741c785a90b6612b477b817908fa18046348d0508ca126c55b4f5d8002071c0068f5186363eac6414ef79dee052c0428f51029e0cd464e4f51986a30e424d83fd8a8e0ff277bc31d028a3bb624d8d098c02341264ac08702e131c600e800d0002071c79a856500a20d0432c80930c861cac32b863f0e7619ac6698a931912319c042814b0d2f1a5c618c00d0002071c63880511861319e00081c7191200346388051185a053c3008ccf1863060462b810f1faa3ce419781928cb30a0c8074613863a3ce40a7821b186115961a0838f05310e7e0878f38868303c42b9858b0682105c2098cfc868303c42b9858b0aee143c000800d038e3cd4028834119a2342414183bf0126190c39586d307360d9468143418aee143c0068001038e01441e2839f068215941ce839b08ca0d9462f81791925159679a86d30daa1cac38c86430cb2024c1418c8918e205e462b80b108ca0cfc079434180a200040e3800d1e6a15dc28783c5068203c42b9858b0af2184c0bd8ccf0aca341a309c39f00a200040e3800d1e6a15dc28783c5068203c42b9858b0af2322464a8565850610c404984bf0c921b64309439f80a200040e3800d1e6a15dc28783c5068215cc2bc8565073e10c425f86130da61b5439587190c861964049828318e2333c0c084bd18ae117408780b101d9184e028839d073611741b284bd1a010e7e1e280f10ae6162c2bb850f001a00040e38f35073d15960288001038e003479a85770a1e0f141a080f10ae6162c2bc8c3b073f3334141856486831b9c375872b0d721b4c324839b01260d941418cca86633e4437340f1800203c41988f5119c2404c66c841719b50cc600081c701e233140068c73063a0cc466c8cdb2026338409fc547027d0056141831d002600540a383f704810cc60068001038e3cd40788cc50506014404986430e561b4c66f83c506620e6c1b28cda8663143c288833081e3003400081c71e6a01441a085770a1e149413f80f102f205ec30980930c861cac3698eed1dee3444633839f1a053bde1e285649ddb003400081c71e6a09fc02880930c821cf43318c7919ee332462e831d0162051c24d8cf28c27184c7cd8cf68c27107420b8d0081e309fc1a080010aee149428780f1001a071c79a8c9b19220f142b2841719251596028861286830d0400081c704fe03c400685f70be63bb42108ef718d632241ab831d0aca2a42210c41b08413bde0bd80f10002071c13f83411dda003479a8051012618fc39d86930c02333c67482171dee32aa776c00d0002071c79a8051193a334c0bd8d131dda024c31f873b0d263fe477bc24f05290d0600081c704fe03c40068f3500a20d046418c9d1fd205e40bd8c691a2602c477680930c821cf43318f05028d0d06028800d000203c40e3827f06823bdc2b2c5470c0234040bd8c9288433f2421085649e0702c4251814086833cd418d83411def3224549c17b0d2f180466746958936332a1a0c31d0c0204fc1a086830e7a) (ReplayFast.packedGroup 6 0x16c4298839f198632dc65f8cc109361444532439f8b6616a423e849914ca29547bb839f19f53d76457833311613d560008c1f1e83180460d4f3f853a28aa367c6cf0c7115962b28c611846100c554833b14913ce60008c0b182e30245ff82870066100c04d807f9eca01fa079c7010cb603ca676c22718b50d3679b83fd145618041a68cec9e6f126c2b282e3197d23164578337118903c61718c5d18d233bc0784cd98b6216a4664853119b212645324f2f87e62852627c5b50b520bd40008c0b18063a5c627413f863a04fa563c14f18710c2668985f3158d018e18e80630a8e180418440638b5216c42988cfb1a26126c0314ac789ae2b1c68546978a8e1a5a782c49907f92b1e18e86011586131c64e4063863a18040318ac69e07089c1764eff814a18f277bccfd014a324a776c001180e029460b4ca78506329a687c2dd000228ac74b822719ca051e24d8ce8802308ec00881bb028e32e424d8cbe8c9f1c643274cf9868a064a677ccef18d133de66d8cc50a8e338267ac4330b3533c6141827f198933be2a38c5699b3334c28c8cb0994f0a1c6584c919e2e18a2031c063198531e61a28a8898e309444ae4a2b9e9228aa633c3451455319618282ec989f0c741718a18989b17cc2fa8fa898972f842b38bdc87fb0ff46674c49958612cc55b4c359e7e024a619c2811df91b7e15082468da31b4439e86de986310547f14c2999623f9c6154a9381263d0407648278af2158c32c46978cb2158c57046599ec22b7a329c547144119266698fe7187118de1e5842c8c5b17dc2f98cd902f632441ab83451521157e0da863c88f711ec0028cc888f70e3c20b800519950fbe13f828719650fb62888adc861332fc68985b10b5233dc29880f18a322b72031c5151a29005661a8275001b094461e40058b6216a40e38fa480030034002809f014200046398c7d195a3d72000c0050142027c000801502f6018c078830907de0fb41fecd011a260c7462743ed8c0203c41fe8001000a027c0508063061200540bc8c6907da2adc2308d0e87fb0c741f7c001000a027c0508063061200540bd81c70d290fb600a817b02f216a42d98476861315cc8098cd90b1633d2078c0050142018c00a817b013e00040788421047e018c00a817b0002001404f80a101e210840e38613063a05e42b285b50b5216cc24d85471a1a11ec0898827034a069c5488ad11d6e1204177830915c503c62b99013066a33d2031c01502f605e400081c70b5216cc1c7847d01e2018c34a831d15922adc1cf854706810e7e689846518d1018e078801502f6001404f83410936018c66e43419a0a08fe3008d0080c700040e38005002a05ec309831d02f2159405880f10122003479a83650936344c2a38063042a32aa078c5b3002a05ec2d48179071e11f400280a1013e00040e385730abe03c411f839f0b163f7c1a08cdc873f341c18e834188ca2ada11fc005013e15cc00a817b047e0cd62c58eff19b908fe00a800502f60284683849b19f903c6662858b19990056002809d192600040e38c89002a32742a380f1063a2b241f78ab081e3001404e8c930002071c6448015193a151c04f8c8b0122003479a8335063a32640c08c510162018c10a8c8480c7014401681b91f86090200ac005013a3d542b9400580020034002801518f2404c7ae4015800a03c40068001038e3cd4028823f00c605e40bd86590d2e024c320873d0cc61a0c36f834120261a5400a83fd18d10d0662e83fd1991018e11f8005001a00040e38f3500a218dc0c0865900c60fb41a0862d0cc61cf4320809315260c74564839f0ada3272316c31d02890d0600080050cb200340e38f3500a20d04614809287db018c11f814b0c5a192418e8ac90ada34141f68aa88c93052c31680630002001431b8659030208fc00681c71e6a014404986410e7a198c34186df1862005600a83fd81620c740a3401598be00541fe462d80c6000400286370cb206040e383410c59018e00080050c6e19640c081c720263324329831d00c518de0008637000a196231bc649000203c40028697047e00340e38f3500a2024c320873d0d06198c79a8637028a0c7434a46378d2a30c418e8ac90c0218da618cc9d189a0c741268147002208ea34acfeb199d192600080f1000a1a5c00681c71e6a014434a86eb0d7219643248092847f0014078800d0002071c79a8051047e05e40bd86590c261a5c18e80930c821cf43318f030ac910867828d12847f0014000823f0302128c32c8c311866194c809831d15260e7c2104a9398d2106c62f439f80a20e7a329c181000a003400081c71e6a01446488c5d152602c408786529867071c66490130681196614181c71992404c32c4c31894608fc0c08005001a00040e38f3500a2024c320873d0cc61a0c5499013185230c40a080110162090479b8c68986308fc251831d1853190c39586570c7e1cec3358001038e30c46444a9398ba33240588fda8843108464e46cf8e56185a1a0cccb0836334a031c00501e2003400081c71e6a01442b990130b1633e46488c5d199233d41eb810f06821a1439580628683052c648814d029e31246198fc71dde0d04653462d801a00040e38f3500a2024c321872b0cae18fc39d866b01e2322462b8cd318ce3f1c7e840638c5a018a11fc00101e2001434b81c70c26)) (q (ReplayFast.packedGroup 6 0x462f985f700c60d5c2fa819f04b603c418e859b00220ff465f849b025503c62f985f700c60d5c658801101e100566658cdb0bee17d400a413d863a018c1f780710bee17d413a84d7027a094404c895d0ece258c24d83f5197e024c0dd8fec89af000474b8c7117fd11f618e817b000217dc2fa8c0f19ba126c094822504e2328c4ae82531e0e30ba184c31d068a2a441848a8888430d14548830987e62a12172c6450125004602a85f30bee018c1ab83ef00e2067c12d82e5063a0ff4095849b19320d140518a9107ea024c320873d0cc61a0c008824f19560894674412b807a17cc2fb83570b6a16c42d485f5025228ac54482f5068a04ac74582250a16323c642830919350ff601e85b50b6216a42fa8cdd093604a451582f502563a2c1128cd70a16328c66f830989ee2b12172c03d0be617dc1ab83ef00e216d42d48cc51912333c30980a318ce1064094809305ba0bd4321812b0e5601b433e83e11f41096e2fb85f504ea05c412d831d05ca0c2424d8c99001a30da184ca8912ba0d141288c2685cb322c6178cdd029e126c466425b998a30b46448ccf029e0d1424d88de833f00046068c0f180e3a5c18e8c78827b17dc2fa8275185e30dc24d895d1f020894094c5f70b6a16a42f982ed06a628aa078c5f309ae33146448ccf199a0d1424d84c7161d018e0318c7b18de01d402a828701e23d44641825b1fce091c20d8c6d184a0934019812900fe025c3008fa2825300046028407080631dc63e83e3053e10e2078cc6f050e015463d8075195a15dc63e850f082204a47f3824b184a06d4078412998f632b463e84110aee143c7d38c6f000230142da85b10b66067c04d80a5184a31ac01e812902f204f20cfc28700aa3e3a09ec19f02d201b411180bf0742073401241298c9215ca078c09b0c79018e0318001182a089c672406381e232f403185f70b6a16c42d4812905ea04f40bd82e504b63f9c125817100460ff418480710002302c6018c1f180e30245ff805505c6106c019814f012e23047b383f311710ff6172824b0046091c1268fe704b616a4078806300e216c42d98f390a523ee41d443ed8be617d42c88d0b187234542018eae85cb04f42da85a902520bd40788cbd00c616c42d982e50a523dca1cfc5471f6d0d360a788ae85cb16c42d485f30bea164429482e5063a1a5c6618c6905c6051a172ccd3196215942898cd0827b16d42d4812905ea03c403185b1030604f411a8fe70496008c1728f55061314a474642e58b6216a4294847c827b1a5418e834d05c904a6078806302f2060409e8f5507c204a41cf801b007a092c184439f8b6216a403680fb19010c2634a831d06120ff430088cd158e3272184c49b0842326461b8547029e2352172ca211432151c210413d830205e407885f70be63d5417283091fce05c411383551a1e04f2184c3ed1e0a126c300830885cb16d42d48f0281e301c42da85a9195a15dc2b9850f0af203c465c8d0300aa0a1c1cf82f518be02c41718531063a06ec07982091a021a0433e817b0e021cac649865b0cce1ad4075814103120b92298ceab199503ce17180b1050e015418e81bb1432082425a80f30d010e7e67e81790302324c77b8d011862024c31f873b0dc630ec1e98cfe81e315cc75580f0827b28ac0a3813d1eb903c62da85a901e20bd42bb850f0ae632b40388ca70a6205ec1cf8565063a15ec62a8cbb190e014c0588411014a024c320873d0cc605040a58649853e02222bdc001028e0b8c6768c028acb05ec0388ccd191232c462b8411014a01541718c34873f17dc0b88565063a051c2bd82e31976321c1cf8c2a8af73144630839f184515966668c89196230b462b8403029e0b8c45a45318b6a16a407882f5195a060c29885651456184c79b831d028d15962b981a105420222298c5650a620c740a38f3705c615ea298cccd196230b4309840305c62922078c5731d560604656817900e2329c07883ed063a08fc3248cbf037614c2324c1790bee17cc24d8a2b044e0d52298c055030205e42bb850f195a3fcc64c8eff1a0d0fb62f984d7199a32243098ccf098e298419d8ac2873f053c20188c8847f17cc26b80011d2e306c60b8c07098e2b0a0a3ca211e5e2862078c181195a17cc0bc84d70b6a16a408182ed044e000474b8c1b181a0c7462440638b523e9c2d885310b6a018c65c8d051efa194c7d38d05030208fa031cfa7197a16a42d8853105323d5c03885f70b6a051c17a806302f60e7c078823504b63f9c123824b02e209340da83ed0c9232dc62a8c871852327c1b280b1029e00cc04b80170d9e01ea324c2e318ba31446118519012e18f21f6c3ed1ef23ddc1f6ca1f14ca04f445f40f18b5216c4298864901e232dc6588cc1063a151c1f6439f8b5216c429885f7198631a467d82e31a2a145450f8a651fd204f47f38171117d018e2da85a9028e0bd47d380630d2a0e7c12341478b523e9c2fb85b50be605e40c08f55044e0bb41aa81471455194e17a8c5f05c6287c53d831d066615746658a310dbe29f2078c2e301e20c7462b464999b20c74329457b9e9a28aa23ec5f30bea16442b2864908fa3cdc1718c4b197615ec660447d88fa159c7bf464999860b8c68586490842100c5244f398002307c20d8c0b00aa3ce223eca6514f60fcc527439f873e3cdc79f439f8b52) (ReplayFast.packedGroup 6 0x16c42d4821f0432149c12082050bee17d413a8ce1193a3e0461e412b8be617dc1ab81c719e23cd42fa8cc519a6322420d80a3068a164c668857d0f3a0a6a008c12f001a018c2f985f706ae03cc0e385f5027e0c7411d821904e204ac04380108257104420d8d0a802300340e380630be617dc1ab812f027e0c74008878f0f260fcc3c540118bee00340e380630be60d5c0798219043e16a42f5812f027e0c746788f3504b608fc107813d02560044673425b8b6217d428383ed040b209c11f413f8be617d42cb8cc519a6322466683450afe126458a412f801a018c2f985f706ae03cc0e38cf11e6a17d4809812f0ae615dc2bc813f040a0c7411d820f043e086451582710482096c043823f847e0c246458099184d0c260518097185d096e20b83f50c59090602b8ce2847f024c31f873b0c6a08fc6458ca3185e053c019825300f508fe7c08ef8847700fc01e8f5f1842233446a83f3119108166628c8908f633240518057053504fe2b985770be617dc1ab81c7041e28ac24d8613066a326418e8420825f018c62640f3838e00046068c0f0612301a031c00d000203cc031800d043a071c0008c1f027e3032031c00d00c615dc28785730af2404c65681c71e6a04bc6658cfd1dee33cc681828300ae104c1de80930c7e190c39d872b0dc61b4c2188205073904be00685770a1e404c65681c71e6a08740008c0d1dda305c6098c1d0506104402b8365077a3d6a079c21d1829018e0068063043a3d52031c00d038e32b410e8001181a0c7411f400d847605ec11d800d18f601d40318c7f01e6180464140f3848231d46378c7318fe3ebc0008c0507de04bc1128c6d01e60264612803d00da0f847d340f3836e03ca120cc7f1f5e31bc02a83ef18e6000460285f30bea31f40538c75044a31b42cd81b70c7a143c2b8423b801a31bc02a8c7b00ea018c1f78c73063617dc2f9835718d60d14051823b1ea2320c20d80930c7e1cec3498efb200e09342ad855f049108ee051834518de015418d823b07ea319c16e8630847701d411d85790ae508ee0518055053503ce02a80f28407006c036419f80863a2a079cf2d0c790036079817b0019051e199814682570c741cf400d801a0d040cf80f3001a018c101812b0c0232fc2d885a90be617d42c985291a2215f42898f4506661962101c5b50b52344c24d8a2b02f20bd20cfc00d068217cc03185f706a603cc006819f1e1a067c09585b10b5217cc2fa82ff0b2614a43008d110afa144c7ee8658833f00042d885a90be617d460f8cc31a26089424d82ff0b2614a42838d15033e0b8c0bc8c68833f2994534853314c504a6127895c81e7003403183ef00e217dc2da85a90be60d5c0798cb919b634146498055068a028c6848d0103020bd462f8fbd05c6284418e856d0aba332c5408f3a81e7018c07981810b6a16a417a85f30bee0d5c094413d99ee3f7c7db40f380c60034079812b99c2180466e4129893228aa079c063001a3d5409480f31e1a330a094cc9d0c023262079c5f30bee0d5c1a280f309322c4c2ae8f43162903ce051805507de01c468990010936024c0948c670c860b74395867d044a08040db8cae81e3015410140ef8bee17d478d82468023160468a400d8bea018c006824b002206d401183ef0b6a16c42d485f30b6605e40bd85770ae60bd428780ef0b3614b423b8e8881df05ec0bc800118163a5c60d8c0300aa3d2410180b105c63f82008c00d049606d403180ef002232e2077c5f300c617d40068247049606d4011824d0b6216a42bb857301e2060407780f30b3614b41f08e89097610da079c0011816301c7c48055068a3fea077c50f036a008c00d83ef000216c42d485f30bea303c6598c591fe2015405882090b3614b434083e11d121c04036845d0cb6041c07740f18be617dc1ab802300360fbc03885b10b5217d40c180f301e2166c29683e11d1203ec03640f18002306c20c80f081e7008c00085b10b5217cc2fa8c0f19ba126c2cd852d1456040c74440f18002302c6038f8900aa0d1477d400d80c616d42d485770a1e003465c8ccb01e205e40bd82f518be03cc68040f1999606ec008c05519b6324c1a280a31ff500362b9857700c616d42d885a90be617d42d9800d02f205ec17a801101e20c74627803d0b3614b41f08ed308ee01b40d281a71456126c79b8d0d144a39ac50b40f182f605e428783ef1962333c62b8055093602c41718f491fc2081a008c063002204f423e40118bee17d413a85b50b520bd40008c0d198a32c46678c5709360b8c094894f044a3e02006c5730af215dc287806307de01c42fb85b50b6216a42f985f506ae00440c082f514560034078831d025600f42cd852d07c201b4083819f0476321c7ba8c55068a401c0298a910d360fd4780423b863a01c402a81bb1ea61a0433e87010e56191c342824104760fd412680931ec6028c0a58fef18a1067e1f78cb318b23fc402a8f531e1e3f52095c0011816303c6038c03068a0b8c50840f1830203c2006c5f30bee018c1ab85b50b5215dc2b9801103020bd4515850f07de01c42fa827502e203c418e812b033e321c0068c2a833f01547a981bb00aa1a0433e87010e56191c342824104760fd41288f95012504ae2da85a905ea32cc6458ff1069a30ba078c3ef198a32c46448c5700aa0d1405182e30c61)))) (q (q (q (ReplayFast.packedGroup 6 0x112422c4701870a116a37ec32103de0b6a37dc60b0bfd1be6305843309b11bde22484568deb0c842ff46f3856a0b5a344c32105a912be25786888d431abc35084b68a9b15742a646ed835e0d52375c5db01fa11da371c5fd0bf616421f4c06b07d11b7e30682a306b51b761fb86e48db71cbc2f246d781be1162369c4eb09d20092367c07500e61532366c0e105b1095e14782568d8f07bc16946c385560c7a360c07500e61ada35fc7310e291ae614e83528d6f137c2a7441b80ea106c2bf46b580920212354c15700f51a96648805c8d3716f474f802509d207ea34bc36908e20e9a34ac049010d1a4e14e808686e30dc41b785bc8d230ca4169468f815a0322345c44908a909ae13580868d071adc3a446818b5617aa33ec2b505a519e61a485fe8cef0174338cfd700f9049e09380e48ccf3cc478a458f8b1e16342ff4663886e10e42c684ce8cc3011c1338086847700a40a7823a8cbf3e4c0ca465b881601f232cc1530191195e26481948ca7008c1c6464d8afe3c520ecc4f703b1192e00f81fa8c93193c1cf46479d3e07ea322cf9100bd190e1fa869c84e70d8c27c426f84e617f413746418dc610b205dc01f01760b540fd463f9f22016a31ec369071918de2cb80c886d70db41b585bc85e718142f840eb821e03aa120c04504810bae17585af05e518c636b839a80230154008462d814218da310c06f1fb118761ea8ea680bf014402f405b80a2016a030c05100c10176028805c828301c40a0420180aa080211ec0730479050e03881428737015c1cd407b80de01ea1ccc057073105160388144840f015410340ed80a603b21fcc07507f101f6037807c8c371ccc32f46178e661aa230ac7330e0d184e39f868a873b1cac1ce46118e561bca2d3c72b0ced165e395864c8aff1cec65043518e760d422bec73b0db915ee36086be8ae31b04352456d8d821a421b3c70306cd159638186f88abf1c8438b45478e421c3a298c7210db5135e390870887eb1d0c1fa44af8e861c42255c7430e1911f635c86f688f71ae437544478d721b321dec7190779108638c86f487fb1c6433843ed8e7a0fb21acc73d06b10fde39e86c687eb1c942d343ef8df612aa1f6c6fd09550ef6376844686cf1b0c1b340178c42005a1cfc61b002d0e7630b801686b3185400b43518c22005a11dc09d00a208ea1a6c055186503ae058805301d50d0675b8fbc866b17442f4431b8ba617b2184c04b1d750a6e2e88ed28533000460c425b80023072120c169010908fe08d819484773ecc02d42278c561cf432580c8840b1c843474147864609c209fc607027b174c2f4412f84fe028c1a2829482573d2c34140ef807a0212049c3590bf60d42031c56317b5005639d8660801b00540068ce480233bf411b8f22801b00440bb800c802300340088015025201d409d85b50b5205f4177831b0be617dc1a98a2b07ea018c0e3821919e2024c6788cd5191a014c05183451e663bea049c07502fa314462c8147068a04fa031c00d027616d42d4817d002a0bbc18d85f3002217dc1a98062802b00340bb801480ff01bc04c8255006601ea00ac00d002200540008c15043e32e41128ca9036e0fbc0be8c5f00a60b8c10086790e761a4c2da85a905ea336c09d831b0bee17cc1ab8c9301460d145088295046e09347c54015827a087c11281770be617dc1ab817d002a16d42d482f5027a01d409d831b07de28ac1fa83f707e6051c03f8c8b190e32141718f131ffa1a0438086470c3a024c04c9009015604aa03fc3ef02fa005403f8fb1025e028c1a280931df618fc126873b048e3d8c335814b040901fe18480ef00fe0d147c08efa80ff30bc6518cc504a600cc03f4209802e3efc340420583260424620824f188904be00a8cb3188e328c7f881b71e2204ba0a3c17d18a2316462980a3068a3bec126824f048e315a09ec07502760c6c0be80010bee16d42d485f3181e300c0bb827f00a60d5c7c48c07027a0d1412381c7049a0bd477d83f518cd04fe0e380570f3231748098cee827b01d40be8001181e3e246018c0700a60d1409e8c01015604240bf8c1b0832024c31f86430e761cac3358657033603ac07682dd095e28aa09ec001181a303c2fb85f51f622ffc13a825112d605fc24b8c1a825f02ac08480ea80230004008821b043a3042095c037002d00460068177002104a60008c1080c7018c51540f38b66067c22a4011801a004411385f70be60d54006817d0b6a16a417a8ce5145605f409d831b00c70fcc62d806305c632d2031c14714510056029805518a900460be800118163054601828705c6004460f817f1e81004603a8055000232b460b8eed0822024c321872b0cfa3cb410481b50376092c606400d800200340088c05043e31d2008c011001a071c2fb85f5002a018c079821f043209c4672817b063a3354674849b12ba093c65240f380c60c7400a8011001a071c00080f30252085c60841298002303c2fb85f5181209c409440f380023a62031c00d038e0004606821f198d0056006821d0002086c60840118be617dc0318357001a071c0008011182a324c00a803d038e17dc2fa813e802317cc2fb806306ae00342fa80f3025e004409583e10b2610e2095c00d00c617cc2fb835701e604bc095831d0476071c67885f5053204f409fc2191e5104f618e81c71e6a) (ReplayFast.packedGroup 6 0x12944934e798aa230aa735c5d70b7939860608458925b398448584a51259398625484a7172d396672a84a5094e240a72bce5711c32bdc25488e09caf129425388da9cab2e3c2548924914f39544f384a9114d395625284a7114122a64f484a91151285e50b8c369ca7127c48f4e518ace172430146db85521c9c36d4e318966180a701c3950a7a121470185e4895712ac3964e038e6a151c28d4dc389ba170c7da4da589c6159c6704d9185460d4a2cac5590b2935ae0ea8d0b9a1639ca6b1c2a91f8217926b0c6050e3d34462e18d108b2b0a342ca4d5d85520b0a6a1c4e30ace152268ac27503d20212689c0ef04f1344629a85e29a1f0a7c2cd4d0d83d609c2685c2a91f8134260c6818910e933761918cdc8a5f14bc2f24d078a7e150c4ef4d058a7e150c47c4ccf999e238a681cd0116b6124443a4d018916123c4224cff8196009267ec18d0fb533ee17f82ea976f122c2428bb699ef181c2ff4cf5851a0d1a35dc6bb0bc933ce30584d099e30a7c13c4cef841e14aa627c4e30b86313a676c4b703973b7c4de41c1839607042834cb78b8632dc1c44ce98a72321466bccd70e8d310629c8c4099cf15142f04ce58a7e16123d8c5c10f621c52671c29d19a132162e485630c052db62ae856716d914be297872e8c3b321430e4ce1872a146a66fc33315812b6e1998ada99bb0a7413c4cdb96d62dc263ccc791ce533660fb850a99af1cc44de4be38a7a2f8a66ac1eb0a1923ee47d853f11f1334e2e08e7e99a307ac13c4ccf831620d2334c6690591333635f854c999701ac0994c8d87be08b2626c0a1189902ee05980ba81d702740754c458a6a3112643c5c91919001e05080068b330d842cc4bff80aa2ffa11fc09d047d1966056865887a3321c1e84ac78a6a2b1a32dc09b0cb51aa601886a8893b110424e4cc98c1633d2310c0290c410c36190830c8dfb0c2c37e4cc78c0e0c6a17dc0d505f5331624f84a50f4d12be2a88579095e1eaa661c04703f5330665e8790997f0e3422a4cbd80e201cc3614cbb83aa096265cc0c105911ec639885e2895f1ec403780730eda07543d78259095e1b023d8c5530f6132de35f85e4996716e42964cb18a7e14e456a4caf8e7613ec26f8ba097eb150429d854517e92dae2b1855d16d5321663b8d628c3b31dc6b5861d1ad931de6428c7696cb14cc2a0853f16dd2a4e5b48a9316c932b60db8287040132ae27780248ccf170473c860281d7043c33380ea99530cac640c60b190106fe0df82128dbb0de436e842c988b170c26e8c450bc5313e63a85e29343146462746278c4e180a343cfd30d0e2682653c0c108b5329623280ec99470a3c1a34ca18442141a64cc09d193118fe31f866e993f176c17a46598062196264ec5ad08ad31b6018809718d9326e2db84588f771eec2c14c99821e197c02d46798e6a179a1a7c34f0cf1324e0db8200991f05840424c8d8ac6146a645c5c50bc932261e083cd1ab90f461e88e5107b2394a1e8c3cf07a2396a643c3b9078a0f0c72a4c8587860f141df8e609907359c1da8d609903154c2ff4c7f862a039263ec5c71f063b1263dc2531a8531e6397869f1d8931de63b83d507ae396a63bce5707b2396263ac3f50e5931ce36a8f591d42186400580ec98e3139c283452f8d3e0b22295c52f0b5614aa637c3c31c7931b60ab87988b3f16942cf846698d7043c6ce4c698b82180a633c36507f1318634f82c28f331e6403e4c5f8aa2141262ec6291e2e0e6262dc5550bfd190e32182c2852f3d3c14b4c599aae04446964c57821234b262acc55021e04546cd4c559b4a042c6dd4c5389ce14b2003c62f0daa0efc1cc800700b931461af83b50731313e14480f0989b10b432286e6989700f40364c49803a008c370c56108b1166620883ff07f20de436486e08b2b16542fc8598988f204c29a8810988b1cbc38284f89883170c2f04c3d8892176c2de4c3b8c1e3aa21d7c3af07c930e622d844b07191c7e2ea871e986f137c27c4c358bb611da17dc2fb0e7d30ce1bb854309f130c62fe85f91f5930be2e085e0985b17f47794c2b89ce1412614c5db08e5309e15c80d105b10e262ad84e30a910e061c0838900493096024808a8e3b185438e4c058ba23012386c4df09f61c2e386870a9847079c1374c2183ce0b6a60fce211b2209447184c1d884e160a60dc1b106b530662a885fe982f10fc7b84c158552031c1624c138e5e1a7c4d64c1189be13ea607c2370a95303611b83f31b860b8c7014c0b8c46160a399c3230e6530261c2868a980f174c602c6090bd9300e2f981c98392072c2de49a180e609ec4d04c01810e0cac042435180aa06dc1a84bff850e18625b3c04100d92b1e2a1853f16d92a4e29c853d0a6a2d9a540c56316e5286629f84ff142f39f42f14a1189be13f24a7c6bf0a95209e2c287bb8c461cd2352c6a507311eb61b484548f3b02c40a047998c6e18e23c9c0390191089e1e7822700b91e3e1ac862a8f17014c5494749809e00923a1c4ed0bb216f2095c27b052a04ac7e9439b883e14441cd473f856a0ca416a473d83620d5239dc4dd09f51cce14e835a8e570c5c74e472583ce0b4a186c0db061a0b52390c5b70a091c662d684548e2f18142ff47118c261c6a387c5e90b56141a386c5710585127625a849c8e131eb425087ba8e0f183415185928e07)) (q (ReplayFast.packedGroup 6 0x1a6e2a88e8d0aa21b8c80885f3203e1584813850d0a0a11642dc85ab019e1a6a813d025203f15447bcc38b1ee91b8e2a886e318af31c40ef8e7907164092371c247203e1b8c27581df04160aec0e646e38aa2407c7bc838b0706409c2a8901f1ef21b8c305869518ad3de62868505042a08847ef46e3a03e091c1c1838b0dc63de4067900920520092816c21b05e91b8e2bb84370dc540ae2dc85ab05dd40a627581df041607327bcc38b0d2a3de2810c5b708a9315e0d18c56a03f407c0ef81f10aa2408428285b709d21164813c0cf004940961c18ffe9ef33de4811c17702e940861c1901f03be07c47ff501f854615442868507071616dc27582131d8e0c6480ec06d045d406e78f862aa0330c940d78174a02f0ccc40250158bb603f423c50138bb214b254ac38b1529401627581e30a0d3f7e2dc85ab05d92f464fc900517a13d9612582769c5f035c0d68c5789aa05fc0b64c5598aa34e462b8d1a9c333f7c4c34df59e1603226f8c3831891369e6d38ac309422aaa6d3c49f094a2aa26c6c5fb02e9360e70e8e2f04a236326bec5fb0b2535d66ba8e191b06094c6fa4d759aea093c12a8d7c9aeb35d41288df0928b0cdc19989449a5f3fcc7b2465b806a196a635cd2f1b4e31ac6904d65815603b269dc2a104f134be69d8d2f022a36f269dc109021634ea1dbc3b71ac9404621b859a946f176480485bc8e8f1d1c51b500f8666284a7a8c36920193d367a88f4c819b141c2dc84e909d60b640668024a01b0adc15c8024952b0ca41c18a94a0130aec804500b830204da804c2bd0049401e30587408c4f17043134a9581c2400a51bca95067628da802c4b31765400e61382d9056e0092800c5db08a20af42de4edd888212d476e4fff8ac200940678456993f060464f4ee78bb63b9a7d1c5bb05d9289621383da90d73e8c43584b510c11d1e19b83331449185e30b8746816f02dc05c85bc9ffb0af41764ffb85560aa450d4ff9982626f266bccd718d13fde211818509b11f8e3f1897309221f9a3f1c48509121f8a26bc5c709ad3fd62dd84549fe7175c2944ff182fa04ca7f7c4a1167d3fb623c818108e528ce519883901d22c2a5aacb3b09422d527f5c4df18653fa629a853f14193f9e25a8f4093fb27fc25089ee93db27b425089fc9fc71a540ba4fe18c0e1c7a439c873094221727efc4a113253f7634a84589fb7082c1784fd986d20eaa507ca0f0a8227827ebc4df0a913f561188b6704553f4e29b8bfa88d3172c2344ebf896a3afa7e8c30b0dbd3f3e30785570de93f360748dca9f9707546304fc99f660b4a7e3c55d104e30ba75fc4411d7d3f0e1b98c4499c3156c6704fc18ba23af27dfc4a513d13e9624f8fa49f7b150c4e04fbb8bae16f4655c4ed19551a16277868488d31bbc22084b508d2039c17a4fb98a7e335c7a046798cf213ea6c8c27f014e3bea30dc60d1b21135e0ea861b087e075415482c30d46135c7b884fc8e171c2c5084fb786e6116a7dac481091e217a7d9c1dd03da00921d0c5d9041e13b41d0852c9f630c5436f4faf889e1d0a5cfc4a1173d19e626b86788d0f09ec34346db8b8e1b6a7d6c0e91ba139f62f08e7d1821190e2508b768c370aa432145cf8552173c30d4fab827605ba325c04b0c953ea618b8c049f4f16b47634fa5894a25f27d1c4b10966217a79dc4b11e753e8626f854a8e1b0aa40ea870c9f3b129459b4f9b86d60e327b3c5c51ecd02f605e81049e5f0c4c36347b18aba3cd20fccf2f0f61037606e81f905b13e5602481729f1f0c1c2f745c98b922d1a2c2c28f0b093e261d183e68d0b0834296439d83720e743428fd29f0f139c2844f7f8bb23dfa7c2c55118e13e062a8850c9eff0e8c2964f7d862a04e27bcc08702e53dde2ae8582838307041224f7583e214324a7c94f0bc531d62e184e318ea31027b9c5670a953a4e0bc8e929ecf138c2ad8e029ecb0e9c2954f63819e11627b0c4e30ab6152a4d3c5c70b8a269a7afc4a513dd3d76070845a8e4311542fc87208ff31fe43fe848913e53d561aa822106ad1fe624784810ff1279e7aa89e69eaf15144ee46678aba199a7aac4a5093e27927a9c87309062eca7a8c48f0902122c41f4f4d9e9a12242488b429e9b210c24288609e97129424f88509e93129424f8a489e8b12845e74f4390d612844294f418aba31a23ddc7bb185d3cfe2ec820f09ce14a276cc43f0b4a3b6279dc4b316053ce62a8871698171cd4213854518153cde25a8c689e6b209c4de4f338ac614e42c14f2f8a7a26f43968e77092e3942796c3a70a593ca625a86029db33b6422c4f23839e3e1278ac0d70e013c4e4c68f11894225fa787ca610942292a786c395190d3c160ea853f18c317046304f0383be1582630c9bd1cfe1cbc2d18c60979b2f34252849f17112f365e684a117253c0606b845a9dfb15642c94e539ca63bf277fc4a51675394e2538e529dfb2e4c25489289df312042458b489def129424f8b84972f3bdc250849f172d3bde5e884a517193bce2ec84ef0b792fa65ec849f17d127e625a84b11775279e4f384a113f13bb61548ee29dbf29b4769c49f14c52bde7698af709422c3a769c49f094a2bd275dcb8f09422f2275bc56108a93aae2428bb49d530dcc50b4ea79cfa178274cc04d07191ec629e87b11a853a5e0608ec49d1b13ac0ef85069d17) (ReplayFast.packedGroup 6 0xf0c6d1429584a209ec14a4f4f86da0e32797c1c9048537d67a782949a6f37d469b810f1b713c0e0bf84d498ff0e340108c7e86930d24773c58f08713b5623184949d730f7479541278166049a759c02900b937d608d81111a49358e30784d5030204ca174c2e9012533fe28085ee98e706e4127812a821302ac0844987871a066e0118021130d04260848157006237d40cd4987857e0daa4c2c8b9094222d24a5c60f030a252c26c831501260f8c4c0c2a30871252e0cf84d88bab17547c747e5924e1f640c888e48edb181c26c4657814a195a3b5c03f1d6511ce029805505cd111629a851e862f312c11441478aa6051a183c0b302090bf607e813681770c1c4c380bb130a14fc29c89811306139c17e8509039e111217ec307130e02ec4c2853f05fa2602177c2ff05d902ee2398307130e0c5c4bd85c5017624fc17789710a8614f44c089830aa2139c7c281cf1ac6252c803902685df0bbc4b386178666256a14bc09f052e017a222c307130e0c5c4bd80bb127e11cc2e28ca70a5d0bbe05d893f060e261c30b8473062e25ec17789810aa214340e78c8b0e5e1a7c63942ef854602ec49f8307130e0bbc3f2831712f614d44c18e750e5e1a7c222894b05fe083c67f822a888b0c1c4c38535017624fc75c81d703a613d418b897b01d202ec49f82a9060e261c23985c50eda1dac73a872d0d4e0b9c14380f10cf61b6c221844506b13ae605d893f08e60c1c685898685df11cc05d893f062e25ec18389870c2e322c397869f05de252c1548ca705890bbe23980bb127e0c5c4bd8307130e185c0358c8b0e5e1a7c18282ef130214d44c1820f045e33fe0e78c73935a256a177c3050aa2317c6398e8d0b7216ac274802501ea0bba37fc3050546069230bc307130e185c4c185351e5d185e30b894b066e259c151860d12fa0c1c4c384731da21cb4377831712f6171475f87e506760c5475c83528c2f0dfc1c385d9041e40244be8473062e25ec183898708d21cb4645452783560c947d84473862e25ec1838987090225fc24487e5090a25c423989850a7e14e44c0898309ce0e14380850908aa03647814473834e1be218bc307130e0c5c2d585d7130614d429e8539130225c48258984862f0c1c4c3847312e2150c29e85451302260c4c28e790aa23e1474681f10a4e0c5a302d08120123b9a293c4910fca0e0c67f86f6862f11cc05d893f060e261c4b88545130a150c4c0853d130617047c281cf062e14ba239c307130e11cc4c1853518122602239c3a30a4e16dc23984bb0dfe25f2293c3a3060e261c05d893f0a4e14b42ac81fd041e252c15485c1089211cc23c84ad01ce31a430b82e68bdf013c0fd431781821bda183c5ef060e252c18b9086860f0c1c2f7c5f10c0a26142f789710a763b522f7c605130a3a6c2f789830b5a14cc22a8f2f870a2602340c5d30bdd02ee05d8987062617ac4c086810c0a26142998ed59d36260a340c0bb130e0c4c2f845eb862607bc2f582d30bfa17ec34085068bd716bc2dc85eb0bf2141a05dd07f01763b544c0853f1e5e2612843c33712cd3cbe7978967210b0c84185861a9e5f0cdc4a54edb87463fb276ac1ef09ce14247c2898505fb15141c28970817742144c382fd0baa17ac2fd867d1db6012c76a8985056a3cbc4c085410a6625c44c183a1041e3ecc05d82f0a10b420c83fd07f1305420e17c82b50bb2083c1764ed585fa3b52840c4ed074a14b283fc5350a7a14e44c08971130a07bc2a883850a1941f6070873e8dff127c4bf46038b86159c30144b98972050c78f86fe8e3b160c38e84f8a0f72b3c19d8a6ca0f3401479a50778aba285c7eb83ff0b0541d627383850a11364620a8d90834b06940495073884e3cca831c32120c541c6107822aa0df0a8c306906d9f0a1d02835c90109422462834c5391379419e18081ab0125419617b8edaa0c70bdc33e4efb814e105477d50618aba0d5c1468f34a0bf126c6ea505d8db2005a1fdc05107f5406e01580ad029a02740a1901b00b9314620e8c50a0b7105c1b283988cef0f7434b43cf879e101c33b42278056089a6dfc10f1b7d41662e28ee483ff07fc28e4519883e06dc28c50578982160a82ac315026d414e15583f4a0a31a7c1558ed907e91e3e3c7805ea09f154c30682a10b2541360428278a0970e1462f5005851a0d4a64dc5551936142a615c551070a30aa656c1c9049508260db82091959338e1918ce2800f104c0034fd18212359279ec3211fa131ce2a88f7481bb0ca406e49a18aaa3352354c0970d511cf62aa90048c6f043431b46a580a63cf211cc60f0e79004611c80108c63014c639426184c21aaa28cc5190c622682013c3cb005e0172001c10f000e0efc75080270026000c352504980823b3a823c29f03ce08ca822c03f00d91c961938724a08714147468380a0830c9c2ff503f8aa2141a81ec2ab2077031c7715039918236b62548a508b2315dc2c84d5f9b5a355c0858dca8d37154434d832903de141c2dc86cc876f0f446af83b71ad940de08083a908f140d62fd859aa0670bbc10b82f4a06303d4178502f84320bc205fc5ad0b5e02fa34dc5511d1a1a6c19581eb053e1434283827909d201247ff502989ce409e2ec820f1e59401e27483830a09315e19281af0dbd1a6e2a88c570d351b8e7468ffe8d371a6c3718551200d))) (q (q (ReplayFast.packedGroup 6 0x2a326a3c337143f0ccc50e414182820cdc4a3c333143d25164a289470676255a0dfc1bf046534e66f48d39022636ea545ca2d06762a2a222c4dd088930d60818c349a8b0dbc22a4d3f90da128442a46a580e61a9269ec78b0c6234de00983989a67069c2694807a02e201a698c9a912a207545364d2b86660cdc50d4d29866e403a693ca47095222da2e4c5cb0b9134967d982d69a4728e425488b29a4311247354d1f841e08c268ec1ef1f09338e2aa8ce29a2f16ec22b4d0f814e31ca670c3730d151a9614186a499bf0a7c2c94cb38aa241ba38bc5af1965053e0a781948d730c8c35c45cf8bf617f46874203841e0a7c115822d060a312c1378203049515262a9871687e711041f985cf0e2a152266cc5430b8a32667538c36919f233c56184a71199233e251849f119d325e4da8ab51a162852648c5550716336263fc32703ce09c2062c2ad018a0b1263dc53511090b0e7f48a090a72282a0dec1b7037a0b0a62cc5c71f063572606c5a30585253e78b86f09297324482d47db835e13523eac2130451009e05080268f8b06c47d8479d83563df2375c5d905e91a661558237063d19f6271855b0a72253a339c4df0bc61cbc3968a170ca70dcc82846458036194a31dc85309521f52163ce61058d187e2aa8506872708ac116806b06310d4629d8ce085cb014404f827b05c90b7e6fa82de869f112480a4349896231a219cc4a111f90c7622486ea8613170450b42958dee09a6026845484c315742a5424398e63e8211dc2f90cf9081e0b68c0102dd06761438206833311540adc5ad1f4505162eb8685210200920a0ca8f067628c2054c2ff20e101fe1bb84f880b7337c586402d805a0172019c0971296051402d815b00fe061464b860f064a17fc054823b006613640758343097e0d5c1a4858f070a155c12682608153061430783251ea901fe4a5814500b6061464b860f02b60d0c25f807f049a0c8c61d80a9047609a41ab410f83320ff434c40a9812e00cc130407f9296051402d80eb00fe02a411d40eb98b2046c0878dca80ff050402d81450c1e061407584d902b6252c25f807f068600cc14a8253030a325c083804d1dce0d2419080e5003e09140ce8d4480ff12fc1a180971296056c0758185028a016c0a08033052a094c03f8c97009a0e1437c8243021e04446ab8557069d090e08383091a5234b4185824286130d0c19c4295812e09861a8807a8283016c0a2815b12960d0c25f831d0c3e061404980a980fe06144a580eb028a016c64b8107009a056c30782cf01ca007c2f782ff042e0e1428188b311d622342ff8261118e23bc60688f680ff061404b894b01d6051402d8c97020e183c26c84d508a6056c1a184bf076202a414a83691d4a0c740cc81410cda0c247bd807f04750c7618e811b021e372218ec6451a550c2616783091d3e33fc2de41418686025c0cc866d1ef6061464b8107009a0d6c0ce832101ca3cbc00f80b7072633fc11d40a98762061464b8107009a025c1a18ee706920c84072817f003e02a469b81990cda3c7c0a0819d048a0c746a242958f3a0ec43078185068612fc14a85fd06b631fc30fc61f047708ec08d8dbe8c3f025c03f83518c760ff40cc4295830a325c083804d012e0d0c37a80e5003e0664339861f04920a541a8479d9a3e043c322c1111aa50d466908029023632646e2423b9a7a0444693419d8052046c64c8dca80b700340c280971296056c0758145068612fc0ce866f0cda3dec322879d18f6345c68e860f09b213543358f9102fe016c06086f518760d4482a87c90f8a1f1c15582c70d3a1f6c7c682370d8608ec690cd4b1a8e0f046a643519a3a30ec30786f5030a252c07581451a2e01341a8831504850d4609b824381ca007c121405b930200cc03d824d00fe01bc68f805b072634cc6a88d4f1d0202c41b283511a7d347632281851a39347e6e48d2b0786371a63fc04d059e140c63f4d1d8c1e17f426c85f51dce0d5a68cc4a11125345e307818509aa01dc3ef4c7b8c1e061426a864509763caa635c0b101d91e760ad8645028a06144a580770c1e135482a87df0f9919161a184bf02b6025c0ce866f1f2205140c2860f09b2252c03b83b1070a0f747599055097e0d0c0ce866f0c220ec432281850df2183c26a879d0fbf05fc084479d8fae1f7429f872b0fbd19166988d6d1daa359a31fc0b701c91026058814280b700cc02d4393806601fc63d807a828b0614307818109a90426192817081d7252c0c2860f01d6042408b84d5030231aa084c0971296056c07584bf068604240a281850c1e067433785970cb2135478181811a49051625f8343012e03ac018815b022a18fc0ce40eb830a183c26c860f012e252c0ad8077203206146b180eb028a00a41a184bf06730664322866e828b1bdc0c284d5030234841c98d17022234741ee87cc81d706143078f030dee0ec479580971296056c1a184bf033219b47bd80eb1a3a00a403e84091b5d03ae02b8343012e056c25f894b0dee06146b18d19033219b478f866b00ee4064037814507260f0c6d88d9d082e1e7407583390afd0e4e6908d170222118c3e8414580ae0d0c04b815b097e252c37b8d19033219b478f866b00ee406403781811a3e24340a28393067a15fa68fcd9f078a348c24d8d1e9b3f36dc24d8db29a330ec47958d191b3e) (ReplayFast.packedGroup 6 0x36c68b830ca137129454b4e6d82fa39b2390c3850e4217a284cc0b708a63b3a84bc60f09a94256021806c9ae301bc03a8d709af701cc03780751af5424e2a98cc89eb7015c20f8f5aa12338c422c437b80720dea847c4d902f61342846c5e30e5e1c4c413824f0a9519f62e1867c9ec31294254906a850312442428866847b2a8c2488828837706ec140823c98430c9c6104929925224242538b949883118463546bf98821afc7b0508b966e12a447950898796392a633c46320b5120e22e8f4d16c6120c42646d198ce1b4482d473f85f21cfa843c5bb089611347d985d0a1033d344348b4d091a2eea83fc5af0b7214a266fc5fb0bfa337a03fc53709ba01fa837c4a11245419622a845b07d2415622680e49f9b0a7c7e65043894627fa80dc4a313f53f7e2e98e609f9b0cac2fe81eb1f9a3352507ca0f06460cac7ef8e56a02f112422a8e8f069d3f7e1998fdea01f129c8074927924e128c5e54edb8892175c76d501588921bdc1a787ad1c61403e24f84a511fd3fee25289049fbf0cac50788ce9fa707ac14f8f811f9b1cf435a8ee69d27112434584bb1d253ed625d8c348f8f1f1c25187fa91b73ed446f84a111b53ed625184a915e923162fb8f8509ce0e0c05b8ece916322c44624d0783b607a401248b186660cec4584a0f897617ec78544458b861112494c4a5095224aa43ccd07141d0a0e14382831c01062e0c58b1d1252062443c4d059a0a24ca759c5af0b6a16ec6564467888212d42334e3181960364012400f814a003a6b3c5cb1c610b9603982e48ccb027c3324d638362358a633c41718cd1f6e30787da99ff0c9c6b3476b824a1daa0e2c1c519fd0a8604a8eb2828f0a840a34fb18bae4202628c45f18a1069618081a49a77154c69d429588920a52066c329019918de05586369f5717147014ebf8b963afa7a9cfb51ea534ee1918d3a9de70aec7794fa7968212cc5a741bf837e08c27d1c3dd086d3b3e0258ece829f025c0a74f8f809600940fd8f2587063ada5fbc5ab0b7216c45fb4cfd81be033c655483986d23c920c5c83903160644473483999fa20e27c1c0db0ded3df62ac8f3e9d0b154c7424d9b81d2366a2a4c32b0a913dd606c838708b10c0e18186ec9eab0dfc22a4f2f81ae04e2413c8270bc53c0e0608faa87670ecc7814cfb841e33ea795c4891f993c2e2248e9308a93c0e26e85370a3534362aa8323053a34325fec5c3188a0dcc688872f20a21cb25fdcf0317f6159c5fe4f038aba158c5fc4eeb8bae11e2773c24b04dd3a9e191861a8deb183c37a4e9389a23a4c26a4e6b89ce39aa304c60906420c3c744c2d30b5e17b2736cf070261398622486f708aa01341c683691fd9386e1578726981b0754382869f181a13ea6fbc1d51827304c7684df59fbe14a2420c841094220f2001c413000537ce08b8792822b045480d43818b720af415d838118bd37a61b883a69b9f15747d0494f883a131422f8399129e125262ec1170cae3c2c3c94227815a089a318c631082631726e5c2371ec11d263a48cfa9b930c446e3c0db1a4b115c2dd844b089a34926e2c6d303ea1b326dfc32703ea400a5fbc37107552fd600685bc87970f2c5fa8bf70a8614f45f94bf797ea2fdc2798bf51fa536ee36985089b6f10a42c14cf18aa607a46784db38892112c8134db1a0863a3436983811ee936be30685530542166a6d1c5090a1a16e42fe82d89b3f0cac0b74d9d874633ba6cdc5e7023a189439b4d858922392a6bfc32703ce08ea6bbc91909522e0a6afc42309a534e6010801d01c9095612a8d851aee093c6bf4d318bf217f41a94d2d893e128c8354d1b9abe346c6cd81191a59346e089810d1a351bb630783250dd9295e2a984388e3b14cc26e871c81d703ac69c495f855240ea407c55b0a76160a366c5550a15190e1c184548b7f190c5d545a98b52175c2df833b1571174619486cc8b7f16b42df845515a216fc7d38823091216a473a872f0e0a03a42eb85d90ba216b41b9880f159e284466c81cf15360dfc1c384570b7e16b42e885d90bae3e9c2d4882301d212244078acf1cea1cdc31280c101c2033c183811f136e00946e580591ad6083418c822d053a257a407c38515562a6c34d845715a610d418384271b9d16fe19d85a98bb2175c52b85ad1d8e203c24485a906e6367a2d4c5d91a6229b42d485bf1b39367e22c80c101c226a482c8a1a9b3b285c5384d318bb228b42eb85bf0b5a39b422b80c101c226a47fd8ee2945b16b477545a98bb217442d685a914da3bac6ce45a98bb2175c52b85ad09e63b1c4078e750e5e1a7c2d48d3108ad16a62ec853f14e616a42a98e850c1a34ac5164d31818203844d48d310591367651f869b0a8a29ca6b3c1f301c60b626a9c55503d631c269ec4150afd201e403833710330cec40c4b65864a0d5a12ac2551c36094c6fb425584aa09446f94ac78b160a92549c32120c90f2e5498ac716ca2dca02fc02f0796017a318c3bf00bd003e20981110776118c318800f1a7918c608883bb08c618c21cdc3c50735354604e811b00b918c631883989a9f0da4624447d8cba11f424a4d4d8b1610f23a4c21d01250d161b88e88825f0dac3a4405f8142017a087c12f068a043a133c2670d2931fe2518b84964f154c14f8c7e888b3444255844495b72b6c5934d479a8e352e5178a8d8676)) (q (ReplayFast.packedGroup 6 0x23a419988d69963019429f8bbd1da21cb473b901b0ab232c458f8d671619406e10785d90a523d7e2db8cfd08ad32c65de862706662b4c2598ac0977b2ef45dc848910f52ef6247848110cd276e7af8a06925712945bf4647841e019429f83050c8e03f649580fd122d191e2ec820f060a35a41d0806b045e341c68f82a50bb2083c1828d69074201ac1178fb30c8d01962ef806513b63abc2508bd693b72ef4032c06513b631a61078fb117a70a541c6868a977b14e455dc5df19622f4a4edcb6900c9119e25a85c51cee1bbc634851108cd240e068802480cb019455d88f3926621162518bd680cb14e40328abb125e177c17ac4a91d5d049e48d84a11205019655d90e90b8a049c2ec85451576177c10782ff00ca0bd447990ad108a432c81e89db056a0bb217ac2ff041e17641d090d9177a406c875848905e943ae17f820f0b8a176417682a720760bd25dec5d90fae246c24484b51779019609385451576019484581398bb2083c17f8d6903620e84302806b0b6e16c41178ecf0271049e55d812721d324442518bac824f151455d81272115436e47190d789462c42093cabb1f7e420c0938489217f1f5c17ac4a310d9049e1d0820f0b8a1764645872d0dde01a485f845708aa0e1c804812705e942fe2ec843f0b6e16ec80982f5071e039c2355031856a0be41764fbf8742083c2ec830500d635a486d4f9d85f201a26b4c2bd206132c62508eae95772aec2ef83cb00ca17046588bc117e601945eb84b51ad222042448e750c4e1cb428886ef08cd32c6661853919622c826b4c1ad060a01ac7974cb1866632c255dc065198601946328d3f041e176455d8b070b8a122473a872d1ad22c4255dc06518ca34fc1078abb1beb12246cecbad09422de255dc5c10bb23b44199872d15762b146b4c6ef08d2119c1c7871698cb319485f4cc385fe1bb2632c305035a083c2ec83a100d604e4069900918c901960328eba8f3b01ac06b879c80cb01942528b9c80cb396439f85df21ca15140328f9d16d315cc6ce40659ad2019472c90df0a8a2da466140fd8bb203f486a4cc3841e176417f84b3177b189c07ec5591be901966b485390a8a396407e8481177a06ac18080650c8e2d1207ec5df21ca06ac180806501f9191e10785d9064a06ac180806b1a3e08bc14e86050b6e16c427786471986034c0ba4605841e435a07ec54521d23efa032c20f0bb203f430280d300ca04c2874c20f0bb243ac0e7822f00d643a45a250eba1d6304c55d50eb841e1764874d0d50ab241fc63250e78bbe43962528eaea1c7039c37550e1894a215286fc4a516f135a66b48ffd894a2be26b4c5df066612946b44069841e17641768ffd0742402403490db9a3e08bc68382a496d3177c5b4848f0902218c86d8f7e977b3b245de50dd893e2f4a86dccfd0ded436615a8a9321a602cc17850d78bb2273a7bfc20f1efd435625984810c4d434e7d990629abf12b46af444f889e3eea59dcb3b095223da791c2a91e453bfe77f8b5ea1a3305c1fa50819a1e160a7f7c29d1a5136de2ae8db69d2f0c543764c1b862a306a11cc315047138de74b86f68ba3073c2e84949a102252240dce37103525264a48fef0676231a7f7c9491a453e9e30584d49de33bc408449499292430419d909a9293289c4a48b59854634a2520c64508a912c67d384b1096a2d0a4a4c94916b23fbc4a4c949152e0cec6914a198bae39824a4ca19144e4344520833b148a268c7828949053a34a48604a4186762902868ca9d154626cc7828959053a34a484d4a19a1a20cec50c50d1a162348a867c2371b9d286654b8a130b8e2a7450c8aa29a53183c0d78b649433038475e845b039e286260dc60f1835289e6948a271a52433619d8a82a04712a459848eba10223aa5fec4dd17f9390611b8fa089af137c26b4e3789122a6271acd8b11f128661b98a189a03158422b4b6996d234045ad48eb91de128447541f383e612a42538b3483e723c425288ea83c30c9c22c82d9089a112c0f981e100492a5e46384a9152d362e2548b3c9b132364572c4a915c91b4624d86d09b0f362c6c4840307fe361a6c4ce35081636226c5cd8b1c82101c71b4173a04605ca85ec45708b6112c1c690bd0092408a4f0c9e10fea12244ea50cb96d221142448b44a1932cfc2508b58a18f12845a950c596ae128459e50c386e63b6436d4b5189122cc259bcb51166d430651f84a51471426e84d8a9aa16f038422b8ebd08b6112c85b50bf9b663b1a85ecf950719261e4c3845499cf339c5ae50bb967e12945b149d393b212944e950b9841a3cb284ad095045d42de027838ca15b42b4552473f81c21cfa85ac44b08a942ce67e85289b6716dc6d950b181c2421c22b4e2f9c5e035c0d6845b09aa01240bf8206a15f12845a7435b86160c8414e81e706b542b654e853f15452d462508b5086b730841198ea306b5420625484a31665339e2528b388907120c8404c0b9816339a1a8c4e306a142ae3078ec29b3712246cd50a3818210fc22b4d179a2e0b527b5c60f064a3daa16cd0a305b1429607090a49d7b038468b85d08a07140c2ff4c9d993a3af2854c55b0b09429e2098398a13f14e484f50a58ba2428e2dd8458a143079c2e8509f8b86156c4134cd58aaa0e1466a4de59bca0b8c6de509d81c20ca422c85bb05a93e560268f94861b) (ReplayFast.packedGroup 6 0xccc56a46ff95f2128458846bb925e12a45cc45959046016c3058593000214d4481873f121e27cc2e086ff0866134437c84ad030a20dc412859509121c5a2cac6270b2a1aea412c333104920de48785c10a6a20dc58489cd02722a3a37fc5350a861bfa4f9c823123311247da490f8c1638ba481c5430a6a208c000805b023a1faa47dc433211d1fae47a84a9167101e63eb885500f21faa43ccb210a7a2baa419c54317c5208e2c9882310662c641998ace906720cc411887891c3123c8704879866621862528aac907f082c7ff48339046164c7fe48238a6a00044118b9109422f2a414c48f094a215a411c823000214d419984a5155d208e2c980010a6a129457d4743894e3fea38bc33315791bfe5768333153d1bae17f82a30352024a2c9c593000215da2c9c2ff00b60a8c3068d310b2516fe77c8b5e8b4b183419281a116ca00342c744b3809205d20e6c247039911a66d3833315ed0f962fe903480cf019c1c383e48883158451b43a18bfa35f213bca0f04ed0d2622b831d81c6240a134ce3108ad03662db84ed197e01961348456800300046348001041e0e8c38b8c9f1efe16dc1d18c288003016c032800101b2420c18e8fbd13950c7606c800121060ccc4d98543137103661608001063a03646d9845708aa34e474c40d980020c1410785d91ad2036218ec20f1b66115c22a8cfd08810bd641f854310c5048e14f90928003016c0328001023b10cc30584d102f61be2073c1a30df1019617f82a31d4e02a468f80650dfe2d9a032c04105fe083c2ec83a121b20bd40fd40018002039c03290831392083c4e287f90239039e00080e70246420c4f941238002019407381232106229a091d0830ff2169480d40e78002019407381232106129c4514123a1061fe41a44001841e019400081231e9a0c7408e8b070a862b9a18ecb190a862ba2091c00100ca048c4178b05091e129c46e901b0ab23cec3134123800201940738833091239d439688e10742083c2ec90eb08d22c3a073c20f09020472000c06501ce3d340918001176a150c5a140019da21cdc31285c121be150c41f8191094e000447641239e9a083c08e81230a860ccc54d41239e9a36cc22b80c120b22b3a08eced10e5a1bbc73b85c1063900066d98457018233f47718123204e0a9c000874281cf0194073811d096616fa302c90f09522dda259c5df093e3d4a08ec06501ce120424483331045039e0328ed10e6e18942e0820f1052039c259890f10c2031c81d8189023a0a9c87144b38666129c46540e79da21cb43778e770b8212cc31d80e70b4b156430240e78b8239dc37784b3041e1764677907f071e1bac23480e708d6169481d89188c0b3b443968e771e6e1812414c82906920ccc55c43499da21cb473b901b0ab20d241998ab69053083c2ec8ed10e5a1bbc73b85c1074212cc87584690c0b0ccc56144b3841e0c766b384b30ab233bc83f838f0dd6039c23642fd8916150c75542f585760bb2032c305041e03e4175405b80ca016c29a853f0bbe3ac414bc4a117b903f6182806b063a05ec17e406986fe009202dc05b041e3ec45b48bd280b7019429a853f00b6177c03482f5126d01a602d806500d21cfc7f4406980ca14fc02d85350b822f140348885091203f456f406980ca14fc02d85350bbe0f2c034830500d60a5c49b85df09523ac214bc1ad1e5d03f607e8c8a8273122473a80fd8e5e1cb434f80fc80b704e402d820f0bb2019429f9031208504e602d80650a7e181402d80650b8204e424480c70a7e3b942518aca827304e4032853f0e8a016a09cc29700d2016c032853f0a8604e46c5429780b6019429f82970c0b128c5d8429780ca14fc02d8605052e12243a2429780ca14fc02d8605052e128c58a429780b6019429f85c10a86322c39b86250e8a031c0c482968e8b128c43842978a5e1aec09181d703aa09fc14b4605841e17641828d691f7e03666d9845708aa03646558441a04e0da4809405b841e176403480650a7e016c17f86050882330c68288ad07424362302ccc3122d1106302805b05fe01a4032853f0882122437687dc8883016c032853f00d2170466188d7124211045b0872f1da1181602d806900ca150c2ef813911f63a5c034405b80ca181429f805a8c0b019429f86050e8a34143ee8e750e5e1cb434f88291f3a22b2414c53f0fba12242e280fd11ad1d1610785d900ca14fc2ef90830e8a21e440083a1091239d439690eb08d227fa3a2c0650a7e150c2ef874515e20ccc85647458b8a14fc5038489203621c42ac84411e6e1d144148b618d3e0aac4d684f50e4d281e1d0820f21d617142ec853f19161cbc396869f01fa11a456540fd9dca428c07e46058c0a019429f8fbf1a091816632806881fb26b427a905280d3019429a853f00d2439c5f6406980ca14fc2a1806916c22d2c07e84a71a0903f610785d921aa36cc2ac90b308ad01a6032853f0c0a2ef407e85d9041e0e846588bb910f6171403482ff21b22b4c81e8a0680d3171429f887b0a862c7c73a81890e6e1aec312827f00d20be450380c70a5e048c0eb81d5052d32c625380fc8c0b176410783a1060a01ac6b48d1f045e341c15285d9041e18142dc82ee8c8f0bdc83e40fd80ca14fc107864705fe32c407e50eb8b76402436bc3870dad32c62b9901a8c8f019429f86471962))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288a1b3c3671d8e401c22688aa8703139c0f7838118e20e2c1c185fd2006403418e81cd841a07320e8c0f50002150c2a2813b0ebe074400085430a8a03d409d875f09ce3724547838b0706225c060891316f5225e22b86f7112d244e63c88ad93a20cbc4df48978b5a1f7685c85608ec3244c1978ac08ebf29e437ecad9065e2c921f8c239110104ee16b80f5178a03d42a2813b09220b5c4f7839190b612a43ee436781ae283422d41d18a8a00045bd85c1115a143c1548c791a162e642f280c1006e073c3b08939112e1d7c48487dd0e5a1cdc37b8f8703a2030c353891706e603a419f82e701e219ec1ac84e50722110c1f88366827703d42a189df0dfa03d416b8b710a8615144ef895502752f1630784391d8525564aa833b137d25560d7832518f2342c06081cf02ea1a547c3413b8a8a03d416b8b71064a06bc00085c114fe25544d78a231dca1794060872f02de1ab409d4b7196e21bf407a854505ae00044f78b7b115a2e6419d88d69733171c254895f10b52dee52984a9118527be30784391f8922b64f784a911592dc607a854313bd2a5654a83808dfb0e0437e8ee916d70e0c15b831c85af03d42a2800105ae2b4e539833b15a52da62528a5285eb0c9406b81ab02ea39b40b740f581ea354c07a82f50a8600046a3855316cb003461d42f581ea354c17a43c59c760f146ab4b5386321816625823285eb150c0008d4705ea03d213ac1db03d2092c042827485eb10dc6d740f581ea0bd473c838b0aa2401c2ef869b1a3a18145a9848509223a342b08269109e12a43e84b539f0a177c34d81cf00022d4c6858b651143228425088a496cb177c19d84a9192d2d4e000898516430004587c4a909462922302c60b1d2503d617a80f5091612142ef869b161e1812582c4a716092c6e68588a6961f39e42738f850aa2401c2eb800d21321bda31dc491091618ea07ac2f51f0a07bc7c281cf0bbe1a6c07a4b058952292a574c0cb120528be5e983a51fd9287e19b8a8c92c329342508a6285eb0bd42a180011a8d1f1650f8a2e85fb12a463f42f5a10a258424284910f8a0bf44878a1905e90bf624584910a860bf476488748f8b2584248848515d2150c0008b05095224443e287d6960b2de442a87c58bae1a2c5e987c50bee066a574c48b0a8639524b0c54315d225845754af1894227ea575c33b137125864b08ae90b8e0c9477680c121792b3e4308ace95d325841518d290002150c76f49618a862ba44548d0b039e0a8c4b08089048e35d24b0c33b12c12ba62a18001157322f42548a4c941b17f40d68fe293bf00042ef89490a8a29e419d8ad89393272425289c2931b344c116491395ce15145864885808e012c0ba462789ce314c1b48f2c88cf402461e84490e861b4a16bc4a5093e2ccc2a28b8a803302ec25284a1131900060008a9b08ce006400082d7106e142216bc1ef05ad142628485391ead14264ef853d14190e060f7838088cf000454d846689d72dec254891288cf142427584670a8a14e40008885070640a431348858a1213ac23385450a722214313cb4716d612243138a07896a2d4a284c4eb08ce14e400c80010a120e1441b8a0715721f643808455019e2af6282844b12052ae629c88478952215a284c4eb08ce151429c80010a120e0c8148b390a8a14e486345098002119c29c8545110a142442348859b661152275c4670a8a14e400c8001106e3024345838b07062ce480488851ffe13ac74685f51879221625488f488cf00644428abd08ce122438bcb7f09422ec2233c019157200041c28abd0e2e17042f2872d15d22f1c2338be095d31cbc3968e770e26138c6a18e5120a2125c5654ac396fe12a448b413b82761a6255ec00118122ae600c87170a7a431254ec4a917452216000888515370e14547c4550a0a112c2268902940f0e1403583afa16a0eba442ca07151e00644428019140e15bc00083050e2e14f45b8856715360e2c1c18fd91c7e145470a820b10492a6e00085098a1207c40ef8eb68e2f281c00c8297852e2e8a284c5090b6e13a438b4a8f8002302400c9017110b221429e884a940f006441b800093e707bc11d4927853a3daa16bc2d70bfa08ea481c1f103be0092455cc711d1a07c401248378ae63cfa412c56104d114168108508870314246d184e909d60c7207ac8a71826369a00cc0010aa200642828cc908660e0407a87e58c16164207ac5511b6217647c2820f044203d2282c0010aa23de428285df0d36021414f8fcd19a11bae18e8dbe8a0b000400c85df0d36154416b86eb0a091cfe25184a9170d14161968441801a1bea07fc32d0df503d607f82f0803300042a884411d1a36c400c83850ac23d8c22080010aa20e1474a8db100323a342b0850501ea1cfc22c4505888200041c085511b62008461583850d163e041d782250aa214147c083af0b5640ba16bce8d05f20ad40f7850705ae13a418e47438bb640da0c6c7e50312063443b44418002177c34d81f3088200042ef869b0a7a1d0c4934823894e2c6a39fc0b301ca012c2ca471789d642422cac50d0a0e0e2c36944418002154473c8f850b2a013c27385d9200e3cb4108800d088116560008e791f0a013c2738551200e11240068a368b2722ac25489ea80b723942548afa8003208c02d811d0002164c2ca88790e2e14f41998a9c8e2f) (ReplayFast.packedGroup 6 0x7a6191829d1835076e002823c8307030463c40dd97ce12045e040678ac2019a00cc45520aa116a002c0cd00320374193800501c207841c3837f03ce400a002c001003200143f580dd8032001406e8019053e00142a980cd0002177c0ed832b0ff2060c41441db819a006414f80050aa600042ef8fd3072607a40ed856104ea17dc507814108ae3b042ee80b684eb00642ef8001019a154c002829f04ea0e4e41483931cde09bc109801b180114961c3804b08b5001600c829f0aa600142e7855f0a4a079c59387c51d66428407745258032033400285cf053e157c2a98daf0002177c3f681e903b6310c284c0b51ffd05062b0806701ca00941bf86e080cf149422b40058032033400280670b4a0c8c14f8553028214241254005864e0012033c0cd0032177c14f85530002019c19587f90fda060e0ed856108ae033c68380b586fe3ada033c0010032033409185df00ce07a462181db0ac2157c50784570a4a06cc0728307016a12f40c145259eaa38c2033c29f0aa61fb41c98cdf041a1494773808501de019c18c8232800b154c14f81e7164e1f140e383e10a5600142c490408ae3222c2b887390bca22ee2e385c314e9222e4d68d5d143920a61c98e6f04e11fe6195808119e11fae14f8553064e1fac59347ed9e4e0e4a3f5ce6f03ce26323e2cf270459157e14f85531e39142600d81db2099050619185531a2a051a06ec577209d02ee2e18508803303342af80190aa2412c1c28f790b6e3d8c3694019819a047406e81410176157c06e83250ae6225c3fc80c101c21f1400088e10032280a3e2c5350f8a1fb424789948f8b20a45f584d7140902ee2af80dd0fd61f1485880bb143d1fae2af80dd019a1fac44580bb06762b3a05dc535117602ec2528994917735ac19d89ba8fd7000406687eb1116129405d89a5142a37dc526488b8616222a3e2c0010f8a14d44a38a308fd700043f541418002351c29a81408abf033408e80cd1536157a3fcc001188e123c3f5ca6f0a6a29b2351cb1b04d1157e06e8e591ec214d45c884a71209037606680dd01ce03748588469019a30ac3f580dd00020c942b98edb0ff2225c06080199b4e2f3425b86a30d3a157c7c68019067608dc34c8f491dbe1adc24c8a60912f116c34a81728fd7037485887ea91170384194909d05aa20ee1c3837f20191fae0668c2b0fd6000441d888b06662722445c0010032304c0ea83331a9520ee567883310760cdc4e4483b9ad60cdc4ab48339436129450a47eb8002033406e85271db617042f2872d0dde1cbc61589e71b4e3b940608457087e2d8477b8bb51dbe2f2475f88748a8711247f642d78b763fb206ec0cd023a037472b8001066e09a6582826881eb0cec54240dda10a033461580cd000203d445380dd05ae12a444d835b866e227216bc9a5066e270a134c8b5094a22ea07ac0f504d200044c282d706b60cdc445435b89ae0d2619b88e684d3033400080dd1cb23d8405d88b509ae241a07ac0cd094e12a405d8b2101ea037413482d7866e436a134c4d7066e2bf207ace5909ae2e4a06ec60d11f5033607a80cd04d2177c1e586fd019a0b5c07a80cd04d2177c1e581ef152a1514066853d06b5033613480cd0bbe1a6c85b40cd84d203342a88e8d03de40fc2db84e90691033606680f50fd614d484540cd84d2150c419855103de033481f85b901b920ce13490b70a850c461938553164e079c14f8e6f04f208b411583111895150e29e854304d203d400086bb0aa2401c7bc900d1dd20a5c25488bf0ec32394371c32f11a5164e2548e8a8a1317142e38a5a852f20ec5274269852e09a428485392189142607a8269218e2ce216bc0f50ec238d4254853916710a5e14b86e304d20b5a14bc8eb04d303d42a1853d04d21424504901f0aa2401c7468fff0a7a164a134c53d0a8a03d4134829686b703d454e893684d309a42ef869b04d220cc29e854301ea000453a8b5906b520ce13488330dc715448038f790dc5211e25084a5179520ee57d832f155d20ce29e854301ea4374419426981ea20ec2a888971ef2401c29e84911d1a158413487d9908e1f6244bc0f51076225c29e80f511f22414250891c91f315447bc8e8d0ac2401c13480f50b8e257c42348978a7a000443cc8bf0952293a422c4a714dd20ee07a85430a7a1aea3b0c8f50a7223e21adc53d0a8603d456a832f10f103d61ad80f50002289a1f8ca39094228f21adc76106b62f141f8476181ea426c19d83f101ea00041ad8bc521811bf60708df11d7a115c2268e868ae70c5417a435b8bbe0d6c34d83f181ea23aa1adc0f505af000409dc5df129103d62a1854501ea0b5c09d835b090a12446a9800114f22f0450783f10df90d6e09d8d5302760b5c07a85450a86000453c86fd000229e42e083230c1e0a741f8835b1416257c6948932872342547c3436795fe128458a423d847a24242508920847b12a42518b8a83a32bfc25488e8827704ec16b80f50a8a150c00081d1090a12443b0839106ce08f441d832f102d0e4607a85430a8a074424284910ec22b0c1c88a8f07060e2c27388971c6208342b98ff28ec32f044408ec9108a34120e8c0010276151407a85430ebe0e042ef82d703a20d9c18c85c11156244c06086f70ec222b42f2872d0d4e0aa468581cf1f0e42540fe82e701d2201a455ca350666)) (q (ReplayFast.packedGroup 6 0x35141d54829800a203c05d85e10e6a151c87488f306a21aea407c7dd16450ece2ad83b3101d207e03f8afc901701fc42c47ed8e5e1c145e1807f16f90f3e04a83ce80070274001478f897634ca3a4c0711ae1082602a82088c6f01443c743cf806a0f3a318c02b0c6d0efe1df86308b9b171c4af42278232089a16fc2ff0e91043e051810e813f027c16f43518b9a0d423eec32f15ad030e01b86a7055211cc061479b894221ba0c8c8e30fae0644492475f8bbe1c2e18c8e4a8db7109c738469d93563fac4d246898bce1cbc34f870509be430c61b460580d216262ef83818632001472542cb818e0d22162c4a313c907361858c2101c60a740e681c705890a462488290850f12442428864839b079c036822881eb2f3461b80cc81b30a1c483406981ea07341c080f51aa601a450c80f51aa607341658cff00d2115406c85ad08961f720e6c0f51aa6079c75e8373000a0732165c5bb05961162162c1e70c0a308a034c0f503ce0c9c1628553164e0a7c0e3806913190e067fa8724858b03d40f382c5064e309c0f080e3195611542d68561041a273a162c37301ea354c19381e7000a01a40e6c5c10bc61cbc38282c481eb0e048418dc9039a421407a4443840e1152173cafd0952239a148c485105d03d614881cd000a177c17385c1023a252422180f501c2421c22c83730b12258464c879a8b130dcc00285c1066e0cec5468c99152103d622180f50a5b2ae42af84a90a5a28a22afc8b7118222d41bb8cd88a5b12a41998a1481eb00142e08443066e436c07a84a906ee3264473431f916212a407a42e78bae112476d8a2e852342c429641cda1060a440e685890abe038417384a915660cec5bd415182a20c7a2afc30b0abe1a222c4c3f315a6129c76582e791ae0cec4614291839a170400285e30e5e1c143af829101c2421c22c8373186e0b9c53f4291852222aa173c33b15c10a4619b81d08217042c6e841cda1060732130c2b50bb20be410782f102023ebc7d941cd9b920b9c0e682610bbe2524002844305220c84185860f0dda16242e7833b2071173e46a84a9156116268028fc68abf16d47e74443890a124440f833b101509860e682e71e9a0a441a183f308ae03841304291800a0d04617872f0e2617042ae8fc71a8e25147d082911cfa0a3c11b8c7285cf175c22486f7052a11540688fed001a3d447dd4261800a394c46782e7185e098439784430e26433a173c2e71dbd14b613483371cad14ae0f6804d05b5145e253889489eb0c747d982da89cb0e9416b44439112129c4a842618b8e178439a86230e5e1c4c73e84df0aba3f1c130833b21010fce18583210b7611341acc44b1f910b9e19d88ce858b00140938c3705870a1c48f84a1120d0a1e25184a917110736143845508b616dc2dd844d0896038c0128fb303990a1e1c3837f201a081c27781dd0399081e1c3837f063a3402078c2a50455037606b8d9e80d342848528c27056e0e1c03440058a56001406e80010a7e2582002c52b01ba14fc00280cd9dee3aea061c0c301e1001606682c30009076e78081ad040d0016066852b01ba14fc00281db1db637d469f4005819a14ac06e853f0002177c1438edb0ff20b142e78005063206dc7958337160d00162e385e50e5a39dc06680011db61fe429f80050fb612b47a0887f11022efa162c53f2162049a143c52b01ba076e29c853f000a2aea0dbc337106903c635380e905ce06dc14380f10cf60d64272844307e904e619b89cc81bb00140008517058a157c38581db0a2e04e400280cd0b12035c764845b1d8e3d7c1c3843f0b5a15844ed820d0a52156427a80dd0d3a14b424084df172a0fcc5e744f59a161b6c27a87179dee2f9a2c4c5df21ca1622385c0cd02723c540ed45a98bf217ec1384517819a04e4161c5cf035a3c0406b8207870e332c0be8206827300140008139058a14ac09c8005019a157c28b8edb0dee162416187ed0182123c63c45178a2e001409c855f13b62ef434e85a90002171c2af85df0632342c0e782a90bca1ce42bd872d0d4e001407482e703fa1c2c2528aff0456064467a470b8272001419b8b1e8a2f001409c855f13b62ef434e852d0a2e16a643d84a510b514b65f784a5174d145e2e385e50e5a1a9c15480e905ce07f463c80c10dde1cbc34f852b000a16a476c84590db611ac2d685b70a2e137c1c7852d17e51a764958bb88b5300142d4849f094a2e2a2d4c52b0272076c00280cd17ce162426b85a913320a741548bef06e60e1c1bf870b039e3ffc1068c8d0d09157e06681db01c20ca48438459070e0dfc80181dd1ffd0b165b48a728273076c00280cd00021704858852b058a205c2af89af14f23b6c52f813914450b1606680050a56177c0ed90b10e2e1bdc76d80c105863abc15484a1058a1a7473b8871066e20a2438c7db095a2f847288bdc8e2f001438b885b094221c238bc0010ff200142ef81db2162222c18c8f2b0e2d222e002800103b642c429587f90c1e0c940d7888b09122f1c5e089f709ae262c14e835691171c5c440c60f01d2318c7418557053a30c2414cb250a6a2caa3fcc105060e113422b47ed98f622023f5c8c30bbb23a419788d68b9f033454d81db0a7e049e17e81268b4b183c7e2458997ce14d45f6455f800229e429a8a7c8a572a6c0664393893e240213acaf113d1) (ReplayFast.packedGroup 6 0x162402d80051ce61cbc38282e30d160dcc61b812685c73b3402d42e188562e3a0e8c1d10bc107fe1dc8d5883a31cbc3828ce1186d063e854897a80b7022c02d818d961e261208fc55b071210042c140e9936e12944da40bb894a1fda02dc05b011700142ef90b10e15016e002808b00b618141c283af0a0a0894725405b8116181405d800500b60634074815521b617843978705186e0dcc608803b0e261b0439a854703fe07441d887370c4a116c3fc80c1031e047c2518830831f3eb43e5415591ba12a457940e9800a1814045805b031a0ac40c787f905c212a442a87f901d206246cd8dbd02aa05dc6dc42e19f5a1f5a165c2cb0952128c42842cb8fa612843e742b39146128c4f842b1852e12a42518b74852f0ce4486418793ea244460a8862823f03a46cd811f030e0fea0c7c0bb031d07fe2718569072e146a0c7c5e10e5e1c146088c3700760dcc38986c109c60ec422a845b087e030470d8c4f05660ac40c781fd9042128c3e441d189c615ac0ff41b7956e128c465418d901e016c26e8605017600142f0872f188a0dcc22a843f1c36173a02dc08b0c0a02ec002818d00b606dc35d85e10e5e1c1460884df186e00ec1b9870907621784397845508b610fc060872705660ac43ec818f8bc21cdc312872d0dde03a46cd846b023e063c1af8636836f0cdc584415994b23f2c4a6408b8bbe0e04858808a8273353c1d54121938a27341a889d081ff154407f40c382b2328a045c0050ebe1814090808b018604e42548a28827302ec00285e10e7215ec39a85471b5a12a451c8809148e293c253818906a2138c525834716f63eac305828d0aa23bf2061c08b0c0a22dc45f88c11166138c0db408b859604840618605017600142f0813901162b940f78605017600140e88551207e3a345fb84a9052e2a14124896715e608dc1ca8e2483a300142f087350a8e12a40e88afb06a22bca045c7390af61cd431180050952022c0fe82e112e242a459e408b83de00142a8901f01163a3412482e3065e2072171c32f0312256c1a3828d04a90b8625487350a8e0cbc0fe8ab306a22a9a0fec857031207f209cc13911b20cbc46342cb85c60b841658aee85c70b8447b41fd8e7215ec5d18ca3130504e61708605017604e447288dd09c607f209cc0c302420b840f78605017600142f086e30272154480f903f0a1a2fdc04583730e6a14c419788c911960e541ed840d1b2904e600285e102721cd2170c605017600142f0872d0dde06341708b0b14660e54236846b0b42180470142e186920b2e254832f15610636594832f15b905461c988fe82430484296813a8243030c302812102760cdc0c690d7017600142f0872f0e0a3fac41685e10e5e1c1461b83731fd6137c3568a851c3610fc22c80c1055e259c579823702a2366a0fec5671c05063605d80050bc21cbc0c6813b000a1784397870503fa01fc17041fd89c623f40dbc5671f55063638288f5125e3fac48241398fd6188c2a3855b06a2161444841218c0a02ec00285e10e5e1c140908aef1652207c5914121817600142f081210e5e1c1409c80bb000a178439686ef0bbe0cbc0c4894915ba2b5c55f8c45072a03a46cd837308d6030421f84588273220c424880b10fd0486397870511ee24d4498807f120d030e30285df0186154c14f81211f9a07ac13c831116a504860c68605017600142f0872f0e0a177c4a48121027206dc34e84a903fa20144088bfd102507f605d903d142906de44d88bf117a2ff4457413993da230440a903d144104862ef80c31292063418c86050176001416583170242073c73e857113720cbc4e541218242173434481b682431784254829f0e6e189439a85470272138c19381fd045201644e1832f0fe206241718120864f147c1ca89e2862f0d6c34482e191c60cbc46842cb800a1784397869f0e0a27b44148c790fda0b2c405418d8186181405d80050bc21cbc3898b27046a0d04170818d064e0c5c4224327917a157c459418d81860b840f38327184e041430280bb164e08d47378341031a00142f0872f0e260c5e2718f72831b1d840d98823031a3792170c553064e1102061c5df105e0c6417081eb0c0a02ec00285e10e5a1bbc39a85470766030c43c84e3062e29144d788c314be205c1ca8e03207618042cf40c3800a1784397869f018622b42ee8c150e89030e0f580050bc21cb439a8547062e1c2409c8d0b18f213ac06187d8862f138c33e855b213e08d428e828d04de07f418b43b3817600142f087350a8e27b41d98a43118229ec53f881514ba0e5481d85a3190d0ece0028c7901820ecc3f68c9b06e620d443288870b9a24e2432c7350a62289459d483590b21734483482f85c21bae0f586ea85b30c9c6138dc501c60b62375c555200e1cf4286838b0dd520a6498887f182a27b2170c5df000a0b8438547ed926a031c44143b3922a031c43242e18276181405d80050bc21cd42a382e1076629e453a8a7706a229621d9c13b017600142f087350c46151c39787050fda30dc7f58a530766293a3f6ca7b14fe297426e8f0c832306446848ccf16310b860f38327184e041409d8605017600142f0872f0e0a20a47258dd10fda137c61b837308aa10fc225872707560b841db821f1c2d1fb60028327184e04146e8813b017617843f680e911060e546228e5b06e6))) (q (q (ReplayFast.packedGroup 6 0x56644784a312f9035606a84a90311035655484a31191027e2e0855d2119016e1f7857d07f1005e00b809f14a212845334037839e096200bc05b013e005c0ac80370319016e00b8dc900b6027c4b0405b800a016c34583730611016e0ac809f002e001402d80d50e5e1c1461b837308b6035c0c6405b80b606320c3c1cf18c1056604f82e681ab178c2e28159134d027e04f81db01aa005c01b82c281ab0b6404f827b01aa27b43ee80051f960cbc4b140d5813e2c8c04f8afd050a061c04f8afd04f6005c06a824e850b027c13d896f000a3f2c4f6427b813e0b0c0ed827b006e005a13dc01700b6076e04f8bcc830f129458e409f813e005c7c18337000a027c0ed86f70182061a127c4a90942237a0edc0171d92027a06ac1ad01aa0ca40ba81db02dd086e3608fd70d6e0a141ce41db9e0e3fc2090c1211141062625088cc82ab1b4c81f412189520b1202dc0d703b6016a04fc33705b2027a057c55d1839027e0578155000a005c057818905960c44090831f09ce0c442e38107000a178c3978d89055e12142d6844b1c963cb4740821b043e085c7158e331ada37f413d824f013d0c7e00b80af03120c4416580051aa604862e385e30e5e1cd46c48547024205541548485063e12a41578aff15f610fc63a431f91d20d444724311870a1c0422a80cb15790b2e16582d99b92005a165c0af000a06242e385e30e5e0abc2db844b089a240c81f42af8d3e115c15780c109523b1444e42af88ae030476289c283130abc057801701b6116c2e38373000a0622157c0af055d0ace26f90d109f10abe00285c7030e030422d83730313285c86d41878b8e178c397869f1d8a227425189c6815f2bdc00b80af006f00dc062c5fb1c5d02be00b8dc9000a005c57b80d703b6016c06280af090a04ea057c5c701ae1784397870508b60dcc61b86fe80b706b41958175010230e47634037835a3b1c06b817502de116c0be838b0266158439e8f06802f016c00b8037102a12242488a5d14861a2c76d8c0906e629ec6228a76806f005c01b879b10b100de01b805b09220cdc00b8aef1db61a2c5948c09063d00de02d8489002e0cdc5854017806e005c40484a1101900de01b805b0922005c0c380af1812348a0c3c03700b6005c00280af0d160dcc2e08a17157102be2448d26806f001402d80170912124485880af006e302437b89a3018233b450940af80b642c40028017015e1bdc060868b06e60c244d58ced143902be2448037948e128452a4017815e0b2c00b80af006e171c02d80050bbe1bf40c385e30e5e1cd434f8623031207d437b80c10d363b1440087e10fee1b6c3fa41f59082121442784a110bd062637e870101823b141cb41878dfa171c3f982a9030e20ac1a48290830f0d1c3804017815e0b2c057805b2162001469f8017072d02be2e3805b000a12440578187065e178c397869f03121bdc60480c11d8a23ac60490b11365062602d8037091212440578187000a171c2f187390af61cbc34f85df031225cc0fa8297a04623b20fad0b113aa1a6c7628b4b022e328a0c4c05b006e12240578187000a171c2f187390af61cbc34f8701070a030422a8ec50b6e317c0fa82af052e06242548ca316fd0abe4c484a3112107d68588380830f02bc02d8491091200140c38c092199061e2e38ae70e02030458185e30e5e1a7c76289c52162128c46e40af866e02ba062c9c512d21c3458340af80b6122401b85c7000a178c3978705015e42c40aa868b06e630dc54640af8b8e178c397869f0e0a02bc34586f706e6030461b8ec5139502be4e2896909ae2c1a01bc0370dd602bc06284a910aa02bc2e3800506820abc2518820818b02bc18885c7000a1f5c1a082af0f9102be19b805b092200dc18880c5015e3622062c0050b8e0c4402d8489018a178c39787050952061c3458373186e2be20c3c05b0912171c0028b0706820abc54340c591ba0ce447140af83ea0e1416c40378622016c0c382b2802f171c2f1872f0d3e3b1462c80370e5a1a9c15484730e26137c3608a1703a602bc39380c50952128c1b1839f002e0ef4223848506f10ace3e385c7000a178c397870505523b8406086f708b60dcc61b90bf0e020acc254835b909e121441e42b38fa212143e6418780b6124424483110b8e00142ef85e30e5e1a7c0c382b3181223aa159ccd513c2305447641878b8e00142f1872f0d3e1c140c3868b0dee0dcc0608c371d8a22a20c3c5c70bc61cbc34f8187142e0dcc22d80c11d8a0aca188d0b106220d6c1c940af806e178c397871309be1b0450b81d30e4e02bc1b186490f250e5e3fd84a10fed0e4e1978389903a1284410435b80b612441ad8a27070a1c0422a80df0b6e3adc0f186cc86b7016c24485c7000a178c397869f0e0a0d6c37b868b01820dcc7628c3715d50d6e002835b0703278c25089f086b7171c15483411b390c4640c805b09220c4466a8a2686230c442e380050682351a188c2a906210d2637b834781823b821a0c5e30e5e137c50b8c170e4d0ce6754868a8117037c06786d280b7016c045818c864f08dc2b38fa085cf3d2478742e38aba3f1c7a08d910b05016e19b82e305ce016c171806916521bf47ae831f9f862c8a02dc0050b8e0b8c2f0872f0d3e016c71b89ec85c70cdc18f82e30dfa162218bc56f1c990c4615789b085c7) (ReplayFast.packedGroup 6 0x64627e8a1109ba2fe20c5cb8109422eca034c0691afe0b4a034c06905a627cc2fe8e9500d207bc16982f90de601344f985fb056a1a4418580d1070a1b4c81f831d025f10e4847406980d204ba081c5db056a040c012412f85a60ad418385df025e176c2248f831232062c22b80d1032206cc7e4868b001a0daa0d9c5f70626191415b419185a60c1c0978449056a115c2ed868b05ae040e105810305e1062e7c1907d00020c2c0d98ded0322062c2e081d0825f0c2c18382d3025e371c83e81b6825f0c2c169830720fa000409781fd050a073c08e81270b82178439787051cfa0ca2142c30b060e0b4c2e081fd0002178439a85470e5e1c1483e812f047607b4093828506532cec194833984262bf2194c4a900fe24d2109c333156107f683e831c83db182c2fe84330b2106de0db833311b504be03482d303da0c1c0fe844908ae077406885db056a1a2c006812e83fb112415a830b047617dc61e845506da03c427841ed842607b40ee81fd1b920b4c183907d0ac2115c22a82d703eb23ac24881f48643177c0c490ca84270c2c1698307042603c610580f084270c1c16986f30616098416b8213054a08ca189c0d101c600941b5826083fb01a418382d306260c2c00081cf20fa07f4093431d863a395a189c2d3060e41f4185823b0bf60c4a18ec333119d0c4e00085df0b82178439a823d11b60564311828f1ce20ae4211908e861f056411e858511b507f60fe85e11cfa1cbc382873b15ba0ccc59441fd8b3a19e20dbc1b7091207f2183c2f905a50b6e6958a8a85af0dfc18e42d5973e2f62169c2d300420c4c185874685a70c2c00b42cd9132128c4c942b78d160d8a130c0e31d6d00860108ead06160b6a109c0db208906fe0df833b066e2a120dfca15066628a2010c0210bf617c41858021065206fa0f3ce4b1bd604446e64021a162008205ace690765008601080db1a2d02162b084428043008404281dd03da079c16a80b50639079e2dd82cd08ad021601082d705a500861c08021010a1c940f38c210b7616d42d780e3064211547a882b71292084c35a82610cc6187215bc6071d11084e185808518421c942dd85af01c611547a88fed0ff203ac15b40859a2e008418580d1010a1154109800d05b633dc179855685b7005c3a342b7802e21ca109cb6b0d8d02162dd83588043008439281e70b5e0e0482382b718420c2c0d980e3063a0c8410985ed0bf202147b24213886a0adc109830f0b5e1392010c30b00420bcc0df4021870200820dfc0171259008616d81dd03da0ce40108561061606cc0df82d508b216bc403836918aa3fb408241bf83da0c2c0d982cd037e03ac40341bf80420c2c08282a5001a113c0df42db861606cc16d82d3184e16ec2d782b709ea201c1c0830701d50c862dd8b6b08a90c1e1838fed074a0c82187c021020a0d8c075830f07dd0c8615287d48427084c80e430d9216128c5c64207839a081c1cf430b86160c341908d16861b0c340ee830b039a0c841f980d11eaa13d212ac25502b10d56244848f16ed0c361858eb5039a0b5e41d8ff48573394c4948fc71259073618581cc84c332b413741cd84c20c345b381cc84c3073419082db007e0c3403641cd84c23b340e6426186160c84130860f03520d52130c30b02520c2c0e68c0705720b5c15a81cd0bb60dc413083a8868315bc1e842d785720c844f9908504c20f2c842843505722a4c30e90631afe3dbc0688575039a1174869835d07f6366472e8e63076e35ba130d06304c2073215cc30b0572301c0e642b985720c2c0e6832108920b5c0ee81ed0f5a0ce216bc1cd08920ae418583211d6a0efc22a42b98572421421a830b05ae07bc1e5861d02760ecc72242d79d6a08bc15b821285730c2c0e6832105ae0e941a08d2105720adc27a42d78642073418583411a42175c16b43d187f6393a1dfc52b1ea10ede01483be821736d40858d6c873b0edc1e88c8907390fe609a8c4a839b42c40e643b396e62cfc2148b62839b0c2c0e64393806637b20e6c30d06420e040e643118726392a187c4bd061e21ac72f430f87f221ec2138852839b0c840e6830f08023ad416d85b50dea0c445b583b30aad0c461888401861e10040d48f3c88030c841cf804f084a07341878557001a1bd2187c321061e418c75a82db056e038c19c840106d22dac3048949086e1872200c311061f4214187439f87e61152187c30d08560c3c1b181ef086a0f2c1cf8d6d08023f6463b442b80d23014496436386c6120a212c1e507060ce20e6c30d03991006241856f1cce0fee5b68cda873f0fec1b1839e87f7120c25884bd1cc90ce6806833887f31094215885a86c73d341b141139c1e044c6e043ef827621321edc3db0a26145471f43db9c12144470a43bd940e2d1a1dccd8f1bf2094c70f43b3854608ca1d7cdef1af2094c700439f875a0eda1cec3d119050e4e6378d5887032d9c03680e305b50d8e1b1848d08fe21a21b1c87d090e2eea1a0c5b909da13bc19cc31d05a90c7e2128ba8862f2fec18b43119fea3ad2187c30f1d390b66369900918790b2e25585e2850b23ac2e0828504f63694162cb75094623f2157c847170e127c5c84285894212a44868da5123909ee39f890482a33d840a8824f894e128c5c141db89c6159c728845f0a350626248848510c505660ac84a91a31)) (q (ReplayFast.packedGroup 6 0x3661518089048e0952057ca2d0e41018e4628e7880b7036402d90750bb2139c638820f1f0e17d431390010451016e02d813108d1016e07880d901fe0744097805b1232001409885c10bc61cd42a3872d1cee1bbc08f862300c608e40c18155015e038a0aac28701c70ccc40d4063800a17042f1872d1cee1cd431180ff0656155409880631e823f1c2ae828d04e208d435f83bd183a094c07140638bc61cb437787350c46018a08fc5c1036e076c0e3811f09422d5c5ee8da51761047e1998b2c80b703fc0e8812f026212fc0a5800502aa17042f187350e5a151c3118e77031607742e085e30e5a1bbc39a86230a8e1cbc38980630cce15742c1841500b607d405783bc80b7047c2718cb70a360d9424b805a80c72d541278c1d0942018a0eec1db09422d5c5d88bdd1b4a2f820c5c5c1031606dc3f1818307f616120aac91901b104be0d68f1501ae116c097869502aa0372097cd8d025d055621c817f02a9076e5bf8ba7167a36945d140d381a612ca0e8c0ff0bbe154434d84330fc9071e5608adf15463b74565418b89220a4424281ee8307071c5738aef03b62bb207fc151026203fc00285c10bc61cd439c86230af6062c07f8183004203640e8800503da17042f187350c46151c3978713045a12a414080af03b908b659d84a9090a24520e8cc090459060e09885df01fe00142f387350c460a140e883850306394c4948e570572199c2ae828f0b0613044d0897e83070a1407f80050bce1cbc38987350c46394c0c18928850b04c407f80050bce1ce42bd87350c4607440c5c38508aa16dc366850b0bf2056411e818b11b5074601080d9045a170407f81d0850324e471a89171b4a24da13ccbb70b7d03fe7e980fe84a70ccc55740ff804204c481f81510b6203fa127cba117123b745be422da02e09ea0e3c485038d07d6557833315f507be43387e70db6213a0e3cb0d161241cc579408b8b6e022c22c413181e2071c14e813103de177c34d8bc501b20a047a682b70dee0e2c06782290da617d428341ef826207bc0fa81ba84530e2c1c182d883eb04c40f781c701b20a8c41b824f08920d3c32183a883df071c09880d9004208a4151883704f607d20e3c13101b2071c19282530aaa09c413c8081045a0e0c7ff81a503de3d3422485db0dee300c0b48f2084a704c406c85df0502094c7a682b70dee0e2c1c180cf001a0b62140c30105e9071e0108131050203640fa80a904f504c6098829d0bbe071c34d828501b2001441b85e70e5e1c4c5e682af1b4e159c2718c0f03f90a6606f8172850b071c66180d884c306bc1928ef0838f071c0988f85051a00142ef82b901b2071c7c282ff13de083c1c841c781b20a140988229051a00142ef81c7057108a64c085a4838f0a8c098c0d902620984838413181b20a6419281310aaa09c413c81c705fe08a40d28c4a82630a6406c8261058a17e409890210a1504c6098838b00da0e2c1c1883f045104c619280d7035605d47838130858b098414c832506a50a6614080d9050b008413d85c1196607460e8823c8503069406c427b8dee0a542248d390e860392130c2ff01b1094e17f8f6a82630bfc11482e90261093e7b081ec84930684049423986b612445a840d984720364173423b934a12944d4423981b20cec6d341fd9f4a3c4a06cc0d9002e42ac0fe80f1087108de56584a1156507f606c81fd064a005a116c6cd0116326a0fec5510df616c481f40d9802e03642aa8cdd01de0a746a98d0d1cde08b20f7c55516c9064680584d481b3005c659802101b203c40028191024206340f685c705520d220c8c121031a12a425085c705520d240c841ed858a1214475419191de121448640d981b224a406c80051ec230bc39a8623049e241c83586670aba415a0c1c11f0b25036611e80f1002e0084002818309ce31c47c385f5184a0e2c0f785fd185e1cb473b81ed01b20b140c88fe711fd06462518239032107be37b85d7016e365c0728033036237b20f6cc2f0e6a188c25088eb095202bc48f418381e200840c141dd823e23d20c1c5c103a21bdc0c681830241074647581d101b209ec7b382c483a312a42508c0b123a156c48f41bb8c7607ca0dbc281169612244254191949227942e688508317328c7fb8e7082ab068c26941038bb62fd2071caf51e6e2bca068c34d1eda06ea042c37504350086169908321620082034c42705c10086183808500d21a2c010844908ae038c068837f020503c61c2850480d30214224830700420ad403485eb063617cc0328c3d1e9e1a2a034c3070042021403489191259021618380210baa074407180f103ba0214185806901e207bc0e880db060e00846bf88730d560b440e78eef036e24b40aa838102b223ac0c584870c160a642ff908f0b1a360a0aacadb03221c1438d8bfb07960c3a078c069060e008411d80f102aa07b44964155860e00840e8815503fa082c13041fd83a2036c0718307203906de56d88eb06ee0c320aac307004201a46bf81d101a2038c07881550c8a036c1248873061606dc0ac80d5031623ac11b84871c3906de597833315c503c6183802103a2038c06d80691afe0c2c0db81fd01e202120feceef17f615bc1e5901d1bfe36647408e2d04a638620dbc021047617ec2fe80d100d236c40db41d1860e34920dbc12f125906ce18684a920dd) (ReplayFast.packedGroup 6 0x604083811b1a8200fc0368021016603940ad8e09030a38440cc819f08a638347098e0f09a6131c22f810518520b6c0498693021104160828bab0baa00044fc41998166041c34581990209056e1ef80bd88aa1a2c0ad80bc82330464707400388c6000a088ce0f02223702176c42109290bae253842c85d3103421642e388be383a170c4031c150b7e1e98e1285b30f6470942d782fe3752169c6ab1c01046e08d8e0e85a334f432041e181c20782166c00d0bfd0b165ef84a117490ae62e5855d1e510ade01089ec855f067c09a82ab833e035c35a403d807a09ac60084ca855310dc14ccca908710a5e1c78297043a088c1ed8dfb1c26146472742979ab614446ac429188ba12f2142c02520123f6a138c0ad093612e2136c4490ba61a2c1c183a91fd9091e37b801c83eb2a045b7401d803a09c2041c28118b10076142801d05322b9c151826d168a07d41488cb303e2020c4b982ff1ac2091c5a68001183d0a460fa801d04da3f4c5a241f584da2d1400e829915ce1a6c54c833b1dae28ea00ec01d052e0a6457381f515320c0c19d8a3a83eb2d0424f8b42803b0a5c5a58b4d003a2d1c834872d1cee1cd431185630a72172414c8ae7104e07d41468d29168509f60f5805a84db2a641998a99003a13cc2e48b470f461e84573872b169a252429a85e3050e1cd44b982ff0c460c8c0d3861b1695069e29a8ce90ac6160c0d38f34803b09b400e42718042275200ec01d04fa2d2c5a28291049a09c42ac87a30f422d342e0853f1e6a335c2f1827f0e6a188c2c182991df509f6148801d168a09c42ac8b4904da2d342e0800504fa178c0e7872f0e263e8411a814715ce0a661998a98852300745a2829114760cdc573808f1f522d32148c9730042275400e8b45050e17545a6428780023f2a00ec01d1aa625ca00ec2850bb2139c12681ef041e409c5988627003a2a6421c80870666361c17f8ae6850b28ec19d8a988503073c02d4271804227541368b4d000a09c413e8b451e7e316451d427d9692137c12a427184da2d340028b49039e016c5a285c1142e2d3402d8b4503a2083c2ec85290b6e3dc2136cfa915ce0cdc2ea8a3a84ab00146694253800a1ec20fbc1f703c60092127c5ab0b7240b4815424984fa324a0b7c00501cf07442ec80e708aa00840e884f3089236cc08e8f0102de11a2073c1d1041e09242dd8db301ce0bbc234424989e607447af820f202601941b4838d146e0f7c12d421599fa11620e8c08f002d071e18a873282eb035c06281ad02e9011e0238c011ed209b4265419d88220ffc31641419e623c5c232841d1a6e3292095cde9073903ae0f483aa81b30bfc0b780eb0dda04ac06c815b00ca039405982ea81b305bc075820b05fe1bb4095860f0d72074406c82ff0dda3b5c0d9412b88ae116c2d6844d070e04ac0a0416f85fe05bc124815b08ae0bfc14e82eb02fa05e4059819d064a037c64a419d9dae24b4072804b01b105be0b78249042a082c14e80eb1d02071c14e8ed705fe3bbc06c84bd17a20ee4166416f84920a7417f819d064a06840b781751cf63f720cec249042a3b5c0ce424985fe09240a841c781be14220cec123125903ae0ce860f1dae0bfc16e86b9049e024c15184d502fe060467d82eb05be03ac1e58e811bd635646ee81c71b9a388404e80b10d49093e0d4819c848b382420e8e10838f0eb42ba8e3d083e393a0ceced706c60bfc0ce90890546024c0bd8e490c0215dc726419d85fe083c70785d90256143c1a182dd19f6071c0ce817d053a091433f8ddb0d06387211dc455070638c2116c5b71922158210dcd0704dd07f6792882483eb3ccc2608c8483df176473c820f0c4d07b62248ef3202907a669c8d4e83bb186c2bb83a083b7037c7ca8458834f0cf477d40f981f2069c09b40b5816a2fc418f8b7283a3012c0fd408181020a620e3c09302f233ea095c2bb04160bb2047c021000a023a079c60d1d0903a62cc8fd6811f060c27980f3011e123c245813b0f3a1294404833b1039023e1a181c7049a03a4095808f01e612940e8408f8b8219cc04741d195620cec528412b8686071c12689bd0e6a188c07980e90e5a39dc252877d0efe0b8c4f640e981d204ac529833b156504ae25280f381e604ac525833b155504ae07480f303a204ac538833b15a107467a28b94825726f439a86230e5e1c4c2e09076811f26f43968e770e6a188c39787130b821ec473e86c11b9e074c171808f0255071e07989e71f9607f2079c1831fde060c30780e909e6155c0068e8281d3060c306852701d23a146d780f304b503a60e381d1067626f4396872f0e0a17040748fcb05520acc4b141d18b8208ec7e588330ce6254a0e3cb590305064626e8faa830700840c1418b8b8e3c8c0914183800a04bc0028123039e26f43978705182227b20aac6450bdd048e091805b024d048e010812282630ab410d41238242048c000812f81aa04bc18482c2825f0dcc15585c1068e116a091c01701b303640a840f1841e038e035822e81b3016c09380d905fe183c35c80d920c6000407140a9854602a206cc0d900b603c4093853f0479047e0d883150c1e01ac0c840ff80420482078c02100b6170409085e30e5e1cb43828127031a0b0c15482b281c726f43978159181a048206cc005054603642a983231a76048c0f48c4b0f89)))) (q (q (q (ReplayFast.packedGroup 6 0x11470682df0f1e0072014c0291c1a01161ee84531d223ae42eb804d000632d441c84390c16018c60c4029805235e4170802d80be383c1ea82a10c6611ec04a8003097e04142164029829200567078003002a35e402f80291c0e00b470681691bc612fc0a580a5032a19d423d83c7020a10b41ff8e0a805b00a470380151af205a46f18003029612fc02f802d1a8202740ca866f1f223e64709402d802a35e40228003196a00b41f08299010d00b670480291c0e0d7c70783b5002a35e40b48de302d601140a5800300be32d4043802d04d6132c4a78e10805b093425f805f196a381405181950cde3d642d38c511c22011c2658def04ca00ec7008e1303720762014c0151af205a46f180450296000c0148113005a0aac6a0402d9c1212fc02f809d032a19bc1fe8f9100fa37bc01683c31c1d01f634a8cb504ce098c0238e051c02091417240299c1a00a47048413002a35e40b48de3000612fc02f814b014a383c26983bb01b60a42014c0151af2011401480bd1a8100a600a8d7902d2378c00184bf00be052c70680a5032a19bc7c88c3f0222383200ac003029612fc03e8d410052378c00a8e0d0222025402f8124802b00a46f1807d1a820054703804d0006383c04a814b097e017c0898e090786049632f82a082270f7475c8cc710721a6c21c402980fa052c001815f1baa00a4058c1791b8100a602f8029099a38447078c410caa3c7c204849b1c1500a66a08e0d1c2600a402f83d705c2044a03ec00300fa02c40018077030a134c26c85fb02fe05c206dc19508c6036c33540bd87be035c03640b1802a381c06b819e802b000c00a809700fb068c6f140159c1e0dcc0a580151b8201f46a08125017901f602f83cf1c1500d60be8dc0802b00d40a58003097e017c00a815f1bc606543368f7b026d00566ea80b1006a052c207807d0c6a00540a184991c1504de03e84071c15046682d8e0a82270a8404a867080c3350402f806081b73c5c7988399002603b2007c40b000f05246bc40038182017c0898e0d1c1e04640018e09000e370416f800f1a8202840a283690332210c06d80d7026e27644788185036a125437884211e6218bc63582a1005a19a40ae41b588ba0e9a0ccc1131c1a06d47074145801e35040898e0d1c1e381c0da805f004e18cc23d819d1c15003e0898e0d1c1e046416f8ea3007e01b4065800f1c1e38346f184c91c2605141118e050b02431417983e516c61b7c0008016828b384c7038def1b7613dc5ad400f8226383470781190006382416f8ea31bc6132401f806d019632d42298369001e088c1b48e8f074e07b474d8b6300b62522007ccb504563a9482440079c1e044c70682df1c1e044c7068119030238442618e0b1c222d3c0be905e8007383c0898e0d00060ba4264815280070514224845d1c1e044c70683bb071e04646e084790bb6000c6a08ea31bc61324007833f147d000e02f800700063a846f18c6b03310ba60a2845d1c1e044c70683bb0232017c4218495024a10840038d40828b383c0898e0d0776046416d801c8233046408987290232044c1f4811901ae044c70686b507be35e41d88d4100be0a84319847b0136383c0a28e11082a130c174414582f6402a08cc14502310b6e22f84631c220a460c08dc0828b044c148838508a6384c1d88e0f1c1a017c22e8681028a0b6c70483e700421dac77582ea85b71ad46bc805f07460b8416d41458d02044c14883851c26383c706805f028a3e2416d8e0b080635e41208de3099221d443b853510f90516067868108ba044c1488385009a384c1d88e0f1c1a017c1ef81451c120bae16d8e0b00be416c20186d51af2108412084950992378a16dc85510ba14d442b42919c1e383402f8e071c160ffc42981b58992130c08d8de2822710dc0898e071c160d8402f83b11c1e06d406d80d7029235e401a840706f21b142238f170c660a846a083e10ed638246338dc0836b044c345811980be12f44358e10822710dc1f18d4107623e8c7048e0f009a382c0898e1108760a4402f8cb520b602cc36c8d790c663004332858f1c09044e1b2805f08be253c0598de3048235e2086c125033d02ce1e1894b0541017e0598de300be35040bc811280bf017c7068107033e04646d49045007e0f840108e0902b602cc6f1815f1baa381c1af80571c1e04346bc803500de14240da817b02f238446e08c51016241720adc0e5017302e422a411980be3834083819f194d04360598de3021a02cc6f180ef0231017e0ad805f01de0b6a0adc05f0166378c086c1691b52056c6e0810d1c1d0b6e02f80b31bc6046608c82411b51017e0ad805f0226350202fc0b31bc605ec70881771baa056c6e0805f1c0e35e4083804300da383c1d883df08c2382470584030da1056e059815382f2378a08cc1191a8104461ea8e0e80bf017c084c3c91c25017e6bc81091a82102c01a80b31bc6056c02f8c4d0c563dec253865a821335e40848041007e37bc6d48e1309ee102c01a81110166378c31c865b02a606660bb8dd4821302cc6f18e13020e01b4084815b1af2088c6f784f7081600d4088840b013618e437382eb0cb5056e20a811b82f63842088c6c906f9042670980211af2102c1b9809b084638142c08105085e1b947bd865b02964192082c4111c1502ce088817d016636a408b8e0e8167) (ReplayFast.packedGroup 6 0x19bc007805f008602440ca84bf00260ec421b4043801200f46e08031000636a40558e0b0832061403a805f0f16025c04e8d79055e3502018c45d08ca00c201ec00f1c16002420c80031b52383c262803d02fa09c46ea403d88ba117c018ceb91c11004e707800f0012000c6d4805f196a13140138d4107c6004c0ca80971af200b601686b4802732d43368f7b00261ad40018da90012003c26280271a820f8c016c2a90d29004e0c280031b52002400784c5004e35040cf81351af21aa4009817d02d9004e1f1801311e1009e0158d511f2608fa007c0031b52052c0ab86b51af100260c28e0b000636a47088e0f0012105c2088e091c1a003c0138d41005635443148f31005a381c1ee869706d237040da8fd0805b06147088e0b0012105c70484111c1a003c70780031b52009c6a0802b1aa218ac1fb836106f20fac08a82d6804f06147088e0b0012105c70484111c1a000c1f080271c0e00b42388060805b000c6d481851c16017c6e081350156312c0358d78801f383c00183b105b23504013800f1c0d009e022819e8013383c708818500120b646a080271c1a00a40278d78804f383c00482d91a820ec470881850006018c0218e06801300c470a8e0f1c22382c03a80031b5200246a0802b013a3544028862b0c5e09fc1418f7b07fa381403d817f1af2375412e814d044e1a547034009806238547078e11030a382c0018da9007a0024013827f1c0a088c0bf81811bde375409a80ad029a00b40cf8e131c0e13dc1b08df306f6111c328402d800636a470880311c2a00f40bf8dd5029a02b40c08dc11c1e061402f8e0d0052132462e8d7901b6381c03b8e08801338440c28e0b0006014c00480571b82382403e8e0d005235e403b8e0707fe00b203ec0571c12014c6e08471000619dc1f0806198920e9a01ece11196a029404b80a31c1a35e4702858b007a10ea013ce110062385470780031b52009c0a682d6804f382c03a8fe51ef615fc335807b1af21864364805f0c9a009c32b84bf1c0a38346a683e31c260184703407b800636a402f815700521aa40138193049a38141a18ac68063383c70881851c1601d40018da900be156414580631c0e01ec6bc8031012e055c014807d00a235040cf81350cee382402b83651eb6106c14b866b004e3812028c051012901f60018da900f635e40ab809700c6381c1458e0f1c22382c03a83b100fa350402883c30c32382431886971b8101f61d8807b1af200a400180631c0e383c70881850087010c03681350cee011c704407b80c6381c7078e11030a32d403d83b1013235040278e0d0d2a01f435a409980920f541e18e0d1c121ad40898fa280f70a2c7078e0b00ea000c6d4807b1a820144015809d012b3bd46a8407b80c6381c1458e0f1c2206140018cb500ee382402b807b1c1a1a5435a83e300fb0cac52b84cb086d01ee705807500be029426480330c9901de1ef869707f100b67058361000636a401c805f06f21b2c32780c9029a00b2035c40718d9018e0018fb680c3382c1b080031b520dec27b86611bdd0166001845a809f383c00183b1078e0eec6258e071c12011634b81348053000c6d48157005100d600184568067052c35a40139c2600cc6a08013045d00ce126802900ee000c1f18043033e00d41d7822b008a0a940d880331bc501162c681c1007f19146804035849a088c702825105a5004e009802f87b2383a009c0290026350401783e300061bdc75c801d1c120b8c0bf8e10805f004c6a082231c0a02640018da9006200bc126803500f500be0148013005e350201ac0031b52375402f86390b2e1962017c021033e0f8c027815503be07f2009c029000636a4018805f00b20a8431086290c5618bc78b8f0907fa3e7c00986591ba9004e702824d009e000c6d4805f005e385401a88391c120e6c00980c8806b38542808e0b006a38241ee83691a5e3a4201ac365073500be02f858b054a10ec0bb8343097e065c6f14029800636a401480ad1baa02ac01a40299c1a1034706809b000636a4018805f0f31009e0518cf8802b052c0774007804e0cc40ce40038006001c6e0801502f20604269401580c638240148e07196a005434584550b5a16ec1a28de91a820ec40178060802b005400181491af218bc1fe80071b8212fc02f81791bc6053c016c17d1ba9001e00380290171001e0148e071c1e001c007c3cd1c25001e0318e090052005465a80951baa001c0078d41007e0084072868b08aa16b42dd806b1bd1003e6f180291c0e383c00a8003097e017c022807c800f00a47038015000602cc70884cd1c1a003c05e8d41005a001a05ec03f025a008407240b3812a37547078003097e017c230847d188102560bb817f1c22383c23080631c1200a47038003097e017c6f184d3012a350403e82ed0c5d02561f0868b003901f60178d5080c700a47038e0f000612fc02f83b500c637042318ed50de23cc40a08c6b05ae3842031c0291c0e0d7c70783b500be05e46f1894f03023842022c62f07fa053c00340299c1e005402f80291c121ad46bc8e0b008a350416d80b2808b018c0148e09008a3834707800307c604346e08463003a12ec23a40638052382470780478782384a022c0291c12383c1dd8003097e017c16d84950de23c5c08c4029809a383c0018369005235041ef806d036a)) (q (ReplayFast.packedGroup 6 0x365c0858078805f192c0174049862a005a01fc3931b2d005601089fc8013014c03b80050092128402f84f303a2002478081ad018a3b1c06b82fb06e6034c2b08c45007e00542e28a1700522e846308211039e0c140714015802a2df2004c05f0092128403b8005001212245be808506e600562e08014810b116c7ae80c113c633b45534009800a216442785c50bc6285c39783730d3e116c7ae80c1001212dc1c4405f8092128403b805300be08e478081ad02ea031476380d701a6158401f805b03c61a5202fc049094201dc002805f00b61bf478a8701039e0304042809183960b22042c0a913c5017e02484a100a601dc0028b79173612242e288550bc6243c3968b9d1cee0ae2024c05300ee00142e085e30e5a39dc024801703a23a5c02f8085153602aa042c7db095a3a5c7a0809c809302940298077000a17042f1872f0e0a1cb4024805f0566005460882a70ba2178c3978705182200ec1b9872d0566137c3898091091227c45ba87b51f960212048c705182200ec1b984df0e2602441cb875510a2021682882ad080a021202fcbaf091221ba024c4f3000a17042f1872f0e0a3c040ba80d706e6012401f8c45142e13fc02f8bda814b014c03b80a51e0205d4763844b089a02bc02d81f70d2902be0298077000a029448781ad0b82178c3968e770e6a188c5ea8bd70aba3d046af8582814b0294055cbad091221b2054c489072d029602d81df03e2028e8128eb680ef028c00282b10b8a178c397870500ee0b0a051c2b1090a23ac54d8126813b06dc016832080bf073c02f405382a2014c04e80a31e8612245d584a106a9028e78a8f01179a17041b980151d75027e25b8da6813b129424f848116e9014e0a885df06c609e406b845b013a122c029409d8b820dcc00a80051d76016c37e809b839e279c04ccff91b4d025e01089e6812b27b40028c108123304401081d5072d0206010831880fb00b46d3407b8b8e1cc400285e280ef00f46084047800a26f42ae82530e6a129c66b827f0952188c0238582805f0b3c017406b815e09b2031c32b0101018629f858280bf0c14078405d89ce187a02cc53b1449014e240801c80972cdc1f885d500a64324025800100b6073c7fc8a968097012c13e805d0002012c86280591379017600090c5064a183c17f883707f641e202cc72f0e6a1a7c311805700022a0c4ac828f0b0a010c2ac8f3f153d015e14089ac80a7013c85d405185023fe2027c04b04fa20dc02287350c461cbc3898005218a0fec66b85830982369c5ae8b5f1b9625d2025cd610d3600b40f94047814e10541684045800226f2021c5630a723cd201ec1cf024500e60cd8e98801f0c9444b4009801e177c0e880390ffe27b426f8009100209540e780a88013074405d87fd0a7e177c4f6800f0c1e00242ae832305fe41e201cc00f1006344439a86230e5e1c4c4f684df000a170c73f81cf06861d3c3a680090ace09342a58235028e20040d387f08013200c3f080090fe6023c00089bd0e5e1c1438989ed09be30440e7809f100202a43f883270ffd00d61c287010096056a016c035005a3e9a01ac035005a1be201ac5510c1600d434d82f30e1e0a6c1108740806b15443058fd3006a008419682cc806b1544256872b0e0e1a6c2ac81b3000a335a019c9bd0e5e1a7c1648120805b05ec679802d0aa200342674031802e06ca016c1a9005900be02580e4805b00b40f5860b09a210cc0178021065900be34d85510c160a6c0178ead19421d02017c60b0b5617a2016c5510c161c3c017802d0aa2016c2838179049e1d1a017c2a3005b1544305906c805705bc091402993da00560028a16802715743dd400f8fe6002619987f0800f170c165851c8007017c0018da91c16001c6f1800900263504015800f0762018c70383dd1c1a028402e862b1e1200542018d790d6a052c0248c8f0d1e375200ac05f0026350400783b1000636a4015800900c6381c1ee8e0d01420174319847b1c16104470780071bc610b4261811a801f005400780030e05005600483a706de00d2007c00906d206d40098d41196a384c00a8e0d001e37040168d79005e000c6d480ab0026350402f82a10c523cc40764015800e378c058805f0026350470983d7000636a401580a100ba18a47988d648027004c7068e0f1c260f4c004805907be0da40da8003048d004e004800300b21bdc75c400f800e054a004c0071bc605e46e08e091c1e118c0018da91c16017c6b2865d0db2011c82d400780be00240078e0d005202942638d79000e381c35a814b032a19bc0098009001e3834263805f014a00a46bc80071c0e1ad40a581950cde3d1c0248087006206140018da906d20e346cf817d1b823f4422e8d531fb1004e0078e0d1c12004c1dd8e0e8027382c1b28f59001e383400990a6800f003c0148d79001238342638e0b0832017c1ff80071a820424052842d0dd20ff400a8194806300240078e0d098e02947058419000636a41d880311c0e00e41b083ff0db900c60188e090762003c0148d790012383426380031b520f7c7078d410066009a018c3b1001e00a46bc80091c1a382c02f83650062381c707845f214e1b541fe80330cad00c670583650012003c70684c7014a10641ff842d0dce004c7ac90a680270b8c004400f80b200f46e080031b5200240188fd11e8e) (ReplayFast.packedGroup 6 0x12843de400b8016001401386c10e2a185461b83730e62179c3458008804f00dc01383330f29009e00580370686005c01387150e620112013c00b006e0d0c00b806b006e0194384802700ce0ccc3c840679f0a002c002807500e63c647144027806e0d0c013406580ea01cc271854e806f002c01b80650b82002a032c0050bc6002a01bc03700ca1cbc01080710f7212843d5406580ca01f43cb406580421cbc3568cbd13fa00b439786ad197a279a01bc06500ce1cbc036800b011e1f0c005827d006d01b6389807500e6153201bc0370eca0cec3b4403780da008401b406d8e5e184c039806f04b2073c3568cbd0016023c02d8790806f002c047872f0c2601bc0398781006e016c005406780ca1cbc382806700da01c638986c10d5a01c203bc04d01b101c603b89ec80db0034005800100e201d417b82b520c6073c39d84fb0e12136c2ec85bd1cf63762033c0210e5e019c03689ed0e5e1ab403bccbd0f2901b6389800b00e619f43678f7d0e11019e356802119821e02032c00b00ca019c397804480d7002c03a8073199a0112033c6ad00d5019603282c10f0a002c03d86af00cd01ae01080678eee32f43c3400b8016128c25487a6804f1e5c199879e8017002c036875b06661d72005c00b0f8201ac005c00b004d01960108776804f3314032400b82960234005807100ea01cc25f860700ce0cac006854919ee01e41328dd702c605846d58de700ee389c26c83b1022e009c0ca8d490cde0f8c2cb8df31c4501e66bd806f00ea1d24195800d19ee097c6c0824d097e052c0878d7302be05ca033c07500e63e2c036802100cd01de0b084390ed9019e0338077193a05dc120874880ef181c26a817f1859019e033860719ee068c26a817f076212fc0a5874902d63c1c03880751bc236846e980271a69019e03387770ef61d8c3ba877f00f21e0403b87831ac20cbc3b9407780de01cc2a0842704ae0a3c03b40798c0e01bc039802d066a1e0c384842704ae0a3c29d80778e22161a033c13f00ee020467b80670f121e1c042868d0ada081430a87230d7a01e43cb8f39095e0a6c3c8807f0e1101e6303828f1946061426c84230b0e14ec03c408580de01cc65d879104ae00b43cb40778c0e38bc03b4079866a1c2203bc0770dee05ac0b2874880ef01dc03380790f1a121c3c4408180e201d43b78769197a1acc2b2849d0ee101e60338fc10f121e34038806f0e120eb41ca8d9302ce377a033c0670182327203bc06f00e61d4c3a58751197a1ac41028cbb04ae1d5c016875880db1cac3e0806b89421eca033c6a1197901963db84a10f510176234808f050e060c32389e6807f017415180651d4e18340838d310b36067c73c803f04563f5402083e103f61c64342403f807e019602e8ea7054608cc1188129041a34c438385230a42024c0bc8d1b016e3e3a02ec2a303b900e604f89e6806300940268030804b112422b844908aa283c0328ec900ce076c036800d00720134012838306d22524154861c804b1124507806703b6033c012845500ca1cf43224039807217cc09e40398d161bdc02684490ba63fb41b480cf1d9a0194767803900ba01aa033c44902fa1bdc06f80cf02c601dc2e9868b08f200341b48067004a3b3c2fc807880ef1bdc0708163019e037c7648065009a112403b80810bae32ac03681291a420afc0e181c904ee15544c340818d1601dc04286f702be037c764817d00ca003404083cb03ce2104036863d141e11d430e843d14ae132a040c6f7019e15541c181f70b2901de764804d01020a746948ec9009a020437b816300ca338c14e8085019e022410d826f086a085c1128fb10d160dcc1b4861d00ed0226764804d01021bdc0b1829d02be283c1ab85f91e35021614f86f70aa6058c5078f1c80ef2cdc862813b03ea02d438e82c480cf283c0328c5b1fbd019676d8067009a0194042808f00ee2e5a042c07700ce1a2c1c28be90d160e1402688bb000a01dc1b980890bc501de032860f1d250196033868b070a0134032801705a90196507800d00ee32040338065009a020434584bf0762117400b831717f615bc16284930de2184478b86e71c86416c71f83dd07be393c7238d5b0a660284208843080ef019c5cb804d002d019e026872b027e2bdc19b82e680cb1a2c764815101f63b24032844900ce12ec23b40678246174c0d94065801a11247ba80651d3e019a032c06501ee032c05f817f08ea05dc1ef813280cb0dfc683405f99d6089412d404d809a1a2c07e804d00ee191480a404d809a0194345837f08921b5c37b80cf004a082c2248c3500be327a032c6f708920194042409d849616a2044c72f0e0a03d2026c6f700ee017c2ed868b009a00347cd40858042012203cc1c904ed01de66a829500be112403b8e6b187a13a4233407780be11242d8810280930124072405f8d160a5415d82bd004a0dfc2da82290bb63982029c3cb0681012602484511f69012608085db057a40cc09185d5125900fe10e821f0126086439581a1024606ca017c5431a720ea200cc1e9074d003e00b860f00120014024800f00b600bc029803f03e208941a5801904b6140a029c1e5040d00fe01781f1011200fc00c402f835e0c9444281df0145003e00b802f0fb606bc00780df010e1f7a017c02100921fe40e88009000a048c7b78225005e))) (q (q (ReplayFast.packedGroup 6 0x170401d8b150f7e2f845eb8c6109be30dc0eb837317163b641998375080a04c41fa403b80762b2400e802b00762a2400287b105262b14017802b000a1ec42e0801d002e01143968e770e6a188c7bb8f41082a0934397871318c2074c83b8dcf0f4a1a1a01dc02b0b82007400b80450e6a188c3978713000a0ccc5888b1320ee2bd2017c01d0076011c017804912d60ccc4ae4049805600747828b11009e2f52017c049007600ac00e8017008a1cbc34f8047135a2b2400287b10056007400b80450e5e1a7c02389ad058200ec4ae828f005d0126140802a808f00ec015801d0042271c4f6804f128100ee01d802113fd00ee0158005058201cc140801d0056005c022872f0d3e26b4565402f803a271c4d68a88803b00bc02380cd00760a74694801c807700bc0238ac5004227ec015801d064a263c0248bc9035e00ea024c02f008e3bda01dc00500762f52023c02b003a023c17f86ed0042279c6d3802b011e00bc01580450e5e1c1439680010b822f3403580f4806b419c01b402f806a00ac002801d04fa13cc0108325005e00b40d789ff13222f84026803b937a1cbc3568ced1e061a6201ac02b000a008401a809b00b500d60158005003a0084192860f035e41844f68051159100be015800500b6073c04c809680570074566833b066629ac58b82ff0dda2e5a00ec04903060084090803b0b82007448d805b005a073c4908005008e178c39787350d3e14c416480c10dee1c0422d890d00f6002c1b98485123a016447f401d85fa007409181e3095200ac03a8850803b00ec016801d0246073c01780450e5e1ce434f857b0592019c254815901862bd2017c00501062c3a015c021020e00bc0058049024600d401540498366007402488df06662332024c01d11b600ec30383370e3e2c3a017c02f0366012407f80c70b8212440324049805e248c2e0802109221794397869f114a041c02586f7052a0304024806c809700bc491800500de00bc49185c1004212442f2872f114a0ec4023807b1236303444980530b82012c101406f805e248c248806f121a248c48e853d008e0b741ca803b097e17042f287350a8e1cbc34f870500422294038891b09ba30cc0c88445051206f410083ed0cf501c601d802d12420d4448f404780422294023802a80df00bc49185c1004212442f2872f0d3e22941d881070dee09ec060806d9d8a22e2017c03b00da00bc37b83b11f8204e4037402f80da00ec1d88021020e3f0401780eb00df3f8419b8a5514ca121c1ca8e5b0a7614dc534802d14c500be2e9802e80db007446d406b89be194a033c4a91715014e0368920809b2b2c0168ac48097073c038401d80961cac0d9801d0002048c0e78ff900dd012e01080668077403c6bb401d8e5606cc0158021003a001401d8083114d00ee45c84a714c100760158021007600740054047810622e201dc701070a016c292811f02b500760c6801d0a8a00ac0108083024100ae0c1806a803b007401d802b0306298c002818a80771cac535833b159900ae040823c803b008439589ff1402060c4fd8021005a229a005c00b003a2cd424f8b32803b002c25290ae801700747f0800a803b00745134011814e004200ec72b00174324010804d000a002c59b81d1008a1cbc3828047012a27b461b803b008a1cbc3828c3706e61cb473b87350c461c4c345801d011a00ac8624047a192002c59b81d1008a1cb473b87350c461cbc3898705009a001463081d70096011c012801d0056014c862808d15de0ccc550408d986e15747bb82b901d1011e864800b166e17040e880051f96011439787050e5a25e461b84df06e64144023404b800a04ba005d0c9009a002c27980050106012a005c02d218a00843bc89ed011a002c44f408d804227b401690c5000a02343078325035e4182046c02104fa24f44f6802d218a2704027c28f04a501360268b372192013c0268b372192001400b81cd07e2020c4f3404da192074401080051dfe07cc4e9804d218a039c6738bfd2135013686480450e5e1c1461b837309be00844e987350c461cb402e808d009a00742e29051213502364ba8db712e102260908d0b031900f601e89ac80ab1bdc0c44043811e3962003c5630a66137416e8045000e010c6e187350492151c3118f97190e3ccc20980a700a90206016815080f70114397869f00f6020402d81cf1972139c6f89026810b16ec15382c681030114397869f00b6073c03d82c901821c0203dca9b00f501fe14787b113d901f601689e680f7008403d81ef13f901ee2bc8836808f25640108aa5166e0a1c4d9400b8016011a03cc00b041101560058bfe80a700ac8628f050bbe13cc000860f05fe014c107800300aa01ec0c3807880f7002c4bc855d20f2011c192888c80f3249c091402b80f600ac00089bd0e5a39dc3978705004201e44f689dd186e39441b9868b003a12d44eb407980f201ec30581d5024601f44bb8bfd12b101f60068e8480f30004010804500f21cba03dc0010042073c03c872f137901e6382869f012a30444d68aa080ef38e40ff8e3c80eb08b411d845680e727fc4c88fcb17ad01c600285e30e5e1a7c4d6806f919a12a4554406d8a7e04ba035c91b09522e12033c9e509522292032c03d0a5d00de01080768067030444b4027859e073c06081b3000a00ca005c00b0f5e) (ReplayFast.packedGroup 6 0x1a7c01080330071003600e8d2d00130024005800505fe1bb4022872f0d3e00040108123039e00346c28010801b001417f86ed024606c407c82230125002600282ff0dda2a6c0064005800a183c7498013000a2a6c00a8003001e1bb409340058026008400c805b070a00140ef81f11812170400485e10e5e1b8434f80268033000c06640158006006413e801b1fde007c00a833b1da5007e001907a8037000c13e812680330a740d2827d006d0056001886080230e244d68396801b049c001c047000613cc008853f0032023c022872f0e0a1a7c0128647001a006c00f8023039e13fc657809506e61764042801480470a7401b81ab013a071a00fc01b004a000c0318560803700640478025000613cc01485ad0046007c00d803705fe0a140d5817d01b900a600c8003004a023c27980370f3a2902012c0110a7e048c0e78c610042048c0e78019011e01143978705012900660e880450e5e1c4c00185df0062004429f8009067215740158666802b08542de40118022000c0c18025002a05bc00c800515e62bec4de872d1cee2bf400e84b50c05006600680f2802b000c0c1801109e62bfc047829d0069004600289bd0e5a1cbc38280030022084c26f8c3718220dcc0e7812303c2369c2e0905113cd00461098005137a1cbc34f8705000630dc6088373039e048c0f0801119520474073801d0b66002c22c81f901822abc25b89ea80230ccc5594007955e26b44f54003800600a404780070022005401082ff007e1fbc4cb85270a2d005601082ff008a1cbc34f8c5713da00f44b140118042001c014808f008a1cbc0008c0d13d9001e014808f0002011439787051822073c831800305fe00fc003805d0246149c7a587e8800f000c01482a3011e0bfc00080450e5e1c1460881cf1ed6048a001c029002a023c022872f0e0a1cb40008021000627f42e0800709be30dc1b9905112c9001e00a899f00070054003800312c5001e014808f0002011439a86231eee0044001c0070052023c022872f0d3e26b40eb8015096e0bfc35687050e5a000416e84f30b8200b401d8003003100ee022872f0e2615747dc802b9fae125c00e40118052023c00a80450e5e1c4c38280010686258c6088dcf1a1e094a001c20f0006034436180ad00f1001e014808f05fe008400a80071286083c001893b13da023c02287350c461cbc389800105ba0d0c7bb8dcf0022094a00ac029011e01143978001181a00ac00a80210aba27b200ac029011e0004022872f181a0052015c029011e0004022872f181a00540148021011e011439a862319ca018405380010e5e30343898705068627b404a8e41048500a6020802b005200ec7828333046d010601d802b00523c141b3402b8056011c4b3402b805600ea016c4e104e6414a015c02903a2000463081d3008a1cd4311872f0e260ccc4b2876712c61ec47dc8f771b9e0a4c20a86868053060c014802b003900a60e88001008201746068028805700ac250861700590106397804503a100b601481d100023f2c4ab816f17fa25b2014c021005a010408e85c100160ddc0144041866626d201dc021005a0ccc02389b4805b011c4e1402b893e3c42013c0c1007100664ce899f000e266a009c03b0026077c009803b003201040fe803b16ce006601680430076073c010801903761a8a00cc03b0026077c0f88005005a010c01085df00561a2c00c80270dc10066005801900ed00ae01d802d000a017c00b860f002607c402180210bbe002c28080490dee3c2c013863f08de00aa024c03b008600840e78009011100b60218049002e001401684350076073c010800b062a356472289e707aa342c1344049802e004c01d804907062ba46b1404980161a2c22a85ad0b6616ec0954043802609f400b8573001600840028017008601244f68397092200847e3828d1a52279a024c013000a020c01d8017000a073c04880c105ce0c940d78885010e4062021c02d004200ec00281cf13fa17042f1872f0d3e26b40218a22808f128400e4043805a00844fe80050106004a01dc05b002500b600b80130aa20a8c306802d2021004e00b8013008e023c005803b0922015440880c1000a31f201dc0470026023c768803b18f2030400e872d0dde1bdc2508b791d7e215201dc08f12c1004e00985730091004e02580430096023c2e080130a4e340c00e85e50e5a1bbc01d8a6d10ea3afc0128bb48027002c025808f0026151438b40138096023c38b800b00960a740478069009a340c0098b9b002612945f2404d83560c54049404b9fde0126023808f000a048c0e78c591571011e0e6808f04e900ee24f801c80570c441e283c107b2355200ec01d0e5600ac515402f87060e2c804402b8baa007600e802b002e00bc2bc803b008e01346d34047807600ac022872f0d3e007402389ad039e016c1998b10808f00ec010802f00fa27ea01dc021007600ac022872f0e0a00bc023804913ca3fac005811d13cd012601d802b008a1cbc3828001186e0dcc26f872d0b824142023c03b005601143978705005e2aa47f5800b023a369a01dc03b06662b2201dc01d162500be015802f04fa00ec023802113f5011e01585c1003a00ec00b80450e6a188c3978713000a011c01089ff20ee2792023c2b7007700bc126802b003a005c022872f0e261a7c382872d000a)) (q (ReplayFast.packedGroup 3 0x6ca003c001172d00160008b0080072ad4000c005002e000c022872f0d3e0004010812100ae0352000c0090bbe000434d800280030074001800f00b607c40ef8561039e09f40048013008a1cbc34f800100160084250800d0022176400a8057000e07e45584015800a00844fe89c300fe24fa008c0110b79003602d81cf04fa002400980450e5e1a7c0028021005e021434589fd13da00344e140118026000402f400f80b609f401081c50115003600980450e6a188c2a38001001601ec0068351031d0036022872f0d3e008400340099536000e00e80050006128457c83331559001600a80050012003419280450e5e) (q (ReplayFast.packedGroup 1 0x175400040038e56000600080050666011c0014005808e0012000c0070e5600040059096800305fc0048000801706bc395800080133fbc13040018002) (ReplayFast.packedGroup 0 0x2011c00181be8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29797 : (runProg 6 (evenMask 217) (s29797,get4 s29797 0) p29797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h63 h64 h79 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s29797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4796,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5395 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1926 46),Z5960,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7568 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z290,Z4891,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5504 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z6288 u116 116),Z2248,Z2248⟩,Z3505⟩,⟨⟨Z535,(R Z5005 u102 102),Z535,Z535⟩,⟨Z1426,(R Z5606 u102 102),Z1426,Z1426⟩,⟨Z2596,(R Z6664 u101 101),Z2596,Z2596⟩,Z3756⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5262 u102 102),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1741,(R Z5723 u102 102),Z1741,Z1741⟩,⟨Z2897,(R Z6986 u101 101),Z2897,Z2897⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4818 u93 93) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,(R (R Z7650 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z341 7),(R Z4941 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R (R Z5528 u93 93) u117 117),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6356,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3566⟩,⟨⟨(R Z571 u28 28),(R Z5033 u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u126 Z1539 126),Z5638,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2652,(R Z6744 u108 108),Z2652,Z2652⟩,Z3830⟩,⟨⟨(R u79 Z787 79),(R Z5308 u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1794,(R (R Z5743 u102 102) u117 117),Z1794,Z1794⟩,⟨(R u57 Z2945 57),(R Z7062 u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4477⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4841 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,Z5448,Z1049,Z1049⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R (R Z7754 u28 28) u101 101),Z3384,Z3384⟩⟩,⟨⟨Z440,(R Z4962 u117 117),Z440,Z440⟩,⟨Z1288,(R Z5556 u93 93),Z1288,Z1288⟩,⟨(R u46 Z2456 46),(R Z6444 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3620⟩,⟨⟨(R Z620 u15 15),(R Z5200 u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u31 (R Z1574 u15 15) 31),(R Z5672 u109 109),(R u31 (R Z1574 u15 15) 31),(R u31 (R Z1574 u15 15) 31)⟩,⟨Z2678,(R Z6808 u28 28),Z2678,Z2678⟩,Z3880⟩,⟨⟨(R u65 Z843 65),Z5340,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,Z5804,Z1826,Z1826⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7217 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4869,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1107,(R Z5481 u109 109),Z1107,Z1107⟩,⟨Z2196,Z6216,Z2196,Z2196⟩,⟨Z3441,(R (R Z7844 u108 108) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u106 Z485 106),Z4984,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1355,(R (R Z5581 u93 93) u117 117),Z1355,Z1355⟩,⟨(R u57 Z2515 57),Z6532,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3665⟩,⟨⟨Z680,(R Z5229 u93 93),Z680,Z680⟩,⟨(R u1 Z1666 1),Z5690,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2829,(R Z6861 u116 116),Z2829,Z2829⟩,Z4111⟩,⟨⟨Z895,Z5361,Z895,Z895⟩,⟨Z1851,(R (R Z5832 u109 109) u117 117),Z1851,Z1851⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7384 u101 101) u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4802 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,Z5403,Z943,Z943⟩,⟨(R u46 Z1933 46),Z5976,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3303 126),(R Z7590 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4922,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5513 u93 93) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6304,Z2252,Z2252⟩,Z3527⟩,⟨⟨Z547,(R Z5009 u102 102),Z547,Z547⟩,⟨Z1430,Z5620,Z1430,Z1430⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6684 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3780⟩,⟨⟨Z770,(R Z5277 u109 109),Z770,Z770⟩,⟨Z1754,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1754,Z1754⟩,⟨Z2912,(R (R Z6995 u28 28) u101 101),Z2912,Z2912⟩,(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4823 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),(R Z5432 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2044,Z6048,Z2044,Z2044⟩,⟨Z3351,(R (R Z7676 u101 101) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z387,Z4946,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6380 u101 101),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3575⟩,⟨⟨Z577,(R Z5038 u117 117),Z577,Z577⟩,⟨(R u126 Z1545 126),(R Z5643 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2661 u116 116),Z6752,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3837⟩,⟨⟨(R u79 Z794 79),Z5320,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5750 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2954 121),(R Z7097 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4845 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5456 u102 102) u109 109),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6144,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3390,(R (R Z7763 u28 28) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4968 u93 93) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2472,Z6468,Z2472,Z2472⟩,Z3635⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5210,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1643,(R Z5676 u117 117),Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6823 u101 101),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3886⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5817 u109 109),Z1830,Z1830⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7244 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4874,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1115,(R Z5485 u109 109),Z1115,Z1115⟩,⟨Z2212,Z6232,Z2212,Z2212⟩,Z3454⟩,⟨⟨Z503,Z4988,Z503,Z503⟩,⟨Z1375,Z5591,Z1375,Z1375⟩,⟨(R u121 Z2541 121),(R Z6560 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨Z689,Z5238,Z689,Z689⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,(R Z6874 u108 108),Z2837,Z2837⟩,(R Z4199 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5367 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5841,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7449 u28 28) u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4807,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5418 u93 93),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5992 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z305 7),Z4928,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,(R (R Z5517 u93 93) u117 117),Z1198,Z1198⟩,⟨Z2262,Z6324,Z2262,Z2262⟩,Z3534⟩,⟨⟨Z553,Z5023,Z553,Z553⟩,⟨(R u84 Z1434 84),(R Z5626 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2619,(R Z6704 u116 116),Z2619,Z2619⟩,Z3801⟩,⟨⟨Z777,(R Z5289 u109 109),Z777,Z777⟩,⟨Z1767,(R Z5733 u102 102),Z1767,Z1767⟩,⟨(R Z2925 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4830 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5438,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2055,(R Z6064 u28 28),Z2055,Z2055⟩,⟨Z3357,(R (R Z7695 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4953,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u63 Z2404 63),Z6404,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3594⟩,⟨⟨Z593,(R Z5043 u117 117),Z593,Z593⟩,⟨(R u31 Z1555 31),(R Z5654 u102 102),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2665,(R Z6762 u116 116),Z2665,Z2665⟩,Z3860⟩,⟨⟨Z803,(R Z5327 u93 93),Z803,Z803⟩,⟨Z1818,(R Z5793 u109 109),Z1818,Z1818⟩,⟨(R u121 Z2958 121),(R (R Z7159 u101 101) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4851 u102 102) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5460 u102 102) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2125 121),Z6176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3420,(R Z7799 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u106 Z476 106),(R Z4973 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,(R (R Z5568 u93 93) u117 117),Z1331,Z1331⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6488 u116 116),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3644⟩,⟨⟨(R u46 Z656 46),Z5215,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1653 u95 95),(R Z5681 u109 109),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u126 Z2809 126),(R Z6833 u101 101),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z3995 u93 93)⟩,⟨⟨Z869,Z5349,Z869,Z869⟩,⟨Z1834,(R Z5821 u109 109),Z1834,Z1834⟩,⟨(R u121 Z3046 121),(R (R Z7288 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4742⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4880 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5490 u117 117),Z1124,Z1124⟩,⟨Z2233,Z6248,Z2233,Z2233⟩,Z3472⟩,⟨⟨(R Z518 u15 15),Z4995,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1391,Z5595,Z1391,Z1391⟩,⟨(R Z2556 u117 117),Z6628,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3725⟩,⟨⟨(R Z702 u110 110),(R Z5247 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5702 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6926 u101 101),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u84 Z906 84),(R Z5382 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1877,Z5850,Z1877,Z1877⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z7508 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R Z4785 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4813 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R (R Z5423 u93 93) u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),(R Z6016 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R Z7639 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),Z4935,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,(R Z5523 u93 93),Z1206,Z1206⟩,⟨(R u46 Z2304 46),Z6340,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3548⟩,⟨⟨Z561,(R Z5029 u109 109),Z561,Z561⟩,⟨Z1443,Z5632,Z1443,Z1443⟩,⟨Z2632,Z6732,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R Z782 u15 15),Z5295,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1787,(R Z5738 u102 102),Z1787,Z1787⟩,⟨(R Z2929 u116 116),(R Z7036 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4834 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R Z5443 u102 102),Z1038,Z1038⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6100,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3375,(R (R Z7746 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R Z4958 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5552 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2423 u15 15),(R Z6428 u101 101),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3613⟩,⟨⟨(R Z598 u108 108),(R Z5051 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u31 Z1564 31),(R Z5658 u102 102),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2671,(R Z6783 u28 28),Z2671,Z2671⟩,Z3864⟩,⟨⟨(R u1 Z817 1),(R Z5334 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5799,Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z7184 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z4855 u102 102) u117 117),Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z5475,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6192,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3427,(R Z7825 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u106 Z481 106),Z4979,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1339 u122 122),(R Z5574 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6508,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3651⟩,⟨⟨(R u46 Z665 46),(R Z5223 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1657 u95 95),(R Z5685 u109 109),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2825,(R (R Z6846 u28 28) u116 116),Z2825,Z2825⟩,Z4039⟩,⟨⟨(R Z887 u20 20),Z5356,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,(R Z5826 u109 109),Z1838,Z1838⟩,⟨(R u121 Z3059 121),(R (R Z7356 u28 28) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4746⟩⟩,⟨⟨⟨Z267,(R Z4885 u117 117),Z267,Z267⟩,⟨Z1128,Z5496,Z1128,Z1128⟩,⟨(R Z2239 u108 108),Z6268,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3498⟩,⟨⟨(R u79 Z525 79),Z4999,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1422 84),(R Z5602 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6648 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5254 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1734 u42 42),(R Z5719 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2878,(R Z6961 u28 28),Z2878,Z2878⟩,Z4265⟩,⟨⟨Z910,(R Z5390 u109 109),Z910,Z910⟩,⟨Z1893,(R Z5864 u117 117),Z1893,Z1893⟩,⟨(R u126 Z3201 126),(R Z7528 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),Z5397,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5964,Z1928,Z1928⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7572 u101 101),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4894 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5509 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2249,Z6292,Z2249,Z2249⟩,Z3519⟩,⟨⟨(R u79 Z538 79),(R Z5006 u102 102),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1427,(R Z5617 u109 109),Z1427,Z1427⟩,⟨Z2605,(R (R Z6668 u101 101) u116 116),Z2605,Z2605⟩,Z3763⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z5263 u102 102),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u106 Z1746 106),(R (R Z5725 u102 102) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6988 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4819 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R Z5428 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨Z3335,(R Z7661 u101 101),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),Z4943,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),(R Z5529 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6360,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3568⟩,⟨⟨(R Z572 u28 28),(R Z5034 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1541 126),(R Z5639 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2657,Z6745,Z2657,Z2657⟩,Z3832⟩,⟨⟨(R u79 Z788 79),Z5315,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1799,(R Z5744 u102 102),Z1799,Z1799⟩,⟨(R u57 Z2946 57),(R Z7064 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4479⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5450 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2097 57),Z6120,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,(R (R Z7758 u28 28) u101 101),Z3385,Z3385⟩⟩,⟨⟨Z443,Z4963,Z443,Z443⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5559 u93 93) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2459,Z6448,Z2459,Z2459⟩,Z3629⟩,⟨⟨(R Z621 u15 15),Z5203,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1606,Z5673,Z1606,Z1606⟩,⟨Z2680,Z6818,Z2680,Z2680⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R Z5341 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5807 u117 117),Z1827,Z1827⟩,⟨(R u57 Z3020 57),(R Z7232 u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4870,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1108,(R Z5482 u109 109),Z1108,Z1108⟩,⟨Z2198,(R Z6220 u108 108),Z2198,Z2198⟩,⟨Z3443,(R Z7848 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u106 Z486 106),Z4985,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u31 Z1358 31),(R (R Z5582 u93 93) u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u57 Z2518 57),(R Z6544 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩,⟨⟨Z683,(R (R Z5231 u93 93) u117 117),Z683,Z683⟩,⟨(R u1 Z1668 1),Z5691,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2830 63),Z6864,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4191⟩,⟨⟨Z897,(R Z5364 u102 102),Z897,Z897⟩,⟨Z1857,Z5838,Z1857,Z1857⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7413 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4804,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),Z5405,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,Z5980,Z1937,Z1937⟩,⟨(R u126 Z3304 126),(R (R Z7591 u28 28) u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4924,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5514 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2259,Z6308,Z2259,Z2259⟩,Z3528⟩,⟨⟨Z548,(R Z5010 u102 102),Z548,Z548⟩,⟨(R u84 Z1431 84),(R Z5621 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2611 u122 122),Z6688,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3783⟩,⟨⟨Z771,Z5282,Z771,Z771⟩,⟨(R u106 Z1758 106),(R (R Z5729 u102 102) u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2914,(R Z6996 u28 28),Z2914,Z2914⟩,(R (R Z4377 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5435 u109 109),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨Z3352,(R (R Z7683 u108 108) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),Z4947,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5535 u93 93) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6392,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3589⟩,⟨⟨Z580,Z5039,Z580,Z580⟩,⟨(R u126 Z1546 126),Z5644,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2662 u116 116),Z6753,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854⟩,⟨⟨Z796,Z5321,Z796,Z796⟩,⟨(R Z1815 u67 67),(R Z5789 u109 109),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2955 121),(R Z7112 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4846,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5457 u102 102),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6160,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3413,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u106 Z470 106),(R Z4970 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1317,(R (R Z5563 u93 93) u109 109),Z1317,Z1317⟩,⟨Z2488,(R Z6472 u101 101),Z2488,Z2488⟩,Z3637⟩,⟨⟨Z652,(R Z5211 u102 102),Z652,Z652⟩,⟨Z1644,Z5677,Z1644,Z1644⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6825 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3983⟩,⟨⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5818 u109 109),Z1831,Z1831⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7253 u28 28) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4738⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4876 u109 109),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1118,(R Z5486 u109 109),Z1118,Z1118⟩,⟨Z2213,Z6236,Z2213,Z2213⟩,Z3469⟩,⟨⟨(R Z514 u15 15),(R Z4991 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1388 u95 95),Z5592,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2542 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z695,(R Z5239 u109 109),Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z5698 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2838,(R Z6876 u116 116),Z2838,Z2838⟩,(R Z4209 u102 102)⟩,⟨⟨(R u84 Z903 84),(R Z5368 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1873,(R Z5843 u117 117),Z1873,Z1873⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7451 u28 28) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4808,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5419 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1984 7),Z6004,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R (R Z7595 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4929 u109 109),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1202,(R Z5518 u93 93),Z1202,Z1202⟩,⟨(R Z2263 u42 42),(R Z6328 u101 101),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3545⟩,⟨⟨Z555,Z5024,Z555,Z555⟩,⟨(R u84 Z1435 84),(R (R Z5628 u109 109) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2620,Z6708,Z2620,Z2620⟩,Z3803⟩,⟨⟨(R Z779 u15 15),(R Z5290 u109 109),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1770,(R (R Z5734 u102 102) u117 117),Z1770,Z1770⟩,⟨(R Z2926 u116 116),(R Z7018 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5439 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2073,Z6076,Z2073,Z2073⟩,⟨Z3359,(R (R Z7728 u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),Z4954,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R (R Z5539 u93 93) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u63 Z2407 63),Z6408,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3595⟩,⟨⟨(R Z594 u108 108),Z5044,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5655 u102 102) u109 109),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2667,Z6768,Z2667,Z2667⟩,Z3861⟩,⟨⟨(R Z810 u72 72),(R Z5328 u93 93),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1819,(R Z5794 u109 109),Z1819,Z1819⟩,⟨(R u121 Z2959 121),(R (R Z7161 u101 101) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4852 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5461 u102 102),Z1082,Z1082⟩,⟨(R u106 Z2171 106),Z6180,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3422,(R Z7801 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z477,(R Z4974 u93 93),Z477,Z477⟩,⟨(R Z1336 u122 122),(R Z5569 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6492,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3645⟩,⟨⟨Z657,(R Z5218 u117 117),Z657,Z657⟩,⟨(R Z1654 u95 95),(R Z5682 u109 109),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u126 Z2813 126),(R Z6835 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3999⟩,⟨⟨Z873,(R Z5352 u102 102),Z873,Z873⟩,⟨Z1835,(R Z5823 u109 109),Z1835,Z1835⟩,⟨(R u121 Z3047 121),(R Z7301 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4743 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4881 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,Z5491,Z1125,Z1125⟩,⟨(R Z2236 u108 108),Z6252,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3473⟩,⟨⟨(R Z519 u15 15),Z4996,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1392 u95 95),(R Z5599 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2560,(R Z6632 u101 101),Z2560,Z2560⟩,Z3727⟩,⟨⟨(R Z703 u110 110),Z5249,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6940 u101 101),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4255⟩,⟨⟨Z907,Z5383,Z907,Z907⟩,⟨Z1879,Z5854,Z1879,Z1879⟩,⟨(R u126 Z3195 126),(R Z7510 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4814 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R Z5424 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,(R Z7641 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z338 7),Z4937,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R Z5525 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,(R Z6344 u116 116),Z2310,Z2310⟩,Z3550⟩,⟨⟨Z564,(R Z5030 u109 109),Z564,Z564⟩,⟨(R u31 Z1458 31),Z5633,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2634,(R Z6738 u28 28),Z2634,Z2634⟩,Z3827⟩,⟨⟨(R Z783 u15 15),(R Z5299 u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1788,(R (R Z5739 u102 102) u117 117),Z1788,Z1788⟩,⟨(R Z2930 u116 116),(R Z7043 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5445,Z1044,Z1044⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6104,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3376,(R (R Z7750 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),Z4959,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5553 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u79 Z2434 79),Z6432,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3616⟩,⟨⟨Z599,(R Z5194 u93 93),Z599,Z599⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5659 u102 102) u117 117),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2672,(R Z6789 u108 108),Z2672,Z2672⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5335 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5800,Z1823,Z1823⟩,⟨(R u121 Z2963 121),(R Z7192 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4856 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1103,Z5476,Z1103,Z1103⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6196 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3428,(R (R Z7828 u108 108) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u106 Z482 106),(R Z4980 u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1340 u122 122),(R Z5575 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2507,(R Z6512 u101 101),Z2507,Z2507⟩,Z3656⟩,⟨⟨(R u46 Z667 46),(R (R Z5224 u93 93) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1658,Z5687,Z1658,Z1658⟩,⟨Z2826,(R Z6847 u28 28),Z2826,Z2826⟩,(R Z4067 u93 93)⟩,⟨⟨(R u84 Z891 84),Z5357,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1839,(R (R Z5828 u109 109) u117 117),Z1839,Z1839⟩,⟨(R u121 Z3060 121),(R (R Z7358 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z268,Z4886,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5499 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2240 u108 108),(R Z6272 u101 101),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3500⟩,⟨⟨(R u79 Z526 79),Z5000,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1423,(R Z5603 u102 102),Z1423,Z1423⟩,⟨(R (R Z2582 u54 54) u58 58),Z6652,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3742⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5259 u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1736 u42 42),(R Z5720 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2884,(R Z6976 u101 101),Z2884,Z2884⟩,Z4267⟩,⟨⟨Z915,(R Z5391 u109 109),Z915,Z915⟩,⟨Z1894,Z5866,Z1894,Z1894⟩,⟨(R u126 Z3203 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4791 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4799 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),Z5398,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u46 Z1929 46),Z5968,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3301 126),(R Z7578 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4895,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5510 u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6296,Z2250,Z2250⟩,Z3521⟩,⟨⟨(R Z543 u67 67),(R Z5007 u102 102),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1428 84),Z5618,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6672 u101 101),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3776⟩,⟨⟨Z758,(R Z5265 u102 102),Z758,Z758⟩,⟨(R u106 Z1752 106),(R (R Z5726 u102 102) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6990 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4821 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1010 84),(R Z5429 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2041,Z6040,Z2041,Z2041⟩,⟨Z3337,(R Z7671 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R Z4944 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5530 u93 93),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6364 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3570⟩,⟨⟨Z574,Z5036,Z574,Z574⟩,⟨(R u126 Z1542 126),Z5640,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2658,Z6748,Z2658,Z2658⟩,Z3833⟩,⟨⟨(R u79 Z790 79),(R Z5316 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1805,(R Z5745 u102 102),Z1805,Z1805⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4521 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4843,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5451,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2099 57),Z6124,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3386,(R (R Z7761 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z446,(R Z4966 u93 93),Z446,Z446⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5560 u93 93) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2461,Z6452,Z2461,Z2461⟩,Z3632⟩,⟨⟨(R Z623 u15 15),(R Z5208 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u31 Z1614 31),Z5674,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2683,(R Z6819 u28 28),Z2683,Z2683⟩,Z3882⟩,⟨⟨(R u65 Z847 65),Z5343,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z5808,Z1828,Z1828⟩,⟨(R u57 Z3021 57),(R Z7234 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4734⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4872 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1112,(R Z5483 u109 109),Z1112,Z1112⟩,⟨Z2207,Z6224,Z2207,Z2207⟩,⟨Z3445,(R (R Z7849 u108 108) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z487,Z4986,Z487,Z487⟩,⟨(R u31 Z1360 31),(R Z5587 u102 102),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u57 Z2524 57),(R (R Z6548 u28 28) u101 101),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3690⟩,⟨⟨Z684,(R Z5232 u93 93),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5693,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2833 63),(R Z6865 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4195⟩,⟨⟨Z899,(R (R Z5365 u102 102) u109 109),Z899,Z899⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5839 u117 117),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7419 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4773 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4805 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),Z5409,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u46 Z1939 46),Z5984,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3305 126),(R Z7592 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4925,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5515 u93 93),Z1182,Z1182⟩,⟨Z2260,(R Z6312 u28 28),Z2260,Z2260⟩,Z3530⟩,⟨⟨Z550,(R Z5021 u109 109),Z550,Z550⟩,⟨Z1432,Z5622,Z1432,Z1432⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6692 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3784⟩,⟨⟨Z774,(R Z5285 u109 109),Z774,Z774⟩,⟨(R Z1761 u102 102),(R (R Z5730 u102 102) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2920,(R (R Z6997 u28 28) u108 108),Z2920,Z2920⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4827 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5436,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2052,Z6056,Z2052,Z2052⟩,⟨Z3353,(R Z7687 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),Z4949,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R (R Z5536 u93 93) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z6396 u116 116),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z583,Z5040,Z583,Z583⟩,⟨(R Z1547 u93 93),(R Z5647 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2663 u116 116),(R Z6754 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3858⟩,⟨⟨Z797,(R Z5323 u117 117),Z797,Z797⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5790 u109 109),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2956 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5458 u102 102),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6168,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3415,(R (R Z7765 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z472,(R (R Z4971 u93 93) u109 109),Z472,Z472⟩,⟨Z1322,(R (R Z5564 u93 93) u109 109),Z1322,Z1322⟩,⟨Z2489,Z6476,Z2489,Z2489⟩,Z3641⟩,⟨⟨Z653,Z5213,Z653,Z653⟩,⟨Z1649,Z5678,Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6827 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3985⟩,⟨⟨Z859,Z5347,Z859,Z859⟩,⟨Z1832,(R (R Z5819 u109 109) u117 117),Z1832,Z1832⟩,⟨(R u57 Z3032 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4739⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4877 u109 109),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1121,Z5488,Z1121,Z1121⟩,⟨Z2214,Z6240,Z2214,Z2214⟩,Z3470⟩,⟨⟨(R Z515 u15 15),Z4993,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1389 u95 95),Z5593,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2547 121),(R Z6568 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3703⟩,⟨⟨(R Z700 u110 110),Z5242,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z5699,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2839 63),(R (R Z6879 u108 108) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u84 Z904 84),(R (R Z5369 u102 102) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1874,Z5844,Z1874,Z1874⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7484 u108 108) u116 116),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4809 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R (R Z5420 u93 93) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),(R Z6008 u101 101),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z335 7),(R Z4933 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),(R Z5519 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2264 u42 42),Z6332,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3546⟩,⟨⟨Z557,(R Z5025 u117 117),Z557,Z557⟩,⟨(R u84 Z1437 84),(R Z5629 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2623,(R Z6712 u116 116),Z2623,Z2623⟩,Z3805⟩,⟨⟨(R Z780 u15 15),Z5293,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1773,(R Z5735 u102 102),Z1773,Z1773⟩,⟨(R Z2927 u116 116),(R Z7020 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5440,Z1023,Z1023⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6080 u101 101),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z3372,(R (R Z7742 u28 28) u101 101),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R Z4955 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5540 u93 93) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2413 63),(R Z6412 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3609⟩,⟨⟨(R Z595 u108 108),(R Z5047 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u31 Z1558 31),(R Z5656 u102 102),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2668,(R Z6773 u101 101),Z2668,Z2668⟩,Z3862⟩,⟨⟨Z811,(R (R Z5329 u93 93) u102 102),Z811,Z811⟩,⟨Z1820,Z5796,Z1820,Z1820⟩,⟨(R u121 Z2960 121),(R (R Z7168 u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4589 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4853 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5473 u109 109),Z1088,Z1088⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6184,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3424,(R (R Z7813 u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z478,(R (R Z4975 u93 93) u117 117),Z478,Z478⟩,⟨(R Z1337 u122 122),(R Z5572 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6496 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3647⟩,⟨⟨(R u46 Z659 46),Z5219,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1655 u95 95),(R (R Z5683 u109 109) u117 117),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u126 Z2816 126),(R Z6841 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4017 u109 109)⟩,⟨⟨Z882,Z5354,Z882,Z882⟩,⟨Z1836,(R (R Z5824 u109 109) u117 117),Z1836,Z1836⟩,⟨(R u121 Z3048 121),(R Z7322 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4744⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,Z5494,Z1126,Z1126⟩,⟨(R Z2237 u108 108),(R Z6256 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3475⟩,⟨⟨Z522,Z4997,Z522,Z522⟩,⟨(R Z1393 u95 95),(R (R Z5600 u102 102) u109 109),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2564,Z6636,Z2564,Z2564⟩,Z3729⟩,⟨⟨(R Z704 u110 110),Z5251,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1718,(R (R Z5717 u102 102) u109 109),Z1718,Z1718⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6955 u108 108),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4259 u93 93)⟩,⟨⟨Z908,Z5384,Z908,Z908⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨(R u126 Z3197 126),(R Z7518 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4815 u93 93) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R Z5425 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),(R Z6024 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R (R Z7648 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z339 7),Z4939,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R Z5526 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),Z6348,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3563⟩,⟨⟨(R Z569 u28 28),(R Z5031 u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u31 Z1461 31),(R Z5634 u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨Z2635,Z6741,Z2635,Z2635⟩,Z3828⟩,⟨⟨Z784,(R Z5303 u117 117),Z784,Z784⟩,⟨Z1790,(R Z5740 u102 102),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R Z7049 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4457⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4838 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5446 u109 109),Z1046,Z1046⟩,⟨(R (R Z2081 u72 72) u103 103),Z6108,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3378,(R (R Z7752 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),Z4960,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5554 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6436 u108 108),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3617⟩,⟨⟨Z609,Z5196,Z609,Z609⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5660 u102 102),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2674,(R Z6802 u108 108),Z2674,Z2674⟩,Z3868⟩,⟨⟨(R u1 Z825 1),(R (R Z5336 u93 93) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1824,Z5802,Z1824,Z1824⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7198 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z4857 u102 102),Z163,Z163⟩,⟨Z1105,(R Z5477 u117 117),Z1105,Z1105⟩,⟨Z2189,Z6208,Z2189,Z2189⟩,⟨Z3430,(R Z7832 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z483,Z4982,Z483,Z483⟩,⟨Z1341,(R (R Z5577 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R Z673 u30 30),(R (R Z5227 u93 93) u109 109),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u63 Z2827 63),Z6856,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4071⟩,⟨⟨(R u84 Z892 84),Z5358,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1845,(R Z5829 u109 109),Z1845,Z1845⟩,⟨(R Z3069 u127 127),(R (R Z7360 u28 28) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4748⟩⟩,⟨⟨⟨Z269,Z4887,Z269,Z269⟩,⟨(R u7 Z1135 7),Z5500,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z6276,Z2241,Z2241⟩,Z3501⟩,⟨⟨Z529,(R Z5003 u102 102),Z529,Z529⟩,⟨Z1424,(R (R Z5604 u102 102) u117 117),Z1424,Z1424⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6656 u101 101),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3743⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5260 u102 102) u109 109),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1738 u42 42),(R (R Z5721 u102 102) u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2885,(R Z6978 u108 108),Z2885,Z2885⟩,(R Z4269 u102 102)⟩,⟨⟨Z917,(R (R Z5393 u109 109) u117 117),Z917,Z917⟩,⟨Z1897,(R Z5869 u117 117),Z1897,Z1897⟩,⟨(R u126 Z3208 126),(R (R Z7562 u108 108) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z5400,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z5972,Z1931,Z1931⟩,⟨(R u126 Z3302 126),(R Z7589 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4898 u117 117),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5512 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2251,Z6300,Z2251,Z2251⟩,Z3524⟩,⟨⟨Z546,(R (R Z5008 u102 102) u117 117),Z546,Z546⟩,⟨(R u84 Z1429 84),Z5619,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6680,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3778⟩,⟨⟨Z769,(R Z5266 u102 102),Z769,Z769⟩,⟨(R u106 Z1753 106),(R (R Z5727 u102 102) u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6993 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z35,(R (R Z4822 u93 93) u117 117),Z35,Z35⟩,⟨(R u84 Z1013 84),Z5431,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2042,Z6044,Z2042,Z2042⟩,⟨Z3341,(R (R Z7674 u101 101) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5533 u93 93) u102 102),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6376,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3572⟩,⟨⟨Z575,Z5037,Z575,Z575⟩,⟨(R u126 Z1544 126),Z5641,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2660 u116 116),Z6750,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3835⟩,⟨⟨(R u79 Z791 79),Z5318,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5747 u102 102) u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7078 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4523 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4844,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5455 u102 102),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2105 u42 42),Z6128,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z452,(R Z4967 u93 93),Z452,Z452⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5561 u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2463,(R Z6456 u28 28),Z2463,Z2463⟩,Z3633⟩,⟨⟨(R Z625 u15 15),Z5209,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5675,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6822,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5344 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R Z5811 u117 117),Z1829,Z1829⟩,⟨(R u57 Z3022 57),Z7241,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4735⟩⟩,⟨⟨⟨Z182,Z4873,Z182,Z182⟩,⟨Z1114,(R (R Z5484 u109 109) u117 117),Z1114,Z1114⟩,⟨Z2210,(R Z6228 u116 116),Z2210,Z2210⟩,⟨Z3447,(R (R Z7851 u108 108) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z493,(R Z4987 u117 117),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5589,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6552 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨Z686,(R Z5236 u102 102),Z686,Z686⟩,⟨Z1680,Z5695,Z1680,Z1680⟩,⟨(R u63 Z2836 63),(R Z6867 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5366 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5840,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7428 u101 101),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),Z5415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1942 46),Z5988,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3306 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4926 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1197,(R Z5516 u93 93),Z1197,Z1197⟩,⟨Z2261,Z6320,Z2261,Z2261⟩,Z3531⟩,⟨⟨Z551,Z5022,Z551,Z551⟩,⟨Z1433,(R Z5625 u109 109),Z1433,Z1433⟩,⟨Z2613,(R Z6700 u108 108),Z2613,Z2613⟩,Z3789⟩,⟨⟨Z775,(R Z5286 u109 109),Z775,Z775⟩,⟨Z1765,(R Z5732 u102 102),Z1765,Z1765⟩,⟨Z2924,(R Z6998 u28 28),Z2924,Z2924⟩,(R (R Z4389 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5437,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2053,Z6060,Z2053,Z2053⟩,⟨Z3355,(R (R Z7693 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z396 1),(R Z4952 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1248 57),(R (R Z5537 u93 93) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,Z6400,Z2402,Z2402⟩,Z3593⟩,⟨⟨Z589,Z5042,Z589,Z589⟩,⟨(R u31 Z1554 31),(R Z5648 u117 117),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2664 u116 116),(R Z6760 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3859⟩,⟨⟨Z800,Z5324,Z800,Z800⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5792 u109 109) u117 117),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2957 121),(R Z7152 u101 101),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4539 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4850 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5459 u102 102),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3417,(R (R Z7768 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u106 Z473 106),(R Z4972 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1328,(R Z5566 u93 93),Z1328,Z1328⟩,⟨Z2500,Z6484,Z2500,Z2500⟩,Z3642⟩,⟨⟨Z654,(R Z5214 u109 109),Z654,Z654⟩,⟨Z1650,(R Z5680 u109 109),Z1650,Z1650⟩,⟨(R (R Z2744 u54 54) u61 61),Z6832,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3987⟩,⟨⟨Z864,(R Z5348 u117 117),Z864,Z864⟩,⟨Z1833,(R Z5820 u109 109),Z1833,Z1833⟩,⟨(R u57 Z3034 57),(R Z7283 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4879 u109 109) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5489,Z1123,Z1123⟩,⟨Z2232,Z6244,Z2232,Z2232⟩,Z3471⟩,⟨⟨(R Z516 u15 15),(R Z4994 u109 109),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1390 u95 95),(R Z5594 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R Z701 u110 110),(R Z5243 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),Z5700,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6883 u116 116),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4219⟩,⟨⟨(R u84 Z905 84),(R Z5370 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1876,(R Z5847 u117 117),Z1876,Z1876⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7491 u28 28),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z5422 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z6012,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R (R Z7628 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),Z4934,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R (R Z5521 u93 93) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2297 46),(R Z6336 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3547⟩,⟨⟨Z559,Z5026,Z559,Z559⟩,⟨(R u84 Z1438 84),(R Z5630 u109 109),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2629,Z6731,Z2629,Z2629⟩,Z3806⟩,⟨⟨(R Z781 u15 15),(R Z5294 u117 117),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1782,(R Z5736 u102 102),Z1782,Z1782⟩,⟨Z2928,(R (R Z7032 u108 108) u116 116),Z2928,Z2928⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z5441,Z1032,Z1032⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6092,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3373,(R Z7743 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),Z4957,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5551 u93 93) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2415 63),Z6424,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3610⟩,⟨⟨(R Z597 u108 108),Z5048,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5657 u102 102),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2669,(R Z6775 u108 108),Z2669,Z2669⟩,Z3863⟩,⟨⟨(R u1 Z814 1),(R Z5333 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z5798 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2961 121),(R Z7170 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4854 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5474,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6188,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3425,(R Z7823 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u106 Z479 106),(R Z4976 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1338 u122 122),(R (R Z5573 u93 93) u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2504 u110 110),Z6504,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3649⟩,⟨⟨Z663,(R Z5222 u93 93),Z663,Z663⟩,⟨(R Z1656 u95 95),(R Z5684 u109 109),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z6844 u28 28) u108 108),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4027⟩,⟨⟨Z884,(R Z5355 u109 109),Z884,Z884⟩,⟨Z1837,(R Z5825 u109 109),Z1837,Z1837⟩,⟨(R u121 Z3058 121),(R Z7337 u101 101),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4745⟩⟩,⟨⟨⟨Z247,Z4884,Z247,Z247⟩,⟨Z1127,(R Z5495 u117 117),Z1127,Z1127⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3491⟩,⟨⟨Z523,(R Z4998 u117 117),Z523,Z523⟩,⟨Z1421,(R Z5601 u102 102),Z1421,Z1421⟩,⟨Z2576,Z6644,Z2576,Z2576⟩,Z3732⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5253,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1724,(R Z5718 u102 102),Z1724,Z1724⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6957 u116 116),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4263⟩,⟨⟨Z909,Z5387,Z909,Z909⟩,⟨Z1888,Z5860,Z1888,Z1888⟩,⟨(R u126 Z3199 126),(R Z7520 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4788 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4817 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z5426 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R Z7649 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),Z4940,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R Z5527 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6352,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3564⟩,⟨⟨(R Z570 u28 28),(R (R Z5032 u109 109) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5635,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2637,(R Z6742 u101 101),Z2637,Z2637⟩,Z3829⟩,⟨⟨(R u79 Z785 79),(R Z5307 u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1791,(R Z5741 u102 102),Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z7061,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4459⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,Z5447,Z1047,Z1047⟩,⟨Z2083,Z6112,Z2083,Z2083⟩,⟨Z3382,(R Z7753 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z436,Z4961,Z436,Z436⟩,⟨(R Z1282 u93 93),(R (R Z5555 u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,Z3619⟩,⟨⟨Z618,(R Z5197 u102 102),Z618,Z618⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5661 u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2677,Z6807,Z2677,Z2677⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5337 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R Z5803 u117 117),Z1825,Z1825⟩,⟨Z3018,(R Z7211 u108 108),Z3018,Z3018⟩,(R Z4637 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4868 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨Z2194,(R Z6212 u101 101),Z2194,Z2194⟩,⟨Z3437,(R Z7843 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u106 Z484 106),(R Z4983 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u31 Z1353 31),(R Z5578 u93 93),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u57 Z2512 57),(R Z6528 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨Z679,(R Z5228 u93 93),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5689 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2828,(R Z6859 u108 108),Z2828,Z2828⟩,Z4109⟩,⟨⟨(R u84 Z894 84),Z5360,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1848,(R Z5830 u109 109),Z1848,Z1848⟩,⟨Z3071,(R Z7379 u108 108),Z3071,Z3071⟩,Z4749⟩⟩,⟨⟨⟨Z270,(R Z4890 u117 117),Z270,Z270⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5503 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2247,Z6284,Z2247,Z2247⟩,Z3503⟩,⟨⟨(R u79 Z531 79),(R (R Z5004 u102 102) u109 109),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1425 84),(R Z5605 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6660 u101 101) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3752⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5261 u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u106 Z1740 106),(R Z5722 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2888,(R Z6980 u116 116),Z2888,Z2888⟩,(R Z4271 u102 102)⟩,⟨⟨Z935,(R Z5394 u109 109),Z935,Z935⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7566 u116 116),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29797 ok29797)
