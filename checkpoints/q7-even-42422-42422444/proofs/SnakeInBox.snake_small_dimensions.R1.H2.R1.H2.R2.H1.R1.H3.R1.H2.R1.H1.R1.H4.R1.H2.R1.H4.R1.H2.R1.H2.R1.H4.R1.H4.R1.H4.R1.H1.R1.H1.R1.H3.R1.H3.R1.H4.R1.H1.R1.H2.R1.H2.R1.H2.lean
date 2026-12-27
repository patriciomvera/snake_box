import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s23332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981870486713761816) (lf 57349) (lf 57349)) (node (lf 1368229) (lf 864790088797077556) (lf 1368229) (lf 1368229)) (node (lf 1080987069898670224) (lf 136347898544204) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3211535)) (node (node (lf 647179) (lf 136347495530520) (lf 647179) (lf 647179)) (node (lf 132503030849709) (lf 1035927976698921014) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265145767599913156766) (lf 6272613637970259607564) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3293511)) (node (node (lf 84023517546408279781031942) (lf 864776895462899740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 125351037075514) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1071983720075411622) (lf 828753600967917590) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064886702104)) (node (node (lf 35736342732825) (lf 8855256905078282829868) (lf 35736342732825) (lf 35736342732825)) (node (lf 118211393151171) (lf 8855464081656258527296) (lf 118211393151171) (lf 118211393151171)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091)) (lf 5100748811))) (node (node (node (lf 1335435) (lf 864790088797028376) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 8855301945472603127860) (lf 11745452195) (lf 11745452195)) (node (lf 1613973) (lf 1117010363788755030) (lf 1613973) (lf 1613973)) (lf 3277083)) (node (node (lf 5435957261) (lf 126452293746712) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1116992771199664182) (lf 3959857203) (lf 3959857203)) (node (lf 17248821409) (lf 765688909446594572) (lf 17248821409) (lf 17248821409)) (lf 3490135)) (node (node (lf 87421711769747) (lf 85770363273244) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959873567) (lf 1026943867054456890) (lf 3959873567) (lf 3959873567)) (node (lf 15906463915) (lf 6493992588950267789338) (lf 15906463915) (lf 15906463915)) (lf 1026906486276390940)) (node (node (lf 1008894837821505680) (lf 8043645201829859950636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175202411205714526218) (lf 1008923970718318664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523800663) (lf 101166479114282) (lf 8523800663) (lf 8523800663)) (lf 105562445021248))) (node (node (node (lf 10000375941) (lf 105557411708952) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1116991671688069172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16644833494) (lf 9150621011627589025888) (lf 16644833494) (lf 16644833494)) (lf 3309867)) (node (node (lf 1812127763) (lf 810733698726395932) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 9150566945342316298294) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 8781587004781436207116) (lf 1876069) (lf 1876069)) (lf 3424615)) (node (node (lf 10477894764999764770828) (lf 9150566931048665137180) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027619828400288) (lf 1008911876090298432) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1957999) (lf 828753601639006240) (lf 1957999) (lf 1957999)) (lf 94566456066055)) (node (node (lf 15235113123) (lf 1026915279751970860) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 1117018059967332424) (lf 5302214727) (lf 5302214727)) (node (lf 17249018041) (lf 999913478834339920) (lf 17249018041) (lf 17249018041)) (lf 123154631229516))) (node (node (node (lf 1155211) (lf 1080969471201902616) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8486529193584326639668) (lf 11879702699) (lf 11879702699)) (node (lf 630813) (lf 6051198665889813790732) (lf 630813) (lf 630813)) (lf 3473723)) (node (node (lf 83417800140907063963435012) (lf 8264961085922410414108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107986675685277862) (lf 1026926274868150330) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 61029942616103) (lf 882806691967041556) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 270367) (lf 7084360466799689891884) (lf 270367) (lf 270367)) (node (lf 8338874188302428700867) (lf 8412679173491640680512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856913457) (lf 891800694129475616) (lf 62129856913457) (lf 62129856913457)) (lf 100059450884107)) (node (node (lf 15369281669) (lf 8855464070661142249516) (lf 15369281669) (lf 15369281669)) (node (lf 62127843434573) (lf 1117012562409111628) (lf 62127843434573) (lf 62127843434573)) (lf 3195139) (lf 1035951066443415563)))) (node (node (node (node (lf 155659) (lf 1080949679992307736) (lf 155659) (lf 155659)) (node (lf 12416589989) (lf 1008905279020417076) (lf 12416589989) (lf 12416589989)) (node (lf 5839151171) (lf 8855419057754612645974) (lf 5839151171) (lf 5839151171)) (lf 3326223)) (node (node (lf 1433745) (lf 1035945568885194776) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 1004422578034032798) (lf 8781370831999322030092) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457353)) (node (node (lf 117658348609682) (lf 8412580074508629049372) (lf 117658348609682) (lf 117658348609682)) (node (lf 12685058221) (lf 8456339514) (lf 12685058221) (lf 12685058221)) (node (lf 62129454243941) (lf 936849887629803542) (lf 62129454243941) (lf 62129454243941)) (lf 125353654517784)) (node (node (lf 53330676293657) (lf 94563100737580) (lf 53330676293657) (lf 53330676293657)) (node (lf 126458200121538) (lf 1035933475868033088) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023651) (lf 936849888703545382) (lf 2023651) (lf 2023651)) (lf 125351036928011))) (node (node (node (lf 1597603) (lf 1026919677798285336) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 1008905279020531764) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672326) (lf 9150593986731289870426) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211553)) (node (node (lf 1187981) (lf 774704901707366428) (lf 1187981) (lf 1187981)) (node (lf 12282405043) (lf 1026920777310109750) (lf 12282405043) (lf 12282405043)) (node (lf 6778806339) (lf 8781442889593360089100) (lf 6778806339) (lf 6778806339)) (lf 3277151)) (node (node (lf 711654513434574986) (lf 1035913683047907356) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8523276335) (lf 123153758814266) (lf 8523276335) (lf 8523276335)) (node (lf 15235375275) (lf 828755800259641370) (lf 15235375275) (lf 15235375275)) (lf 85771236130844)) (node (node (lf 2617548835) (lf 8855301941074556616748) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 117656200593480) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 101166881767472) (lf 16712130743) (lf 16712130743)) (lf 1035933474257108999))) (node (node (node (lf 13221666949) (lf 119852807700504) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 8486466143189543338036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066955) (lf 1117015861346893920) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 14161191059) (lf 7896017197248293535772) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 9150593966940080570422) (lf 101716973625493) (lf 101716973625493)) (node (lf 1603338648727339044) (lf 828744804740546580) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3285391)) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1116998268757803072) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574767) (lf 7305703374689027883040) (lf 69826572574767) (lf 69826572574767)) (lf 98959939239947)) (node (node (lf 29140078338053) (lf 94566456328236) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449862223) (lf 126452293746760) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 1071978769453793374) (lf 1941693) (lf 1941693)) (lf 136347495530507))) (node (node (node (lf 42334217805837) (lf 123151745351704) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 8855473082258443518004) (lf 16040452263) (lf 16040452263)) (node (lf 69825498701915) (lf 6272568601973985820684) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 10537312403) (lf 864776894657544220) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 105561572507706) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 108203214782563847118798886) (lf 101165002719252) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506553)) (node (node (lf 6375596059) (lf 8264952087519248678956) (lf 6375596059) (lf 6375596059)) (node (lf 11953832472922519257092) (lf 963875881829974080) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1657386792662138928) (lf 6272640672762163413028) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 100064886882358)) (node (node (lf 10846928735012479320070) (lf 1035922480751755308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192781) (lf 1080987063388209228) (lf 62128917192781) (lf 62128917192781)) (lf 3318163) (lf 1117018059967332363)))) (node (node (node (node (lf 548883) (lf 94561892663320) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 98964502691892) (lf 101166882275492) (lf 101166882275492)) (node (lf 1728659) (lf 8855446079352376918102) (lf 1728659) (lf 1728659)) (lf 3211543)) (node (node (lf 1695883) (lf 1026943867054456856) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 8486367065097252634678) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332689952801) (lf 7305658327697637818380) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 1261025489527685140) (lf 864776898818342940) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362559543) (lf 1117010363385823290) (lf 4362559543) (lf 4362559543)) (node (lf 62129454243913) (lf 891795196571336726) (lf 62129454243913) (lf 62129454243913)) (lf 819740903416971292)) (node (node (lf 106113677910173) (lf 1026915279751823404) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 119852807848008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859763) (lf 8191246172719034187814) (lf 1859763) (lf 1859763)) (lf 131950724382778))) (node (node (node (lf 2483134469) (lf 100059450884120) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 1116991671688036404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14967038151) (lf 1026940570264436826) (lf 14967038151) (lf 14967038151)) (lf 3211559)) (node (node (lf 1319057) (lf 7895981168451274506268) (lf 1319057) (lf 1319057)) (node (lf 12282388627) (lf 100064014467126) (lf 12282388627) (lf 12282388627)) (node (lf 1876195) (lf 936849886958714892) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 8043744272225569259548) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362477601) (lf 125352782102586) (lf 4362477601) (lf 4362477601)) (node (lf 129757540335786) (lf 909828290133966874) (lf 129757540335786) (lf 129757540335786)) (lf 819749699509993516)) (node (node (lf 11208532131) (lf 1008900880974020652) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 119855223881800) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117028512710705334) (lf 999906881764573252) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1116998270033264704))) (node (node (node (lf 581639) (lf 131948912001048) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 8412697181293080428596) (lf 3288719399) (lf 3288719399)) (node (lf 122060489244826) (lf 9150666049822886068324) (lf 122060489244826) (lf 122060489244826)) (lf 3391797)) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 1035927978309894198) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 130307497435301) (lf 6051252713483388846100) (lf 130307497435301) (lf 130307497435301)) (lf 3441009)) (node (node (lf 720662262378037388) (lf 8855464061865049227292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 1008911876090331200) (lf 13624713411) (lf 13624713411)) (node (lf 16175194343) (lf 8781442900588476366880) (lf 16175194343) (lf 16175194343)) (lf 98961147199499)) (node (node (lf 12148056227) (lf 8412697176895033917484) (lf 12148056227) (lf 12148056227)) (node (lf 16040730831) (lf 1008923970718318668) (lf 16040730831) (lf 16040730831)) (node (lf 17249018097) (lf 8191264204709729747014) (lf 17249018097) (lf 17249018097)) (lf 117656200593419))) (node (node (node (lf 81000834017453136398098442) (lf 136347495497752) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 1080962875072053300) (lf 62126769446959) (lf 62126769446959)) (node (lf 69825364451415) (lf 6125012663782550487052) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 12147990677) (lf 981870486714007580) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 125351037042746) (lf 12953526455) (lf 12953526455)) (node (lf 131407143526567) (lf 6272586621870053474326) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 10805829787) (lf 9150395803058917769260) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 8855419045659984740416) (lf 15369543813) (lf 15369543813)) (node (lf 1153054011731837136) (lf 891813892295540772) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1035927976698888203)) (node (node (lf 15503515811) (lf 819754092120686644) (lf 15503515811) (lf 15503515811)) (node (lf 101553901350691461298487312) (lf 1080989262411497548) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3383707) (lf 126452293746699)))) (node (node (node (node (lf 1204357) (lf 1080958476085461016) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 8043645206227906461748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 1026938371241181270) (lf 14698569923) (lf 14698569923)) (lf 3408153)) (node (node (lf 927837191354318986) (lf 123153758814232) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 132504104607889) (lf 100060658991158) (lf 132504104607889) (lf 132504104607889)) (node (lf 17248821471) (lf 6494019602851450667020) (lf 17248821471) (lf 17248821471)) (lf 3260753)) (node (node (lf 50031738724379) (lf 1008892084880998428) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362526767) (lf 1035947767908483130) (lf 4362526767) (lf 4362526767)) (node (lf 66527500738633) (lf 6272613645666841002010) (lf 66527500738633) (lf 66527500738633)) (lf 85771235721244)) (node (node (lf 123705863938193) (lf 94566456180780) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477237857281687620) (lf 131948912148552) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8121147495) (lf 792726999885283370) (lf 8121147495) (lf 8121147495)) (lf 105557948629003))) (node (node (node (lf 1155205) (lf 1026920777309929496) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 1008905279020564532) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798001593970114710) (lf 8486529217773582450784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 14027071633) (lf 8486276978811053899804) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856932) (lf 8265123229802647207990) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363)) (lf 3457381)) (node (node (lf 15944730714125) (lf 8265123215508996046876) (lf 15944730714125) (lf 15944730714125)) (node (lf 869298094524989600) (lf 1117024657037197370) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1941677) (lf 8191291202118238208026) (lf 1941677) (lf 1941677)) (lf 94563100622859)) (node (node (lf 11476983971) (lf 94566456295468) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 1117015860944044104) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 999907981276201030) (lf 25233924214) (lf 25233924214)) (lf 9329164360))) (node (node (node (lf 106507) (lf 105558217064472) (lf 106507) (lf 106507)) (node (lf 385067) (lf 8486511179185817124916) (lf 385067) (lf 385067)) (node (lf 745549) (lf 1080990362862747750) (lf 745549) (lf 745549)) (lf 3522869)) (node (node (lf 29138736029715) (lf 7084369465202851627036) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691307031) (lf 105558217064506) (lf 3691307031) (lf 3691307031)) (node (lf 1062975421309026468) (lf 6272640663966070390804) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359091)) (node (node (lf 846764701413179532) (lf 1035913684658733084) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161600707) (lf 1116998268757835840) (lf 14161600707) (lf 14161600707)) (node (lf 16040911023) (lf 936849888300892192) (lf 16040911023) (lf 16040911023)) (lf 1026919677798285323)) (node (node (lf 11611185285) (lf 8855446056262632734764) (lf 11611185285) (lf 11611185285)) (node (lf 14966972615) (lf 1008926169741606988) (lf 14966972615) (lf 14966972615)) (node (lf 17248952513) (lf 8191291228506517274698) (lf 17248952513) (lf 17248952513)) (lf 1080983764853276683))) (node (node (node (lf 702640716170477700) (lf 123151745384472) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215908654132681342992) (lf 963870381587251254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123710025195679) (lf 7674539165976971395084) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 47830836387863) (lf 1080949679992553500) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 8456306746) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 6493974572352735019030) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 14966579355) (lf 819749695013699628) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 8855446067257749012544) (lf 56630687883331) (lf 56630687883331)) (node (lf 1153054011731607728) (lf 936838889426518052) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 100064014286859)) (node (node (lf 127005875298467) (lf 8043600170231632674868) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430990) (lf 1117019159478976588) (lf 131956429430990) (lf 131956429430990)) (lf 3260685) (lf 774704900767711256))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637976) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 98960878813236) (lf 12416589991) (lf 12416589991)) (node (lf 131956429430928) (lf 8265123247394833252438) (lf 131956429430928) (lf 131956429430928)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 8456339480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 1116992771199549494) (lf 12953460911) (lf 12953460911)) (node (lf 1008928926708973726) (lf 828750301761896460) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342663)) (node (node (lf 118209782145171) (lf 7896071240443822080028) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 126450682921018) (lf 12953559221) (lf 12953559221)) (node (lf 1108012517094375590) (lf 6494019608349008805910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3892510731)) (node (node (lf 53328528777241) (lf 819749698637578284) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 9150611986836148224064) (lf 127008023044291) (lf 127008023044291)) (node (lf 811059) (lf 882806693175001126) (lf 811059) (lf 811059)) (lf 117653516009483))) (node (node (node (lf 1597579) (lf 98960878764056) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 9150449850652492824628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14094467220) (lf 8412724223781565628506) (lf 14094467220) (lf 14094467220)) (lf 3293467)) (node (node (lf 3288604689) (lf 136347898544152) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 100064014434358) (lf 3557187619) (lf 3557187619)) (node (lf 1153045214564843680) (lf 828759097855049740) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178845)) (node (node (lf 120407194837147) (lf 981870486714155036) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523309111) (lf 1035951066443415610) (lf 8523309111) (lf 8523309111)) (node (lf 16040878283) (lf 6272640667264605274138) (lf 16040878283) (lf 16040878283)) (lf 1035913683047514123)) (node (node (lf 1008911880453079196) (lf 8265006130714777223212) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14698537163) (lf 1026938369496236104) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 891813893100847152) (lf 7986798679) (lf 7986798679)) (lf 963875879145439243))) (node (node (node (lf 11074117765) (lf 4832313368) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 98964502839348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794139) (lf 1035951068054077536) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 10134659219) (lf 7084360458003596869660) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 981884782781349942) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731139264549) (lf 1071933684510949388) (lf 57731139264549) (lf 57731139264549)) (lf 3457383)) (node (node (lf 88521223397525) (lf 981870489130188828) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 1026926274868215872) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826572574823) (lf 8781397864592202580000) (lf 69826572574823) (lf 69826572574823)) (lf 94566456066059)) (node (node (lf 8338730055520019054755) (lf 1035922479140929580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 125352782102600) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477880) (lf 114361558171728) (lf 140754200477880) (lf 140754200477880)) (lf 125351037075467))) (node (node (node (lf 1269899) (lf 1116998268757737496) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 8855464075059188760628) (lf 16040468655) (lf 16040468655)) (node (lf 1567305452923486236) (lf 6272559594774731063308) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3211583)) (node (node (lf 10182728842672787832836) (lf 8412535038512355262492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277846) (lf 1035933474257109050) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 57731273252903) (lf 891813891221798932) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 6375612447) (lf 810742495758942252) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8486466149786613104704) (lf 1613893) (lf 1613893)) (node (lf 62129856716849) (lf 936836690403262496) (lf 62129856716849) (lf 62129856716849)) (lf 100064886734902)) (node (node (lf 99517413499013) (lf 9150611975841031946284) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192783) (lf 119855223881804) (lf 62128917192783) (lf 62128917192783)) (lf 3227907) (lf 1117015860944044043)))) (node (node (node (node (lf 286731) (lf 1116978477548142616) (lf 286731) (lf 286731)) (node (lf 1450149) (lf 1035926877187293236) (lf 1450149) (lf 1450149)) (node (lf 1761491) (lf 981902374967394390) (lf 1761491) (lf 1761491)) (lf 3178773)) (node (node (lf 1695889) (lf 117656200593432) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 1843297) (lf 738667311682322444) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 117659959222418) (lf 8486367050803601473564) (lf 117659959222418) (lf 117659959222418)) (node (lf 12685058205) (lf 1008923970718318650) (lf 12685058205) (lf 12685058205)) (node (lf 66527500755045) (lf 999900282413105174) (lf 66527500755045) (lf 66527500755045)) (lf 8455913483)) (node (node (lf 87045020344130017658339344) (lf 963864884029112364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126458200178887) (lf 9150666030031676768320) (lf 126458200178887) (lf 126458200178887)) (node (lf 2023635) (lf 999900283486847014) (lf 2023635) (lf 2023635)) (lf 125353654517818))) (node (node (node (lf 873787397950750852) (lf 1080962874132037656) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 24741897609229) (lf 1026919677798449204) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 1008926171754922074) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244321)) (node (node (lf 10805715085) (lf 7084324429206577840156) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1035927976699068470) (lf 12148170915) (lf 12148170915)) (node (lf 6778806307) (lf 882806691430170636) (lf 6778806307) (lf 6778806307)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 1080949679992700956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417493144888000542) (lf 1035953265466703930) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 130857723248842) (lf 7674611231267590848538) (lf 130857723248842) (lf 130857723248842)) (lf 810742494416699403)) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1008926169741606984) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 891820490707484740) (lf 16577781975) (lf 16577781975)) (lf 1035933474257109003))) (node (node (node (lf 13221798021) (lf 123151745237016) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 9150548929844295155764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 10403111059) (lf 8043591149838238384156) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1008906380545622070) (lf 103915996881045) (lf 103915996881045)) (node (lf 1603336999258325028) (lf 6051225691885624573972) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342703)) (node (node (lf 103914386186389) (lf 9150593952646429409308) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570601027) (lf 105561572573248) (lf 5570601027) (lf 5570601027)) (node (lf 13503521126143398363182) (lf 7674638256163890004000) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 98965375107124)) (node (node (lf 55528894341157) (lf 8486466138791496826924) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448523) (lf 1117024657037197384) (lf 14027448523) (lf 14027448523)) (node (lf 17181802684) (lf 130854232637544) (lf 17181802684) (lf 17181802684)) (lf 8456339463))) (node (node (node (lf 80999653353768227677749252) (lf 125351037042712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 828744804203675660) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 12147925139) (lf 85766739279900) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 5100863546) (lf 106115288719541) (lf 106115288719541)) (node (lf 108203214755541699262988326) (lf 7674737328758622568468) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539321)) (node (node (lf 253975) (lf 8412526040109193527340) (lf 253975) (lf 253975)) (node (lf 11953940559313576148996) (lf 8265123235300205346880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657386792259289136) (lf 828753601907441700) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 981884783653765174)) (node (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 1117015860944044108) (lf 62128917192777) (lf 62128917192777)) (lf 3350935) (lf 125352782102539)))) (node (node (node (node (lf 548899) (lf 94562832187416) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 864790089333997620) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1008923972731666518) (lf 14698602707) (lf 14698602707)) (lf 3227927)) (node (node (lf 1433759) (lf 1035951066443415576) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 8855301946572114755638) (lf 12953460881) (lf 12953460881)) (node (lf 6510223393) (lf 7453232280287582666764) (lf 6510223393) (lf 6510223393)) (lf 3178833)) (node (node (lf 153933305790484) (lf 85767007830044) (lf 153933305790484) (lf 153933305790484)) (node (lf 4362559535) (lf 117656200593466) (lf 4362559535) (lf 4362559535)) (node (lf 66527500755017) (lf 936831192845123606) (lf 66527500755017) (lf 66527500755017)) (lf 85765799510027)) (node (node (lf 123705863954589) (lf 1035922479140782124) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 123151745384520) (lf 57729796874311) (lf 57729796874311)) (node (lf 1728691) (lf 8781587019075087368230) (lf 1728691) (lf 1728691)) (lf 136347495383051))) (node (node (node (lf 4630618117) (lf 864791188308672536) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 98964502806580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16577716439) (lf 1035947769519194202) (lf 16577716439) (lf 16577716439)) (lf 3227943)) (node (node (lf 1450129) (lf 8043555121041219354652) (lf 1450129) (lf 1450129)) (node (lf 819754100241744018) (lf 8486466144289054965814) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15369789635) (lf 999900281742016524) (lf 15369789635) (lf 15369789635)) (lf 3375461)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1080990361923141690) (lf 175926222913568) (lf 175926222913568)) (node (lf 130857051963562) (lf 936849887898239002) (lf 130857051963562) (lf 130857051963562)) (lf 94561892663303)) (node (node (lf 11476967587) (lf 1026915279751938092) (lf 11476967587) (lf 11476967587)) (node (lf 5436448781) (lf 1026943867054456904) (lf 5436448781) (lf 5436448781)) (node (lf 2039929) (lf 107764488405060) (lf 2039929) (lf 2039929)) (lf 105561572507655))) (node (node (node (lf 1187973) (lf 136347495383064) (lf 1187973) (lf 1187973)) (node (lf 401455) (lf 8855419039062914973748) (lf 401455) (lf 401455)) (node (lf 122060489179290) (lf 1080989263351119972) (lf 122060489179290) (lf 122060489179290)) (lf 3424565)) (node (node (lf 14161240211) (lf 8855247889082935050268) (lf 14161240211) (lf 14161240211)) (node (lf 846776247694688404) (lf 1080963974583681078) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 129757741859012) (lf 6272613642368306118676) (lf 129757741859012) (lf 129757741859012)) (lf 3457393)) (node (node (lf 846764701413228692) (lf 9150611967044938924060) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161584323) (lf 1026926274868248640) (lf 14161584323) (lf 14161584323)) (node (lf 16175194319) (lf 882806692772347936) (lf 16175194319) (lf 16175194319)) (lf 98965375254580)) (node (node (lf 15369281699) (lf 981879285223211052) (lf 15369281699) (lf 15369281699)) (node (lf 13893198023) (lf 1026938369496236108) (lf 13893198023) (lf 13893198023)) (node (lf 17249018081) (lf 8781587036667273412678) (lf 17249018081) (lf 17249018081)) (lf 1008926169741606923))) (node (node (node (lf 95118293082253) (lf 8456306712) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 1116991672091082804) (lf 62126769446957) (lf 62126769446957)) (node (lf 105784551419033653416149022) (lf 6272586616372495335436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178821)) (node (node (lf 12147925125) (lf 1008892084880883740) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 126450682888250) (lf 136902151184567) (lf 136902151184567)) (node (lf 127008828350631) (lf 828747003898052630) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 10805829783) (lf 810742499382820908) (lf 10805829783) (lf 10805829783)) (node (lf 125357547602052) (lf 9150566950839874437184) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153054011731837104) (lf 936849888569327652) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080963973643681803)) (node (node (lf 12282355879) (lf 7084369478396991160372) (lf 12282355879) (lf 12282355879)) (node (lf 101553901350691461298454544) (lf 1117018059967332428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178765) (lf 131949851967499)))) (node (node (node (node (lf 1335429) (lf 94566456066072) (lf 1335429) (lf 1335429)) (node (lf 10994520702000933650442) (lf 8265006135112823734324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (lf 3490073)) (node (node (lf 1187857) (lf 1080989262411497496) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 1008906378532159542) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101321377) (lf 828755799320117260) (lf 15101321377) (lf 15101321377)) (lf 3342673)) (node (node (lf 85231410240267290920763402) (lf 1026906483658915868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523358263) (lf 1080983764853276730) (lf 8523358263) (lf 8523358263)) (node (lf 66528037642313) (lf 6493974574551758274586) (lf 66528037642313) (lf 66528037642313)) (lf 981870490002604060)) (node (node (lf 123708011454621) (lf 864785691287486508) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857751474244) (lf 136347495530568) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 8121147479) (lf 909828291207708714) (lf 8121147479) (lf 8121147479)) (lf 105562444988480))) (node (node (node (lf 1220741) (lf 1035927976698888216) (lf 1220741) (lf 1220741)) (node (lf 103915460059301) (lf 1026919677798481972) (lf 103915460059301) (lf 103915460059301)) (node (lf 1843415) (lf 8855464099248444571744) (lf 1843415) (lf 1843415)) (lf 3195179)) (node (node (lf 14027202705) (lf 8855211860285916020764) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007331) (lf 891789699013197836) (lf 15504007331) (lf 15504007331)) (lf 3506533)) (node (node (lf 18143888187405) (lf 8412697168098940895260) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620096901296) (lf 136347898544186) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175177957) (lf 936833391868379162) (lf 16175177957) (lf 16175177957)) (lf 981879286095626284)) (node (node (lf 12013854883) (lf 963864884029259820) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 123153758814280) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 108864000032838) (lf 25233924200) (lf 25233924200)) (lf 119852807847947))) (node (node (node (lf 221195) (lf 1008911876090232856) (lf 221195) (lf 221195)) (node (lf 385063) (lf 8855446060660679245876) (lf 385063) (lf 385063)) (node (lf 745501) (lf 1117019159881777254) (lf 745501) (lf 745501)) (lf 3359031)) (node (node (lf 29139004465171) (lf 819740898920677404) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 963875879145439290) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 129757741613220) (lf 828753600833699860) (lf 129757741613220) (lf 129757741613220)) (lf 3391859)) (node (node (lf 1302559) (lf 1080949680932519964) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 105561572606016) (lf 15235342531) (lf 15235342531)) (node (lf 1080995317645164718) (lf 999900283084193824) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035926877187244043)) (node (node (lf 15369347237) (lf 9150593961442522431532) (lf 15369347237) (lf 15369347237)) (node (lf 16040714439) (lf 1026940568519524428) (lf 16040714439) (lf 16040714439)) (node (lf 17248821441) (lf 1071971067906293840) (lf 17248821441) (lf 17248821441)) (lf 119855223881735))) (node (node (node (lf 774698310208405636) (lf 125351037075480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11216124826914795126800) (lf 981884780365168694) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245099727) (lf 8191048000041778364428) (lf 122610245099727) (lf 122610245099727)) (lf 3211591)) (node (node (lf 47832447000599) (lf 1116978477548388380) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711688377) (lf 117653516156986) (lf 16711688377) (lf 16711688377)) (node (lf 135805189808295) (lf 828750302432985110) (lf 135805189808295) (lf 135805189808295)) (lf 3506559)) (node (node (lf 14966579351) (lf 819749695282135084) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011597390000) (lf 6494019617145101828134) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 105557411708939)) (node (node (lf 1035927981531652258) (lf 8264961099116549947444) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 123159329751184) (lf 126452293746764) (lf 123159329751184) (lf 123159329751184)) (lf 3293453) (lf 810733698323546136))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555416) (lf 286725) (lf 286725)) (node (lf 1450151) (lf 98961147248692) (lf 1450151) (lf 1450151)) (node (lf 1728595) (lf 8412697199984778100822) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 1187979) (lf 981902372551442456) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 864791188845625398) (lf 16174686383) (lf 16174686383)) (node (lf 1008928926708908190) (lf 7305631306099873546252) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408201)) (node (node (lf 118209782210711) (lf 8043645193033766928412) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 131948912148538) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365720617126) (lf 882806692101259286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9328607256)) (node (node (lf 53330676293661) (lf 864785690750566444) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570228418) (lf 1026926276613275712) (lf 117661570228418) (lf 117661570228418)) (node (lf 679987) (lf 891813892429758502) (lf 679987) (lf 679987)) (lf 119852807700491))) (node (node (node (lf 1335443) (lf 98961147199512) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 864790092957876276) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8486511200076538052698) (lf 1761367) (lf 1761367)) (lf 3391773)) (node (node (lf 5436088337) (lf 6641602571436743295004) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 981884780365316150) (lf 3557187603) (lf 3557187603)) (node (lf 1859683) (lf 7674638245168773726220) (lf 1859683) (lf 1859683)) (lf 3195229)) (node (node (lf 120407060603027) (lf 1008892084881031196) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523309103) (lf 1080987063388209210) (lf 8523309103) (lf 8523309103)) (node (lf 16040878251) (lf 828753601236353050) (lf 16040878251) (lf 16040878251)) (lf 1116978477548142603)) (node (node (lf 1008911880453079184) (lf 8412580083304722071596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14698504387) (lf 1035945568885194824) (lf 14698504387) (lf 14698504387)) (node (lf 16712130791) (lf 909828291610361904) (lf 16712130791) (lf 16712130791)) (lf 981890281211904064))) (node (node (node (lf 13221601413) (lf 5100748824) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 8043744285419708792884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586587) (lf 9150666047623862812768) (lf 6107586587) (lf 6107586587)) (lf 3440941)) (node (node (lf 10403094675) (lf 810733699665920028) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8412724203990356328502) (lf 99517816152213) (lf 99517816152213)) (node (lf 57731139018789) (lf 5682272796012252938260) (lf 57731139018789) (lf 57731139018789)) (lf 3309929)) (node (node (lf 88521223397517) (lf 8412724189696705167388) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1035933474257174592) (lf 1597507) (lf 1597507)) (node (lf 62129856897071) (lf 7305676353091263610912) (lf 62129856897071) (lf 62129856897071)) (lf 819754091852234763)) (node (node (lf 1351717) (lf 1080958476085723180) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1080990361923141704) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 1071971072872398928) (lf 2105581) (lf 2105581)) (lf 126450682920971))) (node (node (node (lf 1400971) (lf 105561572507672) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 5682272791614206427148) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 10182836931262867980292) (lf 9150404801462079504412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1080969471201902650) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808136231) (lf 936849887495585812) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 2080595991) (lf 810742496027377708) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 8855401031261475225664) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454063665) (lf 8781587015776552484896) (lf 62129454063665) (lf 62129454063665)) (lf 864791188308672523)) (node (node (lf 8412526040113556504708) (lf 1026915281496997932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750395977) (lf 1026943867054456908) (lf 53331750395977) (lf 53331750395977)) (lf 3260675) (lf 123153758814219)))) (node (node (node (node (lf 548875) (lf 85770362912792) (lf 548875) (lf 548875)) (node (lf 1515685) (lf 1080962874132086836) (lf 1515685) (lf 1515685)) (node (lf 1794259) (lf 8412724221582542372950) (lf 1794259) (lf 1794259)) (lf 3227925)) (node (node (lf 1302667) (lf 1008926169741606936) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 8265006136212335362102) (lf 16174686381) (lf 16174686381)) (node (lf 6510338129) (lf 6272640659568023879692) (lf 6510338129) (lf 6510338129)) (lf 3162443)) (node (node (lf 117659959279767) (lf 8855301932278463594524) (lf 117659959279767) (lf 117659959279767)) (node (lf 12684992669) (lf 1026938369496236090) (lf 12684992669) (lf 12684992669)) (node (lf 57731273498697) (lf 101165136936982) (lf 57731273498697) (lf 57731273498697)) (lf 774704907143184412)) (node (node (lf 87046200935750735069642768) (lf 981879282807029804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575865442498) (lf 1080969472141819968) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2023603) (lf 101166210678822) (lf 2023603) (lf 2023603)) (lf 126450682773515))) (node (node (node (lf 1089541) (lf 1116991671687872536) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 1035926877187407924) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038163) (lf 8855464095949909688410) (lf 14967038163) (lf 14967038163)) (lf 3277089)) (node (node (lf 11879456909) (lf 774704902646890524) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 1080963973643862070) (lf 12148170899) (lf 12148170899)) (node (lf 6913024067) (lf 891813890684928012) (lf 6913024067) (lf 6913024067)) (lf 3342687)) (node (node (lf 981871590655615114) (lf 1116978477548535836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11732696716321784971294) (lf 1080989262411497530) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 130857723248810) (lf 7674638252865355120666) (lf 130857723248810) (lf 130857723248810)) (lf 810742500255236140)) (node (node (lf 2886000675) (lf 864785694911365164) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 1026940568519524424) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 909834889216999492) (lf 16577781943) (lf 16577781943)) (lf 1080969471201902603))) (node (node (node (lf 188423) (lf 125351036928024) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 963869284760207412) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (lf 3309873)) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571364) (lf 1026920779055136822) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1603338648727093284) (lf 6272586620770541846548) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375473)) (node (node (lf 103914386186381) (lf 1008892086894460956) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 963875879145537600) (lf 5033746499) (lf 5033746499)) (node (lf 13503584177088541343790) (lf 8191147090228696973344) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 864790088797028363)) (node (node (lf 55528894275589) (lf 963864886713696300) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027448519) (lf 131949851967560) (lf 14027448519) (lf 14027448519)) (node (lf 8523735135) (lf 936856481612562500) (lf 8523735135) (lf 8523735135)) (lf 8456339467))) (node (node (node (lf 81000833945388945089052676) (lf 126450682888216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 1035926878798266420) (lf 35737416622125) (lf 35737416622125)) (node (lf 69825498701903) (lf 5903651734897633214476) (lf 69825498701903) (lf 69825498701903)) (lf 3440961)) (node (node (lf 99516339626117) (lf 85767007715356) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 119852807815226) (lf 12416639157) (lf 12416639157)) (node (lf 108203214782563847118569510) (lf 936830093333495828) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3187075)) (node (node (lf 6375596055) (lf 8486313016404165951532) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512800755716) (lf 8412697187890150195264) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 141303419363537) (lf 765702103586127908) (lf 141303419363537) (lf 141303419363537)) (lf 1008906378532012043)) (node (node (lf 10847144912192639614982) (lf 1080958477025542188) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 101553310987325458780586000) (lf 123153758814284) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3482023) (lf 125353654730852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563100622872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 864790089602433076) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (lf 3277079)) (node (node (lf 1695903) (lf 1080987063388209176) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 9150449851752004452406) (lf 16174817457) (lf 16174817457)) (node (lf 1585320401457250336) (lf 747674510937079820) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211601)) (node (node (lf 153933775577108) (lf 963856087936204828) (lf 153933775577108) (lf 153933775577108)) (node (lf 4362559519) (lf 1008926169741606970) (lf 4362559519) (lf 4362559519)) (node (lf 66528037642341) (lf 6051252716781923729434) (lf 66528037642341) (lf 66528037642341)) (lf 85771235573788)) (node (node (lf 123708011454623) (lf 1080958476085575724) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 125351037075528) (lf 57729796874309) (lf 57729796874309)) (node (lf 135255098540210) (lf 999890383721447462) (lf 135255098540210) (lf 135255098540210)) (lf 136348770959418))) (node (node (node (lf 2483200005) (lf 100060390408216) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 963869282075770932) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14967038103) (lf 1080983765792981082) (lf 14967038103) (lf 14967038103)) (lf 3260711)) (node (node (lf 1712273) (lf 8264916049926136627228) (lf 1712273) (lf 1712273)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 15369789603) (lf 101164465848332) (lf 15369789603) (lf 15369789603)) (lf 3391845)) (node (node (lf 18143888236565) (lf 8412679153700431380508) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1117019159478976570) (lf 106115288670369) (lf 106115288670369)) (node (lf 1974509) (lf 999900282681540634) (lf 1974509) (lf 1974509)) (lf 94561892663307)) (node (node (lf 12013838499) (lf 1035922479140896812) (lf 12013838499) (lf 12013838499)) (node (lf 5167947789) (lf 1035951066443415624) (lf 5167947789) (lf 5167947789)) (node (lf 206716307161192) (lf 1071964475802632260) (lf 206716307161192) (lf 206716307161192)) (lf 105561572507659))) (node (node (node (lf 1179780) (lf 8456192024) (lf 1179780) (lf 1179780)) (node (lf 7449485359) (lf 981883683269722164) (lf 7449485359) (lf 7449485359)) (node (lf 120410617757850) (lf 1117018060370149476) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 7748434236364146507923) (lf 810733703289798684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777897163456660) (lf 1116992771602710582) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 129757741858980) (lf 828750302298767380) (lf 129757741858980) (lf 129757741858980)) (lf 3482023)) (node (node (lf 846764701413228684) (lf 1026906485403975708) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235326147) (lf 1035933474257207360) (lf 15235326147) (lf 15235326147)) (node (lf 16175194287) (lf 891813892027105312) (lf 16175194287) (lf 16175194287)) (lf 981883684142137396)) (node (node (lf 99517413499043) (lf 8412724198492798189612) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972619) (lf 1035945568885194828) (lf 14966972619) (lf 14966972619)) (node (lf 17249018049) (lf 999907975907491910) (lf 17249018049) (lf 17249018049)) (lf 1008926172627337306))) (node (node (node (lf 95118293049477) (lf 117653516156952) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 100060390441014) (lf 62125695672337) (lf 62125695672337)) (node (lf 105785658228184424664121374) (lf 6493947545257412608012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195205)) (node (node (lf 810733704834072708) (lf 1026906483658801180) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 131948912115770) (lf 16711622839) (lf 16711622839)) (node (lf 135805726941383) (lf 6125039690877872898070) (lf 135805726941383) (lf 135805726941383)) (lf 3383707)) (node (node (lf 14966595743) (lf 819749694074175532) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 981890280339488832) (lf 1630279) (lf 1630279)) (node (lf 1085498367919390896) (lf 999900283352629284) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1116992771199516683)) (node (node (lf 15503581351) (lf 819754093060210740) (lf 15503581351) (lf 15503581351)) (node (lf 132506252353743) (lf 125352782102604) (lf 132506252353743) (lf 132506252353743)) (lf 3195149) (lf 136347898544139)))) (node (node (node (node (lf 1597573) (lf 819754091852234776) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 8412580087702768582708) (lf 11745468587) (lf 11745468587)) (node (lf 1728709) (lf 1035945570495938646) (lf 1728709) (lf 1728709)) (lf 3195163)) (node (node (lf 2214731789) (lf 125352782102552) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1026920777310076982) (lf 1466419) (lf 1466419)) (node (lf 17248821457) (lf 7305676342096147333132) (lf 17248821457) (lf 17248821457)) (lf 3359063)) (node (node (lf 85232590831888008332066826) (lf 1080949679992668188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358239) (lf 1117012562409111610) (lf 8523358239) (lf 8523358239)) (node (lf 13282196222757368004680) (lf 828750302701420570) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1008892084880637959)) (node (node (lf 123708011454609) (lf 864785691555921964) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 8456339528) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 936849888971980842) (lf 8121147447) (lf 8121147447)) (lf 105558217064455))) (node (node (node (lf 1351813) (lf 1116992771199516696) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 1035926877187440692) (lf 95119232770189) (lf 95119232770189)) (node (lf 2040023) (lf 9150612004428334268512) (lf 2040023) (lf 2040023)) (lf 3244331)) (node (node (lf 1543675923) (lf 774704906270769180) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8486484158687564480566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1859779) (lf 8781541968785162420236) (lf 1859779) (lf 1859779)) (lf 3539301)) (node (node (lf 2214830101) (lf 8486484144393913319452) (lf 2214830101) (lf 2214830101)) (node (lf 1153027620096901280) (lf 105558217130048) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16175177901) (lf 8781587012478017601562) (lf 16175177901) (lf 16175177901)) (lf 1008900883859898412)) (node (node (lf 15235080355) (lf 981879282807177260) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 1035953265466703944) (lf 6376005711) (lf 6376005711)) (node (lf 17249018103) (lf 1071965575314260038) (lf 17249018103) (lf 17249018103)) (lf 119856096297036))) (node (node (node (lf 352267) (lf 1026926274868150296) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 9150593965840568942644) (lf 7449468967) (lf 7449468967)) (node (lf 794701) (lf 1117024657439916144) (lf 794701) (lf 794701)) (lf 3359035)) (node (node (lf 29139004497941) (lf 819740899189112860) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 981890277923356730) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 2214846491) (lf 1116978477951549468) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 8043744292016778559552) (lf 14161633475) (lf 14161633475)) (node (lf 1974385) (lf 101165808025632) (lf 1974385) (lf 1974385)) (lf 1116991671687872523)) (node (node (lf 12148056197) (lf 1008900882987483180) (lf 12148056197) (lf 12148056197)) (node (lf 16040845519) (lf 1035947767908483148) (lf 16040845519) (lf 16040845519)) (node (lf 1157561459784024256) (lf 1071978764487688286) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 119855223881739))) (node (node (node (lf 774704907278172292) (lf 126450682920984) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91882494649641645491191824) (lf 1008906378532044854) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245099679) (lf 693631315408535564) (lf 122610245099679) (lf 122610245099679)) (lf 3227975)) (node (node (lf 84022336846697872777953286) (lf 85770363158556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1116998273120780468) (lf 119852807847994) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108016365720846534) (lf 6272631657866327261206) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 94567328481304)) (node (node (lf 999887088878043286) (lf 8043600165833586163756) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98531217785703672605851654) (lf 1008911878103760960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 828755801064947750) (lf 974947) (lf 974947)) (lf 4832313355)) (node (node (lf 11879637157) (lf 8855256909476329340980) (lf 11879637157) (lf 11879637157)) (node (lf 131955422773392) (lf 1117024657037197388) (lf 131955422773392) (lf 131955422773392)) (lf 3326221) (lf 85765799510040))))) (node (node (node (node (node (lf 548871) (lf 1035913683047514136) (lf 548871) (lf 548871)) (node (lf 1515687) (lf 981883680853540916) (lf 1515687) (lf 1515687)) (node (lf 6107619411) (lf 8486484176279750525014) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 1302673) (lf 1008923970718318616) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 864791189114060854) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008928926440472734) (lf 8191075021639542636556) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424585)) (node (node (lf 100066162565266) (lf 8265006121918684200988) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559197) (lf 136347495530554) (lf 12953559197) (lf 12953559197)) (node (lf 9076870067985174806694) (lf 891813891356016662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 119856096296984)) (node (node (lf 35736342700049) (lf 94562832302124) (lf 35736342700049) (lf 35736342700049)) (node (lf 126457663250626) (lf 9150620994035402981440) (lf 126457663250626) (lf 126457663250626)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123154631229498))) (node (node (node (lf 1597587) (lf 1008905279020367896) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 98961147363380) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 8855446081551400173658) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 5436219409) (lf 6715389547731715719196) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1008906378532192310) (lf 3959873587) (lf 3959873587)) (node (lf 6913040483) (lf 792710507210866700) (lf 6913040483) (lf 6913040483)) (lf 3162463)) (node (node (lf 120407194820755) (lf 1026906483658948636) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523309087) (lf 1117015860944044090) (lf 8523309087) (lf 8523309087)) (node (lf 16040681643) (lf 6494019610548032061466) (lf 16040681643) (lf 16040681643)) (lf 85770362912779)) (node (node (lf 1008911880453062800) (lf 8486367059599694495788) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 981897982089117834) (lf 1080981565829988424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130775) (lf 936849889374634032) (lf 16712130775) (lf 16712130775)) (lf 1008911876090232843))) (node (node (node (lf 11074183301) (lf 117653516009496) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 8265105214304626065460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909840411) (lf 1080987064327864416) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 12013707411) (lf 810733699934355484) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 8855446061760190873654) (lf 103916265447573) (lf 103916265447573)) (node (lf 1603338648727339076) (lf 6272568606372032331796) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3244399)) (node (node (lf 103914654638235) (lf 8486511165991677591580) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 1080969471201968192) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574799) (lf 8191120068630932701216) (lf 69826572574799) (lf 69826572574799)) (lf 819754097556504628)) (node (node (lf 55528894275619) (lf 1116987273641558060) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731143) (lf 1117019159478976584) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 122058139566174) (lf 2105533) (lf 2105533)) (lf 131948912148491))) (node (node (node (lf 1663115) (lf 5100863512) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1026919679543509044) (lf 16040452267) (lf 16040452267)) (node (lf 53332690034775) (lf 5903633720499123699724) (lf 53332690034775) (lf 53332690034775)) (lf 3326271)) (node (node (lf 99516339626131) (lf 819740902544556060) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986675685179542) (lf 1116998268757737530) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 108203214782563847118798918) (lf 999900282278887444) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473785)) (node (node (lf 253979) (lf 8043591158634331406380) (lf 253979) (lf 253979)) (node (lf 55530505183301) (lf 9150548936441364922432) (lf 55530505183301) (lf 55530505183301)) (node (lf 1657386792662138960) (lf 1071944679627227168) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100060658843659)) (node (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 62127843418185) (lf 1035951066443415628) (lf 62127843418185) (lf 62127843418185)) (lf 3293443) (lf 123154631475296)))) (node (node (node (node (lf 286739) (lf 810742494416699416) (lf 286739) (lf 286739)) (node (lf 1515697) (lf 1116991671687921716) (lf 1515697) (lf 1515697)) (node (lf 1728707) (lf 8486511197877514797142) (lf 1728707) (lf 1728707)) (lf 3162391)) (node (node (lf 1433739) (lf 119855223881752) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 8412580088802280210486) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338081) (lf 828753600296828940) (lf 6510338081) (lf 6510338081)) (lf 3195211)) (node (node (lf 18143619768341) (lf 9150449837458353291292) (lf 18143619768341) (lf 18143619768341)) (node (lf 864795044384964764) (lf 1035945568885194810) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 66528037642343) (lf 1071957876451164182) (lf 66528037642343) (lf 66528037642343)) (lf 810733704162213916)) (node (node (lf 87046201075363972919820304) (lf 1008900880973905964) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 1116998269160849472) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795)) (lf 131948912001035))) (node (node (node (lf 1409392645) (lf 98964502642712) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 1080962874132201524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134423) (lf 9150612001129799385178) (lf 14430134423) (lf 14430134423)) (lf 3326241)) (node (node (lf 14026940557) (lf 774704902915325980) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1116992771199696950) (lf 12282388643) (lf 12282388643)) (node (lf 15504023779) (lf 909828289194442764) (lf 15504023779) (lf 15504023779)) (lf 3490145)) (node (node (lf 981870491076804746) (lf 85770363306012) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 1117018059967332410) (lf 1581121) (lf 1581121)) (node (lf 130857723052202) (lf 8191147086930162090010) (lf 130857723052202) (lf 130857723052202)) (lf 819749693805658123)) (node (node (lf 3422871587) (lf 94563100852268) (lf 3422871587) (lf 3422871587)) (node (lf 5436448837) (lf 1080983764853276744) (lf 5436448837) (lf 5436448837)) (node (lf 16577650871) (lf 936856486981271620) (lf 16577650871) (lf 16577650871)) (lf 1116998268757737483))) (node (node (node (lf 319495) (lf 126450682773528) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 8265123228703135580212) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244874) (lf 1035953267077333092) (lf 122060489244874) (lf 122060489244874)) (lf 3375413)) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163571348) (lf 9150620988537844842550) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 125909316706469) (lf 6493947549655459119124) (lf 125909316706469) (lf 125909316706469)) (lf 3408241)) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 981890277923455040) (lf 13356277955) (lf 13356277955)) (node (lf 13503584176538181550126) (lf 792721502327144480) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 98965375221812)) (node (node (lf 11611185315) (lf 8265123224305089069100) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 136347898544200) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563640414) (lf 7674755370644922777670) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1080981565829988363))) (node (node (node (lf 81000834017446539126980612) (lf 131948912115736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 9150666023434607001652) (lf 62125695688749) (lf 62125695688749)) (node (lf 69825498701855) (lf 6051225687487578062860) (lf 69825498701855) (lf 69825498701855)) (lf 3522881)) (node (node (lf 10537312389) (lf 963856087936090140) (lf 10537312389) (lf 10537312389)) (node (lf 136901614297269) (lf 123151745351738) (lf 136901614297269) (lf 136901614297269)) (node (lf 108203214782563297027211302) (lf 6125012669280108625942) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3219847)) (node (node (lf 778271) (lf 8855247897879028072492) (lf 778271) (lf 778271)) (node (lf 15369543875) (lf 8486484164185122619456) (lf 15369543875) (lf 15369543875)) (node (lf 141303419363505) (lf 792723701350400036) (lf 141303419363505) (lf 141303419363505)) (lf 1008906381418037302)) (node (node (lf 12282290339) (lf 1116987274044571692) (lf 12282290339) (lf 12282290339)) (node (lf 101553901283135817486237712) (lf 1035953265466703948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3514795) (lf 1117019159478976523)))) (node (node (node (node (lf 1138821) (lf 1008900880973791256) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 7896071253637961613364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 8855464093750886432854) (lf 14430134419) (lf 14430134419)) (lf 3326231)) (node (node (lf 1695919) (lf 1117015860944044056) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 864791192469504054) (lf 16174686353) (lf 16174686353)) (node (lf 15101321425) (lf 8781397853597086302220) (lf 15101321425) (lf 15101321425)) (lf 3244369)) (node (node (lf 1269787) (lf 981870486714122268) (lf 1269787) (lf 1269787)) (node (lf 8523358267) (lf 1026940568519524410) (lf 8523358267) (lf 8523358267)) (node (lf 62129454227529) (lf 6125039693076896153626) (lf 62129454227529) (lf 62129454227529)) (lf 864776894657298443)) (node (node (lf 106113677893777) (lf 1116987273641410604) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532530700077023300) (lf 126450682921032) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8523817079) (lf 8781650069469870669862) (lf 8523817079) (lf 8523817079)) (lf 8456192011))) (node (node (node (lf 4630683653) (lf 1008906378532012056) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 981883680853688372) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036119) (lf 1117012562812010586) (lf 14430036119) (lf 14430036119)) (lf 3309863)) (node (node (lf 11879587985) (lf 8412490002516081475612) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 963870384271835190) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892579) (lf 7453376395475658784780) (lf 1892579) (lf 1892579)) (lf 3424613)) (node (node (lf 18143888236557) (lf 8486466129995403804700) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 126452293746746) (lf 141300197695665) (lf 141300197695665)) (node (lf 1941733) (lf 7674755346455666966554) (lf 1941733) (lf 1941733)) (lf 94567328596012)) (node (node (lf 15235063971) (lf 1080958476085690412) (lf 15235063971) (lf 15235063971)) (node (lf 12248998395249496195084) (lf 1080987063388209224) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307161192) (lf 936857586492899398) (lf 206716307161192) (lf 206716307161192)) (lf 117653516124167))) (node (node (node (lf 1138699) (lf 105557948629016) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 794715) (lf 9150666050922397696102) (lf 794715) (lf 794715)) (lf 3506485)) (node (node (lf 1220629) (lf 819740897981153308) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 105557948629050) (lf 1499191) (lf 1499191)) (node (lf 125909249589412) (lf 6272631656766815633428) (lf 125909249589412) (lf 125909249589412)) (lf 3506545)) (node (node (lf 846763051944411276) (lf 9150620974244193681436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624729795) (lf 1080969471202000960) (lf 13624729795) (lf 13624729795)) (node (lf 16040911055) (lf 909828290536620064) (lf 16040911055) (lf 16040911055)) (lf 1008905279020367883)) (node (node (lf 12148121765) (lf 8486511174787770613804) (lf 12148121765) (lf 12148121765)) (node (lf 16040714443) (lf 117656200593484) (lf 16040714443) (lf 16040714443)) (node (lf 17248952545) (lf 8781650087062056714310) (lf 17248952545) (lf 17248952545)) (lf 1026940571136852058))) (node (node (node (lf 6346382602072256233604) (lf 119852807847960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446929) (lf 100060658876470) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195727) (lf 828747003226963980) (lf 123710025195727) (lf 123710025195727)) (lf 3227973)) (node (node (lf 47830433718291) (lf 1035913683047759900) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526453) (lf 136347495497786) (lf 12953526453) (lf 12953526453)) (node (lf 135805726941351) (lf 6272613643467817746454) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)) (node (node (lf 10671579287) (lf 7084369473998944649260) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445818464107209818288) (lf 101166076461092) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1116992772475125814)) (node (node (lf 15503646887) (lf 819754093328646196) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353681) (lf 1080990361923141708) (lf 132506252353681) (lf 132506252353681)) (lf 3244301) (lf 136348771008632)))) (node (node (node (node (lf 1204363) (lf 98959939239960) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8486367063997741006900) (lf 11611234467) (lf 11611234467)) (node (lf 1728661) (lf 1080981566769725526) (lf 1728661) (lf 1728661)) (lf 3244315)) (node (node (lf 3288473613) (lf 1117019159478976536) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1080963973643829302) (lf 3691421747) (lf 3691421747)) (node (lf 15101206689) (lf 8191120057635816423436) (lf 15101206689) (lf 15101206689)) (lf 3408215)) (node (node (lf 85232590957989897410068490) (lf 1116978477548503068) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959873583) (lf 119855223881786) (lf 3959873583) (lf 3959873583)) (node (lf 16040960227) (lf 6272631660065350516762) (lf 16040960227) (lf 16040960227)) (lf 1008892084880637963)) (node (node (lf 864779649745649808) (lf 7896071249239915102252) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 981902372551442504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 999900283755282474) (lf 8523800679) (lf 8523800679)) (lf 105558217064459))) (node (node (node (lf 1613957) (lf 100064014286872) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1080962874132234292) (lf 97318390243469) (lf 97318390243469)) (node (lf 2040033) (lf 1026943868799320160) (lf 2040033) (lf 2040033)) (lf 3260715)) (node (node (lf 1812111379) (lf 6715425576528734748700) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 8855419040162426601526) (lf 169328347742228) (lf 169328347742228)) (node (lf 1859747) (lf 909804097522712588) (lf 1859747) (lf 1859747)) (lf 3359079)) (node (node (lf 1946329101) (lf 8855419025868775440412) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620096835744) (lf 981890277923422272) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15906676909) (lf 8781650062872800903194) (lf 15906676909) (lf 15906676909)) (lf 1116987273641295883)) (node (node (lf 12013887651) (lf 1008900880974053420) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 1080989262411497544) (lf 7449747535) (lf 7449747535)) (node (lf 141303956299961) (lf 936859785516154954) (lf 141303956299961) (lf 141303956299961)) (lf 123151745384459))) (node (node (node (lf 614411) (lf 1035933474257109016) (lf 614411) (lf 614411)) (node (lf 909359) (lf 1008905281033994292) (lf 909359) (lf 909359)) (node (lf 794653) (lf 5682263784414951669772) (lf 794653) (lf 794653)) (lf 3391803)) (node (node (lf 29138736029701) (lf 8043600157037493141532) (lf 29138736029701) (lf 29138736029701)) (node (lf 828762948696850582) (lf 1008911876090232890) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 61029942616135) (lf 828759098391920660) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 2214846487) (lf 810742494819418156) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8265105220901695832128) (lf 15235375299) (lf 15235375299)) (node (lf 62129856913489) (lf 7674737335355692335136) (lf 62129856913489) (lf 62129856913489)) (lf 98964502642699)) (node (node (lf 15369412773) (lf 8486529189186280128556) (lf 15369412773) (lf 15369412773)) (node (lf 1712209) (lf 1080983764853276748) (lf 1712209) (lf 1712209)) (lf 3162371) (lf 1026943867054456843))) (node (node (node (lf 385035) (lf 131948912148504) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1026920777309962294) (lf 11879702701) (lf 11879702701)) (node (lf 1008928926708973774) (lf 8781343810401557757964) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260743)) (node (node (lf 84023517438318590189256710) (lf 864776895194464284) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959775259) (lf 123151745384506) (lf 3959775259) (lf 3959775259)) (node (lf 1108016365720846502) (lf 738672809240461334) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98965375057944)) (node (node (lf 1318945) (lf 8264961094718503436332) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8486529200181396406336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 765703203097755686) (lf 974899) (lf 974899)) (lf 9328721978)) (node (node (lf 12416508069) (lf 819754096684089396) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069898670224) (lf 131949851967564) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162383) (lf 85767007469592))))))
set_option maxRecDepth 524288 in
private def p23332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa41664eb3877a17fa758c17b020d3abe25884d29d5b024c0cf44cb894e132a755c09707f53aa617f816702353a9e186853d04913a962ad8ea3896e14c2750c34706f53a7e33486389d3b06340368e9b8bea18a22a5c25109c215842a54e99896214c274bc4b70a0539f629a85309cab01b422e818c997f0ec40364cb7996e138c65f4e41879a0fea37ac02906e51bc601c80a900a91bbe2ff8e408ddb00940f246e588ae047236ece1303c90d2e1a584c6848b0d1c1be4241848a172412046d98a72090a36ac0ab1c911b2e020807c8d9314e412346c586aa0d4c2ca4279813e00c411682788d8702e41fd46c185ce042203cc04100f10b9e2d782e085bf0b7c2c682e684f3016413c46bf80b23952303c04f0c0d085e02e82168d6f0ef473e411b80b6046a0f4c04f03d101be02c806e8433017410c411d80b6047208fc05b023d0df6028837c80d7016403543a180be0e821bdc05106f50dfe028837e83db013c0f64101809a040207fc04d01fd03f602680fc873f017c1cf406d80b201b2038c05900e1086e02e821a8d631b9436046878dca1a1a348c6e50d6d1a3637886908c871bc432146258de218922f1c6dd0bc5183636e860c8bff1bb42ff45df8dda177a338c6ed0d1919be338866e8cb319c432c46af8d621aba345c6b10d151ae636a86c28d131b5434446ad8daa1ae22c3c6f50b0d1aae37a86be8cd319a436546a98cd21ab234dc6690d351a9635586c48d471b24354462d8d9218b22f3c6ef0bcd178637785e08ceb1bbc33a45878db2161a231c6a308c5179e3528462802b179c00a45e58bca00522f1c5e3002917862f080148bbf177c00a4e3d809e38f274ac15d1d29388e0328e22874f019c1d3407d80c201f2111c065044537ee0328dfa80ef018403b412b80c604aa094c063025104be031812e9c230d5c708414f807e1a9a03cc14f00f13a5602d80bf026a046a749c4bd00553a4611986550c8f1b543234e7182e6041a701c0390152391203cc061015601e25c6c49f03450d06209845486730d042e3833895cb016404f822d006201aa31bc0151ce218da549c03f1c0518165728b8d06462a4a0f5c04f03d5020e30280829d1f00e40548e489d1b02ec1e680989d1702ec1e780989cab395403748d791ae0c6c4744e8985060262743c285013138f612b8e3c8d1f1bbc3474e8580ca098404c429185220262326c0830c9a03fa304c60901053a0e2e6832c9c17124470545ff8bfe020a303c60703d53a0607884228db71bc436d85869cff0c8c56e4e7d89220fca561cac3062e29ea332c6c90cc9390e00a80831c861782320c6ab0c81100604b84009cf705ec21a81088cef1b7433b4e798366091a341c6690d05395672a80828c0318040414e0b81060fcc70585fe9cef098c2b8466d8cda0cca10bc2ff042d39d602e82168cbf1bc432f4e738d3619a42fe4e598c821aac2fd423f80c202b411f8e588cdb1b8c33645eb8bd61a6a738c6ab0bcd1bee2cb85b68dc71b9437146a18d421ac437d4e6f85420aea736ce33057139ae15082b89cd3196433886eb1bd9399e32c86710dd616e2732c50b1bf1391e0558e469cc70f4404c4e618152394a710c087011a3882319c6dd0c65397e71985b69cbb00ec3534e5b854238d671a85b68beb1bbc2fa407b80c201ea72cc04300ed18ee31886ef0c75395e0cd834280f702bc03d4e558bfe1bb42f94e5380c200e403b4e51917223440e5894e8bd7020c2f586088c07180c041467d8dba19f213cc06b04f2192e2fa86ef0c95393e0338e4d87960262309c6dd0c25193630986dd0c0517a62f4864c9c97010c724c06100f5391e030814f1c41183e376860e8c431b243104e4580c201e230ec6ef0c3919e637686789c871bbc3004e418c4e0632096c063025938fe2f486368c0f18dc04185e90c0d04c603181309c7b06b40f44131819604c2324c2790106192437685fe9c770d442694e21808201da369c2f50b8517b62f686d29be337c42da465d83be3882327c063026106f6327865c837706ec0de85948de70dd425285068be317c43794e39854238de2dc8e35857638ce37086518de2194234ec69d0be317c436f85b89c63168c1bb84289c5f0aa41674e2d88420542715c0d7057538a62e885c29c4f165c2dc4e259c2600aa32dc6f50cb5193e37a864e8c370a7c15d45ef8bde186a329c6f50d390a663728652850f0a6414380988d9b03ec215418784ee061c19944038b9e159c37986f50d990fe61fc808b0805388e0d9823b0445381e1ab8e069c430bdc18182cc9c3f030c07a4bf79c3e2fdc284851517f12fde5fe850b17ed387e5f98bf10a1e2fba70ecb01160e14545824e1b860a172a70cc08b012a068270bc67f0c2b1b2430a4e15812200aa709c1b5036e1652708c3d30709383e0ba84808d4f02c402a41a78dda1a9a0d1c1a7010e068a706c3ed0cf2382e37686929c13098c2ad4e0780ce0f4c1d34e0583be136a700c5db0b95120e03383511c0111fe241809508fd380e05a80549c030f2c1d34dff861a172a6fec3070b9537ee0dc82229bf316dc2648df78dc21ad637886b49beb164c2c5817705c537ce06480d302a537c636f8def8dea1bca6f6c59d0b7137ae2078411005537a6139856a9bcf06e413281fa9bcb0f946ef4de384e608ba6f0c3e707d62faa6efc377072d) (q (ReplayFast.packedGroup 6 0xfc62f583f09a3706a40f44d198a86139a66eccdd072d345e0e582bf1a2b1c3c2664d038a7a172a67ec6e10ca2186a33fc44b001d002633f867d0c2a180c00480fe99e312bc26a4cdd8d161ba2282c651057d140628285890a0133660af8d1699af16142bf842899a3165c2e74ccf869a0e7a666c6510571332e25384c685930b242dd4cc783961332662c53b09a532661b9842285e716a417987148e771cec77f4c81990236546c884df1b2d32066408dd509c2375a640c4e309ca3772637c43d090d188e25785028af3149c29484fc85ff05dc21b8108842f0f6c1c3400f86a20e9a002c2ff0452001408d8003001e15e2002c6230c4219042fc8217000a01aa636c16f04be3a0a2bcc24f1cb115d62ba85c50af131a60a487ee98cb0dc402384d898c7052c3f74c618dc21ad42634c5f8b3216d23ebc40b0f8b16bc2ca47958bb6386a15ec58305791e461b38519098d1dde17d87148e4712c474987230a551dbe25784d28ed70ab407582d28ed3011403e476380ce0194751474b86761d1e13585688d231a44368473d8b4a1c5239dc7c50d791cde0eb82d48e63368465a82291b511cb6329842a8e530f9c2b3471b80ce018c22947198b4a170a38ac5d50b851c3638d84590e311c0629885330a6a156a37ec5510ae50b2637086511cdd046617d877702320b2438a87311a421cec37e870708ae1cf237ec2f70e5a1bf415387010e191c5614487148e43118422d87bc8e2b0c14364c06100ca1b22388c4c90e1f1ab432a42c982320bec3bb806100ca1d8c39b859d0e221e4416486e10b6e1454144878b03b60902164c1190e6e0bec3bb876305921c54328870e8e230c140308065051e3c9a387c2f70e0a1d2c384c29f01ba0aea164cf2b038a1c2406b82c90e960a7c73482bc8e130c1437fc06100c6055a08cc2fb0eee046437f87628e0f0c1c030806319f91bfe17b87050e960a7c37f87150e03037473482ba8dff1d2c14f806100c60c1c6f686e10ca2331415d41199e4a04641838f2303361bfc3b78d2108ae1daa37fc2f7060e3c8c19a86ff00c2019438082070e0e08b463482d919191c1e68182d91af51c0617b83071e460cd437f80650e02081c663470180ce0194112801700421c3a37fc2ff0e51046617b82251e4a019c00b806500421bfc19a870902320bfc3904119866a007c00b80f500c2019408c87470e02037463180690ed1046600f801701ea018403280630e22046464c870718c608b43ca47079a421c1c06e87548f2b1e5466b82d903fe3362388cc7319e2349c16c822d1a4607fc68f47098e121c42394c22500ce005c03280210e43333468c870f9d260792384c3230e511bfe17b82fb0eee019c03286ff0e221c3c7498721039639a473546ff803e005c17b80f5044a3c94033806100ca00840318c810fae317c6658c6518da043c37f8e9303ca1c240e58c6e8faf0bdc08c8d210eaa046400f801701ea0894033806100ca00843838e9301ba07943eb81cb19a204dc6304ccb845208ac09d8d1b0412345262fc06100c6317c114822b199e08246654c9980c2019464c813919b9334e37086511cd5333603080630456089c63a4c8180ca333464081370272334a640cccd00c201946318135190133f60cd8154998f33f416c8d68998b035c0ab4795998e0bfc66247778eee1e52690c06700c63afa68cc06100ca018c6378d1f045234823bbcd190eed3cae183806100ca018c120833502a93ca62f685669e4f14f41234d1986461fda666c06100ca018c6398d1902763332792c08d003e041a791c06100c6055277cc3051df107060df81c10b293c8603d830d1c893c7e24d84869e3b096c0b786029e3702dc78cc17501313c5e1ed838a846f098411b8f158366088a789c03d00a92f1628c851517893c4628785130a162efa787c515099a37de6fb85b69e1b15a4785c5ed0dcd39d6223839e9cb308a40358e591ce91936026864c8c9712e42d685948357093c0d58227043109ee325827a9e1310c4783c3d907153b4e1e98ed29e0b0aa418582ce9e07126c2284f0187ba382277fc4a709913bf62748efb8d561aca77cc28906853bde2ea85ca9c47104c22847ef818a04a2391c2671c450a461488723087e1fba77ac5350b953bce05783fe9da70d5c1c347f18ba2172a3f0c53b0af51f1632c82b88f1b1b8471347238e461f123adc40d08451c8e3f886e11da61f8432f84610e461d6c3c64ef18b5e10e2777c5af05c53bb62ec82950ae53bae2eb85ca8fe3389c3f847ab85520b423b8c4b10a551d6e3f8805b00ba0c0419182a10ee20c5c3ad87ab05d60c2c2ed8ee983360cf2773c5d9052a0d0a772c6e10b713b8e2ec85ca9dc312d4259802a9dbf103422742919da61f82140c28105213b762518edb8332064c04c4ed981e20b4a118c27304613b5e25884d49dab0a841804ed388ba1f12768c28906753b3e1e783f701313b3602786810cfa38fc301800b03d53b2e1a783849d9317d433d4ec7896e14aa23dc47b0826113a762c177019604a274dc06b1d360632761c0d1025103f60b582d901f93b060628171028604a274cc0a100660ec40374e938a6e3a626ecc0451c91374625f8e929b9f37441de83c51b9d37466ec83bb1ba13afe20684549d7b0a24724435b86b60d642ca4ebb86160b3275cc3cd070d3ade2c485c29d6b) (ReplayFast.packedGroup 6 0xb8282bc1a502a141562588f4f8a723d3a829ccd30df5414620d8450a09f166460e50098b6e1bec80449f393e60c8c50047958a721e527dec1cb1f7941362d584fe9a2b345415c504b8b2e166c60f50498b2e167456950478a1614545344ccd83963332822c9e7039629aa821c34f071128c6537851714614106789821098af143462b46cd88e21b327eec1cb1fb93db60e585eb9eda160c2f546cd880e1b3281fc36318c140f64f581cb14dd12260458488a07716ac2ca8ebf89723afa2f5c5eb09913e662ec8f988e5b1cb436f449384e637a424983329d230a7c748503983a2077401550378c8619aa81ac45917e539ce73983eca06719c42f945eb8d5a17aa351c0830d4611ca818c45917a11aee34586ba8e7b0bec39e502f81e20b3a816c45d137940ae234846b18113a460e58e90910b11a423588848c33194430c502981e20562240c3d50901409e22e8b94a04b0d6c1c650238116121a810c09507f5407e067810a87ff02541ff4ee785f63b9a80ec6d5203701140ab4ba58b3e2e9280cc2730ad1405e2a18568a02b104c7f34f739fd23c2c7b950138a7633c2808c54108ca3342807c1890665403631085e48dab054c36a8156a017078426d4e919d220ae2804c59914d9401e1ea8486a00b165c2ce859915a1400e08482dea0030fa41f58a269ffb11745214a45948a29542338a4c948b11ac2348a44949f3ff45274fff8a3628b27fec45d08ae28da791c085011a06947914ffb8b3a166c5444ff982a6055c05581a49fef117422b8aa49feb11746004ff388ba2ff27f8c5971c6d3fbe28d85ba9c5705fc19c45858b5a07dc25784fe880b10142c28e2a9fdb14ec3f84f298dce0f9c28d8f289fd711c46684f0d9e1a1bea7f4c5430a1e159a7f3c50309fe0f6c1c24e2b9c56108a7f2c51b1e613f8e66386911bd13f861f5859f0a86144423584029fbf072c28a8fdd8b2e33327edc0fb05f6342a7ecce33057d333637d8df90dc2160c6664f7d88d23df27ebc45d08ae2f6a614c45f13612fae614845908ae2faa614cc2908ba2f8225dc5ad097616527eac041015a01da527ca3908b2293a7e8cfd108ae3f4e22e8be29fa32fb422c8c2a9f9f3f3c5a8845916d53f3e22b845d169d3f365f2845918453f2e4828457120d30362388c0c9f9301241b94fc7896a074c26a4fc588ba251a7e1c5970b322fea4a9c95308c22fca7e0c5ab0b293efe2bf8f6c9f7b1c4415f4fbb9f7624b422e894a9f77118422f8bea9f6f3edc22e845f124d3ee67dc8b5108c2241a7dcc45d08be24027dbcbe508c225127dacfb517da11844a64fb588ba117c4974fb3987e3ec622e8bf49f5b3eb47d7ca3908c223327d6c45d08be231a467ca3b08c2233a7d5c40d1f53012c7d3c04708453e9629d835e9f470bec14a82109f43260c4e680fb10353e7e1bb85131f3e16e2355c6ab0dbd3e7e37386b909cd3e760e58e65894e16647324f9b852e15ea7ccc29506753e5e38782be9cef39dc2bd4f858b5a3e127cac1cb1cdb39b46f64f938ba21b4a743c2971d0d1b4e2d486d29f23072c7c7c29f05713e362e885709f17072c15f4f898b86080c2b94f81853e3e027c3c1f70a0d317e2858c5e9f0b07dc28140af815e39127c1c59b16d13e060e282b89cdb0a7c7364ca9998232a42b28cc2912306140c088909eb30c147ac4f659eca16e2719ce330b753dfe28a8519145d247628a851912393d267a489089efb11ac6024f7b85e20b7a7bcc3051ded3dde2e985ca8cdb19b42dc4f75851a092a7abc0b902a938ee7378e330df50d7e1af8e3a8df3143c7b48f570df13dce2878c5e9ee3146c2da4f6f82ee032c0954f6d9cda16ea7b5c5150ad13da62cf85430b9d3d9e509831b13e93d9628286e09ec7105c2ca4f6188e2303a7afc41702063bc27aec5d709453d6e04981a4837b3b540de8e6a965f0c5c5974f598512092a67eccfd1bd93d5e37186fa86030c045084f5582e202627a9c1db09b53d4648f851512393d3e0ed84d49e9b1b842da4f4b85120ce27a4c18310b93d1e1f5856a9e8b165c2ce89fe8e77142439d400584a6001274dc09d1d3539662848e5898c3142c6304d7b813a35ea68cc59f1a313c760278f1c9a4700c469147238b921c8a5e2c50b178932fe0508cbe9e3f05d478f46b7814a1ada751c3b91d453a760bc8e9c9bab00bc6ea4f4382e6042217fc0cb05fd3d062848efe9e4302bc7904dfb8a763b5a3b8c5370ee109961328dfa8f77115c22e87ba9e7f1e2479ec05b00ba3b5279dc3dd04ce026279cc3d908623b2a79bc1cb04651d5e06b82be8ea31d5c22e87509e6b16442814f33896214dc26a4f318ad63c2c2dd4f2f815e394a796c5a30b36168462d4f118a2e144428d8c4c89fb12bc27e4bc78a12145c28a8bc6977b2f047888bbc9e5706a412d81e89e4f10342284efd82f21fba75fc4bb005537c62cb8df10b9d3a8e1a483a9073d1136069844d0c9d3a761ea844b09093a0e1868e698bae340a72cc4a71dfe150c77e4c618b32129c63085b68be317c42e74d7b805e35ea09ec13d031938fe71f81ea9c37112c0954ddd82da109c07f4dd784e60cca34ec59b0d3a10a224ec49d0b95375609d809d00d9365e0718d958c1a187a6c8c3630eb535ee09d8e9c9ad31104693c40b0845052e0a584509a4708b40374d1f8a761dba2f5c6e70b75))) (q (ReplayFast.packedGroup 6 0x15a436786b5098e0d9c48c471d85f60cea1dac3250a6e241c19283b5128a14d44a485b30e391c7e19285c9120e1cf44a589330a7a14ec45a89450e3e3e62499c907064a252439e894b0b2e37e417b88cd0a6e251428a8ccd126537e64a4873d1296249448c83f90a3633761f38dc28e3b252c28a871d126714e445a471d9296165c66688cd09de43e21dac907038a14dc4a2871d128e1cf44a585970a6a252478785150a7222d44928ccd119a0bdc0ee807d076a32d238fc2f105ee23847ca88cc8e3b17242e2871d0a6a252238ec4a70b3e150c7a085090d6a37e4367894b0ad20bec86a471583ee16b432ec4b709fd079e0f382e08c9333742da44ef860643b2192c90721e61b8437386b50ca21ae42f683250e7a0bec2ea89470b3e19244a284a70cba13bc4a485090a863d042b4826b06760c1487d44ef8e7a251c2ea82fb052a3e8c2b9871503ce15042d384ef12320ddc499465da1e61b843288649128a1cf44a386b5038a3d0487b89488c930bec179871511c216342c4865d09aa3e04466432591e60c944a2890721e61b843288ed7038a077c87e4325920e440c4a5859721e61b7c6f786e70bda1b8435a871f0e3a43d44a48325116a333446682f7060619242b38cd11ed60ef40b7826b04de09d419c86010bea23cc19188e121da43bc0e28e4709923bfc78784ab128e181c65f81f7191d43fe1d2844e8c93252c2cb910321ea252445a8ccd119a0bdc2a08543128e12dc29688f304ca0c8c47082a90b5a0b82192c90721ea2524881894b21e61b843288225051243fc47989070e3e1c741918325064e238417886490a86251c883c1f70421192636f8def0dce17b42b38cd10c923daa87fc1c503ae43fa87ac2950bb2440c4a58597220e22d466688cd05ee43d2883c2950bb20c1419d82f121f1440e4a59103128a142c28a8947129244162ec82950df9440e87986e10ca23b5c0e281df21fd440632c8e6aa1f722d40e588cd21eb0c0c19d50f3a1ea252487990f79f2643e287ad0f5128e43dc87d894aa1ff23cc87ece6b119943ee17990f991c20c8c47950f78a1e1bea87ac73d21e7389c4a550f19bce08420e4c1c91cd543be1758e2ea1db0bac75a4649814e0ef432450eb809619a2874c4e509c236ea726c17100c602e472650e782e204a2872c3c1069a0dea871c0bf02ba04726a6c0b51a93125c8384cf99a9a35242138cf8a1c312c429650df8b3638e286ec0d70eb5436e18390d98bb23bd286bc29f21913c2e78585b68b0f0a842c344058ca20a842028586a1ab09ac19d456f8a7a171c2b7824a8c6f06a431b8f2a9cb3167c72c50d3821e434a6e7c4651b9d423629a908c9ea714fc7a94d23813e348a004c04d0011434e0af908ea1a300ec02a50cf8612172a866c53b09a9432e15090c981ba38da78dc2631e35431e29682650a0d43162e3857aa1870b8c0ff82e8a0af018c0308085011a415a85ec58b0b1a0352142c2850aaa15d26ecc53b1bb2076c76b507d895e402e2d681f71fcd3e96259836f09a5001604f80049dc70c5c5014dd98a763abc8058ee31bb214ec2eb857b00f60fdc1fa85731f8e12c483d8555217a3e92771d00b1bb214ec7e38ee30b8e15cc2bd9075096241ec79080b909a6120c3348421024a0542771c53b1dc63c8c83e500b8a760dc4805507d8a7612c426984d506de0dc40e986670056108483e50c184060ba285fc5910b120b8a0e1c1ef0385376614282970a7612c426984d506e237640e98667210e0e8c85ecd210cd202642109051024a05d40a844f789ee165285dc3070336056285cc31710613b8e1838ee288f7113c22a847b02f2026285bc5ad0a0542d620684110c9d42ce0448f5aa14b05c43275089a1122e3a827c41506c1136625884d89e5b3cb482740e7861605640aa80e7214942c6154864aa15f35dc65a822b1b4142b61bb8c20a1570dbc2078422a153262422e898ea11b15442964667a10e42347d281b30ccd429e4ce845d13453d8e2d58f62a14b018c01550a384ca4132850c5c702b136d66d885cd1b6919a60338668a13f171c2b9497586360c5c4ba509da0e61f121a0c34108a60f3c243509b862227fa80ac58b20294136280904d1c21414609290508f8b104c3e2509984c2098c296509784c2088a810c087204142560bb8108a127012c2694cbf806632fa848c1770196041a334c3510055199e04b82228a9b15343348666a11f02f407f508d896214ec29685310aa63e967d283a69b9f0f0c6e7508b86ba0e9a244c0870911401e8038454824304840a9817301a9422659d831115a9421e258853b0ee214c40d9907a9d730e943b846c18d820b7a10bceb9042e15d2842c12308a141d62bd90750ae5417e2d690730b292a5682f8a94a1070c5c53a5081869e41da83fc2e5019f033c2ca507d824a1b5283dc5310aaa088a83cc0e7005541de15582ad005541ce1579072a0eb0f441fd5073856200aa838c3cf07f541be2e7859f166a2e1e18b8b868be3165c2f8506d84d207ea54acae706462a52835c0f105a9105e2d7841705621652718c40708e238c2834c59305c129e618b831b14f1419e1f38ddea0cb0c4442a4885910a22342388886a0c7223c830c4671115417e18d831715053bc60828ef0a0bb2f341f28bfea0b316a482c40c9818e03242ca505b811602540d250598562) (q (ReplayFast.packedGroup 6 0x5540208152a2fb011c02181569ef314e47bc4d03860a340a095c0c5025502be02080ae8c33037408886190c3545ee1778e2e9e230d6c1c44c579f262b2a628c5d71de92a2653c8a88989714d429c829a977b2ef47888c510a32144c6254c519e22315c628517988f2421262bc4c11e22315a66fccdf0a3237da15ec6b50ca20af42644f758a7a07647ba50ef860613bc02390eea2ef0c340a951758b2e30ac605c5970b3610ec60551738612075c8975171927211845ec4f19804e007407a4d6d80ce0f5478c4c8b9ada329c6458227194145be2e285c9067545b62338c1e980f301c2358c24a2d7309c8158c34926705c4499448182f212028b4ce19090d44ce2c5859305c53ba62ed83071dd10a3e147833a8d2314242538690a23314d43b891190a553b662a090e09b330c2c76c47478a7244cc12185410e8d33ce2d285ab0881337e28c84cc83c7078c07982d28a7f14fc0ed8cf098d70ef40b785fe908333cc09b8c6a906720cc66f831b064621026b7c307067d35b66b68d99045635ba6b6c22d045235b2759c0a51d652f1618190ee977b2ef45e28bc71795459e0228668a2bf156c1eb8530835f126c0d74ecd87ae098c8af424587760e3c1224e638a72092a1bdc0bb06f506be1ea81ae89f70f5422583a680273b34009837e89ef110c24444f389e613ec2ca44f189e213da705c1631c15180e1df825f0c050dee1318e62801300241bd5165803a01528b1c38f1d413cae16c8f2aa2c312dc29384fe819f03340674e0b877a382a8afc0b3013145760b082530bfd456e0bd81089d3f029c2b283f283d73a7c0f55159861a01cc0ac5127852e02d42bd508988b62f6a832c95508b630c2275cc5f0d5613aa597cb2f17052cde8938ad1966e0c445684a8f959a2e141888b3094ff29fc547832315c129fe18d831714fd2a06893831b062e2a024d6c97512ee261419189ac92eb25d44c183111331337e419906510c920ce419883e952b2a548444a8d951a0c8c56f44eb894e13aa63bccdf18ee335266fc33118ee337a8abc359084543ce1d490f2a2ab169432ec5510cb942e63268009002300441bd4833a17220ca841c317063629f273ec0b521a131be18d908296272c4c55b831116d11bde37b83cf087e408463747d58a6a42642aa85728def10fc29a8e7d0faa17442b885510a82119421e847f081a108c37b8ba5977611745ce46f781ae2e942e786f70ca245545c98461123203c45148e6f15dd455606b845f08ba244c0788a271cde2baa5d2c5a11749454e433845d10d13f0654c846111b539f629a85d11b2e15ea3eac5d10a6a15ec3ea8d978166440a3eac5d10a6a15ec2b885511e121f541078d971b860e3c6d94d9787220e4c6d74c6f887e31ba3eac7d50a6a17442bd820f1b751f5629a85d10af602cc02a820f007e36ac1ca8db68f83365c08e477f83a63cca3a9c40b1f811c863dc83170efd1c3603380651cf9039e0308023002e008469087210ea6039c38647bd9a421d563aa87c108ae1ef23aac45908ba1f523a9c75508b21d4a753c06100ca3a9a8a8c30b01e21bfa8a7c5c71e4545361468572883b10742ca4f358b1a3cd28a5c017010a015274bc5ad03ee3a5a380c091011e019c0328700a29304dc0c64ed1860a3b4208cc2f102313a96752852ea28f00a401382b2a28b0a3429e86f10496171c37e51438a7a1fc2889c4552226113a8a0d141162a117c478514188b6115c4794fcb9f96117c22d8b6aa27f28145838e6d14ed44f622e846111e5411e03280671d251c7628b871c81b70a9406d82ba9c1f02c47894a61a08e29842878a6281ff02f40b680fe835f112c70741a9835206bc15c4e5f8b3a397c7c7513b8b060ae289cc325129919ce33c8672a26f02dc1255063876a30fa442c88520c6226289ac5ad05d144ce29c84b70a5944c6039824aa257115477e844e8deb006c37a4f1b87ba3c6a846c491031d347625b908c98ef44ac68e8c76a25f0bb475a512d8aa23b1a790c1511e42054a895c13b18ed44a62c59068a24f2e24571832315210f361e6838aa24b0bc4883512386ce131a63bcc83026a31da68ec1391a393c2e785856aa24311644594e8b896214dc84c8e8aa23f0c1c0aa511d8382088a33fc3d50cfd446e1ea800ea2330d541b95117810e02541fe51158252443600c910ca22705e4094511182f60432887c04b00560dbc8764c7380ba016c639510d804e0dca885c029004e0acc362510991be116446e5103807e0152403c947100e062448550fd816205cc0d24ff99ff205cc0a950958196425270fc03b1c3d43ee05881a4a1f30434085808721ef006402a460787a60d5c1c64013801a004c303480d901a2df4432818312212036406894d03022262406c189030a2032870c53721c113ae28584ea88db151c23685cea1eb030c08550f387720fba876c04b03c943562e2876e9f4725ec19189889d6f0be40ef8fa3059a17242e38eb709a93e8e2c685910b86171426a4f81933a0c6c4e44ed786060bdc7cc4e4785da0aa46fcc5ad03ee0b82666c4b70b2912e625c83830a051d2e0788f048e3f150c77f86b50d9e1d2a38ec3e706ce1a462b38691098d0ed6590832315890c9648383250b921c7c1da894b199a1c744a44ccd85f63e62499c0b103411c7649285c50b92251c38e826b0a8614dc4a284a70a12) (ReplayFast.packedGroup 6 0x1c7e284871e9e7714547b64369868e0da2792c5db06793c1632887089d9317643f04e578bb60c1c72b4ea98a7214b274cc3a708860472738c593084539860ef8f329beb175c6fa4e5581e20c2c2118593059d37d629e90ce9acb129c28484c69a6b012480d4cf58a5614c4133911c99df118447a44b588ba2baa0d8c4b50362135266cc85b1cc5328e59c851715ed027e0318f54801b003465880a71945003604f80a11b4d002685c800d0011112622483d521152fa60318df517d204aa669cd5b196604dc69a4c0d8b36466a33acdeb08450dae33d867506d52fa62ca8b9588361064015435d86ba42c21f9c3bf0ac60fca12bc4b11422464a10cc45d08c244e20d6c1ad04ae08620b2cb9502ba059467a4b9599b233ba4f5c539097e087c29649e79bce14b239bc3090e6d278e6b2892b08be2fa246bd1571d923a62406c0651e750ffe04383fe89e7235c27988fc8c3f303461f460b88d2119c5d4423f99a616d2115cb9508c2246a08dcdcb21d23632072c3a301c903f64f389eb0a12278a072c47708a501de67280fd00ee08ac184830301ca1eac3058cb11d8a34cc09c85c70b92046c6ac820b1b4e370c2bd8005066236744868f1504ce15846e2411b9d8a34cc0b98ead033e3c5405b8d9d000a369a072c22b06060c2407e8077056a339411f80cd05a2182c6588ec51a6604e401780bf0236187c30680e482373b14699816709e6046a11fc0fd00ee3b146998ce5047e04d48d7423f84560c0c2e3807701fa041c75881730946356446b880c8457339407e80771d8a34cc71782d5059e3c94156822b1b4e08fc11b81fd196236746c4802f027206b40278e55068a40e272ac0bf00b6178c30f8ea884570b3c15682d51c5e339407e80771d8a34cc39b860b196204e40028d9d1e2a024c083407780ee08ac16a81d70c1508ae72a807780ee03f46728cb11cc235cc16a82d10f560c2418182ad0556439c69981391e0a369c84b8d9d045639c2782cce5196201dc07e8e6105a20ab48738d3302720b5418183090f5635cc1168e71914e22a418888aa9cc3383c03b40e1899e0dca03bcce51a1202f415a8d59021e057c03b80e1196101de03b8e55861203f4730460b81fa010c03e407799ca34246ac80fd056a0b543058cb1008602a40eb80768c17057c08780bd01c300bc09d809d01c218342fb862b1ca903f618582d503ae3a3c18582cf055a32c467282b502660c2c78282d501fa3424738815881fb082c6d380fd021e383c6ac40fd817a027c01780e10c16183430785f700d608a46ce826501fa36228d7c10702e6356264ec05d00b232728d5c2ed1e0936662c9840f082240e46cc51a58b1a164427f514d8b8e17248a6519d838a39aa7bfc30d11f60c147bf890ea193143425391228387087c25f81c29eff0c5c4ae40d588b22502069c0d301a93dbe22f90c8870f116c7bf412d98de2be2069c12f01a6009c2d7919d025a3dbc04a81791de246941c351a7a0e600ac25f87d6877302841dc50c988ae1174491509b88ba24a27bfc4591249354647580dd108521864868a2101ba21825a7c3d7074d0906030824081ab16442c7810301a924165a7890508b224025a7c45b08c22d3a508c5591d8d235e27988d691b3073c0ec802a89e7354446c8910837706ec27981f70565236619188d887730eac1dc86be90b710ec42d4907a136284242dd1a71efe165c182830d120e117c23091af23562b7c15090c910b546be1828309151d46ae18b8afe920f46ac4798317120d46ae22e91ab120146b618b88c0a35711748d4c31711d913ae2cc84eaa27b44f457f845f11d9469e21e830d1f753dfe1868fb49acb1174230894894633dfc5184d51862e0c444734d4b9aa2352c2b08d649aa315942af8d50a34b13cc17451a397022cb418b8c52a3434434211425b94820374496425984b609646be4809912a21840c28808a33f379c0fd826921c12a3e5048a1b062e297a53fca7f151d247648e8950a33b0344097519b8b3a165c55b519988b22e4a8b1c0450845192628d8648a29305748a450158b1e4052002c1670009333e1e08cce9a07176468151578776458a0f1c30903c53b360338ecc897316ac25c4ef387963bca871c13521c53cb62d98f2c9d5f14dc757512d8a6a44b2639c05918e504c60bb8130a0df3344837447b882611ea83fc2b120fd41ee29a907a9f3f166c7cf501588324052366c5a10d993cb62cb8f2c89770abc25d4bab869e455a5cfcb9f176211ac5d5448188961202712c0471c49452604e9148a32f01141a8837284f7027c13d806aa32b03bc0748ebe9bcb15042c246bb8d7637928b4c53d1bfd0d0e1838293032e0d0a8a1c17522d11cb61869142873b1cb42da40f9873a0eda07bc0f901ee390a147c3050bb20a3a62fc59918c20d8c62f86e1080a1b7a39dc1cb0e75421623d83a3013211f484251938a6214ac133855a8d23150c3485191816e06927a0c43f136326c422e89ae9d6b3e5c7a042ef85de3ad2614cc291159136629b84d8a31f0eec1f742bd83960af289dc1cb0d6a194489d84c8a31b072c8c5ccd31c4d0a1e14385d91add462621a9094a3070e548c151878a2e14545e7518585260d0a68ac2a11a290d6e1ad83849d5b02247565183876213145ca51818156394a5a5c31106462d2a73ac3cb074d0f0e1e18e74a2ff)))) (q (q (ReplayFast.packedGroup 6 0xaa40ef84d505a212cc53143d1900e06040c2889283f305cc6ec891903f205cc6ec851305cb0b941e841f982e614ec68f901316fe012c25785ad229607e25bfcb7f02e507e67d28fe703f22ea25bfcd1f2026012c257853b22963e94205905e91a323442308a3c90d711845aa417390d605cc7bd91b516fe2fbc2898af097df0c5c595494f929e11845f74f7b82e621ac285851917922d1418b8af296ff2dfc2898b429daf11745804947862e2dfa1e8c3d1128d386622e887c97ab11745fd448388ba2f521e8c46117cd0b9622f909a832b0064724417382e60b9405cd14b05e20a5484f903b06720f4405c8195013209a61349040834314d42bd4173a18a0b942ec8ed705e20a547cc8ed1067240ec1838e19017206840b8817502e63dec85f913303de114483d848323b3108c78c83a6a3af102c21c51b59786144c627461f8c3e308a862c2f1218945be0c88307024644ae8bf8e49223d44560148222a18b0b9414a909ea163064419e509f8bb245bc2b9504b8eb64454793503b8bb23c9419d5023881a44aa80ac95513ca01a45fa4ff1810e408a7e0c40d0b293c962e490c4982f290c5d7c45d14bd2eb601d8422975337ac82f4ba78b92427a5d1c04104952d2e42d824894c703cc5d44a31890e05e422a486b85ca130e2d681f70cb910a67e08b76880b103481d42e58b662ef453184290b5e21ac28c85b3229607dc17884b905ca2d2c8da8a310b2e389c8c586e10dbe07142618d97080910a621485b31779247623b8098885321ac28a8519174e24740fb85ad10d6145428c85b32296298c1788b4b14620b942149015175d247648e886b0a2a412c28c85b310de432c8da4429880e16b417084710b2210a248eca6310d6145444d8f251239298e43585150a3216cc5a58b47062e46d244dc5b308811a86175874a8853165c2d690b709fe0dd42a084290d423342435cbad087621ac44d85b31fe22e8c4a8489ba3ae21ac60b889b0b5a166c7f8895103ee0bc459690cb2162298a8ebc86b23452fde18b8b2c975303ac015486b8a1e21ac7f8894f0b662e8e2308bf6833b06741788293067128ae49d8459124d21ae28d8ba30b362ea42d6851b1fe216cc0fb82f1123646d443590cb145642c615482e0a02b405485851b394ce22748658b30a30b242422d8b6c9fe32eb479291a3175a2ea4792c30703360bc47924ba98a3616cc5d44fb188b22fd25d9c4770746113a578c31715e12eb65d68bb29c3b12dc82f4bad975a11745f84bad9f6e46ac2d98fb11c3a0bc428d85b303ee46d45a58a2b05423fc48c5845701ae07145d68d97202a108a81dcfab0db93ec622e8bf69c3b3ec470e8fc188ba2d4a70ec5b3062e117470e4ba9a36a2d2c18b8b4285cb0aa45e28ba901860b925d9cbb30a3630ea6a8c46b0be12ea681c84ee935f105481d48db833a4612456c07506e518664568461135d0cfe1458d50854f236c145d1b31f820a9c191828b064623aa153cfc1054e04b48d9892123ae24845e1859d0bb210ec4398ba901f6476437085b50a162f2414a8ed7146618640bf833f0b9244128ecc6510e123b5c5194fc1a3663f028ebc45f177546ce09690db054d461e1838c509ea30e942954ba1973e11a42388ba09b3345446cc42a7854e35465508bcf06462bda46dcbcf16920c6c55042a7a366477c1538b4b230e236c5188f510a2a165c86b886e91b70a9c8da91df2366246c8ec843b23ad0a9e8ef91b31aa2236c15383230b3a24845198e3501ba21ca46dcd51154627d446d8e3b01ba20d26a8ca751406167414f8d511c69477e8ef91b516960c8c8c351dfa36604b48f091df23ca0c8c5198f6d13720a245ce845d23622eea8f2caa3153e27d47ef8979051246c48e551e195e22bd45018af91fbe261c14491b10969475608b9176a36747848d991d50646478e4908461173947867e091b3a3c24754096832323662e928f0c12d2366472a8efca9d06462f0a8ead1d5025a46cc25a51dd8de23d628d8c5db033635ba8c3d1b115392d2e5e191871799155e2ab8559013104b60968a85025a2d2c56b412d825a0c446378aa2a36f46dc76351db830218625c8c45f1451244e5c8891298bf129c62f4917881640ea489c91708b2244a8ecc45f1765475e5e0891b174621ac515859b21952e4e21f89199232118422f8b929233246422e8912a3ab23ac145c46115d509fe13f828b0131247e5cd8461123d474e47f8461167936b60458095033d32ae8e98dad07560ea46554dad9b5a0ec465751d3996236fc1d68daea3a3093c6be51cf8036088a80dd01b02ad4736327911ea3972a6c22e8a98896b12d457751c9887e409a8e3cb3d08ba2d028e2d07305c9470e5cc845d176d42e685c8bb4a3832e6c22e8bb8a37f28a422e8a26a04f409c5d951bda37608426cbcd97042146ee05980549ff342447fc51b5a36a2bda8d5c0f1235528b67328a2ca373053c3788158a22f024c88b4e8985263a22880d1010d7946de7088506a22f025488b8edca18f12dc86351b595e2145457a51b385ee3ba28d8ca9f0a2a2a825c8c46108b62e42632c37118ca108a8d7c07d0ed20104211519ba13202b414d50ff972a43fc01550e99ba2165285cc45d172d3b661098ed8a14b14e42e55079861a261a80dd0a502b13dc607690789e533ca47b84f5581860422067c0cf0211) (q (ReplayFast.packedGroup 6 0x14349014a918a6a41ec29545338cd241ec88c407d818e07440ee916b1bd601f425e81df03a20bdc242916d0416080405a80890116110429985a5184a140c2e28e1119e914ce11180270216156c1c58c07112a11fc608891908fe068c90183030a22352c5cf83d1152112160138be080fb0bdc06381d103ba077c03e412f97020f9c5a941078126021c14d407da2d604bc167858d00fa041c8b68089010e022c11184850a65041e25e83a508f901f68b5807d004e041c8488eb10126021c14d8f27034613cc63b8fca825f45ac25e8deb058a401c7b185950b4e0a9c5de916d016a022404582230ab6301c70388952405031e16682d5018e47ac26c40c7859a0b541558a63200e03cc2c8858d0b26031c29a8cf51c0e21bc097808922d904be0fd91bc818f0b3416a80c70556298c803812f22da0224043808b0446041c2428533044603cc5319007090a334a608cc11173e47ea669c07d05ee46f410281a319a629fc09689ad0a2e322a669cc1119a613ca299c5910b1a475c1ab83830ab614ca803c3a520450c0e1818c109efb088c8af4be1874a444a22dc92d08b62f8270ac4bd0a5e38542ad4c07897a14ca4abd00708a1187e5fc846112ad0c0e181861f0a123df48f3461f980e30cc2338c1c86070c0c284861e8607301c62142f785ee4854105830317420ce290ac30305aa397419c830305aa00ec8dd521383ae41aa24ac3eb0929420602490809ec712dc4d7cf63135e00aa908c00f2325431e25b87529743383c5d04bb997962e6c1f48bb890df1544863486990de219c1f48868912b0124033835122d521fe43f889507ce21e2907ce111e2e1dc28b5d07722d521fe1f283eb10fd3d6629c8f58a41b483427084e31b7948366c284df1b1d457e8af852c84cf099c111452f8a5a14bc0338dd09743397416a4b9f9a160b646c5460b97422e7c3058bbaa4170f64765516d9e26015407982d491b7176c46d4ee1884e36f2608cee1182145ae53182ce9d1b3a34251502b87ca2ff2608cc11188e11c48b54ee1a05645b48b54c258b4a0be42e14be79dc241cc3eb46ab8d5616da5eecc2517ba115c5f35013a02624a2890c939121a117c22d8bd89db73b6c8bf49bd937a118489049bd915e116c4de48f1a4161184478520b95fa116c4764cef99de2c02904c5990b362d8a902c1c5046547967358a7aa26307142f54d9181ae3642753c06500c209223f7cec30fdd0a06753828122620262478c45911e124e6230845908ba24e2463c8c708c248125c8cb9111894576042808f05353d1e1358f46a213116442450d7830221aa846c43b0bb92f961f58be4a10b01cc04c503fa07e240a7a4d1e522113a06413894988ba2092481cd991d01200e481846116991ffe401845d0ffd25163fd84611049249677584408243042c08680cd0241248e7d28388921b2494491486b921a06244a44807900e0f44435489186ee36ea402c80511223d245bb43f3814e0fca31bc0a5128903de02680f6809f013c31b441388264212759c59d21ad028e051915c9d17058c759494582c64232484d0471d150d961b284a9098d2016484880503122512903c3e71bd1481622d8a36a40736cc6dd838f1b85054e76d8152a403150479451ff8b261044207903905a147f62308874922324442308b5aa0d70c2c83551fb957e115c563404983ba012416a511f833642ec062911e9f9b3f5c7e6516f810e45ba204c4090db542262e285c7048528ae51584612111256e5ff846112b5249622b89249ec32fc42308950966f0c3403a8f7495032a0459b4c07980e11a47b047ef8fde0b3a8fcc9c908ba27728fbcb2908ba2c228facb5b218b0c445844edd88ca3b727b8c4791d0d03b607681dd03a23dc2076c30b1d760b5407690769ee30c2c7b89077059d0a1e043808b032e0a1a46ed0c511ba117447051f396a611844844fc588c23f12612c45908ba30925efc5190a26253a145c5b3051524ae5ef892b08b224fa5efc46108b62f7a8f8cb5708c224328f7c489094547b651f88d388c2234a8f5c36f0556298a8f4cbf508c225528f3cc3108ce3062463c8c708b2232a8f2c46108b62a928adc7530881431622f90c488fb102c22784551f8211f476150c588c22a9a473cab108c2239a84dcaa908b22aea83ec9c108c222da62ccc5910093ffe76b8b209fcf11745544c5988c221ea471c8e308c22aa2599c08903ea4102534ca1b08ba2852061c0c322b51076267841c8087010c0238158896712bc311834f1fcd05ce22e8a5a81732ccc05c8173096629a4862907d179314dc7d244b383be12ca534ca690a1e3ffa534ca2f0a2629a2599cc591666146c287817321360dbc83e8bc91e6607148c58af2a1373abc0b94c5986a605ca599c0b902e6452c29b8f331d5e3e947e381c521362ccc2898bcd23162bd2599cc5923162cca8f0c5db1bf9477e0ef912e9caf0a2472b44b38966172489743538b5e452c25885371e663abc7bd8f4f1f8e46d4875835319e9431625781f70972105c29b90c4a36b07840e9802aa18b452c6788fc703c200aa84fc1e11e6510060448400a13712bc1b88ba8a0770c2c77540b982e6415405c41f9812a0f740cf84a2817305cc29d81f91bb202e4259830f18a1404e22d846117b93e6623088c49ef712c420b45538aa6003a5bfcdef20dd12ce7e3914b05da) (ReplayFast.packedGroup 6 0x7bc0f98f7c833f0b4c02491731cc238bc3d585c903a20774156819f05a9039e073802a85db163c25e8c9881ab116c23080d485cf102c8d041df803607ea046c08d22e6064a069c87f10d10236046819323be1724702808d03be064c17684210f55023616980d3011a130c024408d811a07440ee819305a60be417380d30a6a16cc0cf851f05962492173c2a905cd0be6100808c833f0dcc886843881cf2e541b0408d83260b4c3d582a91d760bdc15a82f901e603ac3eb8dd1010a02340cf80e685f3064c16987ab1cfa0be220bc7ab01d60aa475d840d090a298c0f7841685f3064c16987ab01e61dac17c44178d820b7c0bd8ec51e4d0be60c982d30f5603ac07982f7021244bc2e382a91d7600ac80382f90d4e2e7a17cd1411fa20c5c48242c78a5e01946e88f51005504260468701021242fa0f3c1e71cb109a60e88b9517c240e2069c19305520b4c6fc82d30326202c0e882f703ba239c0e2874b01720aa406980eb04d21f5c6e8843b0ea909a64828f2d0b6a1b9c2f686e10d6a09a417c906484d3133477f892b137a0b1c80940d3838a1d2c05c8e2f0b92147c1b1826901a63cb42da86e10dce1ad42f684cd20ca0be48c240d381a6105a17ccbef05f22fda473c40d1a42202c0ee81d103260b4c3a5848522d6298c2e482d50a3d22161b18cca9017064c89785c905a61eac07580f30e9602e415482f7058a1f5c4058f2d0b6a1b9c2f6892b120a26f480c85410a5e09948de480b832644bc16987ab01d6172407982c50e021d2c8038a630ed707bc8de46ff8b36166460a42f9862e150c80c899085a70bb40c942c7875e37a20c9ce61058e064c6fa82d2858f0bdc0c982d300920be454a8535207629fc0638a8118c20d8c77588f1058e1d6a169c2f705a60b3e167908315190b4e44282cd88ba1cda160c45d1699083e166820f0312252a107c863059a243a0c9ce6100920be40c982f70582240c10742c186c62ef45dc420f80920be419f804905f2064c17b8bbd177229fc1b388e68327083c024820d040e0b0418586f101e2056416986ff032606642ab91a48ab313d429542c3a06a30ba160c2f70585083e02482f9041e2ef417b8ba112060d8c5dc407d80fa202a107c04905f2081c10782c70882102c25c8423054f00fc1b9420f85ee012417c820f041a081c15386f105820b4c2c9858d234a2a544f385591cc62fe44d642c18ed600ec1608055010a3afc8ad4bf9a23a322a4f3c51b0a32468a442d1f708ba2d6c1888ab085573c5c1e6857083e33b7c4424049809217242e382ab13ce07c25d5ce290b16108a589cf1304162c4a0f8cbab03e20ab25dcca81152a29fc66590051bed2eae02482ab0b8e1724079912700a92e8617b81d696270fdc2bd49e7807e2a4c7cd805484d343ac1628268855b0ab421181d103ba0612162c4bf05890b4684c829a8557012415582cb03e20c240e881dd0a3e077c2e482d485572e840f882ab08420b42155c0490612172417b859105563df404490991626279c1084ba180920ab407580f303e217248de8de70a5e245c02a4b9fa3de0152156ce7105a107c673080490b921d8c18481f123fe108c15681d1142244348754a11896e284478a8530855b01240f885c90ec647fc21184b706120b442c682ab055a33d4278c03f0cd10b0e279846111cd07c602485c9059603cc18482c309e207c48de48e391c633bc19191e891cf1cdc47390c512211cde39b832306362b6239bca77062e2a1a278c4b70ec637ac278852d0446022402a44f189e246f228fc18508450b561b9910d0cd212f413442c59ba2147c032852e83af13cc7dc8fb508be420a029c71b172a1142024c053009240ba076d16d174239f48f7404980a60b542c8870101da00745cf873705560ab487f805303ae0b140248e8f093605625cfd06b00a52c4e299906d04211cde16281d7055a406c36a8e49010e193a16ac053205e014c589873717561cdc54482d496274544076473781e2014a024c05305ee012439b4a91988211745fc4a79894e139c77d84c8912b416c78f4049809212f444a852b0a72301c13280290446022484b9040912b2254029404980a60bdc02487379e4603b2024c05300920d3c72a42cf96522df41888aca84d3464c04b8f7c809309a475b8a7900a63954024837301e236641aa8737059e16342e185c519e9245e044808b0ab5147e6e885250a3e023c70a453384c60a6a134c2f700a63c8c076921304d20074013802900a6395421cc3550a6509a648b805305ee11040788d99059e3fe42c6843907ba3c042ad808904d1245e00e80270046014c220906b122e2a261008f3494f3014c03380ed112b0d4472a47ef96262a241918a7915b50d861d28360883f37845dc42cd830606045bd41858b1e1c046f5407d912e06144314053a2da021c3f7807d016a0bdc0428ba100a60b3416781d114c603ac20f843b182212645484053a2da164c17b808500a60ab41558b9f0cea225488988f0973f45b417b808500a641dc04387ef173e01f2608c4a317c212225cfc43b1522401c2444a919e4e23c6478890506223d2203ec07d010a45b21abc43d1f7501f603e81d722da1bc40598e62818f347425b912d0aa2428a03ec0c703ba077c0e882f722d601f429a87f122da082c05a85750aa2009c25e8a910a660a9c1ab8a8114fe))) (q (ReplayFast.packedGroup 6 0x1a412182d5064a14e405c84611f72230c62f890b0b5a07dc488843b0df61b9c8a291d303e617b48f883878a821ca2192c46111d10b5612180b900d211844618f6d1155090e121832500d20b52192c0690e6d0be645d8b5485cb1bec37385ed0d72129c6308fe9071e346216ad1f515610af629a86fc848701a423084f2815701247d6406980d23ccc0558fb684333db44ee40ab8156142c28a80690432090c4f180b90a6a441443e89291d662aaa121c049147e278451e421980d2105a055c0691f6a0b54034832f0df61b8432f8219057a0c1414482e508be243420685391eb244f412183230426087446e8ed505e2045c2288455067202ac6b642e580d20cbc17242bd870e1ad417c845f121a0af445742f98d6a26fc5ec82bd857a364466342e58b2e0c9443c90cb15fd0b5602480691f5908ae1f38791021316b40fb85410de60e5a034c2d505ca01a408484ef1e660be42d681f70876233c5158c5923d208ac677848508ee165c86584b7070a254436a892685f33ccc08480b905e20b943658d77196a40544c090af045a36a484b8265003646f2172c2d500d2042417880b909de10ec17c82e50c323db44e484611179186608484ef087602e43fc89e685cb3cb46bb81cb0b6e1b841728619114a27144e189bb094e1fee2a18f9e85f30424277843b00d20be446387f9890a12dc80542f988761b2c17880b920121b8437386b505ca17b417c826b11a21fe480b8a3e85f302e440a42d59c063d62034cf33021213bc17c82f1052a10ec03488cf114e3cb43658a2b18b2253c1158cef219622dc49a837708ee0e2c3fd8d7080d301a408484ef0876229c17c8f2d01720b541728f4c85ab02e47ee8619114a270c62f82d4914b1bec37086b51fba118486488b880d3042427782f1052a10ec17c88a701721b2c03488158df61b8435a89e7102a2292453c2952249205646488d118c239941b1875b1e320e243fc8a2706ee1fee656822d1b451fe623090c9118901a652188d512e601a465a42f985e2176c768410982123ccc17c85810ff2146c14547f99e663d822c0c519051510ae02488c685f33ccc471810905f21fec3ca8f331eda10ec60688bf0b6e1b8436f86b50ca2194c2c0842b0515160640a897b0e1222ba215c4610f223ca43fc88a71162160407d85cd085522fe4c188bd1d66206a3fdc79502120be4024843b11922294799828b08b63d142db86e10d6a11844958f2922461fec45f858101f6241217cc0490f2a41248f68f4d0ca244ec17c49e78df61b844de913b118d04262ed8f33052a042429a85730aa216cc5ef833e8213340c08489e18aa214d47764485881a1212486c9391219095e29b8256870f115c1c349df8b262fa20ddc049037507e604581f88dbb012436e49b3814a382a1e8c32f07a11c6e38d90fe84af025c12b42e58d6a298a084c2e51e663edc1728fb505ca4014024832f13be0422172cf3305ca012451590050b6a1b8435a8a3514c50b9680285b50dc219441728541052a012479989e713662e7c6f8846513c1279e80285b50dc21ad402489e714c72e8489d8a629743290c53690c91465279e799804905ca279c5cfc5411be2119480285b308763c9c76f85b10a463f0414e80d1114a38dc06b875b15bf1bd415949e785ca15046f88465052a27863658edf0a4e322a172c2e51e66279c4f04a6393d2298c4dc49e180922782084c5b502121b8489c881712d23c144bf42e593ce3ccc1724a8d8a6a15ca531d0c9139128d64de8a2b1fba231a4f3cc51052a2e9a4f0cfb51f6e26f44efcfdd1f5926ce44e895514ce1c2456642e5881a40140248fb71366129c17249b38b6a1b8435a84c706c6108c06b8fad1c7244f240ccf2718c6412a365c7691e5e46043658e530eb620624c0c0b90df61b9c2f689df138226cc4b789e1230e41f24b7c5430e511c3e3878cc6925744ec492c46111a924162e68268914b2294230896492073484206905e91e33a3c0a8447788ee0e8c76f48c9946a118446448e7a08e1364437cf7b10dd22ee18b8b029153108485e4553896214dc298855321c121fe206875b1d82255a437c37106de2f9a3d5c01901de406a0cac1950f5521a60cd8307225520662ed84a308761222405c7d708811f0689390748f57066c88f91cc8ed705ec7934167859239ac76a8035017e059c3e0475593ee11744fd46c18d82297a3a5c45d12c91c06521920714651b5690085068d830c8c50446a78166092a31dc3e7200228a2297cac7164a0c8c623445b948627dc21cc3231409105e1978218873b2eec1f38bec86c31fbc096837715010d5e47c846116090be64b788bb13021c2440c42d593120b4e23088a8859714d443742ada1c21dc41118097001d0a060398f5684d3166c1ce41ad9c7a18ec0d641f3896e46da0e8d17d0da9067e29e828083272b6422e8ade8213117c22e88ae8093064c723804881e742b45e7408d9cfa480a024c2d3011a46ac02440ed97e6117461e40eb87ce2f92046c08d05a6067c07580f31a4201241348416811b03b4046843b06ad03b6169804901da3e4c0cf80f3021211020c2cb2f18a9042673e8e5d00aa12247ae40ed833e03cc169804901d604246e89173055207cc0e881850b2a16a415685c508820b4c16580ec855b07747be8089213241020f9c04922e644bc2e491bd03bb) (q (ReplayFast.packedGroup 6 0x3eb2128c3cb1d5e003c23c902083eb094468d418390d6060c86b8b7883771304142808c837307dc85b834f007e417a046c4c3096e1c342a8912d1a3a13042d9904d03720cfc063914d051a2cdc2ba8deb07963a0c0fa902107f61b0c0cf828122b207fc67980c503760232142c0b90b01088e11185d71189088e0d982230112025c1fd8284918b06cc11182370aaa2a3245bc1b30092079212bce9304ae3c52265c1cb099509161d88e0d048922c61c7918e8023183c33c8427078a00446ee486197ea2aa418d8b528ff3416c48b8f5b0ab51c1e10e82488c17126c873845087a3416c361438982b222c40ab435581123aaa181c38b0712022c8b241ef83de11040ce835507a200ec18143d18de211042d488c10b850d5622085a903de0d5470f803b1e3247121aac4410e0e108c01f830380aa021c3fc42e3861a42920f7c1ef1f2611020f7c1f7088216a40f7819d0b86171c37882e31182397407780e90842055402a808701160e2c073864e85c711042d483031e32387c01d907305c50c0e0d186f1040211042d483f906aa1d6c211847f0606164c4028f1107a2182c6e38d75196636c48c18dc087a3480c45b850d0a2e0f444304355888216a42e185c5007e44341b980550cd20d5404591929183171c850815702e243ea181cd5d0606356a45fc9d908ba271245ec53b162637ea45ccf6d182d22be03480d4833b22e4457819c8a5f36141e28d8a833b0bc419c819d1e260814894852e915f22e40ce82f11cba01540a78019115d22e61798440916f3394670838f19c522d66a58d631ace158c6a743db9e8e0f6a458c171232122be7a19133084522b62e986d291571a1c36848a78a6e4782452c51112dd12367f4848d1ed11abe29d8fc71e663dec84390eb1d5d1256839841c87b71bec37486af1c561252082c5ad095e16140fb90b707b62294744810509663aba452c1f7095e16b483f90b7220e46d41a78eae8edf16a42e185c50ede33c425781f70c4641fc1a791b48dcb07948768fa68cbb117c37242df8b5a3474132865c820b041416f487da0fe00aa0e1c2af038520560778d3508451fe682c90028ed70c1c85847559fe63112383c5a920d11bf684a876b0da9039e3ad80ef01d2374407346bb86ce1aec86446f394de142453545339372072c51943f5922e14ca0fcc5d707ea07e42bb441f883e31148158bca8387073c0e146ed81e6316a36ac40d12ad1b067fa8c488ce7165c7c143698ce60da230dc21f05c914be6cb8bad2379116e03a87aa8643150429c81f28483019412040b7816e027a046c421011903e602480f885cb414438d40f98982160407c42798bb245a210cd0b50845059e1c1802a81f31b5407c82190dda0454183813304f2290c5ff8ab116121f345f687cb0b761b9c2f686e10cbe194435a8c5f1cd639bc5fd81c5038e073406b8fd108ae1d6c3a383630426131c0b38ed509520c8406c900d023909e622e86ed043203e408a8baf0b761b8432884c11652317c7358e6f1886071406b8fd119e61d6c88588ad1eb103e610c853908b616cc37d86e10dce17b407c827908ba1944260828b05ca0fac22b85670a821b041918b0315fa3b1c89f852f0c351b0629c8aab14ee2a94763918b1cde14be0e280d71eb2465c3ad445b81f2117422d42798daa09e421ccaad06462c1213cc45d01f31bb407c8aa706462bfa07cc6d50dda086429786fb0dce17b4370868d0d6a165c19781150266130429c828b06ce1e441f3872919be129478585410a9209e407c852a84331bb421c82191ffa3db48fc42198432297a21cc6ed0d8210e47b6845d1f4510e63aa845d08711b063608f6d131e0c8c4bf46c18d821d52376c795022a1c1c2ed86d50dda0a4c14188690de6026423b81948de705e488b419590d2065432746eda362045236ad0db0229139664a84e519751b2e2538f9e8afb072c11f4115898201242c08417022a15f450a89f70636290a2becfad022a27dc2ce8069038a1b2c51f8f0f06c601a43ca88c71f5615f43ad46cb93c2045403481c51cca28f208ac069038a04542c085ea822b3eb408a851500d2071473288d300d20af4468411588c2045446a42bd8bae0af48968551096e07f482646198846011c2bec6ed01e9140e37a90ec882f44c4034411580d2071437d86e10d6a13341b385eb118901a608a8f3323d20454799824300d22d4c169c31719dd090e08a8f3323d2090c799811508c20c5c47a424380d23ccc8f98115809201a408a8fb51f720c5c89e411584860b4c08a8a43125e02e458482a1082e166c21d8bd6882f38d406e8882822b01a412180b905a6105c28186fb0dd217bc1928317108a060406e81148a07285456c8e3b01ba216220bc06923522402192c31714090b4e02482d285ab037416442d3864a090c05c82d505a6105c281857d062e3ed22bec41718be118429c8243017210ec2dd86e10d6a131c2be831712b216b40fb914503e6256c2a08f2923c5140e230836306ce140c7da893921ba38ea281c91308761d6c06b90df1229105e230845d0a72090c05c88fd11e61bec37385ed082e318447b85ad03ee10ec8a288eb03e60e1c47c441786ce23aa169c2431e660c9405c85eb1eda0b4c62f845d08c226f445a8e5108ee12142d684b703ee10ec1c28502864b0b54192831712490c9623088c085ab) (ReplayFast.packedGroup 6 0x1c66d80b11a82000c0438133026e020a003c0b51b1200246c580b11a8212441de83f1013600bc09d80a31b06001c739806c800f000c05a8d8901160eac0078d868007002400185930886114400381330006021c7614007800e19c2051c3b11ce632fa003c0091b1602d46c480a9191e001c31b83310d45001e0048d8b02c602d46c4849100b20ef41f8809b0c4e18bc0d3869b08ea0fb42e683ab1b1e361c2938259000e17fc0288d848013028c0588d410006021c0548c8f001204dc7618d24814704cc004c0a31b06000c00480b11a8205842c8858d016a362404d8087016602a46c08c8f00660ec465f80c30bf217ec31685e90662094c0c7827d07c6033c49586be814702c46a083f1016a362404d80b3015236046478f391b0a01441dd812b0842336c01780c300d6028c2f9412b82762432061c0030b1a164c0448225045204aa004c00908623612004c0091b0602a46478033016a36241d8842522ae19ec34785f50185002605a8d8900120eec79c8d84825744746be40098ce210941f8809b02c202cc6c08253086210d46c28d010012043c48640e1816a0ecc6c440c38152323c0588d411baa336c04d808700da0e7c09981370886020e0958d24800704c405a8d8901360d6c6c280a9191e02cc0588d811a82000c6c183b1006636342b288b10d2e1a5433e868f0bea455c1cf842509ed000e0588d41016636040548c8f00b202d46c4835b1b0a0eec02881310136022c00183ab1b0e0d4488d84fb08863494210815d19b6438c47a86211b1e020c29391d0800702cc6c080a9191e02d46c4835b1b0a0eec1f8809b000635ac69185fd0d36093c1f740038152323c1ad8d85026203840588d41016a36241dd83f10136021c7f884890916110c1f686950c3a1a3c2fa839f199e37540018d8719b6112c48880c31a4a059408e40e1807e10cc21686c501c216521d0c42522ad0e7e04d80871baa01b4667892481470cc405183390f310d6e3518131016a36240458d8d08620fc413585651e0e0d6c46284f50ae904c609880b51b12362c24886708263362c3048d850152323c338805900a202d46c483f1026226cc0598d81049f15946c6413187e602d46c483bd07e202cc6c0824f1afa0e8434b86950cfa1a3c2938d87069a0eac87283c3073e109c6928443026234021f9cd8f0d46016402880b51b120fc404d825507e631ac34946098c12094c351c0b31b01182600384738152323a1d0c3f1016a0e846c44007816a36246c583bd07e2026c0458059000e3404026816d0bfe182434986a907da0ec41d58d831b0e381c2218473084a3b2a003c0070ce302c46a043a19d3e3632003c059016a36246c583bd0d4610943db86711d16001c70883a11b0d1ede1f880b51b12026c045869307da0ec47658d828d47362c0b18059016a36241de83f101361edc2ff86a30d26110c1f683ab124d1ede1f884370f6d24ae0268d00924b336c4888d8687e302d46c4808b124a36341ca8d83016602a40588ecb1e7236046478d41084a10dc6c585650922058c680804d04a602d46c483bd00b2026c1f886a30756110c493ce071b0d249605a8d891b0a24561c98d8c922734948c48d00922304cc09b8d25018a386a486c42119b524260e591011dfd04161788104913f065c04f48098be239b20e7c1cf05c9186e29c830d04961b6403a861a8c3f009c886875b074d060e0c18808815b2cd40568c5a841317141868073226e4562056cb87015a1e5454840ad8c3e2424488891318360ad46269045121a2b3c548830718a2227c07d80ad1dd246c48488209177a33fa489c43b152124464538a90921b2344548490b85e23be2484c04914d502b60cd830723620554056917f1d7924166e48ee11a1d1d8e3b1855691f33d9c51948f5827202fc02d8051078e095404186211d310d261a483ad078640cc03648e9860643e468848e788ba209a471ca1b14b609cc4b446f38de6299246eca4108ba29721d0c3ab0741234e221847e882b415429b84b1208e06742d78f7b11ce46d420a8cf5208e14dc0ce88e706be46d2468c43b033915361bd83dd0945097e12f83c918da17342a648cf84464332464c5d9151923164678bcb118a02e41458f33038a2a7c2ce85b90dc219447c788c8918b2f344678bcb11a22d1c17b88d3118a0a2a469c8d1168e0bdc51788cf17961bec37086511e6607147358af491a30c5c57a48cf887e470a464c049145d23165178b99177e2f3438689b715ea2f3418b845d168e1e545db47e18be2397a333c6671bf50a3e17d828e8e1b02e47ee45f1838a3cca2a9c1f703e5148e2e8857283af27d40e58978816f14ec128835f016e0e9c7578f3307ae154c11b8574816f09443868dd90a463b2405b81d68a4714ec12880b70e1a1f842ba852306be174466284d50096019c2f8486b9dc6284a386c20b1e651bde5e78b49062e2bda361c5890b22430485f40b784a2019c29d85d70fc215c473b83d70a46331426a800f00961b0c22580b71eb91b0e7b8845103a62e52128c067079612c47578f3304a2003c1a885810bae0fdc3ea8f271c9e049c8da45f1a13a11022c0c3cb016a0fea2b6c5951c26034487542519e66019c25882510b021bdc6ec853b121211947a783550ada2e9c2a08fbb0be23ed22c0c5d70faa3b3a2b6cef50ada3c542964281857e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe428b8cdc82ff10f40f7417382e61cf4167417780922c8457785190b662bfc1b38a0916521bec7ee8c610dc2263c59186b50a7213340e280691bfe06ec8ee85dc82e7212c089816f087a2c2c5918a7d15de0ddc0b44113887a044c425416f96462c942888aee82d303ec47441139f260124504811305f60b3a089cb0b14fa03ec089911102de0b3c0b988f32286037467d833d067205a41828efd1faa21020b9c11308fe0b3c0b78307067a06440a7887e8227044c0b7c5d5059d044e5858a7d01f605bc479870901ba195c2f7811282df2ca4585816f162a11c468582cf060e02ca0b7c6fd1e4e3b7c6858e11059e1734482830707ae0cec19e8263113d05a64258a7d161603ec66491112122339c7938b2908e22c520b2c5430a1e3c320b1c4e51985058623087fc82bb0c14852413d81ba252a09cc1c500d104de22e8844826b0124028413188ba225a038c26705590146740843f105a01444148071026220aa038c82508ba209c07f882900a210fc416405180a225240384051903a03e4028882080e320bc41388d100e22082098c94510463fbc37385ed104a0f9c28d8f330ad604d40988820826b09cc0ed880e8263229c473412b990e32142138c668243424c26a411b8b3e168c61040ff8bae22f2071c1bb00d103864cb89ef062e26aa062d20d0235030e0b7832a816743d480f8120814728fc0b980a314e210ec5068317033a2882051ca7113fa0c8c5064083808203140a480f480e30c5c40f40518622207a01ec58f099e108a01cc5990d5613a201bc379095a139a010c02100ca005c03381e50a7214c2008ca610de500268489111203e1142003c3bb0489000e6c984e31ba500060018d89000235040088009029e1bc46c18cab007a219a001c0a30003000403880e08003000c66d8a931b0600dc00080111b0e002401c8d25017e04d4223800701c500e6004800319b600446c3800102c62a4c6c18039091603841d68d7a8073408454980030431001e6ca90e28003362c01c8d85000e000448a8d88800300046c540079b16001c02840718006336c09d80c2800300046a44051800201441e780ff07f501460088d87007236141e0834d00e2360c07f80830d2a02cc1be805100be362405290f3025618040ae815f122504ae2ae84dd049a15146c783dd0ab503fe6c180111b0e00e46c283c10006336c24584971b1202941d483ed0d2a17d46ea80e0816701c40088d87007236141e0867b0cfa1a5c041848b092e362405283a907d9020e0088d870002020c8388d8881071a3c0414071807236140088d870006336c212843521ca01c4680408391a63a8a01dca3108fd00e621883d9070a0d640018f39084500460018cdb010635040088c8f027600e40614011807236240418d41000e360c0018cdb002200ec2128431086a361468083bb071e3a84038ce1721a500ee0088e031d1e0c3401d8499214900ee7478e030022020c001848122ed00460418d4100723624052800319b600246c58163092204f431380b301fe189c059812b0012001c6c1862b0cfa362c0418d410006455c01d801100e23402095c0071b060e3c07f403981063504003800300721d6c70340b3884a001c6c186790c1e455c6c284310166362a041c08301c31bc46474083800e000c6938003000e336c0708d250272030c24f8083088103860038d830006336c00480e11a0202f40d78d8b1c2236142978ddd084e185c3418ea10722363207fce111b0903860658f42819f08b412a856104f5030e0038d890006336c01780091b0632fc2fb867d0c1a038c0018cdb017a02fc6808d2505fe42541d08d848167000c66d8009084a10dc07f8d00800f0004003409d8ba21c6201ccd85079600040598d4d07fa0fec6c5809d191e00e47248e831c0502ce6c2817f1a4a0f2c00180011a9a0fec6c580b3191e00e47908e44813b122c04e849f1a81027602c83c500a2000c66d80090002058c04e813b0dde0634126862b1c9e184c0bb8d01084e423a059c00319b600bc02c83c500a2122c00480bf02d204e424f8d41013a452474d86ef0c520894126861d023a3a5422182151cea44546be403b884a109c84a8d008067455c01983b106d1002601d8d890012028e6a08a931cfa127c6b48083893e2eac1fc403b8de200ec6c18009029e350201dc03b007b0e546c6403b991e028c00b803d007635ac66d8d8d098a0ec401980091a8200048208083016619dc1b640b3876202840048d410bee1a5c65f83ed026604e424589331a49028e000805481070efc1de8d8f1e36362a004c0091a02043c0018cda801336340049095084a42440bb8063000202e417f80072312020c6c28d830a5e36241c88ea10d023c4c82086a51ad60dec262920d0a39020e0529095084a05dc00082ff000e46246c28d831b1614bc1c89157092219f434b8e9f0d6e0fb46c0855f0752363c7668d8680130004001800880e30004004d0f71cf6362c66d8001000e360c01b8d25026a05fc78986f1191e054404e83491b0e36346b58e7b1b0613140048e111b0a0e4426c891a801300dc21284371b0a14bc1a3839106d63a82003c03f237a082c8204003a1a2000623980091b1602c46a080b51b1212441de83f10136016407083ed0d2a1a4c34c85f50c5a000c31b806d000200c47458d6b0416360413680708007) (q (ReplayFast.packedGroup 6 0x16bc205885b05d2040c8528f19087a10ec2c890c30db2149410b80af1ebd0ba629c86c91e3238945d180f4815f16441df85750b5e10d41748eef03fe02bc66c43bf90b6429421e908c842f085c2ee420f85e23bba03ec20f00f90e9e05c8fd9149d0c163878f90847711744e1412780922922007c3050b8e17246ff81a3087e003c093828d1e49049e18285c70b9237fc5c6400f801e0c142e385c91bfe3ab46d681a309363b7c752823b115d003e82a83a70b8e17246ff83051b5a068c867800f0936182c79381271031003e00791d8874f171c2e48dff060a36b41d343b19cba108a1d4c5ad03e50e9e206908a87430124051439f9cde044a1bfc04903c90df6206875b232e1152114c50d030904ae0958cf9045235146a3842719ed0bf67358112836711740f24137a27619ac3678492826b002421f81368013214c1d08851001202e428a8831109a3ccc02481c5073d00261be884710aa0024424847105f900261d0885110aa04d42a1884f036616b44298009109a12dc2a0837d1f820aa40288fdd102214e42a942fd90a621540d983a110a204d42a1884f096e15041be8847080e16b434e83751f0d06ce4298009074d058602482fc826b06cc004884d0742214442988550b2e3c3c0b0813483670024426884506ce09420b0c853074221441bf8009109a215436f8def06fa211c7f588490dce17b47b5826b19a211940e2861b00d10026128837f0dce17b41d0885106fa211439485410ee238448848f33074221441bf86e70bda2114394854121c206cc3b8837d10aa2294427853709621c1475c8fab17520b1c00484fd0752112c85e80e902c10ea642282e502c10e861d080ff026d0e861d08136826b04d440843a18a6a175c42683a110a604d440890cf00a2214c6ff8416826b3db409a43a190a602e41d083a7909a03e441943a190a63ccc0e280b9106201241cfce6d00a10dfe42a86fb10a50df6422845d0876044a1bdc57f017216da09bc13702250a3e17a804902fd0946128804900a20df4195425186f6094440983a110ae0bdc028887310e20e7c7ee42518742215c1bf88c5051e21c412880f8851f0e8442b837f051e23121d0c873062e210a1cfc37f118a02e42858115037621b21bfc13506f621c41bf82630a2a21cc7ef88130a7217ac0e28843062e477442b437f8be20dec438839f1c660dfa1cfc37b10e202e4736883486ff39ac421437d90e60c8c421437b887e454a1bccf97099509162a88244806f168c01b4033871e00ca1b6c5390e0d0dae186845a86d3143435d435b8a2a159a08dc59902350bb625882ec8693175c589419f861a067a162c4b705890a1e04282868657098c17f833f0655077636985c51f8e0bd42d484b1208e41547998eaf02421dbc0ee825706a221f219fc6d30b8a16a47d284b1208e3ccc757812109290cae19f8349082a3ccc0ed832b06b302e42dd432b8656231437086e70ca217b41a680b915f22b5c4c38273203205942a0858515e50d362f88e6a8693234437b433f869202e479981c5067e16ea1a4c4150ded0cfe37086511cd612d219dc45d02250cae6ec80ff12310bfe54c826305fe3ccc0e28aa31542165c77286511cd629d217fc45d087e2a6a156c3071ded09f605c86fa84a317641284263a04e10ec13e8a9d04c606745a1427d85ae0a2c8e48bc084c72bc45e142598a821c52128c2f11da10866468833e83cb079452e8a8f031a41540c78a5683cb06347bc8a8e831b28a40b48a1b03ca291c1288eaf06c6093452d821914b214444b48a390c76419c4558de882d3063452e82f3031a297417d816884a328a410c8a5914ae129c1268a5b14be150c38e8a3882d327ec1268a5b043229645148511031a29742ea85c30b4e291c1bb8169104d093e29a82510af509360c68a5d0a6a17447d68dfd151d09162d285d122aa14d47c44219951e063439e8a5c842b0bd43b741e5831a10f452e41af8b6e1b8437386430bda069e6f18ed9203106360c68a5914be069c52d8fad0df20594471818f14ae119479981e103a60b9452741a79f5a2a3c2ec818f14ae14ec6fe418f831e03e20c8c317022506360c88a57031a27ec07c8a1b0636297a0c6c19114ae16cc261818d151d06467578faf1472297c2cb819121c215045148dd91e52296a0c8c19109620d8c52f88cf14b628e42cb8a290c763dcc3248a5906ea33cc2bc4191947212c429b8a5f0b2e3a4c29588cf0a82296c7948a28831f16cc0c68a390bb214d42308dfd1199063652e84c101720b5c0c68a5914be1bec37086b514720bc40fb8001031e131c25581ed0c721a0c0ce80b90df61b8435a8a5b098e12a451c86e70bda165c2128a290c761ca4324854706fd059e25b85ad1f820ac420684bb0eb6039c07781670339063e1b38a28831b295c52e8a5b031a28e41d78f7314bd06366308a5c82e7025c1d3416f861a05062ee90a48227044c5938177028229f40248809141105060248a0902262c9c0bb8aef017205042c28f330a822bfc0e2816f164a3efc794416f82ee376489e4141822611040bb8b2302822c9479981db0d5d05060898b27017216642da86e70bda2bbc57f896f1651044e0bb8aef0f0e044c0b986d305ea17143b7843d12462c8c0b788911615047e691811f028105de0bb8b2702e605dc5938b2115de2bfc7c982f5164a) (ReplayFast.packedGroup 6 0x1f32068c7e503221e9a020cf3300ea01048cb8057029200a433a404180ae0b8c79991971d3a17442e2814900ea0344844804105ca02bc25b851e808301cc02089eb02460e8c3b18e0881a3051403a830d043e08e4294802b1be603442ca85a90b4a16fc878417d846240dc6eb416d82da10fc0cb817d0e49065e0cb879502d9065e39f816d00b2017445387e9009223443ae8e910ee9063e3e984590f7d05b60b6818f032e044c3cb843d0f061df47f0873d0521065e17981970fca0c8c3b6419785e611743e683230ecd063e0c787f30f1e0c8c179877282c70a4402c805d02c6064c6468c910a4e137c64b418f8baa14d414a87c082c70a440c7805900ba328429381628327016427084e3197a149c64e418f80be016465b8c92830b11743e3416d82da1f8a0bec4610f9105b622e87c882cf13042d980f902ae004c07c84c102ce268c4bf831102ed059e22e801301f2059c7c0897a82cf16cc07c84c102af0064220414388221034207804706d600aa094c2c116bd02a60248a168087010c17240798a2a0e82037c27f0c35004e0098fb5002601bc03c8bd5037602a42dd810389820a12054c04900261b8432880a9017214545388f9115a502a60248013117101e60378013188606ec62385151eda0dfa037d03f00263e7460b401380f203e4386827d0dce1b7c2f68def00de1a840c7801305e2123401980a2802701e407c82f100de1c34350818f04fa1b7c6f786e70bda02e42cb87bd149e117451e81bb03ee028c000846d02ce0d8c8df900107b63c2c324846f08d609bc13a801280f301e4024819300f24634534407980f202e418b82cd022501e60248fdd03ca1174192406f822a1c340554033806623444f08535052a17640d088c906920fdc2aa805503be0842019c033052a17640d08a931cfa35a2019c2950bb238a42c581a11cfa2a4c211401f873e079200ec06500ce023c0488ea48033006400b843b0345006601081610032005c010843b00f1006600c801d002e007c21d89190876320c1128581084a00cc6ac401f803a320c00c8017004210941128d5700de35641d5801f006702a46aa88d7006502a66ac80a91aa60e546ae40a9869e3f22037ce7d003100ce2108d52803f098c08a8b9a8033007400b802110b6102c21d81a302c201e466a8c830066355c00c9113002e085a00cc07902c2068c012801f0032009c886916b1aa60eb4430811504b62202019c021002e10ec03c81a302c200740378d551906109408180a9004e443473a8d5300663562054c40b0152108a081c75b05ce02a637a84f080df005c21d81a30042216c2128225086e10c4037806707a6381c769861f218e1d6c8408ade80df01bc05a8e4080df355c67d8d5b02da335405e804d190600bc6ac80a107720eac03785f70c260404194831916b500767018017802e216c00e840b102a020c211401d802e216c20588151cba01540548154802f10f400e80170292216c29c90a5087617740818337041a092a081c85b214a00742ee801702863d2a00ec28d002e03a429e814901de216c025801d00c600ac1d2864f01eb021c868401d802e03c429e814910b603bc0748063009600ac1238d03004242942e881610816374410e912d228e16540fd9041010e193c219871a802f005c42d840b08460074041c14f00aa02a40ac40178816108c00b905506e501f607780e90106012c174407980fa0454402404b9cf2092a023c029008314e425f8040808b01940574041843e02ba010c049008a0abc158802101ae01040238067005610ec1d2843d00f2010429c885b0095011e01084210082011415782b10a72164429880650056413c1c1843b0092008406b829d087a10c476f80471ea62ef45f585bb0dc2194415d8a4e808f01240228591055e0ac401080410a7214ac21d853100ca00ac07a8dff209e10c476f8437087a0e0410e80d7008e01e60e283a717d5011e15880f5033e15bc041807902f901060108047008214e442d843b0b9610f40944021808a0ac415785910a7216bc42d843b0042005c081847d087a1d6c2e58fab22ce04a67ba8f590bb9040e0108017042d02be2968b4f0a61005e00b853910b637fc03a87ab1f5608241b68412804314e442d802100971bc43538054804301142c880490096411c010404b808a0abc158802b0876164402580af090a4482057c53910b6102c21181570cd208f4298404b808a0ac4157840b00c600ac02581791de20d3c211404b808a0abc15880630056045c0e2843b0b220a74024853910b6102c094864f08460b9421e82c7089642ac1b184650a8214c4109823d101a05640cb81b9009602e405682290ded012e02585bb1be21b84328865f05720c02025c0ad030a129c26386b316fe1b02022c045015e1f5c205842300960bb2022c0af0fae12f4258804506e6349a022c103015e1f5c863840b0846216c29c8ea7087a10ec02290a506da092c5a58529077e216c104847b0f55040e10787d7097a216c08182890d922362081c0af0a7216bc42d840b1d4e43a48b18f58815f1f5c86380490b5e02bc081843b087a0a2425e84bf10b60ba402380ef077f068c034807d09620a345de83f9083e358a174c02b1e4603d2081c85b08161b2487480ef05d102be02490c70fae083c07481030d8602ba107c103041d085e21d9120815f))) (q (ReplayFast.packedGroup 6 0x10847574003800600a4370835900561e5c00d800a8057000c3c680298052002c0248749062e1d7a014c65f1e7a000c15a865100521cd40158f8f0ec202e42f59055008100ae32f8f3d0f0200a439a8003056a1a3402b805f00b2071479980690082050c22c878500560d8c63083b7052206ec3c783e70ef900ae17180030846035c07780e919fa11743b081130386126438d4029856a197c321805900ba3cdc03d85f10081002e025804900161d143a483230ebd002e0258003001603e401580031c4e016c02e87eb00521e5a025c00306b200ae005802b0096000c07c807f0f2a1f7c22e87c280ff4154025407b80b20174119404b80961cbc3a183230e69012e03d8049009501ee370864300ba016411981c50cbe3cf400180f91e661e22025c00301f21b84321805900ba1d649028f328057000c005804b005601d6468801280571b84005804b0cbe01d4370865f00563cf43ca807a80571b8435a804b00561e543a8407d80420672015c0030172015c02d805f00b243bc17582a909de2f140ea81c51dfe132414884a50b5a16540158d31195e05244ef402b8b5a03241ae802a80eb130402d805900ba1cd479e872b21de0bac2778bc5116e326c6948c6902923882025c6e1082a197c02480419e7e1d62005c00b008100a60148f3280171b8432f8049001501060018ded0b7602e43b2400b8e9a3cf43bd40038016000c23087cc8007002c00187268017000c0b6800b00060c5c38984610f0100a60e281bc80171c5c230879e8007000c3c980030fea05b418b87ae800705b421f804b001616a4001804100be016402e802905ea32bc6cd814504ca355c1708331037e425c6d2402980b6017c17a8d30801701ec005801b062e002e3bd80810f69000e001802900fe000c0148317001500a60018041009600a418b8734809701d43d3402981a2000c014866b1f260c5c3c78273201e1c0a014c05900ba190c11883171f261e3a001c0410006016402e87b50e861e5c014804b0cd6190c32f82311e7a01f43af822306160bba025c7e51f261fcc139900f0e15000e0018e9d00961ed43cb81850035012e0018e9d00b60174025815900ff02043bd404b80063a7418b818500170c6c3b0400381a20174001804b0016016464f81451a8e026403f87b481330174001804b0016016464f81451a8e02643bd81890e050266025805d00060c5c04082f51b3d0206191876480f7044c22e87808097000c0058041087a012c04c807b0101026623580d081031e5c3da805900ba0c440aa877880f705340a4807a80ff0624385407b80b6016402e87b50e861e5c188877922f61d7c79e81bd0cc2072c32387eb04623fb403e40298f6a1e5c00dc3110ef1000e020852704ca14a4001904d05223b4c64040038a52010429382650016000c378801b005201ec0688123037201fc1488543013101ee294852704ca01ec03fc5a509fd01ee2268265080244742d3860702c500a629080410a4e17442b983cb212e02ec0148e85024639d200dc5210a4e3e3437880030a52010400580d10036425c08381bf089a16542d385a500fe0a442a181968037010402c801b00fa158c2af8ca68037016465285cd00fa1ed41398742800714a429080410a4e002c0688003029a051400d8f8d0b96466c03d84910b82371203dc8b500f9000e00580030b4e0104068852700b201ec6608491191205c4859844d223901ee00580590082034403d852707f2016412282911da6051a001c05901a2149c0018081091e32220a3c19319850206020852101a2000c04081471c9a1fc420040818a4e016466084911912051c0b885cb0fe211342de807f0382425c65440038082034429485210a4e09940a6814500363e342e5919b00fe22d424885bd1bb645841488607000501fe3f9846b0f9d01ee2938265192e051400d8d430922364a005c18f0a4e063c020805b00b21484294800b18f634fc00d8d391f1a466c697856300f9006e2948ef300f617443ea91ce8017063c290804104ca016c02c817d0016425c13080bb00360a6c122829100f631c463f84e118f9002e00585231de5002e005808100fe016c02c8c7118fe31f463a854b09c207aa0bec18f0a521484020805b00b205f463c8d3d01a23e340cf919b03be34b20bec18f0a4201040d280d102fa15c40cf41a58ba203440be819f8fe606e42358e230f9d05f624883e90e721e7c02c805d02f9063e63980411d1d061602e805b02b30bd4694415585ea326a04cc4570fb90106020819e80fb1eb43f983170f1d012e3d187d1062e1e0a020c72d00820c3402b843d081a05540918125030a113c1d283a300960694814807c8097103421e8185089e0b8c29c830d02aa0494044809908460e24104804b21d50266206844f074a14e4396830d01de1c6c162821f0492457c2d28e2480fb14e418681a501320564077807d058a42620c2c539061a05540928123081a3fc4240803b07ba06944f5815901de0b1a0aac1551e4e05d436a40418e5a063c02080d1039e061403a820f07d21f3418b8780841f016c02f805d1a6e34ac11c85271a5a34f40efc5611a75073e77983ff068101d622e879e80830b8c2e285d10082063c091812500e701cc03a82c50a5614c410f880d05c906e622b87d8831f1eec0c7404180823a7403a81cf033f1eec068419788ba) (q (ReplayFast.packedGroup 6 0x1241ac86e1237e17ac0e281c70026197c32882d7007201a425a90b9026639bc0fb8001035a07b476a8631064e02fc30e811d0cba4662039c16d01ee0a2c4688049017a036c0b680f701760a2c13188c501723cec2f581c500e61ee44dc8539173a11640258477081a37fc8bc80c3893201ba039c16d01ee098c05d88c505163cec06d80c3118a0a2c1318039017217ac0e283590dce17b4370865f0ca214e4186801d00e62b5c5a28e6f0e8e035c109821d1daa2cf408b845902a611dc59f40738a72007418688c5007202e42f581c506b21b9c2f6831715d62bcc22c8021028607dc2d684b70e8e2bb41d48fc122f211dc29382b104fe01cc73140db82da03dc14580db02ee248206dc04908c2289c13180b9082d02ee07b816d051603dc0b880db029202ec0ae817791d60c5c47f415d88be05dc18b8b40817702ec0b6414982e2478a06dc5d902ba05b407b814911a205c461440c39372036c061417182da02e407b8263011a02ec0a480990092098c0b68963136a317c06140bb84c602ec128414986b21b8405c804904c6004c89d80bb00a103de0b684c10092052416b817d01ee23146ec832b01ee231407f8b9081ef0d6437385ed0dc2190c05c80f71e6607140d3817082fb052416b84c10656012482a896282e310545094149809205b40b881491e6607142ce85b9065e1b843288f8f11f10526260814882e30124260814902e21b84328817d1e6607147c791be82fb13040a48f33038a3e3c5098a27114e3e620b8c16d009213046f6814882db1bdc48f91c1114e086209ec13d03c905ae78c90aa82cb0d643708651027239aa0b1c3071ade0cf408c8e8882bf057c1058dfa82bf057c2e8824e82bf41548438f32816f02dc84341598ca239ac7d6415585fa07920a4c2ff13e904fe15f8e6b11ee037442740a7814e2d8c60e8317161d049e21f813e814f04fc21f8127015a029c60a80f906b21b8405c8483181e44ec4e582f11e5a395c5878889219624da053c0ad0092029c524413f8906303a08fc2fb0065029e4048ab306b21b8432885f11cd62c3a01cc5430a12129c16b835900721be40b28e650dce07d435c85ed0c6634647f483bb014e047a082c1f7212a44d2011c3590dc219440118f33038a1d5c25790ab2015008e02481050146008c79981c506b21b9c2f680b9029205340aa8a13027e28520aac597035d05363808a24829314fc024810501460d6437385ed017225944b1813f9bca1ca2082c023009212bc79985ad017203fc29d8d1f151e3e9409084b31206291423f8dc705ba1072011c4af020a008c80540f780da3cca061c98700922bdc1318af90e1a280a036c0b9038a03dc32286d1034e411c2ae82250186084c117823304de09d40a6806d236a052412b406d882a071405c8f7b0ce616dc370865105720afc2c182a3027e00bc036414d882a411c0e280f70da202e42b385410b0a1dc40a681492369053607b86d101723dec33985b70dc219447358ae31fd22ba2036c0b9082a3dec33985b70dce1ae40e982d70ac60ecc03685f70be618cc0f484e904ce16145c487a9028e37c2061c0b9038a03dc32286d1034e105482382d721c23a4c2a085690ace09bc13a8149236a3dec33985b70dc2194415c82bf0546030c11983b3027e00bc03685f70c6607a46d081ff1afd030e0e280b901ee191436881a71d2643842a081490ad209bc06141498a6e0d7a061c41503c2074c2589047038a02e416b91b51ef619cc2db86e10dce194435c8e6b0572160c151821b0c7a18fc31986651c7a13a40a480c31be105265d48b8881ef0a64371837b0571000e00180f6828f000c63541458006180a027c003009d04c60018e42823f000c78e411180061792083c0030bc1038e00185de81bf000c30040d1800617fa00ac0030029032600185e28177034405d85d701720124064853322d22be416a8920819314d477580bb01a2072c46880c90bae01a4171907901b70c5c4cd40d191a2012405ec86b146502ee05c85eb019202e402480bd01c602ea064c4c3038a02e402480bb017217ac05ec0491466258c3ca886a81773db4516409980421102040c7190b8a33c203fc1cb0e223e3a03dc049149d01ae7c791e480bf145420b405d927611845ed405b984611745ed405783c637aa025cbb1009229544478057186e012c4a180dd00b616ec37086511cde2c7a02dc05b16ea015c61b851b0a2630d44f08c328097016c5ba804b00ba229c618405d80ae30dc02d8b750096176c0cd805d1816012452a8519047e2c7a02ec04914aa07147998c3101f2072c48589d280b7012c0248a5500ae30dc4478c0b0b721b8437486250ca217bc02d89430e12060406e80db219619b40888f6502d6094c0e2832d0486198c30e85f5023d016e02b8c370092302c2dc86e10ca2295402d8c311e6607147358b1e80b7000c0248a55111e016c06c80df00ae30dc60585b90dc21ad43ed851917c617ac864836706ca071c61985e3011a1b1c61a83e71e523f943248255078e153a02dc057186e012460585b90dc21ad452a8f651c6e07142c18f3318621e445f1405987f2342202bc43f00973f4c6154041885e407a015c00302be02f4869864d0c22184c2fa862b00d609b40c540298baa3b4200dc8a31102006c431813111a220f419181348037228c18b80088017) (ReplayFast.packedGroup 6 0x14c02e848702f622a202ec49900a5016e258853702423f1c82a815f00b601540448f7c80b7169421e8eaf1e66016610084b28097012c06a805b1f9d012e035843d00ba0c1c096806d00d6035405980f700e6012c55c8c0301f601641f3811f184d016606a806b05f6047c02c404b8096035423f80f700e601ac1f2815301b611ac17d811f07f2370206dc06b01aa01cc60280db02be0fe439e82fb024e14446e1415381ee01cc1f2804b00d60d9c0a9873d023e049c3488c0882a703dc039806b0096035423f812d08d60da40a9873d1579054e02e8307025a01b403580b31fb503de0968aa501ee2bf2096c06b05e6016c0968b5d00d60bd42d48e2916e2054c5b78073087e2dac7f0804a82a7016c3d2806b02a608545b6415380b601ac0a988ad16d5054e03584c1009205cc02e405b8092016c035843f149d016e0b8815300b62b0a0a9c15300960c6c7fb84c1056a0174035832f02a605ce24586d305ea453c0bf416d8a2201ca0a9c0d50322012a096c43d00d501b643b806b08ba10fc446405b81aa01b402d905502d901b603680d5025a3f34039806b02a6452c288821517b9054e139804b044a01ac19782f51b52457418b821507ea372c2a18b18825b01b461681dd00d5035621f806a80db3e4c035c04b00da01ac0a980d502e60894333812d16d905ce06a8177162e41540b9417782e60c5c06a806b20aa2db20b9c0d500da199c4e840d580da0354035815300ba059c7418173031e26820b9c17300ba01b406a806b02a614d40b3903b02ee0c5c50c417781aa040c7b6417381aa054c036805d02ce14d481d8a7b1f2a281a0a9c17302a601b403580d500ba14d40bb89a10e1a004c81d8a1882ef054c0c7806d0a6a035402e81730e1a004c81d817c82e705dc0368dd900b9054e036805d061a31440a9819108ba0c5c57e415380da0174186806b18a23f3a036c06d00d62dc458d8317009501b6025818b00da01ac73f8a8a80db017403580d500da05cc0c28f6d03162684186804b0df61b9c2f686e10cbe054c01c8add16de38ec3a380d70426429476a8fcf022e12848bb418b81aa01b40b981851eda012c0c5818f862e26320c5c06d01aa012c0b986fb0dce17b402e8539062e062c01c8afd163207dc2d6801700e60e1c0f9418b80960c5c18d8a7a830b012c0358049143205f618b8a0680db012c036817780d62db418b8b1682e70354036806b017214545b681711575054e036806b01aa05cc28a8b6d02a6012a0b9c1c502e603540368e5f0bd62aec1ac86e10ca239ac58b4173838a012c0248a3700da294406a859702723c3a0a9c0d501721454096c31b157501b6024806b01aa41540a98b711432268479981c500da2a2c0968e5e82a73ccc06a817102a62afc1ac86e10ca2012452981c51cd62c6a0a9cf33038a03540b881730096165c0bb8153035d05de06a905512fa02e4829898c82e7415402489f912ce0d6405c86e10dce190c2f685f1034d05c618d804a82bb12c429b80af119e3c540b9825680e302bc03882211e2901ae035815d02e2308c0ae806b02ee234455d417780d6057407b8b1682e301ac7eb815d81aa017418380f905e205742ed8e5711b61dac0ca415d81aa004c0ae816da05a273a0aec0d500f701f407c406b80ba01ac453807a80d7035420a804b0b2e3ccc0e28e6700d5054e09680d482730d9c03940d581aa2b0458e80f78646012a06ac04b163a2fac468831716e5017e1f3807280bb0174400846110ee0176039815d01aa017421580dd02a6122c8ba81391ec901760a9843b01ee05744a0815300ba146428d893b127e0af4799405d81ee05744a0804911960174011893b0986017a071ce5b08c6036407140f782ba05b44988941127a144c02e82d706ee054c24591750b721b8432886b50092232c07b893b094e1e4436584eb04ba06a40f485e70c6103de289805d0092232c0a980ff127e3ccc0ed806d1165017602488cb01ee01720b6c43b02a5057621f815280bf017c49f41539ede45c2096c51b00e503de3f088de80bb045402e40db980a057c60440bd8092299a05dcc390026275a039c0f7017642e409680db017a01cc179879b051d036e06d80bc825b02ec85c80bd00e6036c390828e81b7130402482d700e60854195874e817b01cc05e873d238e2e9418d91ca817b42e405dc0bb025a01cc2ea80db1bfa248422f80bc825b02ec09680db00e62e947bb830d23c504b609680bb15f202ec4dc804914660a8416b80731f260cac39d88c48177054c03980bb02ba266c0b6843f185105b606d82ad00e505760a980bb062e261a05dc15d05c602ea0aec0730baa174c25a8317238d054e0b6815d118a054c039832b0e76072c14e82a114ea16a417a81e682db01240a989f514060c5c03982f3142505760a980731f26047c6378a8482a7054c16b812c82a701cc06d85d50b960c1c05d40db81b604b42e286d300e5052617a81ee81b714e417b80db144e06cc07bc43f00e5036e039873d029214dc13185c901b603dc462807305f60bdc2e281531546075c38f41538a6e098c07b8073118a0a7c39d8f4082932e5c22e843f176903de08f807281b70bcc03940bd887e2eea05dcb9300e705b407b826301760a2c02480b900e6004c8df85eb038a02f42ee806905c626c205ecba505160bc413188c50172)))) (q (q (ReplayFast.packedGroup 6 0x37e1f5807281ab27741f489c88193004c00a80f90072317c4cc40bb802603e41ac86e70bda02e42b38541002a234426080c9047602ea064c0130e2a03e203ac01301f2012400a83590dce17b405c8973007225b403a807984b2159a03ac04911a205a41f48964802b004c03a80f88027005400980f101723db403c40a59e4e012a00ac015214e00544ce8013002a01244b08985014a0d6437086e70d121ad44d4851518be10ec09c89a70ce6131c03981091e51029600a84c101aa25da00ac01300f226b41ac86eb0cde1b9c2f680b90026037c4f6801504ee0ccc052856a802b004c4d683590dc2037c4cc831502561944737812d01721ad40a385eb039a071c3a089ed0626032437385ed0262051400a835b07c2272200ac0f706b21b8432889991cde04b43a080b90bd607340e386b5028e005432081110c42197c09983c9078e06ac76a811d088a1a7421d89cc828b3dac0a2856a828f0d94039412d81b2206a083c4a90696161a06fc013135a02e418b89950072264c06f82591e19037e00989ad06b21b7c6f78317132a00e44c9859701be09642e740df802616cc095848b135a02e41ac86e10ca217ac18b899504e209dc3998597038e073437385ed0d6a0c742e6835b028e0ef434980df001204b415d8583054a131c08383af06ca0fb2096c733038e073415b80d9020e10ec2548409131504ae0b383590dc202e402491f9062e04a6089845d024d004e00980f6824f262489d8a048027049c00990a9024e004c095814d0092004c18b8972824f01cc29a903b01e202e409686b5024e44ec094814d131243240dd8992829b0c5c62f81bb13d104b626086e106b201aa094c129098201ac05c8f6d130a06ec62f89a68257004c85341298092049e0dd812b024e28540948a1e8257290c536812982723182093c32500e60d9c6308317141501e602480f106b21b9c2f680790146049c0a68972824f01e407883590dc2028c37385ed0d121ad42cb803900e6049c18b8a15143e3ca409c822a82130f9c084412792be28049038a0481ef012408a83590dc21ad405c8069038a03dc090c139099903de08a80b900d207141ac86e10ca21ad426084c91dfe160c15c8a3d0b5a101446340f1898201aa076c2d70e6e47d206ac2d700d5030e161895318aa2cbc076832f01861e5407640c39706066c2ed916f081a2ecc0b140b7881a3c0c1be815081531164025407183960de201ac035169a10fc22e8b5e806b2d9c038803516c101c602983590dc219440248a171e6607147358ada806b16cc054812916ce200c01a8b6503763a0c0539209133e2b6c285857c806b2d9c4018f3b133e2b6c0248a1709822d9c62f80a703762d945a6867300e600d4794806d8b5a07dc190405b83963ad201dc40d0c0e3b7c1ec803a80a701ac05b820b041a3c4c70783391d5e0224024805302d6074c0ed806d0a6e12c41878f7d00e2016c2e540718a6e12c4038405380d614dc05b80490186014c18380d51f8e036e1b79047221e03a40e8812502b9014e061806b016e01b42d980db1d5e14dc7e3837106de058429b84b1208e37ac22080f71d264384057805300ba0fd448b904081b716cc0b080c300d6411c05b804901aa0dbc1b880db221e03a421d80f121c203de11b8f1504ca022482040f18a6e12c41338e93015e0f5c09282e51e3e23c206dc77f00d50356757806a8187415403540b79e6601aa036c06b20aa01ac05b8f3280d70124036806b006a0c6c18b8a7680db01cc036851900d61bec37086b5006a0d9c26681c508b2012c06a811502ce0b8c206917908ee348406140d58a321bec370831b01aa44ec4ba40d5862e27c2035c03500d6012c22c90c5156101ae036811502ce10348bc84771a4200d403985190b761b8408a8907227625d429c82e3061a17ac0e280f0806b01b40b380730a3201ac06d804901aa16d421d87b3152e2d6c4328ae9144a1b8436f8b69053e0d9c72d8d150d6a196c07d8365199600d406c81c7063e0b6c71f801481ab01cc0368519022a03540b386fb0dc201ac206917908ee348435a873713e60d9c89d84cd135a071429c82e3061a03c613f90890496087484240db8b2e167454b40d5809601b4039806b01b603dc08a80f101a903de036811501b616cc035816102ce01cc28c85391d0600740a180ef01d20b1400b8047061a03c403982b30b2a16c4210849d240638442ac40db809201cc035806d0096059c08a80d50a720c34741801d028646e421140d58a32059c21d8ffb0b6a1b843288459150e28547c8899c81973ea436e406d94fe01ae07c806d00963ec4036806b01f2389c065804b0dbe194c21d845917a61b3443d40cb81f2426a035c0f900d501b607c806d00d701ac7d9406d80da176c20682f701662ecc8bc819b02c502ce20680690a061862036c79501f23ecc3ca806b81f201ac55483231ffd01ae22e83b480bb14dc0d8919e80b712c429b8121081a3abc79990471f8e284402d80538b5626bc2b680531e722a2202dc5c70a6e10348238f331f4a46d402e8125235e032c75784b10242240c508867f0ada3844063807300b633cc70084a104162ccc78a8833152a1fbc27989ad0e6204ac28d81810c0901767998537096204847d28fc7208e46d45088e110746031c02d8eaf00a6017431181fd09323c7c19c85dc80bb) (q (ReplayFast.packedGroup 6 0x1aa00ec01506a6014a00ac04900ae005482a8f3303a6036c75740159136015c628806f00ca005403a804a802b226c02b8c510a72007402981c305c6005401d84990942010a032c0031136015c628805306b21b8432887ed17ea02f4598807d08b239ac00a804b038a00ea02bc89b00a60d643738689017201cc001830d00ae01bc261806517ea02f45988c19189e116416483770096035c3ad83630731019602984c300e6171c2e483590dbe194c37386890172023c032809706ee38c4025840d1a4245e423b80851d0e0d8c03d83df072d02162e385c9081a34848bc84771d0e021403d4097803e000c4a34065803e0192047c053098601cc00185c70b920d6436f86530dce1a2405c878b161a2cac718804b081a45e423b8e8700f60f7c6ef8363010b1d6c24b814a80f7014c26183590dbe37bc00f85b30aee15042aa8edd20dd01be001801f00a60d6437385ed017201cc03e806f010a01ec5708991240e2cb2042c05306b21b9c2f680b900e6007c0248003014625ac9038a1c80f7007c02983590dc2000c03a804b0dce17b432f8651017201cc1648e6b062e035c0978b81134a01ec05b406f803e000c037405791360c342e480531e6612c46ec8023213e074c3918f7d241e022404b8e4900ae484475740579e66074c8238057074a039c27d849b1c5901f602983590dce17b405c8073003e000c6298bf513ca481c5c240758006116400f806f96a60c5c580406b800600e67ff8039062e3eca01cc01f000610a200fc0030072014c035806f060e01d486c807d022630ec1ac86e10ca2012400f80d7000627540c681550cbe02e47e6875b203a045c76a82271e6203ac039407d80a601ac037830721b2000c01c804900ea0d6437385ed0dc2197c32880b908ae11740258bf11ffe270451d8e6b1cde035c3ad80df203a01ee2b58117044e3b5203ac41500a501be0358053000610547db406b91a2014a01cc00300fa41543ca806b00723ecc1918fe680d7000c831406580062d8418b8b0c80af427c3bf82e4808f011c23088d5235a230a023ca43140a0c5c50a404586b21b843288e6b06ad00e60018ed6801316cc0048e6b00a1004e0ac913c8007000c009840d01510056206840f0b1e14e40228142802703c40018013002a00e403485b308b2012c04c803b85c6126423b917900dd00e60018d21015100560788003038a02e41ac86e10d6a0482001c01300f600ec28a800300d2071408a83590dc21ad426484a50bd6004c29c80150b26103c20680af008e231c0328056802b00ec28a800300d2071408a83590dc21ad42668363099212942f58e651f52108c02483590dc2194403481c5002a231c78c890280071304035801305c614e404282a9053a164c1ac86e70bda1b8435a86df026600ec28a855d0b6600742ee848b0006110c23b9179011e02fc5848a050b2e00e42f58e351606071406b827f00e902fe1ac86e70bda1b8432f8651062e290c05f80e4811f13042d98013003200ec28a879d142a19cc0648ad88007004c2d98539010a0aa415885910b260d6436f8def0dc2194418684c10032012c0018b4d16b6285456c8feb1cde150406b852b0846465c80d4003807615740098539003a02141b59073068a012c17185b30bba0aa414e83590dd619bc36f8def0dce17b4370865f0ca2130400c8515011e02fc18b8afb140a04d47f58471080e17ac0e681c7030e151c2a4800304d102fe00982e3061a00ec28a8a43161217ac73781c501ae1d1c10984a123aa3b52047c04b06b21b847e1808f094e00e436d840717ad023e45d8bfa810b004c01d855d010a00e429c801d0286023c221836b05f2192c70e408f86b20214047803b0aba012424585970dc21ad436f81330a2a012c05f83170f3a2854064c8590bd607340e3810701c5023e009830d0b6600ec2ae8140810b004c01d855d0b6605bc1ac86e10d6a00ec28a8013061a13040248a430bd60714042807306ca16cc00c81c7039a122c328813302862f5c3e58b091106166c7378c5f01c6035c5fd84430846192c1b58372810b02140478ea718960902046c75b009500ee046801301920c3400b80d50a7a06ec13c81030f422d6c5a68b550df61b8435a8eeb16a235442a089eb1f9e00ec44280e681ab004c046807b16ad03260648b0501ee0e82064c11500260234681853d00d2071405c8b5b15b224048298a1506123bac22f8b50811b02340648b08811b032408180d5011a03de0b28114811b2ffc04680e598be2fea06ac0c90092290a064c31702061bec3708013160a03247348e83061201a44768a05038a141406e813481930cbc26085b302ae004a05fcb0500722c0c25b85ad0b2a004c1868539003a0d6436f8def017216cc20d85cb0832177405f80e50192112406a854113d63aa45ca821d1db503560098f0d04d6236430d40c99d8e404422940bf896e1f140824075861a0b8c3a3861b0412087423c891c802b2c0c7358a3c8027004c07c80750092005446880bf0e96093205fc075002603e41ac86e111a214d402485d90ca202e46fe8069233a04a203ac015002601d407c88d1117d02ee227804a80eb01d400980f9009200541ac86df0dc202e446880c9017603542cb80bf02260fa409340bf85e2197c32886b505ae39ac7378107039a037c4eb81f7000206b476a80bf009d) (ReplayFast.packedGroup 6 0x2aa008c011002e0424095802108ba0c8c05f405791a63702019c00b0881008603483230109007e0cc9158802f002c0ce40158122015a005c43d0876002c00180150246020c08a4015887a005c21d843d002a00cc00f802102c100ce21e801f002a00cc07c401f8092002c21e80770006102c1fc81050a061b9421181b7036a035c04c843d0016000c00f8753015901de0418077087a10ec08240838106008686d802080ef01dc21e840b08760d541fc90210106008414390711c9e0282041c015087a03e203bcd79010610f40058003002a102c00d80af004e01dc0518139017637347588d13084233b4087814f1ac502be21e80151b86058417b800b00060a9c6e68139024e005e00b8012814710f4005800306a201dc04cc1391b99020e21e80151b86058400880f680ef005421e801b1b86058417b800b0006049c00b80af1e3233b2005c40b001601dc211843d002a05841b88013060e020a03bc43d001610ec03b80b1220635a203bc6f1087a006c005843b013204141fc807719ca00546ac810f1a1242440a8811d08ba02ba04cc43d02b1008621e8012802b10f400a84150042026407780128043008404cc43b0026415c00a840b10de108a010c02101d2004a010c015208e14dc7d291a6802b012421e8013002a03bc074914b004205540fb84b9234d00860108003002a035c051843b027a04e422e80991a2e0792051c0030b5e0084205843b01460bc401983f9020a36bc0658139024e35ca051c4210029028607b80ba802b028421e80150816108c1b1843b004202cc00181e50226072c05140b3887a0054050840b08460d8c01080d50006072c22e80530147345416f8154814310f421d802102510056050843b0042000c20584230092048c1b180a3002a02640238d1508ba049a051c43b0092045c00181cb00060284091840b08460d8c68a843b0255028621d811480e3007425d85ad096e14dc6328cf501422ea2030c0670095016e0309084804705946df401f894e02f47de80b8802310fc00891b10025004621f80111dd2004a008c43f052a004414985db04060cd408c801f012a008c1fe84a2804705e40118012803f0a0c2ed8e89003e14041ec8e8c8023004414991031d5d004621f80ad05120a5413580490006129c008843b00b600e4051817301c61b44358813f1a31016e144829504d6012421f816f00b601c432a8f8b1cde011a038c6ad0bda3bfc80b81068023000c056816f01fa00445e38071027202ca02dc08f00b601ea0b9c039202e028a0b8cce902e233848218ce3028e2a4c6724171828a050467283cd19c502be05c80dd015d05be06b843f00261bc485d416b88b201d20b4ccb11b4e08b46b941679a12043c6ac41659b82111c69941638b4a10f425981630b8a080467841638b4a12cc103871882bb2014091818282b3376400941579072002441d4155815a00240014153803a02ea039c39700e505361cd807282970e3c0394147872601ca0a2c39500e505061c88072827f0ddc03941238a2e01ca078c4430c9d012e22a804a819f0e8c02540a98246012a050c3a50095024623c804a803f025400f40318062033a003c38f000d008e3ca8868803f02442a640078142001a00cc3170151004e00984610032050409f801f01e2067200fc01308c2006405f83230281004e00f8013003203c40a08317033a008a00fc0190646007a078c43b01e1050e02480388033006423080748283014c230801e827f0c5c05b413d80ea02dc09ac31700a504c602980b9121202f2097cfc5125104b6868842282570cec02941298132117405e40ff81fe39a2093c0b9039602f2092c3e500e503de22180f68243049402540d588ba02e2061c0b708ba0352001c003018503f600180fc823b000c09e401b8006006a08bc00311b90456001875481c3000c07040ad800602b2088c0030dd9042600186c0820f000c81e40f3800603ca082c003083d040e0018ca281ff000c7bf40f980062a5207bc00317d503c60018fba81d7000c3d840e780061fda072c0031621038e0018a4a81b7000c57340d580062dea064c003171502fe0018aae817b000c4e340b98006290205bc00316b102ce0018bfc815f000c49640ab8006288a054c003141d026600189da812f000c4d5408f800627ba042c003159101f60018b8e80f7000c62e407580063002037c003167501ae0018c2080d3000c624406580062b52029c003160d011e0018996808b000c59c404380062a0a01cc00314e5008e001890e803f000c47d40198006257200ac00312e1004e00188e4801314340394003802a01a4009800901fe012400c8015000602cc5154013800600e40048013003e00f4662401f80a60d643708651038a16cc267801f05720a74405401f802a02aa009c05306b21b8432881c5002a012406b82808013014c1ac86e10ca200540018069038a002400f8e6b19dd002600a8069002607141ac86e10ca2012421d802300e6002400f834d008a04fc15f82b901ba160c47787fb11f9007e00a801f0092011a009c01500d207141ac86e10092004a00cc01500d2076c0018a2b00a6006400a806903b234842068015090a387200cc01500d2076c00f85b30032000c37f804305a647ca02bc4510095010e0018015009246cc4aa403ba0a2012a00ec40d0095005600a801d0876))) (q (q (ReplayFast.packedGroup 6 0xa022c0130e6d010e0098a80807f004c82d403d8b7a000a01dc5a7000500e62d28002806f17440014035802600d2019c01316ed00c600981a2805f004c42e402d80262192015c01310bd008e2e18002802b004c5bc400f80262a5a006c0131711001e0098b7c800b004c44a400180060014005843f0046000c00a800d1b6e10fc005800519ca000400386f1007e440c0a791bb1962026c7f88d591b4e00bc09d8dc1014a0f140079095027e00ac68440158006004c21f80050b4a02740168dc30b860054378814f118205746ac402d800610fc005800500470234003c001000e015a002c00300020014005843f0842384437890d119563fc4441887910ea11ac6e0400d8006002c708843f00023c240f88dc0800b36dc6e18141084236ba000c003087e0004002816719ca002c2108daf21a2022c0438dc3090e05046db83851c22009c0a980f100450016001843d0006004c84a80050002356421f914b0de243e414781511f2608540c1880702da370a002c00b01ea3d52000c003087e1bc40588001005a0152000c013196243f4684804d21f605d46e0905b016242cc04f8d3302b6068c0998033000208041028dc31ae6369c006816915ca00c4129800504f617cc6e28d9d0aba03443fc84f90a4e373a019c01321fa342487d905b016242cc04f8d330182056c0a78daf00663c4c6b9403385b2013c7958345068e18d46db8615070a1094080402981be4172010c00b2416010a00fc0030042057c61f801f00120914621401f800600840af8c3f003e000c02481e50042315c00180131132002c609815f187e17445be830501f627748ed853d1bfe2532010c04902260084005801300062df43f3831102922b2a010c02106c63aba010ceaf0026311c5be8029004209cc82a89dc805305b400a8c428043311c1ce856b0da21a1c0a6401f82722fb200dc43f0005006617a8002802f000c04e82ab1b75004e00182fb002500560b180028027005400980170ed200a40014017802a2a4c001873d002a108400982f7087e002c1978017023e05c44f18fad01ba44e406f8dc302da04ba00bc015029e000c009800b002a1cf48218421087e005c77382951e49005e06987ff002e006409f91fc80333864449401799d632e409d8d5e802b000c17d80150672000c3bb858b052604b200ac003002a1dda009c00305f6000c2ea8307067a000c00985d50b8600562c583b08027000c17d80030baa0d0c88140118006169438c84b321a9003e44988a108d6029a003c00720c22262003c47108d2221a001c00720aa000a003c0490022001c05b800302b2001c008809708b2006c064800300be036c005803500fa168405580eb00d20b5c03880ad0a8604fc0b685670d9e1b4432886b11cde39ac0e484ed006e036402740078026000c79980031792000c003801d002a3764008800b001e023401e84d1002e0094090803b00960f5478f81511c9602247be807101f1005e0018007003a00548da400f800e0074007801580c60182007c0e9236a000a003c16b08b204d2001c0330032000c07f8c510bae0b8c29e801101f20054003800b051a130c0fc81550716006c0c0800f1ac1000e00880f905ae005c00a8039009200642ae8007000603840e580c7015a055400f8021026244ec35e81390d3e196468a82b904be335a021ce1102a500660218017008a011c0018075003201ec09c81231a29011e0218015062e011600a8003008e014c08180450272017c7f14043802a001c001805b00ca014c08180450272017c3488073015a1a2c18d86d700f2010a032c3170029016e0038003001601d4034807b0272048c02f80730d0a1a2c35a86d71aca159c03680ac802b004c008801500b6000c05b807d000e04e40328e830192017c3488073015a1a2c36b807901f101960018011002a016c0918e830191016e00880c2802b004405b8003009202ac09c80148073002c035831701c900860038003001602b40aa811b14f1007e03b8002802b004406d82a1012e072c15c86550d5a132c01c80ac800f001c00880c3000e008418b8108800f01a402d807508b2002c009800700b6019c032811103ee0dd42d6801f01ce12dc283855701520052032c013000e016c073801100fa008400b813306ea000c06b8e6f0caa1ab4188806500ea04e407f807b1aca02b48ca8f8480cf016c0b5801c80b70084008800b00d2016c0568317027e00d202dc05b000e0044009800300ce02dc008800b006a168409980ff0192017c09182590805019e18b802080b7001c009846500420c3400880170266000c037847102a6029407f806701520c5c05b80c90272048c68a81c5019e09fc73186d9043a016a037c01100160c5c01a4021801603940348021027e02b2034c01101f100861ba8e96800f005c1ba800300160084003806f01ca04fc05680690b5a02140418139011e0a74666408f83960ae432a86ad0596040c66340858b1e3e12041c00700a501a600880db0636010a003c0690042020c00580f3002201f400b8003039639ac32a85ed0c8e01ec1398123026e08d42b580071a29020e0058069018e0442034c31700d101de05681551dfd01a601080170006072c008800b006a04fc0568039027202da01cc0111a2a048c06380c8804300440704019811e000c0e58142802f004402480390032) (ReplayFast.packedGroup 5 0xc0c78980b5122e3fc4000802900de007c0354005800e018c0028fc709b600546cb4005800e018c00484250b8a008c2c484d72086006c00183f9000200a40698421000a007c0064009801e001c0048039009e12bc03185c509a6002c02c4009802e001c00580a7003a14dc004401d800e002c001831b1569005e0038003003600a200ac1fb0112440a004c0070006150c0b68dcb122e4154258805d009a4102003c01b003a01bc00e8007001220e418d802e801300740038015002e055c004831b0055005e0108049003a01440058015003600b44498887106e129c09f807f002e205a016c00b005a35742478dc6805b3c240328dba8043006c00e8e5d0042000401680d2803b001c00a801b003a008472e80058002002c01f838b000a00b402a814f00da36d2016c037008e06842c582972206108a010c01b00c1007600580150606007473e8a93001a00846a981411ab9008600580150606007473e800d1526008468281411a190086005801d1cfa00540878170801b341c0068d54803b002c00a83030002007c6dd81450039007e0058147029634346ae8db3021e10840b8401d9a0e36ac6aa8421001b043c6714007803a001c00a801b003e00d40c4800d084a04fc0168acd001235740108dba801b006c018800b001900a600f83f900520002006c01f001a307a018c0070036007c01a81890066007401b804700762adc60c84a7001201fc6868d5d1f4245a40184035806a002c44540358066006c00e8425027e227441f84a7001201fc40d806f002f00dc29e8016806700740038015003601244ff8051003e01240c4802d00162932016c425027e03ec6838cfb004300fc1c5401d800e00545684007800e003e0058034800f00b4003800e801b037c0064007802a006c003400d87f20002003c0fb084a00340038457003a04fc0228d06802b005400d805b07f2000409280df087201a200ac01b003e016c00a802100a6017c091831b0065017e0058d0d07f2000403780fb00be2f42029c01b158a048c67484211b6604e45534021803601240f280390046035c010883701ba238437880528043006c02d806f0036007c005802111a640c407d80671a15008606b800b011a008403880fb063600d2038cd0d1a0e2a4c0a38000802b006c02d801480df0fe4069800080db052c0a28dba802b005418d8ac680d736e42e68dbc808b384478380ba8027004c0228ab080d300a400f406788ce11c400f4013802603b2032c01306c1000e0af800280c70204001406180260f4202dc09d0005015e19f800280ab004c3fc405380262302027c7190005013600982d08097004c16740479c52)) (q (ReplayFast.packedGroup 2 0x1248a581ee8003000c0008047007643e2001c00b0002042c00280cd008200f42ca84b70002042c012810d0126001401e8095019a07ec2ad902500050016000810b004e009408680950126008c01c81fb0ab60e34001c0c5008500060038001000a002421282010021000600484250036001400380031c1e) (ReplayFast.packedGroup 0 0x4001801b0095000e22e80128003006400d800b0006015c00040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23332 : (runProg 6 (evenMask 217) (s23332,get4 s23332 0) p23332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h68 h76 h84 h93 h100 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4743 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u68 Z999 68) 84),(R Z5327 u93 93),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z2081 u100 100),(R (R Z5752 u102 102) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3384⟩,⟨⟨(R u7 Z310 7),(R (R Z4857 u76 76) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1212,(R Z5426 u93 93),Z1212,Z1212⟩,⟨Z2449,Z6934,Z2449,Z2449⟩,Z3649⟩,⟨⟨Z519,(R Z4980 u102 102),Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5536 u93 93) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2662 u116 116),(R Z7217 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3992 u76 76)⟩,⟨⟨Z770,Z5219,Z770,Z770⟩,⟨Z1802,Z5640,Z1802,Z1802⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4786 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z5349,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5816 u127 127),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3446⟩,⟨⟨(R u7 Z338 7),(R (R Z4897 u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5452 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2499 108),(R Z6980 u116 116),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3722⟩,⟨⟨Z626,(R (R Z5001 u100 100) u127 127),Z626,Z626⟩,⟨(R u31 Z1565 31),(R Z5566 u93 93),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u117 Z2755 117),Z7309,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4100⟩,⟨⟨(R Z806 u76 76),Z5239,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1894 u53 53),(R Z5673 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3030 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4813 u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,(R Z5371 u102 102),Z1123,Z1123⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5845,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3524⟩,⟨⟨(R u1 Z398 1),(R Z4938 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,Z5486,Z1317,Z1317⟩,⟨Z2560,Z7030,Z2560,Z2560⟩,Z3787⟩,⟨⟨(R Z673 u30 30),Z5034,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1657 u95 95),(R Z5591 u100 100),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2825,(R Z7413 u28 28),Z2825,Z2825⟩,(R Z4249 u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z5262 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),(R Z5696 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3116 108),(R Z7760 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4835 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5403,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6887,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3594⟩,⟨⟨Z461,Z4959,Z461,Z461⟩,⟨(R Z1389 u95 95),(R Z5515 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2620,(R Z7129 u28 28),Z2620,Z2620⟩,Z3859⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5195,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1706,Z5619,Z1706,Z1706⟩,⟨Z2885,(R Z7472 u116 116),Z2885,Z2885⟩,(R Z4315 u93 93)⟩,⟨⟨(R u84 Z906 84),Z5300,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2033,(R Z5730 u102 102),Z2033,Z2033⟩,Z3319,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4748 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),(R Z5333 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2097 57),Z5793,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R Z4871 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),Z5434,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2453 u127 127),Z6945,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3656⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4985,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u126 Z1544 126),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2667,(R Z7252 u28 28),Z2667,Z2667⟩,(R Z4028 u76 76)⟩,⟨⟨Z777,(R (R Z5224 u93 93) u102 102),Z777,Z777⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5646 u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u121 Z2955 121),(R Z7592 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4793 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,(R Z5356 u100 100),Z1079,Z1079⟩,⟨(R Z2210 u44 44),Z5821,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3470⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4923 u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 Z1265 121),(R Z5458 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2515 57),Z6991,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩,⟨⟨(R Z646 u93 93),(R Z5007 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u31 Z1571 31),(R (R Z5571 u93 93) u127 127),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u117 Z2764 117),(R Z7333 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u1 Z814 1),Z5244,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R (R Z5679 u100 100) u127 127),Z1925,Z1925⟩,⟨(R u121 Z3048 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4449⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4818 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,Z5385,Z1127,Z1127⟩,⟨Z2332,(R Z5852 u127 127),Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u65 Z422 65),Z4943,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5492,Z1328,Z1328⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7043 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z683,Z5039,Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5596 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2834,Z7437,Z2834,Z2834⟩,(R Z4259 u93 93)⟩,⟨⟨Z881,(R (R Z5267 u102 102) u127 127),Z881,Z881⟩,⟨(R u7 Z1997 7),(R (R Z5701 u100 100) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R Z7767 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨Z267,(R (R Z4842 u76 76) u100 100),Z267,Z267⟩,⟨(R u71 Z1174 71),Z5409,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2404,Z6905,Z2404,Z2404⟩,Z3613⟩,⟨⟨(R u106 Z473 106),(R Z4966 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1393 u95 95),(R (R Z5520 u93 93) u127 127),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2635,(R (R Z7135 u28 28) u116 116),Z2635,Z2635⟩,Z3863⟩,⟨⟨(R u7 Z720 7),Z5201,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u42 42),(R Z5624 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7489,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4328 u102 102)⟩,⟨⟨(R Z938 u20 20),(R Z5306 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2044,(R Z5735 u102 102),Z2044,Z2044⟩,Z3326,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4770 u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5339 u93 93) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5799,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z4883 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,Z5438,Z1224,Z1224⟩,⟨Z2463,Z6964,Z2463,Z2463⟩,Z3672⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4990 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u31 Z1554 31),(R Z5557 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2672,(R Z7276 u116 116),Z2672,Z2672⟩,Z4064⟩,⟨⟨Z787,(R Z5229 u93 93),Z787,Z787⟩,⟨Z1821,(R (R Z5655 u100 100) u102 102),Z1821,Z1821⟩,⟨(R u121 Z2962 121),Z7615,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4799 u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5361 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2220 108),(R Z5827 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3500⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4928,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5463 u102 102) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6996 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763⟩,⟨⟨(R Z651 u93 93),Z5021,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u31 Z1614 31),(R (R Z5576 u93 93) u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7356 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4196⟩,⟨⟨(R u65 Z840 65),(R Z5251 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z5686 u100 100) u127 127),Z1937,Z1937⟩,⟨(R Z3069 u127 127),(R Z7745 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4823 u76 76) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),Z5391,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5860,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),(R Z5502 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2605,Z7068,Z2605,Z2605⟩,Z3828⟩,⟨⟨(R Z700 u110 110),Z5044,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5601 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2852 117),Z7443,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4271 u102 102)⟩,⟨⟨(R u84 Z892 84),Z5286,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2013 71),(R Z5718 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3301 126),Z7820,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨Z271,(R (R Z4847 u76 76) u100 100),Z271,Z271⟩,⟨Z1191,(R Z5416 u127 127),Z1191,Z1191⟩,⟨Z2413,Z6919,Z2413,Z2413⟩,Z3620⟩,⟨⟨(R u106 Z485 106),(R Z4971 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u84 Z1425 84),(R (R Z5526 u93 93) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2652,Z7176,Z2652,Z2652⟩,Z3875⟩,⟨⟨(R u71 Z733 71),Z5206,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1758 106),Z5629,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2925 u116 116),(R Z7524 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4351⟩,⟨⟨(R u84 Z947 84),(R Z5313 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2054,(R Z5740 u102 102),Z2054,Z2054⟩,Z3341,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4781 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u53 53),Z5344,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2126 121),(R Z5806 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3433⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4888 u76 76) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1228,(R (R Z5443 u100 100) u102 102),Z1228,Z1228⟩,⟨(R u108 Z2486 108),Z6971,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3692⟩,⟨⟨Z609,(R Z4995 u100 100),Z609,Z609⟩,⟨(R u31 Z1558 31),(R Z5561 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2680,Z7295,Z2680,Z2680⟩,(R Z4080 u102 102)⟩,⟨⟨Z799,(R (R Z5234 u93 93) u127 127),Z799,Z799⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z5660 u100 100) u102 102),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R u57 Z3020 57),(R Z7641 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4807 u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R Z5366 u102 102),Z1105,Z1105⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u71 Z369 71),Z4932,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3780⟩,⟨⟨Z657,Z5029,Z657,Z657⟩,⟨(R Z1653 u95 95),(R Z5584 u93 93),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7389,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z5257 u100 100) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R Z5691 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7751 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4512 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4827 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5398,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5867 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3570⟩,⟨⟨Z443,Z4953,Z443,Z443⟩,⟨(R u31 Z1358 31),(R (R Z5510 u93 93) u102 102),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2611 u122 122),Z7095,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3833⟩,⟨⟨(R Z704 u110 110),(R Z5050 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5606 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2864 117),(R Z7448 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4291⟩,⟨⟨(R u84 Z902 84),Z5295,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2021 71),(R Z5725 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3305 126),Z7834,(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4639⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4852 u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1203 u20 20),(R Z5422 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2431,Z6927,Z2431,Z2431⟩,Z3642⟩,⟨⟨Z500,(R Z4976 u93 93),Z500,Z500⟩,⟨(R u84 Z1435 84),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2658,Z7191,Z2658,Z2658⟩,Z3883⟩,⟨⟨(R u71 Z746 71),(R Z5210 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,Z5635,Z1779,Z1779⟩,⟨(R Z2929 u116 116),(R Z7559 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4367 u127 127)⟩,⟨⟨Z958,Z5319,Z958,Z958⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5745 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3376,(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4744 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5789,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4858 u76 76) u102 102) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R Z5429 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2450 u127 127),(R Z6936 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3651⟩,⟨⟨Z535,Z4982,Z535,Z535⟩,⟨(R u126 Z1539 126),(R (R Z5537 u93 93) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2663 u116 116),Z7227,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨Z771,(R Z5221 u127 127),Z771,Z771⟩,⟨Z1805,Z5641,Z1805,Z1805⟩,⟨(R u57 Z2946 57),(R Z7589 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4787 u76 76) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u93 93),Z5350,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5817,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3447⟩,⟨⟨(R u7 Z342 7),(R (R Z4903 u76 76) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R (R Z5453 u100 100) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2504 u110 110),(R Z6982 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3742⟩,⟨⟨Z629,(R Z5004 u102 102),Z629,Z629⟩,⟨(R u31 Z1566 31),(R Z5567 u93 93),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u117 Z2757 117),Z7320,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4103⟩,⟨⟨(R Z807 u76 76),Z5240,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u117 Z1911 117),(R Z5674 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3032 57),(R Z7690 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R (R Z5372 u102 102) u127 127),Z1124,Z1124⟩,⟨Z2295,(R Z5846 u127 127),Z2295,Z2295⟩,Z3528⟩,⟨⟨(R u65 Z415 65),Z4939,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,(R Z5487 u127 127),Z1320,Z1320⟩,⟨Z2564,(R Z7036 u116 116),Z2564,Z2564⟩,Z3789⟩,⟨⟨Z679,(R Z5035 u127 127),Z679,Z679⟩,⟨Z1658,(R Z5592 u100 100),Z1658,Z1658⟩,⟨Z2830,Z7422,Z2830,Z2830⟩,(R Z4251 u127 127)⟩,⟨⟨Z859,(R Z5263 u102 102),Z859,Z859⟩,⟨(R u7 Z1992 7),(R (R Z5697 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7761 u28 28) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4836 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5405,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6889,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3608⟩,⟨⟨(R Z462 u42 42),Z4960,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1390 u95 95),(R Z5516 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2623,(R Z7130 u28 28),Z2623,Z2623⟩,Z3860⟩,⟨⟨(R u7 Z714 7),(R Z5196 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z5620,Z1712,Z1712⟩,⟨Z2888,(R Z7481 u116 116),Z2888,Z2888⟩,(R Z4316 u93 93)⟩,⟨⟨Z907,Z5301,Z907,Z907⟩,⟨Z2038,(R (R Z5731 u102 102) u127 127),Z2038,Z2038⟩,Z3321,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4749 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5335 u93 93),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5795 u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3412⟩,⟨⟨(R u71 Z322 71),(R (R Z4875 u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5435,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2454,(R Z6957 u116 116),Z2454,Z2454⟩,Z3658⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4986,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u126 Z1545 126),(R Z5552 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2668,(R Z7254 u28 28),Z2668,Z2668⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨Z779,(R Z5226 u93 93),Z779,Z779⟩,⟨(R (R Z1816 u67 67) u100 100),Z5650,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u121 Z2956 121),(R Z7594 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4796 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,(R Z5357 u100 100),Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R Z5822 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3471⟩,⟨⟨(R u71 Z362 71),Z4924,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5459 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2516 57),(R Z6993 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩,⟨⟨Z647,(R Z5009 u102 102),Z647,Z647⟩,⟨(R u31 Z1574 31),(R Z5572 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7338,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4191⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5680 u100 100),Z1928,Z1928⟩,⟨(R u121 Z3058 121),(R Z7741 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4819 u76 76) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5388,Z1128,Z1128⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,Z3546⟩,⟨⟨(R u65 Z424 65),Z4944,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R Z5493 u127 127),Z1331,Z1331⟩,⟨(R (R Z2585 u54 54) u58 58),Z7054,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3825⟩,⟨⟨Z684,Z5040,Z684,Z684⟩,⟨(R u1 Z1668 1),(R (R Z5597 u100 100) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2848 u53 53),Z7439,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4260 u93 93)⟩,⟨⟨Z882,Z5280,Z882,Z882⟩,⟨(R u71 Z2007 71),(R Z5705 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R (R Z4549 u102 102) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4843 u76 76) u100 100),Z268,Z268⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨Z2407,(R Z6907 u28 28),Z2407,Z2407⟩,Z3615⟩,⟨⟨(R u106 Z476 106),(R (R Z4967 u93 93) u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1421,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1421,Z1421⟩,⟨Z2637,Z7153,Z2637,Z2637⟩,Z3864⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5202,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1736 u42 42),Z5625,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4340⟩,⟨⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2047,(R Z5736 u102 102),Z2047,Z2047⟩,Z3328,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4772 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5340 u100 100),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z5801 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425⟩,⟨⟨(R u71 Z330 71),(R Z4884 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),Z5440,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2469 46),Z6965,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3689⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R (R Z4991 u100 100) u102 102),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨(R u31 Z1555 31),(R (R Z5558 u93 93) u127 127),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2674,(R Z7285 u116 116),Z2674,Z2674⟩,(R Z4067 u93 93)⟩,⟨⟨Z788,(R Z5230 u93 93),Z788,Z788⟩,⟨Z1824,(R (R Z5656 u100 100) u102 102),Z1824,Z1824⟩,⟨(R u121 Z2963 121),Z7626,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4800 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5362 u100 100) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 Z2221 108),(R Z5831 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3501⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4929,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1282 u93 93),Z5476,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6998 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3775⟩,⟨⟨Z652,Z5022,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5578 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7357 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5252 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u46 Z1939 46),(R Z5687 u100 100),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3071,(R (R Z7746 u28 28) u116 116),Z3071,Z3071⟩,(R Z4465 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4824 u76 76) u93 93),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5394,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5861 u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u65 Z431 65),Z4949,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u122 122),(R Z5507 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7070,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3829⟩,⟨⟨(R Z701 u110 110),Z5045,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5602 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2854 117),(R Z7445 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4272 u102 102)⟩,⟨⟨(R u84 Z894 84),(R Z5291 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2016 71),(R Z5719 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3302 126),Z7826,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4623⟩⟩,⟨⟨⟨Z287,(R (R (R Z4848 u76 76) u100 100) u127 127),Z287,Z287⟩,⟨Z1197,(R Z5417 u127 127),Z1197,Z1197⟩,⟨Z2423,Z6920,Z2423,Z2423⟩,Z3632⟩,⟨⟨(R u106 Z486 106),(R Z4972 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1427,(R (R Z5527 u93 93) u100 100),Z1427,Z1427⟩,⟨Z2655,(R Z7178 u28 28),Z2655,Z2655⟩,Z3880⟩,⟨⟨(R u71 Z736 71),(R Z5207 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5630,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2926 u116 116),(R Z7526 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4359⟩,⟨⟨(R u84 Z948 84),Z5314,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2055,(R Z5741 u102 102),Z2055,Z2055⟩,Z3372,(R Z4727 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4783 u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),Z5345,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2128 121),Z5809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3437⟩,⟨⟨Z334,(R Z4891 u76 76),Z334,Z334⟩,⟨Z1232,(R Z5447 u100 100),Z1232,Z1232⟩,⟨(R u108 Z2487 108),(R Z6972 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3696⟩,⟨⟨Z620,(R Z4996 u100 100),Z620,Z620⟩,⟨(R u31 Z1560 31),(R Z5563 u93 93),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨Z2683,Z7296,Z2683,Z2683⟩,Z4092⟩,⟨⟨Z800,(R Z5235 u100 100),Z800,Z800⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z5661 u100 100) u102 102),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u57 Z3021 57),(R Z7646 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4808 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,(R Z5367 u102 102),Z1107,Z1107⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5840,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3519⟩,⟨⟨(R u71 Z370 71),Z4934,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R Z7020 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3782⟩,⟨⟨Z663,Z5030,Z663,Z663⟩,⟨(R Z1654 u95 95),(R (R Z5586 u93 93) u127 127),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u126 Z2809 126),(R Z7390 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4224⟩,⟨⟨(R u65 Z851 65),(R Z5259 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7752 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4831 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5400,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3572⟩,⟨⟨Z446,(R Z4954 u100 100),Z446,Z446⟩,⟨(R Z1365 u28 28),(R Z5512 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7097 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3835⟩,⟨⟨Z705,(R Z5055 u127 127),Z705,Z705⟩,⟨(R u65 Z1701 65),(R (R Z5607 u102 102) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2876 u127 127),(R Z7450 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4295⟩,⟨⟨(R u84 Z903 84),Z5296,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2022 71),(R Z5726 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3306 126),(R Z7848 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4853 u76 76) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1205 u20 20),(R Z5423 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,Z3644⟩,⟨⟨Z503,(R Z4977 u93 93),Z503,Z503⟩,⟨(R u84 Z1438 84),(R (R Z5533 u93 93) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2659,(R Z7192 u28 28),Z2659,Z2659⟩,Z3885⟩,⟨⟨(R u71 Z749 71),(R Z5211 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨(R Z2930 u116 116),Z7567,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4371 u93 93)⟩,⟨⟨(R Z969 u67 67),Z5320,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5746 u102 102) u127 127),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3378,(R Z4735 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4745 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5329 u93 93) u102 102),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z2083,Z5790,Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R Z4868 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R Z5431 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2451 u127 127),Z6939,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3653⟩,⟨⟨Z538,Z4983,Z538,Z538⟩,⟨(R u126 Z1541 126),(R (R Z5539 u93 93) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2664 u116 116),(R Z7249 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z774,(R Z5222 u93 93),Z774,Z774⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5642 u127 127),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u57 Z2947 57),(R Z7590 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4788 u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,(R Z5351 u127 127),Z1076,Z1076⟩,⟨Z2189,Z5818,Z2189,Z2189⟩,Z3452⟩,⟨⟨(R u7 Z343 7),Z4921,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R Z5456 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2507,Z6987,Z2507,Z2507⟩,Z3743⟩,⟨⟨Z632,(R Z5005 u102 102),Z632,Z632⟩,⟨(R u31 Z1568 31),(R Z5569 u93 93),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u117 Z2758 117),(R Z7322 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4115⟩,⟨⟨(R Z809 u76 76),Z5241,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1914 117),(R Z5675 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3046 121),(R Z7691 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4440⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4815 u76 76) u93 93) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,Z5382,Z1125,Z1125⟩,⟨(R u46 Z2302 46),Z5850,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3530⟩,⟨⟨(R u65 Z418 65),(R Z4940 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5488,Z1322,Z1322⟩,⟨Z2576,Z7037,Z2576,Z2576⟩,Z3799⟩,⟨⟨Z680,Z5036,Z680,Z680⟩,⟨Z1659,(R Z5593 u100 100),Z1659,Z1659⟩,⟨Z2832,Z7427,Z2832,Z2832⟩,Z4255⟩,⟨⟨Z864,(R Z5265 u102 102),Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z5699 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z7762 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4837 u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2401,Z6901,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R Z465 u42 42),Z4964,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1391,(R Z5518 u93 93),Z1391,Z1391⟩,⟨Z2632,(R Z7132 u28 28),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5197 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,Z5622,Z1715,Z1715⟩,⟨Z2897,Z7482,Z2897,Z2897⟩,Z4319⟩,⟨⟨Z915,(R Z5302 u127 127),Z915,Z915⟩,⟨Z2041,(R Z5732 u102 102),Z2041,Z2041⟩,Z3323,(R Z4671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4750 u76 76) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5337 u93 93),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5796,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3415⟩,⟨⟨(R u71 Z324 71),(R Z4876 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),Z5436,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2456 46),Z6959,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3661⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4988,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u126 Z1546 126),(R Z5553 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2669,(R (R Z7255 u28 28) u116 116),Z2669,Z2669⟩,Z4056⟩,⟨⟨Z780,(R Z5227 u93 93),Z780,Z780⟩,⟨(R Z1817 u67 67),(R Z5651 u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 Z2957 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4797 u76 76),Z35,Z35⟩,⟨Z1088,(R Z5358 u100 100),Z1088,Z1088⟩,⟨(R u108 Z2216 108),Z5825,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3472⟩,⟨⟨(R u71 Z363 71),(R Z4925 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R Z5461 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2521 57),(R Z6994 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3757⟩,⟨⟨(R Z649 u93 93),(R Z5010 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u31 Z1579 31),(R Z5574 u93 93),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7348,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4192⟩,⟨⟨(R u1 Z823 1),(R Z5246 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R Z5681 u100 100),Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7742 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4459⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4820 u76 76) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z5389 u127 127),Z1129,Z1129⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,Z3550⟩,⟨⟨(R u65 Z427 65),Z4945,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u122 122),(R Z5498 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7056,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3826⟩,⟨⟨Z686,(R Z5041 u127 127),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5599 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2849 u53 53),Z7441,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4263⟩,⟨⟨Z884,(R Z5284 u127 127),Z884,Z884⟩,⟨(R u71 Z2010 71),(R (R Z5706 u100 100) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u31 Z3231 31),(R Z7810 u116 116),(R u31 Z3231 31),(R u31 Z3231 31)⟩,(R (R Z4551 u102 102) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z4844 u76 76) u100 100),Z269,Z269⟩,⟨Z1184,(R Z5411 u127 127),Z1184,Z1184⟩,⟨Z2409,Z6917,Z2409,Z2409⟩,Z3616⟩,⟨⟨Z483,(R (R Z4968 u93 93) u102 102),Z483,Z483⟩,⟨(R u84 Z1422 84),(R (R Z5524 u93 93) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2638,(R Z7165 u116 116),Z2638,Z2638⟩,Z3866⟩,⟨⟨(R u7 Z723 7),Z5203,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1738 u42 42),Z5626,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2912,(R Z7510 u116 116),Z2912,Z2912⟩,Z4343⟩,⟨⟨(R Z941 u20 20),(R Z5311 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2052,(R (R Z5737 u102 102) u127 127),Z2052,Z2052⟩,Z3335,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4773 u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5341 u102 102),Z1025,Z1025⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427⟩,⟨⟨(R u71 Z331 71),(R Z4886 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),Z5441,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6969 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3690⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4993 u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u31 Z1556 31),(R Z5559 u93 93),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2677,Z7293,Z2677,Z2677⟩,(R Z4068 u93 93)⟩,⟨⟨Z794,(R Z5232 u93 93),Z794,Z794⟩,⟨Z1830,(R (R Z5657 u100 100) u102 102),Z1830,Z1830⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7630 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4801 u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5364 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2222 108),(R Z5836 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3503⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4930,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1288,Z5478,Z1288,Z1288⟩,⟨(R u121 Z2542 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3776⟩,⟨⟨Z653,Z5023,Z653,Z653⟩,⟨Z1649,(R Z5579 u93 93),Z1649,Z1649⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7359 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5253 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u46 Z1942 46),(R Z5688 u100 100),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7747 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5396 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5862 u127 127),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3568⟩,⟨⟨Z436,(R Z4951 u127 127),Z436,Z436⟩,⟨(R Z1340 u122 122),(R Z5508 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7072 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3830⟩,⟨⟨(R Z702 u110 110),(R Z5046 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5603 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2855 117),(R Z7446 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4284⟩,⟨⟨Z895,Z5292,Z895,Z895⟩,⟨(R u71 Z2018 71),(R Z5720 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3303 126),(R Z7830 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4624⟩⟩,⟨⟨⟨Z290,(R (R Z4850 u76 76) u102 102),Z290,Z290⟩,⟨Z1198,(R (R Z5419 u93 93) u100 100),Z1198,Z1198⟩,⟨Z2425,Z6921,Z2425,Z2425⟩,Z3633⟩,⟨⟨(R Z487 u76 76),(R Z4973 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),(R (R Z5529 u93 93) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2656,Z7189,Z2656,Z2656⟩,Z3881⟩,⟨⟨(R u71 Z740 71),(R Z5208 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R Z5631 u127 127),Z1765,Z1765⟩,⟨(R Z2927 u116 116),(R Z7528 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4363⟩,⟨⟨(R u84 Z950 84),(R Z5315 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2064,(R (R Z5742 u102 102) u127 127),Z2064,Z2064⟩,Z3373,(R Z4731 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4784 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),Z5346,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5810 u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R (R Z4893 u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5448 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2497 108),Z6975,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3716⟩,⟨⟨Z621,(R Z4999 u100 100),Z621,Z621⟩,⟨(R u31 Z1563 31),(R Z5564 u93 93),(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R Z2690 u20 20),(R Z7297 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4093⟩,⟨⟨Z804,(R Z5236 u102 102),Z804,Z804⟩,⟨Z1871,(R (R (R Z5662 u100 100) u102 102) u127 127),Z1871,Z1871⟩,⟨(R u57 Z3022 57),(R Z7647 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4425 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4811 u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,(R Z5368 u102 102),Z1108,Z1108⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5841,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3521⟩,⟨⟨(R u1 Z389 1),(R Z4936 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5483,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7021,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3783⟩,⟨⟨(R u46 Z665 46),Z5031,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1655 u95 95),(R (R Z5587 u100 100) u102 102),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u126 Z2813 126),Z7391,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4228⟩,⟨⟨(R u65 Z853 65),(R Z5260 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),(R Z5693 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3103 108),(R Z7753 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5401,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5872 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3589⟩,⟨⟨Z452,(R Z4955 u102 102),Z452,Z452⟩,⟨Z1369,(R Z5513 u93 93),Z1369,Z1369⟩,⟨Z2613,Z7107,Z2613,Z2613⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z5056 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z5617,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2878,(R (R Z7451 u28 28) u116 116),Z2878,Z2878⟩,Z4307⟩,⟨⟨(R u84 Z904 84),(R Z5297 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2023 71),(R Z5727 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3315 u127 127),(R Z7852 u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4854 u76 76) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,(R Z5424 u93 93),Z1206,Z1206⟩,⟨Z2440,(R Z6930 u116 116),Z2440,Z2440⟩,Z3645⟩,⟨⟨Z514,(R (R Z4978 u93 93) u127 127),Z514,Z514⟩,⟨(R Z1443 u76 76),(R (R Z5534 u93 93) u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2660 u116 116),Z7203,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z754 u95 95),Z5214,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1788,(R Z5637 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2939 57),(R Z7568 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u84 Z997 84),Z5324,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5750 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3380,(R (R Z4737 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4746 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5332 u93 93),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u57 Z2095 57),Z5791,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R Z4869 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5432 u102 102),Z1217,Z1217⟩,⟨(R Z2452 u127 127),Z6943,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3654⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4984,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u126 Z1542 126),(R (R Z5540 u93 93) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2665,(R Z7250 u28 28),Z2665,Z2665⟩,(R Z4020 u76 76)⟩,⟨⟨Z775,(R (R Z5223 u93 93) u100 100),Z775,Z775⟩,⟨(R (R Z1814 u67 67) u100 100),Z5645,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4792 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,(R (R Z5352 u100 100) u102 102),Z1077,Z1077⟩,⟨Z2207,Z5820,Z2207,Z2207⟩,Z3469⟩,⟨⟨(R u7 Z344 7),Z4922,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5457 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2509 57),(R Z6990 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩,⟨⟨Z638,(R Z5006 u102 102),Z638,Z638⟩,⟨(R u31 Z1569 31),(R Z5570 u93 93),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u117 Z2761 117),Z7332,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z810 u76 76),Z5242,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1919 u102 102),(R Z5677 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3047 121),(R Z7692 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4817 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,Z5383,Z1126,Z1126⟩,⟨Z2310,(R Z5851 u127 127),Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u65 Z421 65),(R Z4941 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z5491,Z1326,Z1326⟩,⟨(R (R Z2581 u54 54) u58 58),Z7041,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3821⟩,⟨⟨Z681,Z5037,Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z5595 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2833,Z7431,Z2833,Z2833⟩,Z4256⟩,⟨⟨Z873,(R Z5266 u102 102),Z873,Z873⟩,⟨(R u7 Z1996 7),(R Z5700 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R (R Z7766 u28 28) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4543 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5407 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2402,Z6902,Z2402,Z2402⟩,Z3612⟩,⟨⟨Z472,(R Z4965 u127 127),Z472,Z472⟩,⟨(R Z1392 u95 95),(R Z5519 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2634,(R Z7134 u28 28),Z2634,Z2634⟩,Z3862⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5200,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1724,Z5623,Z1724,Z1724⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7488 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4327 u102 102)⟩,⟨⟨Z917,Z5305,Z917,Z917⟩,⟨Z2042,(R Z5733 u102 102),Z2042,Z2042⟩,Z3325,(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4768 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5338 u93 93),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5797,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3422⟩,⟨⟨(R u71 Z325 71),(R (R Z4882 u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,Z5437,Z1223,Z1223⟩,⟨(R u46 Z2458 46),(R Z6961 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3663⟩,⟨⟨Z547,Z4989,Z547,Z547⟩,⟨(R Z1547 u93 93),(R Z5554 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2671,(R Z7256 u28 28),Z2671,Z2671⟩,Z4060⟩,⟨⟨Z782,(R Z5228 u93 93),Z782,Z782⟩,⟨Z1819,(R Z5652 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4798 u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5360 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2219 108),Z5826,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3475⟩,⟨⟨(R u71 Z364 71),(R Z4926 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5462 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2535 121),(R Z6995 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3762⟩,⟨⟨(R Z650 u93 93),(R (R Z5011 u102 102) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,(R Z5575 u93 93),Z1606,Z1606⟩,⟨(R (R u117 Z2769 117) u125 125),Z7350,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4195⟩,⟨⟨(R u1 Z825 1),(R (R Z5247 u100 100) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u46 Z1935 46),(R Z5684 u100 100),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3060 121),(R Z7743 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4821 u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5856 u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3563⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u122 122),Z5501,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2596,Z7057,Z2596,Z2596⟩,Z3827⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5600 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2851 u53 53),(R Z7442 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z4268 u100 100)⟩,⟨⟨(R u84 Z891 84),Z5285,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2012 71),(R (R Z5707 u100 100) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7818,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4611⟩⟩,⟨⟨⟨Z270,(R (R Z4846 u76 76) u100 100),Z270,Z270⟩,⟨Z1186,Z5415,Z1186,Z1186⟩,⟨Z2411,Z6918,Z2411,Z2411⟩,Z3619⟩,⟨⟨(R u106 Z484 106),(R Z4970 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1424,(R (R Z5525 u93 93) u100 100),Z1424,Z1424⟩,⟨Z2639,Z7175,Z2639,Z2639⟩,Z3868⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5205,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u106 Z1746 106),Z5627,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2913,(R Z7520 u116 116),Z2913,Z2913⟩,Z4344⟩,⟨⟨(R u84 Z945 84),(R Z5312 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2053,(R Z5738 u102 102),Z2053,Z2053⟩,Z3337,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4777 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z5343,Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z5804,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R Z4887 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1227 84),(R Z5442 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2485 108),Z6970,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3691⟩,⟨⟨Z599,(R Z4994 u100 100),Z599,Z599⟩,⟨(R u31 Z1557 31),(R Z5560 u93 93),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨Z2678,Z7294,Z2678,Z2678⟩,Z4071⟩,⟨⟨Z798,(R Z5233 u93 93),Z798,Z798⟩,⟨(R Z1839 u44 44),(R (R Z5658 u100 100) u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3019 57),Z7631,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4806 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R Z5365 u102 102),Z1103,Z1103⟩,⟨(R u108 Z2224 108),(R Z5837 u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3505⟩,⟨⟨(R u71 Z368 71),Z4931,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1296,(R Z5480 u127 127),Z1296,Z1296⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7016,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3778⟩,⟨⟨Z654,Z5024,Z654,Z654⟩,⟨Z1650,(R (R Z5580 u93 93) u127 127),Z1650,Z1650⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7383,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5255 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1947 u54 54),(R Z5690 u100 100),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7749 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4477 u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z4826 u76 76) u100 100),Z194,Z194⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3569⟩,⟨⟨Z440,(R Z4952 u93 93),Z440,Z440⟩,⟨Z1341,(R (R Z5509 u93 93) u100 100),Z1341,Z1341⟩,⟨(R (R Z2610 u116 116) u122 122),Z7083,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3831⟩,⟨⟨(R Z703 u110 110),Z5049,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5605 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2863 117),(R Z7447 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4287⟩,⟨⟨(R u84 Z901 84),Z5293,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u102 102) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3304 126),Z7831,(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4628⟩⟩,⟨⟨⟨Z294,(R (R Z4851 u76 76) u102 102),Z294,Z294⟩,⟨Z1202,(R (R Z5420 u93 93) u102 102),Z1202,Z1202⟩,⟨Z2429,(R Z6922 u28 28),Z2429,Z2429⟩,Z3635⟩,⟨⟨Z497,(R Z4974 u93 93),Z497,Z497⟩,⟨(R u84 Z1431 84),(R (R Z5530 u93 93) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2657,Z7190,Z2657,Z2657⟩,Z3882⟩,⟨⟨(R u71 Z742 71),Z5209,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨Z2928,(R (R Z7529 u28 28) u116 116),Z2928,Z2928⟩,Z4364⟩,⟨⟨(R u84 Z952 84),(R Z5316 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2076,(R Z5744 u102 102),Z2076,Z2076⟩,Z3375,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4785 u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5347,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5815 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),(R Z4896 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5451 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2498 108),Z6979,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3718⟩,⟨⟨Z625,(R Z5000 u100 100),Z625,Z625⟩,⟨(R u31 Z1564 31),(R (R Z5565 u93 93) u127 127),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u117 Z2746 117),Z7308,(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z4095⟩,⟨⟨(R Z805 u76 76),Z5238,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1893,(R Z5672 u100 100),Z1893,Z1893⟩,⟨(R u57 Z3029 57),(R Z7649 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4812 u76 76) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5370 u102 102),Z1114,Z1114⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5842 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3522⟩,⟨⟨(R u1 Z392 1),Z4937,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5485,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7025 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3784⟩,⟨⟨(R u46 Z670 46),Z5033,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1656 u95 95),(R Z5590 u100 100),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u126 Z2816 126),Z7396,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4247⟩,⟨⟨(R u65 Z854 65),(R Z5261 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),(R Z5695 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3104,(R Z7754 u28 28),Z3104,Z3104⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5402 u127 127),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6885,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3591⟩,⟨⟨Z454,Z4958,Z454,Z454⟩,⟨(R Z1388 u95 95),(R Z5514 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2619,(R Z7118 u28 28),Z2619,Z2619⟩,Z3858⟩,⟨⟨(R u7 Z710 7),(R Z5194 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z5618,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2884,Z7469,Z2884,Z2884⟩,(R Z4311 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5298,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2030,(R Z5729 u102 102),Z2030,Z2030⟩,Z3317,Z4651⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4856 u76 76) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R Z5425 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2448 u127 127),Z6931,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3647⟩,⟨⟨Z515,(R Z4979 u100 100),Z515,Z515⟩,⟨(R u31 Z1461 31),(R (R Z5535 u93 93) u102 102),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2661 u116 116),(R Z7213 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3988 u76 76)⟩,⟨⟨Z758,Z5215,Z758,Z758⟩,⟨Z1791,Z5638,Z1791,Z1791⟩,⟨(R u57 Z2941 57),(R Z7576 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u84 Z998 84),(R Z5326 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2080 u102 102),(R (R Z5751 u102 102) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3382,(R (R Z4740 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23332 ok23332)
