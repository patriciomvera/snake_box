import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27978 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035937874518523976) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 981890283963154484) (lf 11611185285) (lf 11611185285)) (node (lf 13490495625) (lf 1103489671851704356) (lf 13490495625) (lf 13490495625)) (lf 8523800679)) (node (node (lf 7379382255801213173892) (lf 864774699795087384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 126458467762234) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441649815) (lf 1130534361507938372) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 3556941829) (lf 128655075131446) (lf 3556941829) (lf 3556941829)) (node (lf 169328347856932) (lf 9150611998930776129622) (lf 169328347856932) (lf 169328347856932)) (node (lf 15772442819) (lf 118757188632596) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 120407194820755) (lf 131957099724906) (lf 120407194820755) (lf 120407194820755)) (node (lf 869299194305052832) (lf 1130488178260787212) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941733) (lf 118758665027626) (lf 1941733) (lf 1941733)) (lf 83571943604235))) (node (node (node (lf 1335435) (lf 1035953267681312868) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 1026920777309962294) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173196812426) (lf 1130522264866586662) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 206716307161176)) (node (node (lf 253969) (lf 1117015863091724312) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 8633977051981774651456) (lf 7449468967) (lf 7449468967)) (node (lf 5973286937) (lf 90169080578056) (lf 5973286937) (lf 5973286937)) (lf 3490073)) (node (node (lf 84023517546404981246148614) (lf 117660629778496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 126458467958886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 13208400242012121219142) (lf 111060741341206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490135)) (node (node (lf 10671579287) (lf 8633895976193365557292) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 1130500273425743892) (lf 15235326147) (lf 15235326147)) (node (lf 132507192090855) (lf 8781623053369664536624) (lf 132507192090855) (lf 132507192090855)) (lf 12885426187))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (node (lf 1450121) (lf 9150485880549023481910) (lf 1450121) (lf 1450121)) (node (lf 15101141137) (lf 1103489672657010736) (lf 15101141137) (lf 15101141137)) (lf 69826975227967)) (node (node (lf 2214731789) (lf 105564659515436) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 1053947874377547840) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569883) (lf 7231979435594699227144) (lf 14698569883) (lf 14698569883)) (lf 3195179)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 9150639029324633423974) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1974503) (lf 7231979448788838760480) (lf 1974503) (lf 1974503)) (lf 3539307)) (node (node (lf 123705863905425) (lf 8633977040986658373676) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 1130522263792844822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974509) (lf 7969885257028256448574) (lf 1974509) (lf 1974509)) (lf 16644104312))) (node (node (node (lf 581639) (lf 7084369463003828371480) (lf 581639) (lf 581639)) (node (lf 1053937981793255562) (lf 1080963974583681078) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 729109) (lf 16443441240) (lf 729109) (lf 729109)) (lf 3227907)) (node (node (lf 1543675923) (lf 14631206964) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 9150611991234194735176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272225) (lf 108861046964236) (lf 15101272225) (lf 15101272225)) (lf 3359031)) (node (node (lf 119307817394327) (lf 1785982) (lf 119307817394327) (lf 119307817394327)) (node (lf 864796144030826654) (lf 1130496974085505032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407546245347) (lf 104464745218086) (lf 131407546245347) (lf 131407546245347)) (lf 3408249)) (node (node (lf 15235063971) (lf 1080958477025542188) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 16442982432) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 900819990092513334)))) (node (node (node (node (lf 548883) (lf 109960223506504) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 8486403092794760036404) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270217) (lf 1130514568150859812) (lf 14564270217) (lf 14564270217)) (lf 7986798647)) (node (node (lf 614411) (lf 900803496814116888) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1053967664244621370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 118211661586583) (lf 1103500669518282826) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 83572884127876) (lf 12885426234) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 9150639020528540401750) (lf 103915996995749) (lf 103915996995749)) (node (lf 55531981545509) (lf 8781623037976501747732) (lf 55531981545509) (lf 55531981545509)) (lf 3342663)) (node (node (lf 981871590588432522) (lf 16107159664) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027620231053472) (lf 1130496974353940492) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856929895) (lf 104465416306736) (lf 62129856929895) (lf 62129856929895)) (lf 963853892201398296))) (node (node (node (lf 1597603) (lf 1117021359777448042) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 7379562420672666271798) (lf 15503581351) (lf 15503581351)) (node (lf 1941701) (lf 16845717546) (lf 1941701) (lf 1941701)) (lf 2056427)) (node (node (lf 1187979) (lf 8855464059666025971736) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8855401031261475225664) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509721) (lf 7969741112153366380552) (lf 123709622509721) (lf 123709622509721)) (lf 3178785)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 131956026097776) (lf 105015642742935) (lf 105015642742935)) (node (lf 16040911075) (lf 7969885235038023893014) (lf 16040911075) (lf 16040911075)) (lf 3391845)) (node (node (lf 1302679) (lf 864785690750566444) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 1130491477466808342) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317913796782) (lf 130854635290686) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1835147))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8855401025763917086774) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 712787) (lf 1130514568956166192) (lf 712787) (lf 712787)) (lf 210015244632126)) (node (node (lf 3288604689) (lf 15033794604) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 1008923977697640520) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101288607) (lf 81373255860236) (lf 15101288607) (lf 15101288607)) (lf 3457325)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565801316524) (lf 1117021358905032810) (lf 105565801316524) (lf 105565801316524)) (node (lf 1974501) (lf 91270471270436) (lf 1974501) (lf 1974501)) (lf 3408241)) (node (node (lf 1008894837821472912) (lf 1035947772606201900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 1130494776270176282) (lf 56630687948871) (lf 56630687948871)) (node (lf 974899) (lf 8781623065464292442182) (lf 974899) (lf 974899)) (lf 1106046))) (node (node (node (lf 1630343) (lf 8855256894083166552088) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1026926274868150330) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 1130511271360757822) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 10134659219) (lf 128654940913716) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 1035937873914544200) (lf 3557187619) (lf 3557187619)) (node (lf 7181475939) (lf 7231979437793722482700) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 119307280490633) (lf 16107962480) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 16845438984) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407411765419) (lf 118758396592166) (lf 131407411765419) (lf 131407411765419)) (lf 3506553)) (node (node (lf 8338730055520019054755) (lf 7379517383576880857140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 1130511269347491872) (lf 48933166948361) (lf 48933166948361)) (lf 1859795) (lf 100064618856502)))) (node (node (node (node (lf 1138821) (lf 126458468032614) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 963869284760207412) (lf 1368103) (lf 1368103)) (node (lf 1486230763019452426) (lf 1130500274633703462) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16712130743)) (node (node (lf 1663115) (lf 8634040080386325397528) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 126452293746746) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1130534362850115672) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 98966248267908) (lf 1835066) (lf 98966248267908) (lf 98966248267908)) (node (lf 1098981675319574692) (lf 128657894621290) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 195719848296484) (lf 7010483406417541988374) (lf 195719848296484) (lf 195719848296484)) (lf 3195211)) (node (node (lf 4228128799) (lf 7379508371979579588652) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1130507969470382092) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574799) (lf 130853695766576) (lf 69826572574799) (lf 69826572574799)) (lf 11543863340))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 8486367065097252634678) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1130514568553513002) (lf 7449731147) (lf 7449731147)) (lf 2056381)) (node (node (lf 1302667) (lf 1035911485635477528) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 119859653361728) (lf 16040452267) (lf 16040452267)) (node (lf 123709622395033) (lf 7305703361494888349704) (lf 123709622395033) (lf 123709622395033)) (lf 3178789)) (node (node (lf 100615985488019) (lf 12885934144) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220161174) (lf 1080990369439416422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16040911015) (lf 111061009776666) (lf 16040911015) (lf 16040911015)) (lf 3359079)) (node (node (lf 35736342700049) (lf 1053936877918699564) (lf 35736342700049) (lf 35736342700049)) (node (lf 4899512387) (lf 1130496975025029142) (lf 4899512387) (lf 4899512387)) (node (lf 131407344877742) (lf 130855037943876) (lf 131407344877742) (lf 131407344877742)) (lf 15436144742))) (node (node (node (lf 11074183301) (lf 8412490000317058220056) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 119858982273078) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430134467) (lf 1130534360165761072) (lf 14430134467) (lf 14430134467)) (lf 17248952545)) (node (node (lf 1187981) (lf 131952938975276) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 8855401035659521736776) (lf 16174686383) (lf 16174686383)) (node (lf 123159933796510) (lf 7969732107153134878732) (lf 123159933796510) (lf 123159933796510)) (lf 3244337)) (node (node (lf 48930482233365) (lf 136353804124246) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956091) (lf 1130485978969063432) (lf 69823350956091) (lf 69823350956091)) (node (lf 1974473) (lf 104464611000356) (lf 1974473) (lf 1974473)) (lf 3539313)) (node (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1130507970409906202) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1666396739890462770) (lf 1035922481624170540))) (node (node (node (lf 9740205138888510980100) (lf 1026904284635545624) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 1116998268757737530) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104419557713788950) (lf 1103512763341062206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3547567)) (node (node (lf 10403111059) (lf 12214288438) (lf 10403111059) (lf 10403111059)) (node (lf 3691405331) (lf 9150666034429723279432) (lf 3691405331) (lf 3691405331)) (node (lf 7181459491) (lf 7969669061156398088212) (lf 7181459491) (lf 7181459491)) (lf 3244351)) (node (node (lf 972865490711134356) (lf 128658162139236) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926223028272) (lf 1103490769484300296) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224435015574619766954) (lf 8781505954281794551846) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3416479)) (node (node (lf 29140078338053) (lf 8855256909476329340980) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512069) (lf 1130534359092019232) (lf 13490512069) (lf 13490512069)) (lf 2040053) (lf 131948912001031)))) (node (node (node (node (lf 1204359) (lf 14630838398) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1035926878798266420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 1103489671985922086) (lf 14698504387) (lf 14698504387)) (lf 1117028512710705334)) (node (node (lf 9887652990688889487364) (lf 119856969007128) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 131949851967546) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 82472499068936) (lf 66526426882121) (lf 66526426882121)) (lf 3227927)) (node (node (lf 47832447000599) (lf 16107044922) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098981675319459988) (lf 1117018066544164964) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1892455) (lf 7969786155846221561878) (lf 1892455) (lf 1892455)) (lf 3473749)) (node (node (lf 10805829787) (lf 7084369473998944649260) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 1130534357749841932) (lf 5570650179) (lf 5570650179)) (node (lf 69826438324303) (lf 7305793455477668479024) (lf 69826438324303) (lf 69826438324303)) (lf 12214951990))) (node (node (node (lf 2483134469) (lf 109961363914776) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 864791192469504054) (lf 1368201) (lf 1368201)) (node (lf 1646737) (lf 16443113520) (lf 1646737) (lf 1646737)) (lf 2007277)) (node (node (lf 1433759) (lf 1116976278928293912) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 8634112159970596012096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1117015867454570648) (lf 108860778528776) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 125357748158536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576050203) (lf 131956428750960) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870067985174806694) (lf 104464342564896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 106113677910169) (lf 8486367059599694495788) (lf 106113677910169) (lf 106113677910169)) (node (lf 55530236715013) (lf 16845553686) (lf 55530236715013) (lf 55530236715013)) (node (lf 24696987696) (lf 130856380121176) (lf 24696987696) (lf 24696987696)) (lf 15704612970))) (node (node (node (lf 1105927) (lf 7896017195049270280216) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 1026920779055136822) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981902380672499858) (lf 16443293766) (lf 981902380672499858) (lf 981902380672499858)) (lf 3162371)) (node (node (lf 11879587985) (lf 12080070708) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607917) (lf 119860190232648) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843417) (lf 96766418878476) (lf 1843417) (lf 1843417)) (lf 3391797)) (node (node (lf 88520954929301) (lf 15436824678) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705591) (lf 1130493675550572552) (lf 69823216705591) (lf 69823216705591)) (node (lf 61030076604459) (lf 7969849213937586257956) (lf 61030076604459) (lf 61030076604459)) (lf 3473779)) (node (node (lf 3422871587) (lf 1035922480751755308) (lf 3422871587) (lf 3422871587)) (node (lf 963880284776317062) (lf 1130494776672829472) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007219) (lf 1116987274916986924))) (node (node (node (lf 10268778629) (lf 7896071238244798824472) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 1080973869248479290) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 1130514570298343492) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 14631223350) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1026943874704900182) (lf 12282388643) (lf 12282388643)) (node (lf 15369789603) (lf 7969786154746709934100) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1103500665089097736) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941739) (lf 96768432144426) (lf 1941739) (lf 1941739)) (lf 3441023)) (node (node (lf 11611185315) (lf 963869282075623476) (lf 11611185315) (lf 11611185315)) (node (lf 1646791) (lf 1130500274499485732) (lf 1646791) (lf 1646791)) (lf 8523817079) (lf 1035933474257108999))))) (node (node (node (node (node (lf 286725) (lf 1053952273028038728) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 8486367063997741006900) (lf 15369347237) (lf 15369347237)) (node (lf 14564270277) (lf 1103490771363348516) (lf 14564270277) (lf 14564270277)) (lf 8523800663)) (node (node (lf 106507) (lf 7896107267041817853976) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 128657491050554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804250415255) (lf 1130514570432561222) (lf 135804250415255) (lf 135804250415255)) (lf 3195149)) (node (node (lf 99516071190675) (lf 131953610063926) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856916) (lf 8855473100950141190230) (lf 169328347856916) (lf 169328347856916)) (node (lf 15772442787) (lf 130851816718356) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 86871821664394) (lf 136355146301546) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231151792) (lf 1130491476795719692) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906676909) (lf 130853293113386) (lf 15906676909) (lf 15906676909)) (lf 10201653272))) (node (node (node (lf 1597579) (lf 1080989263955099748) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 1053942375476838454) (lf 12282290339) (lf 12282290339)) (node (lf 1663173) (lf 1130534359494672422) (lf 1663173) (lf 1663173)) (lf 25233924184)) (node (node (lf 647199) (lf 123155503890456) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 900825487046672448) (lf 7449600047) (lf 7449600047)) (node (lf 8120901657) (lf 91268592222216) (lf 8120901657) (lf 8120901657)) (lf 3195163)) (node (node (lf 84023517546408279848181766) (lf 14631305280) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 1080992568060018794) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 13208400242012121219110) (lf 118757322850326) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3318163)) (node (node (lf 12819095707) (lf 8855256905078282829868) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 16442884116) (lf 13624729795) (lf 13624729795)) (node (lf 132507192090799) (lf 107764890763326) (lf 132507192090799) (lf 132507192090799)) (lf 13422878792))) (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 900819989488533558) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079569) (lf 1130511270421233712) (lf 16175079569) (lf 16175079569)) (lf 210015244697710)) (node (node (lf 3288473613) (lf 109962706092076) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 1080969472141819968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698504347) (lf 7305766411889671651336) (lf 14698504347) (lf 14698504347)) (lf 3244331)) (node (node (lf 18143619768341) (lf 13422805064) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 9150666050922397696102) (lf 12953559221) (lf 12953559221)) (node (lf 2040039) (lf 7969849211738563002400) (lf 2040039) (lf 2040039)) (lf 3162479)) (node (node (lf 123708011454617) (lf 9150485875051465343020) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1130534358420930582) (lf 1630279) (lf 1630279)) (node (lf 2105585) (lf 8781541996272953114686) (lf 2105585) (lf 2105585)) (lf 16643981323))) (node (node (node (lf 1122439) (lf 7896026202248525037592) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1116992771602710582) (lf 1417261) (lf 1417261)) (node (lf 5973254165) (lf 16443621486) (lf 5973254165) (lf 5973254165)) (lf 3260675)) (node (node (lf 1812111379) (lf 15033860148) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 8634112164368642523208) (lf 1466419) (lf 1466419)) (node (lf 17248821409) (lf 111060070252556) (lf 17248821409) (lf 17248821409)) (lf 3424567)) (node (node (lf 119307280507017) (lf 15302656100) (lf 119307280507017) (lf 119307280507017)) (node (lf 105565935550638) (lf 1103478674856214536) (lf 105565935550638) (lf 105565935550638)) (node (lf 130307900334283) (lf 107763280150566) (lf 130307900334283) (lf 130307900334283)) (lf 3424633)) (node (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 16845635616) (lf 48933166964805) (lf 48933166964805)) (lf 2056419) (lf 1026920779659116598)))) (node (node (node (node (lf 548899) (lf 123159664746582) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 900818889976905780) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646729) (lf 1103500666968145956) (lf 1646729) (lf 1646729)) (lf 7986667575)) (node (node (lf 1155211) (lf 1008923974476415000) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 125352782102586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036119) (lf 1130522267282505802) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 98966248267922) (lf 13422362682) (lf 98966248267922) (lf 98966248267922)) (node (lf 103915996995733) (lf 1053959969005453398) (lf 103915996995733) (lf 103915996995733)) (node (lf 195719848542276) (lf 5903651740395191353366) (lf 195719848542276) (lf 195719848542276)) (lf 3408201)) (node (node (lf 1302559) (lf 16644030584) (lf 1302559) (lf 1302559)) (node (lf 1153027620096835744) (lf 1130500272888872972) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 69826572574827) (lf 107763951239216) (lf 69826572574827) (lf 69826572574827)) (lf 123155503964184))) (node (node (node (lf 7158066364012550996100) (lf 1117024658312331376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 7896071254737473241142) (lf 15503646887) (lf 15503646887)) (node (lf 1613965) (lf 1130507971483648042) (lf 1613965) (lf 1613965)) (lf 2056411)) (node (node (lf 1187975) (lf 8634112137980363456536) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 9150548936441364922432) (lf 16040468655) (lf 16040468655)) (node (lf 119311441666201) (lf 93467615510536) (lf 119311441666201) (lf 119311441666201)) (lf 3211553)) (node (node (lf 118207768879251) (lf 128655746220096) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 136354072608888) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007367) (lf 8781541974282720559126) (lf 15504007367) (lf 15504007367)) (lf 3424613)) (node (node (lf 1564831) (lf 900814488306401324) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 1103472078725873686) (lf 15235375299) (lf 15235375299)) (node (lf 1080995317913796782) (lf 108864805060676) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15301927012))) (node (node (node (lf 10000375941) (lf 10201579544) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 9150548930943806783542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151171) (lf 1103500667773452336) (lf 5839151171) (lf 5839151171)) (lf 17249018097)) (node (node (lf 9731940489) (lf 125355869110316) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 8412679177889687191624) (lf 11879702701) (lf 11879702701)) (node (lf 15101255839) (lf 82472767504396) (lf 15101255839) (lf 15101255839)) (lf 3522861)) (node (node (lf 48930482233367) (lf 126458199326806) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 1117024657439916144) (lf 1564735) (lf 1564735)) (node (lf 2040037) (lf 7969759141945038684196) (lf 2040037) (lf 2040037)) (lf 3441009)) (node (node (lf 1008911880453079192) (lf 1053962171115716652) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98530627489893313900199942) (lf 1130496975293464602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811091) (lf 1032203))) (node (node (node (lf 1122313) (lf 819738703521300504) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 1035933474257109050) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587159) (lf 1130512370872401982) (lf 48934106587159) (lf 48934106587159)) (lf 3449251)) (node (node (lf 10403094675) (lf 131953475846196) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 8855491107652069310536) (lf 3557187603) (lf 3557187603)) (node (lf 6778806339) (lf 7969849200743446724620) (lf 6778806339) (lf 6778806339)) (lf 3440955)) (node (node (lf 119307817394313) (lf 16644833400) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015575691422) (lf 1103486371437723656) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224444023324234498250) (lf 130853024677926) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539321)) (node (node (lf 1351717) (lf 7896026217641687826484) (lf 1351717) (lf 1351717)) (node (lf 1477229061188665412) (lf 1130512368859136032) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1859763) (lf 14630838330)))) (node (node (node (node (lf 1204357) (lf 126458468065382) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 1117012566435889204) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 16443031590) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577781975)) (node (node (lf 1155085) (lf 8855401009271242670104) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1080992560946430010) (lf 3288719399) (lf 3288719399)) (node (lf 5973401673) (lf 76974940848136) (lf 5973401673) (lf 5973401673)) (lf 3293455)) (node (node (lf 1237015) (lf 15301640250) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574676) (lf 131956429504624) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15369789637) (lf 91269531746326) (lf 15369789637) (lf 15369789637)) (lf 3244363)) (node (node (lf 2080595991) (lf 8855247897879028072492) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1103490769752735756) (lf 5570601027) (lf 5570601027)) (node (lf 69826438324327) (lf 7231979457584931782704) (lf 69826438324327) (lf 69826438324327)) (lf 12080701492))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 1368229) (lf 8633941017687197483062) (lf 1368229) (lf 1368229)) (node (lf 7449731143) (lf 1103500667370799146) (lf 7449731143) (lf 7449731143)) (lf 2105589)) (node (node (lf 1433739) (lf 9150638986443679940632) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 123158188245056) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930329) (lf 7969786148149640167432) (lf 136904298930329) (lf 136904298930329)) (lf 3227941)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 126458870612070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16577781959) (lf 118757591285786) (lf 16577781959) (lf 16577781959)) (lf 3408231)) (node (node (lf 10625612834976808763408) (lf 1080958476085575724) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530236715075) (lf 1103478675795738646) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974385) (lf 118760544075846) (lf 1974385) (lf 1974385)) (lf 15435874315))) (node (node (node (lf 13221666949) (lf 8486276976612030644248) (lf 13221666949) (lf 13221666949)) (node (lf 129204361732267) (lf 1026943872557416502) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 16443228222) (lf 14430134419) (lf 14430134419)) (lf 17248952513)) (node (node (lf 10805715081) (lf 136350985551916) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 9150548940839411433544) (lf 12953460909) (lf 12953460909)) (node (lf 15034171550) (lf 91268860657676) (lf 15034171550) (lf 15034171550)) (lf 3260721)) (node (node (lf 48929945329673) (lf 14362329174) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356211759) (lf 1103469878763061256) (lf 35738356211759) (lf 35738356211759)) (node (lf 2040009) (lf 118758262374436) (lf 2040009) (lf 2040009)) (lf 3359091)) (node (node (lf 2617548835) (lf 1026915281496997932) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 1130514567479771162) (lf 118210990497987) (lf 118210990497987)) (lf 2023669) (lf 1053936880133685292))) (node (node (node (lf 9740205143286557491204) (lf 1116976278525132824) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915728511147) (lf 105561572507706) (lf 103915728511147) (lf 103915728511147)) (node (lf 103367511405016791359471638) (lf 1130534361105285182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707)) (node (node (lf 12013723795) (lf 105565330604086) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1080973870188331080) (lf 12282405043) (lf 12282405043)) (node (lf 15504023779) (lf 87970862596116) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 972861642219094152) (lf 131956697071716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028256) (lf 1130512367248523272) (lf 175926223028256) (lf 175926223028256)) (node (lf 9224444022773874507946) (lf 7305793449980110340134) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3359103)) (node (node (lf 55528894341157) (lf 819754096684089396) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 1130494776941264932) (lf 119310502125765) (lf 119310502125765)) (lf 2007269) (lf 131950724382778)))) (node (node (node (node (lf 1335431) (lf 14630871166) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1080962875072053300) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772246211) (lf 1130512369261789222) (lf 15772246211) (lf 15772246211)) (lf 2039929)) (node (node (lf 11611021453) (lf 1035951069798907928) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 136347898544186) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 84671522357256) (lf 48934106505241) (lf 48934106505241)) (lf 3277079)) (node (node (lf 47832447049751) (lf 16643981370) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 125358956331108) (lf 1499191) (lf 1499191)) (node (lf 61029808365639) (lf 104463671476246) (lf 61029808365639) (lf 61029808365639)) (lf 3490133)) (node (node (lf 10805829783) (lf 7379517379178834346028) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 1103472078591655956) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324271) (lf 7969876242132420296752) (lf 69826438324271) (lf 69826438324271)) (lf 475147))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 8486403093894271664182) (lf 11879620745) (lf 11879620745)) (node (lf 1974497) (lf 16845766704) (lf 1974497) (lf 1974497)) (lf 2007229)) (node (node (lf 783713206245867654) (lf 98967589650476) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 1117012018962432152) (lf 111059801817096) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260711)) (node (node (lf 7896026202252887867526) (lf 126457259802696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629418) (lf 136354475262072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175128805) (lf 107762877497376) (lf 16175128805) (lf 16175128805)) (lf 3391851)) (node (node (lf 123705863954585) (lf 8855301941074556616748) (lf 123705863954585) (lf 123705863954585)) (node (lf 6778560517) (lf 1130507970141470742) (lf 6778560517) (lf 6778560517)) (node (lf 1974511) (lf 7305793463174249873470) (lf 1974511) (lf 1974511)) (lf 16107044875))) (node (node (node (lf 73735) (lf 8486313005409049673752) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 8855473083357955145782) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 680005) (lf 16845946950) (lf 680005) (lf 680005)) (lf 3187075)) (node (node (lf 1319057) (lf 105565196386356) (lf 1319057) (lf 1319057)) (node (lf 12953460881) (lf 1053965471529648200) (lf 12953460881) (lf 12953460881)) (node (lf 15101272225) (lf 7010555458514021908492) (lf 15101272225) (lf 15101272225)) (lf 3424565)) (node (node (lf 84122774184073) (lf 15705260138) (lf 84122774184073) (lf 84122774184073)) (node (lf 96111964126363120197550110) (lf 1103473177297993736) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098570) (lf 8781505953182282924068) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539315)) (node (node (lf 6644129827) (lf 8855491092258906521644) (lf 6644129827) (lf 6644129827)) (node (lf 1035937878814244998) (lf 1130496975696117792) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056439) (lf 94567329153068))) (node (node (node (lf 13490004101) (lf 8412580072309605793816) (lf 13490004101) (lf 13490004101)) (node (lf 103915460059277) (lf 1117002666804314170) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564384967) (lf 1103500669115629636) (lf 14564384967) (lf 14564384967)) (lf 3260681)) (node (node (lf 1220629) (lf 15033876534) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1035951073959657558) (lf 12282388627) (lf 12282388627)) (node (lf 15772475619) (lf 104463537258516) (lf 15772475619) (lf 15772475619)) (lf 3522881)) (node (node (lf 10404224882845061103626) (lf 131956831289446) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691421857) (lf 1130522262853320712) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726061) (lf 7010555475006696325162) (lf 15906726061) (lf 15906726061)) (lf 3473791)) (node (node (lf 12148056227) (lf 1080962874132086836) (lf 12148056227) (lf 12148056227)) (node (lf 13490512009) (lf 16443015204) (lf 13490512009) (lf 13490512009)) (lf 8121147495) (lf 1035933476740448320))))) (node (node (node (node (node (lf 548869) (lf 1053952273296474184) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 864790092957876276) (lf 12148056197) (lf 12148056197)) (node (lf 13490495625) (lf 1130512369127571492) (lf 13490495625) (lf 13490495625)) (lf 8523800631)) (node (node (lf 221195) (lf 1008916277894905880) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 14630764602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134471) (lf 1130522267014070342) (lf 14430134471) (lf 14430134471)) (lf 3244301)) (node (node (lf 99516071190661) (lf 136351656640566) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387137825643986964) (lf 9150621006130030886998) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8634112179769926238370) (lf 8781505944386189901844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260743)) (node (node (lf 119857371897994) (lf 15704506474) (lf 119857371897994) (lf 119857371897994)) (node (lf 1153027620231151776) (lf 1103472078054785036) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1941677) (lf 7231979454286396899370) (lf 1941677) (lf 1941677)) (lf 10200743947))) (node (node (node (lf 1335443) (lf 125353386295396) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 1116992771199549494) (lf 15503515811) (lf 15503515811)) (node (lf 1663117) (lf 1130500274902138922) (lf 1663117) (lf 1663117)) (lf 16712130777)) (node (node (lf 647215) (lf 8486529178191163850776) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8412679173491640680512) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 7231871349203642138632) (lf 66526426767385) (lf 66526426767385)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 15033958464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1117021365079048298) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13208400238163494748198) (lf 130851950936086) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3514795)) (node (node (lf 1302683) (lf 9150404810258172526636) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 16845537300) (lf 14161600707) (lf 14161600707)) (node (lf 131407411994799) (lf 108864402407486) (lf 131407411994799) (lf 131407411994799)) (lf 1785995))) (node (node (node (lf 10000343173) (lf 128653061865496) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 8412679167994082541622) (lf 1400875) (lf 1400875)) (node (lf 131956429357200) (lf 1103490772168654896) (lf 131956429357200) (lf 131956429357200)) (lf 1720444884563640382)) (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678124) (lf 1116998269160849472) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1126020317460381850) (lf 7969849198544423469064) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260715)) (node (node (lf 13745439023113) (lf 14631485526) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 1117019159881777254) (lf 12953559213) (lf 12953559213)) (node (lf 1892553) (lf 7969876233336327274528) (lf 1892553) (lf 1892553)) (lf 3285391)) (node (node (lf 123708011454609) (lf 900814491930394668) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 1130491477735243802) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974449) (lf 8781623061066245931070) (lf 1974449) (lf 1974449)) (lf 16644137080))) (node (node (node (lf 1237127) (lf 8412535036313332006936) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 900825483422728250) (lf 26941055131685) (lf 26941055131685)) (node (lf 565269) (lf 16846274670) (lf 565269) (lf 565269)) (lf 3293443)) (node (node (lf 5570207763) (lf 125356405981236) (lf 5570207763) (lf 5570207763)) (node (lf 3691421747) (lf 8855473093253559795784) (lf 3691421747) (lf 3691421747)) (node (lf 1859683) (lf 118756651761676) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 88520954912905) (lf 15436873830) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565935550622) (lf 1130500272620437512) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407411962059) (lf 108862791794726) (lf 131407411962059) (lf 131407411962059)) (lf 3449251)) (node (node (lf 12013887651) (lf 819754092120686644) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1130507970812559392) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 1035927978913873974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945571368353878) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 8412679166894570913844) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270217) (lf 1130534359360454692) (lf 14564270217) (lf 14564270217)) (lf 16712130791)) (node (node (lf 1269899) (lf 8412679151501408124952) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 1053968763756265530) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577650839) (lf 1130534361910591562) (lf 16577650839) (lf 16577650839)) (lf 3211535)) (node (node (lf 810731505810817156) (lf 14362001466) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 1080981566769725526) (lf 99517816152213) (lf 99517816152213)) (node (lf 195719848542244) (lf 7010456384819777716246) (lf 195719848542244) (lf 195719848542244)) (lf 3457353)) (node (node (lf 2214846491) (lf 6715425585324827770924) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 16442818572) (lf 1597507) (lf 1597507)) (node (lf 62129856929871) (lf 108863462883376) (lf 62129856929871) (lf 62129856929871)) (lf 1026904287253135384))) (node (node (node (lf 1089541) (lf 136348771008632) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 981890284097372214) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129755929673868) (lf 1130511270018580522) (lf 129755929673868) (lf 129755929673868)) (lf 2105595)) (node (node (lf 1302673) (lf 8855473066865280729112) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1053962172457893952) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043033) (lf 96766150443016) (lf 136903762043033) (lf 136903762043033)) (lf 3244321)) (node (node (lf 100615985504407) (lf 131954281152576) (lf 100615985504407) (lf 100615985504407)) (node (lf 855784546461073558) (lf 125359358984292) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16577847527) (lf 7010483408616565243930) (lf 16577847527) (lf 16577847527)) (lf 3457381)) (node (node (lf 1318945) (lf 963864884029112364) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1130493676490096662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957436268718) (lf 111063828348996) (lf 131957436268718) (lf 131957436268718)) (lf 15301959780))) (node (node (node (lf 11074117765) (lf 7379472332187444281368) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 963870384271835190) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151123) (lf 1130522265537675312) (lf 5839151123) (lf 5839151123)) (lf 17249018081)) (node (node (lf 10805715085) (lf 126455380754476) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 8486466154184659615816) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602655) (lf 87970325725196) (lf 14698602655) (lf 14698602655)) (lf 3178801)) (node (node (lf 48929945346057) (lf 128657222615126) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 1103458883646619656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876169) (lf 7010555471708161441828) (lf 1876169) (lf 1876169)) (lf 3457393)) (node (node (lf 1008911880453079184) (lf 119858311184428) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 1130500273828397082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811059) (lf 1138814))) (node (node (node (lf 9739988966106397196292) (lf 864774695634288664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458404) (lf 1053947873035026490) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106488855) (lf 1130514569895690302) (lf 48934106488855) (lf 48934106488855)) (lf 3482023)) (node (node (lf 12013707411) (lf 136351522422836) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9150639012831959007304) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 8781505939988143390732) (lf 7181492323) (lf 7181492323)) (lf 3473723)) (node (node (lf 720660063086346376) (lf 1835134) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 1130507969201946632) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234498218) (lf 7231979452087373643814) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3187075)) (node (node (lf 29140078338083) (lf 981884786404933684) (lf 29140078338083) (lf 29140078338083)) (node (lf 1477229061188665352) (lf 1130514567882424352) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 1728691) (lf 14630871098)))) (node (node (node (node (lf 1335429) (lf 128657491288170) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 8855464075059188760628) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156383641610) (lf 16845684774) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16577781943)) (node (node (lf 9887652990688889487364) (lf 9150548914451132366872) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1117021358502264890) (lf 4228259887) (lf 4228259887)) (node (lf 8120901719) (lf 81372987424776) (lf 8120901719) (lf 8120901719)) (lf 3162391)) (node (node (lf 47830433718291) (lf 15435874362) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098977826827436180) (lf 15034171518) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369543845) (lf 93468555034646) (lf 15369543845) (lf 15369543845)) (lf 3342667)) (node (node (lf 4228112411) (lf 810742499382820908) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1130512367516958732) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833871) (lf 7969849220534656024624) (lf 61030076833871) (lf 61030076833871)) (lf 12080021515))) (node (node (node (lf 4630585349) (lf 10201022488) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8855301946572114755638) (lf 11879637129) (lf 11879637129)) (node (lf 1843401) (lf 1130522265135022122) (lf 1843401) (lf 1843401)) (lf 2105581)) (node (node (lf 1302663) (lf 1053925884144992280) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 8486529200181396406336) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454570696) (lf 104462731952136) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162407)) (node (node (lf 118209782210711) (lf 14631370824) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220062870) (lf 1080992568462671978) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15503777959) (lf 7231979445490303877146) (lf 15503777959) (lf 15503777959)) (lf 3424615)) (node (node (lf 1297054836638023696) (lf 94566456180780) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6778560579) (lf 1130500273559961622) (lf 6778560579) (lf 6778560579)) (node (lf 24696987758) (lf 130855172161606) (lf 24696987758) (lf 24696987758)) (lf 15436177510))) (node (node (node (lf 13221798021) (lf 8855211858086892765208) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 1053965470321688630) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 16845881406) (lf 14698569923) (lf 14698569923)) (lf 17248821441)) (node (node (lf 11879456905) (lf 11543756844) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 963880279876485192) (lf 11879686289) (lf 11879686289)) (node (lf 15034138782) (lf 93467883945996) (lf 15034138782) (lf 15034138782)) (lf 3309873)) (node (node (lf 48930482233353) (lf 1835226) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356211743) (lf 1130491476527284232) (lf 35738356211743) (lf 35738356211743)) (node (lf 1117024664420122824) (lf 130852890460196) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3391859)) (node (node (lf 2885984291) (lf 8634112148975479734316) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 1130534358689366042) (lf 127008023060679) (lf 127008023060679)) (lf 2007267) (lf 1080958476085460999))) (node (node (node (lf 9740205143287027277830) (lf 83571339903000) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 119860189790266) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419007622332438) (lf 1103490773510832196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1117002667207360584) (lf 12148170915) (lf 12148170915)) (node (lf 15772459235) (lf 7969714097152671875092) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 136354743648356) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1441187619047604256) (lf 1103492968507588616) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175177963) (lf 7969876236634862157862) (lf 16175177963) (lf 16175177963)) (lf 3383707)) (node (node (lf 55528894275589) (lf 864790088797077556) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512069) (lf 1130496975964553252) (lf 13490512069) (lf 13490512069)) (lf 2007221) (lf 136348770959418)))) (node (node (node (node (lf 1597575) (lf 126458870685798) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 900819985864540214) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15772377291) (lf 1130514568285077542) (lf 15772377291) (lf 15772377291)) (lf 206716307161176)) (node (node (lf 11610988677) (lf 1053965468308422680) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 7896107289032050409536) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 87970057289736) (lf 66526426882073) (lf 66526426882073)) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 1032250) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 30239992635415) (lf 1053968771272491110) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808365607) (lf 107762206408726) (lf 61029808365607) (lf 61029808365607)) (lf 3359063)) (node (node (lf 12819112095) (lf 7896026213243641315372) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1103473178103300116) (lf 13624713411) (lf 13624713411)) (node (lf 69826438291503) (lf 7969885249331675054128) (lf 69826438291503) (lf 69826438291503)) (lf 1138746))) (node (node (node (lf 2483200005) (lf 14630977560) (lf 2483200005) (lf 2483200005)) (node (lf 1450149) (lf 8633977046484216512566) (lf 1450149) (lf 1450149)) (node (lf 1843345) (lf 1103486374122078256) (lf 1843345) (lf 1843345)) (lf 1941693)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1035933475868033088) (lf 62126769446959) (lf 62126769446959)) (node (lf 9150593986187843141784) (lf 118756383326216) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3309863)) (node (node (lf 7896026205551489900678) (lf 128656283091016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814629402) (lf 1035953267077333092) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504023753) (lf 108862389141536) (lf 15504023753) (lf 15504023753)) (lf 3441003)) (node (node (lf 123708011454623) (lf 864785694911365164) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543875) (lf 1130512368188047382) (lf 15369543875) (lf 15369543875)) (node (lf 16175194289) (lf 7969876249829001691198) (lf 16175194289) (lf 16175194289)) (lf 16107266160))) (node (node (node (lf 188423) (lf 8855247886883911794712) (lf 188423) (lf 188423)) (node (lf 1053937981860438154) (lf 1035927978309894198) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 679957) (lf 16443326538) (lf 679957) (lf 679957)) (lf 3195139)) (node (node (lf 1450129) (lf 109963242962996) (lf 1450129) (lf 1450129)) (node (lf 16174817457) (lf 1117015866312949832) (lf 16174817457) (lf 16174817457)) (node (lf 2105569) (lf 7969786150348663422988) (lf 2105569) (lf 2105569)) (lf 3473717)) (node (node (lf 119307280507029) (lf 16107913328) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691372719) (lf 1130494775062216712) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098538) (lf 93469628776486) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3252619)) (node (node (lf 11476967587) (lf 1053936879261270060) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1103478676466827296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023651) (lf 98964502642699))) (node (node (node (lf 10268844169) (lf 8486367048604578218008) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 109959619084346) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384919) (lf 1130522266879852612) (lf 14564384919) (lf 14564384919)) (lf 3293449)) (node (node (lf 3556941843) (lf 125356540198966) (lf 3556941843) (lf 3556941843)) (node (lf 819754100241744018) (lf 1053965472469172310) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15504007363) (lf 107762072190996) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 1270031589404983306) (lf 136354877866086) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691323553) (lf 1103512759717183496) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974509) (lf 7969786166841337839658) (lf 1974509) (lf 1974509)) (lf 3506559)) (node (node (lf 125906229436579) (lf 98964502691892) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 1103486373316771876) (lf 13490512009) (lf 13490512009)) (lf 8121147479) (lf 1026930675263766600))))) (node (node (node (node (node (lf 286739) (lf 1080973870792310856) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 7896107282434980642868) (lf 15369412773) (lf 15369412773)) (node (lf 1777865) (lf 1103492970386636836) (lf 1777865) (lf 1777865)) (lf 7986798679)) (node (node (lf 352267) (lf 9150485864056349065240) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 128657893703738) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134423) (lf 1130534361642156102) (lf 14430134423) (lf 14430134423)) (lf 3260685)) (node (node (lf 810731505810817156) (lf 12214845494) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347742228) (lf 1035945570495938646) (lf 169328347742228) (lf 169328347742228)) (node (lf 1876069) (lf 7969885233938512265236) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 119857170497674) (lf 136355548954736) (lf 119857170497674) (lf 119857170497674)) (node (lf 9445602264933595480224) (lf 1130494775330652172) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 8781505956480817807402) (lf 1957999) (lf 1957999)) (lf 10201686040))) (node (node (node (lf 1597587) (lf 1080992562758418538) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 100064014319670) (lf 12282355879) (lf 12282355879)) (node (lf 13624713357) (lf 16443064362) (lf 13624713357) (lf 13624713357)) (lf 1153058410315284696)) (node (node (lf 81605370723245044590002182) (lf 8634103130781108699160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8486466149786613104704) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930391) (lf 7305658325498614562824) (lf 136904298930391) (lf 136904298930391)) (lf 3277083)) (node (node (lf 87421443301523) (lf 125357211287616) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642841239) (lf 128657491214442) (lf 105015642841239) (lf 105015642841239)) (node (lf 13208400242012120989734) (lf 7969849206241004863510) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375461)) (node (node (lf 12819095703) (lf 819749698637578284) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1130534358286712852) (lf 15235342531) (lf 15235342531)) (node (lf 131957436268774) (lf 118760007204926) (lf 131957436268774) (lf 131957436268774)) (lf 1835143))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 8486466144289054965814) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1130512369932877872) (lf 1728595) (lf 1728595)) (lf 210015244697662)) (node (node (lf 3288473609) (lf 14631141420) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 981902379933417544) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101288663) (lf 8781505937789120135176) (lf 15101288663) (lf 15101288663)) (lf 3309867)) (node (node (lf 48929945346069) (lf 15034138710) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 9150666053121420951658) (lf 12685058221) (lf 12685058221)) (node (lf 16712081637) (lf 7969885240535582031904) (lf 16712081637) (lf 16712081637)) (lf 3375473)) (node (node (lf 864779649745617040) (lf 9150548925446248644652) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56630687899719) (lf 1130493676758532122) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 7969885260326791331908) (lf 974947) (lf 974947)) (lf 1032199))) (node (node (node (lf 1368199) (lf 8486322012608304431128) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 119859652853818) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257321074708) (lf 1103489673596534846) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3318163)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 9150620998433449492552) (lf 3959857203) (lf 3959857203)) (node (lf 6913040483) (lf 130851279847436) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 119307817394325) (lf 15705309290) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565935485086) (lf 16442785800) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407411962027) (lf 111061815083046) (lf 131407411962027) (lf 131407411962027)) (lf 3473785)) (node (node (lf 15235113123) (lf 7084369478396991160372) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1103489671583268896) (lf 48933166964745) (lf 48933166964745)) (lf 2056371) (lf 1080963973643681803)))) (node (node (node (node (lf 1106053) (lf 117656804900950) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8855401024664405458996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130496976098770982) (lf 1663051) (lf 1663051)) (lf 16712130775)) (node (node (lf 1400971) (lf 8486466127796380549144) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1080990361923141690) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 1103512765085892696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 98966046916740) (lf 1785914) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 1117010363788755030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1603336999258325028) (lf 87970996813846) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162443)) (node (node (lf 2214846487) (lf 810742494819418156) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 16845471756) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574823) (lf 118759067680816) (lf 69826572574823) (lf 69826572574823)) (lf 1053925885017407512))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 8412580088802280210486) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 1130512369530224682) (lf 5302214727) (lf 5302214727)) (lf 2056429)) (node (node (lf 1433745) (lf 9150620972045170425880) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1080983770222166080) (lf 12819226795) (lf 12819226795)) (node (lf 136904298930377) (lf 7231916385199915925512) (lf 136904298930377) (lf 136904298930377)) (lf 3277089)) (node (node (lf 118209782161559) (lf 136352327729216) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107989974220161190) (lf 1053968771675144294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040911047) (lf 91269800181786) (lf 16040911047) (lf 16040911047)) (lf 3539301)) (node (node (lf 35736342749209) (lf 1035922479140782124) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 1130494776001740822) (lf 1613893) (lf 1613893)) (node (lf 131957436235950) (lf 118760409858116) (lf 131957436235950) (lf 131957436235950)) (lf 15435874311))) (node (node (node (lf 13221601413) (lf 7895981166252251250712) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1053962171786805302) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 1103512762401538096) (lf 14698602707) (lf 14698602707)) (lf 17249018049)) (node (node (lf 11879456909) (lf 128654404042796) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 8634040106774604464200) (lf 12953460911) (lf 12953460911)) (node (lf 15034171606) (lf 7010501415318493364236) (lf 15034171606) (lf 15034171606)) (lf 3211569)) (node (node (lf 18143619751945) (lf 131955757547606) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244527) (lf 1130480481410842632) (lf 35738356244527) (lf 35738356244527)) (node (lf 2040049) (lf 7969786163542802956324) (lf 2040049) (lf 2040049)) (lf 3482023)) (node (node (lf 1008911880453030032) (lf 1026943871886327852) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821735768226848774) (lf 16845586458) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 679987) (lf 900814492802809900))) (node (node (node (lf 79791760533807327459983364) (lf 963853888912834584) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 1080969471201902650) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12618104419557713788998) (lf 1130522266477199422) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3514795)) (node (node (lf 14161191059) (lf 12080627764) (lf 14161191059) (lf 14161191059)) (node (lf 3691405347) (lf 1053952272424058952) (lf 3691405347) (lf 3691405347)) (node (lf 7181459523) (lf 82473304375316) (lf 7181459523) (lf 7181459523)) (lf 3522875)) (node (node (lf 7969714099905612644488) (lf 126459138850916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356162593) (lf 1103489669972656136) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224444023324234301610) (lf 7969849215037097885734) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847)) (node (node (lf 55528894275619) (lf 8412535051706494795828) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477229061188648968) (lf 1130522264463933472) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 9224480056518695862450) (lf 128652189450298)))) (node (node (node (node (lf 1597573) (lf 128657491320938) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8855473082258443518004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 1130507971215212582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16577650871)) (node (node (lf 1206973497100812292) (lf 963853891597418520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 128651317035066) (lf 7449485359) (lf 7449485359)) (node (lf 5973401625) (lf 5903633718300100444168) (lf 5973401625) (lf 5973401625)) (lf 3211543)) (node (node (lf 47830836387863) (lf 15704342586) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1053967671760863332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003074083391570215076) (lf 96767089967126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 4228112407) (lf 819749694074175532) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1103500665357533196) (lf 5570617411) (lf 5570617411)) (node (lf 61030076833839) (lf 8781505959779352690736) (lf 61030076833839) (lf 61030076833839)) (lf 12080734260))) (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 9150449851752004452406) (lf 1450151) (lf 1450151)) (node (lf 1974473) (lf 1130534359763107882) (lf 1974473) (lf 1974473)) (lf 2105533)) (node (node (lf 1433735) (lf 9150666008041444212760) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 1026926276613275712) (lf 16040583343) (lf 16040583343)) (node (lf 1008925627905540248) (lf 107761266884616) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211559)) (node (node (lf 6715326495144419672198) (lf 15034024008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 128657893867626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143297191) (lf 91270202834976) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 10625612834976808763408) (lf 7379562415175108132908) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6778593349) (lf 16442900502) (lf 6778593349) (lf 6778593349)) (node (lf 202317723713584) (lf 118760812511306) (lf 202317723713584) (lf 202317723713584)) (lf 15704342535))) (node (node (node (lf 7231862348606289805445) (lf 9150359763266782461976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129204361715875) (lf 8486529194683838267446) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698569875) (lf 16443277380) (lf 14698569875) (lf 14698569875)) (lf 1157561459784024256)) (node (node (lf 1187977) (lf 100067638165556) (lf 1187977) (lf 1187977)) (node (lf 16174686381) (lf 1080983770759037000) (lf 16174686381) (lf 16174686381)) (node (lf 14631485598) (lf 7969759128750899150860) (lf 14631485598) (lf 14631485598)) (lf 3375413)) (node (node (lf 10330573015638421438472) (lf 15302606948) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823350956087) (lf 1103472077786349576) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925227) (lf 7231979450987862016036) (lf 1925227) (lf 1925227)) (lf 3424627)) (node (node (lf 2886000675) (lf 8855473077860397006892) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 1103472079396962336) (lf 127008023044291) (lf 127008023044291)) (lf 2007251) (lf 1080958477897957420))) (node (node (node (lf 9731907717) (lf 7379562404179991855128) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059301) (lf 1035937872303685690) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311441748167) (lf 1130512371275055172) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 12013756563) (lf 117659958689846) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 119861129756758) (lf 12148170899) (lf 12148170899)) (node (lf 15369789635) (lf 91269397528596) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 972865490711117960) (lf 15301853284) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 175926222913568) (lf 1130514566271811592) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906726117) (lf 7969885243834116915238) (lf 15906726117) (lf 15906726117)) (lf 3408255)) (node (node (lf 10773348923200854310916) (lf 900818886352912436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564270279) (lf 1103478676735262756) (lf 14564270279) (lf 14564270279)) (lf 2023543) (lf 8456192011)))) (node (node (node (node (lf 1204363) (lf 136354475368568) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 119858981716022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 1103500667102363686) (lf 129207314768067) (lf 129207314768067)) (lf 25233924214)) (node (node (lf 774698310208405636) (lf 1080987066072694808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 8486403099391829803072) (lf 4228243495) (lf 4228243495)) (node (lf 8120901705) (lf 7969714090555602108424) (lf 8120901705) (lf 8120901705)) (lf 3326231)) (node (node (lf 84023517438318590189256710) (lf 109964048269376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 1080990369036763238) (lf 34638307581975) (lf 34638307581975)) (node (lf 61029808136231) (lf 108861718052886) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 1319071) (lf 8486322023603420708908) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 1103478675661520916) (lf 14161584323) (lf 14161584323)) (node (lf 110620845065368920025317422) (lf 7969903263730184568880) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12886007872))) (node (node (node (lf 4630683653) (lf 15033630744) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 8855337975369133785142) (lf 1351817) (lf 1351817)) (node (lf 1974417) (lf 1130507971886301232) (lf 1974417) (lf 1974417)) (lf 1153058959936815292)) (node (node (lf 1140957193) (lf 11543199788) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 8855491103254022799424) (lf 62126769446957) (lf 62126769446957)) (node (lf 1117015867454455960) (lf 130851011411976) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162411)) (node (node (lf 7896026205551422750854) (lf 131954818023496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814563866) (lf 1053967665586847844) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892581) (lf 118757993938976) (lf 1892581) (lf 1892581)) (lf 3457387)) (node (node (lf 106113677861009) (lf 8486403088396713525292) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543813) (lf 1130514567211335702) (lf 15369543813) (lf 15369543813)) (node (lf 16175194289) (lf 8781532989073698357310) (lf 16175194289) (lf 16175194289)) (lf 16643981319))) (node (node (node (lf 319495) (lf 819738698957897752) (lf 319495) (lf 319495)) (node (lf 1053936882281627786) (lf 1053942376819408950) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 729157) (lf 16845979722) (lf 729157) (lf 729157)) (lf 3219847)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 123158725115976) (lf 16174686353) (lf 16174686353)) (node (lf 1843361) (lf 104463000387596) (lf 1843361) (lf 1843361)) (lf 3522869)) (node (node (lf 88520954929289) (lf 16644784248) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372703) (lf 1103475376321282056) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630361895557480490) (lf 96768163708966) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375481)) (node (node (lf 12013838499) (lf 9150666019036560490540) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575462789254) (lf 1130500274231050272) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2023635) (lf 100064618299446))) (node (node (node (lf 13490135177) (lf 9150449835259330035736) (lf 13490135177) (lf 13490135177)) (node (lf 103915728511117) (lf 117656200593466) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804250415303) (lf 1103512763743715396) (lf 135804250415303) (lf 135804250415303)) (lf 3326217)) (node (node (lf 3556974613) (lf 126456051843126) (lf 3556974613) (lf 3556974613)) (node (lf 1482805) (lf 1117015867252473942) (lf 1482805) (lf 1482805)) (node (lf 15504007331) (lf 108861583835156) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 10404224882845061103626) (lf 15436071014) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197744801) (lf 1130534357481406472) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175177901) (lf 107763548586026) (lf 16175177901) (lf 16175177901)) (lf 3539327)) (node (node (lf 12148121765) (lf 7379562419573154644020) (lf 12148121765) (lf 12148121765)) (node (lf 1646789) (lf 1130507971080994852) (lf 1646789) (lf 1646789)) (lf 8121147447) (lf 1026930675532202056))))))
set_option maxRecDepth 524288 in
private def p27978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199e6328c3b0fb6178c2ed85390cce1ad437f8b8904ca10945c78559048e320c6048a77047e2ddc21583e518f12e3e315862916392e2635a8b890dfe021c3ed8ebd0bb6178c29c8c6518760a5c2128b8f1d8a30740eb8eb70d6e197c360824b1d6a18ac763c58b16413b1631586291d8d2e3e318862f048a0a1414b862b0c5216cc11f8ec7183a2ddc75b80c71c252e263ed85db0bc614e431589c88dff1ad43ed8ebd0bb6178c29c81a70312319461d82970c563a0c74786ff1712099c4e44b89810e2e1c5c08b831d6e03240c68e648dff18ac2198b9504ce134c21d862913aa27642c58b8e8d6b1f6c75e81a70312319461d82970d6a3b046078c2f16c210cc0638ec5171200bc37f83e7186a3b6c06d8ed89db72e245e58e9d1daa2f6a76cc1a702c23b5e27081c89dab0634769c0a7012e3b36345876d0d013b1635a87db1d822d846178ec507ca10ac6164ec18c52023c157825d1d823a0a35ac667034e0194318862d0c521ad404782af04ba09841b38e83002a032c040815f07151ad63ed8ebd0bb6178c29c8c6518760a5c318862f181e035c766823f050a2fd40e982190d6a196c3668ed11712030c13582c69da3022c021809e9d9f233447381f312dd3b3631489791d93162c4bf4eb58c562c7a333c7db1d7a319461d829707c2199c7418e6b1d6a2e246078c2f018610cc37f840b16c11bfe0178e9f00e2086433a800b0cb61bfc1e64eb58cce3a0c1f087db0bb6178c29c8c6518760a5c3148eb5081610dc764826713aa3b2e4ec858b13ad3b2675e8b87172a2d3c75b84331d3d3ad631580c9018637a45c1466787c21f6c2ed85e30a7230ec632840b1d8a109414b862b0c521c1c33380c71d8e2dda383c4310866320a333cebd0c5618a43338ec71905199e7648eb70d7a3a7c3338b770e0e3ad2764c62b0c523074763c55916393a7e35a86bd0cb6199c33a87071d3d3b163ed8ec11d7a319461d8297181e30bc5b08433018e10946188395079a1bfc383865b0cce19d435e807100060862761c68f014d3b060458629055e097413c82429d3f3a7c0384ebf814e0f34347875d0e053af602f806118353aee10c8eb983a2098275bc1d704313ad61ca83cc97bf37a45ef4eb38c6218b42f385db06660e2c1b14eb18c56122c26b4eaf8c5618a421884331d5b312470b8c46831302340c44e8f8c5637a25c7c62913ae3ac44ed47db98ca3ab47478e830566019c757819d06ce0dac1158c3b171e18ac13387db0176071426947db8c521f6c3e985930fa13ac62c989e09d5f0acc318862d07163a12756ce8f1d0639ac6144eab80da000408e4ea9812a0b0c753c6830d9f1dbc3674ea5812202ea561c75d0d312afe3148ac3157e164c55d4ea38d323a863ae868e8dab199c36a4e9f800a0f3274ec085010e2f2a747c2b30116019c0d58e8f01753a6e0458e529d331db434a4e9780ba00cc06281491d2b01b472bc0a71cae19d2749c7450d4d3a461b5819d07153a3e318862d015a03347264e8d88d2135a745c2b306653a263b686b49d0f1dbc3514e8583560d9a741c6310c5e18a4144828d011e0abc740c1dd04c139fe3b686fe9cfb1dbc3464e7b833a0aa41be83669cf31aa40da4e4f8bce176c03280670666393a73bc04d013d39d607481369ce71a6c3a286ba9ce304740368e6f8d2a1db433a4e6d8eea1d4a735c6291cc7023c7314e6981221082733c7770e771dc439d4e658d7a029c3338692831318ac0c44e63855e0972730c62b1cbf02340c24e5d83ae085a0c4c0f10311396e1618e59814e1b3472bc76d0d1539560d5836a9ca7012c04f4e51990e385c6464e4f816a02dc1b5474d815e0daa336c66d0e9939361c583669c9717e433986449baf081c70a46e5811a06221b2c5f91bad0d8e1b280b906c519c633886e49c5738ac373466f8cde1da2724ce310ce719cc3b94e47825e0cca722c5fb0c39390e2fc86469c47388c3734e4185ce38fe3108e3d860638ee3b086d98ee21b6271cc5f51c7119ae3b1866b0df20dc2339c6730ebe1882237c607078e11ba71cc2f3062538de3088e249c6b17e43104e3383be00aa718c6050c8d38be1b983230dee1b863ba86e09c5b1dcc715c7750dad38a617283029c4f04641914e258c9e189e2f886268eaf1d5c2e846a18cde1a82711c7750ebd1c763ba871c9c43387c2f746db8eca1b6a70fc025004e141270ec2af04b1386e32185b51c331dcc3ba87469c2f02441d184209c2b17d41a18310820f03a40834e13858e1ad43b686cc9c230d1431f4e0f80d20f6c30983d89c1b018c06981650101382e3828e098e8a1a6a299c3db0a5614cc2f741e1833e134a0efc1df03c217ba703c06907b1381630784ce9c0703bc22c4e01833e13426ffc0d30336057c0e44dfd82ce12fa6fdc159039f03a408441cb839e02b40e54df989be11126fbc0b9039937d63148a969be703641704df1855616ba271c4e30c7d137626e863e9bdf11146f6c0ad09a537ae03483f107360f6a6f4c19f09be134a6f3c06301ae10040404de587f61112106c45108a617b42eb8311041a07f40154de383c609626f0c61f0a1a377e3b087298ee21ca26eec5850c7d376e2f685df04560cca6ecc4410175375e30f86450ebe37563ba87729ba717fc3104dd1857e16e26e7c2ed069a0cea6e6c1e3055a08b26e5c2bf04d9) (ReplayFast.packedGroup 6 0x33a13cc05b04f1033e0678149034a0f6463786c517a131be0c583d918de0524062829f1ce131be1ec81a5019e05245e486c581ce1b125fcc33906b52f3672c86d0979700bc04a417b81ce02145e5817a819f0db4067831b06c60f6660a831f07b205245fc802f006a2f345c84bf9818a062c02d806f17e719e43ae86ad03690f6631583e107b231a41f283e918d631bc23d84d9099d0f660d28bd101ce02140a480c50316016c1ec811f0d2a1db4340842b1d822e421ecc0b50c5611a426784d918de11b4635839b07b12f362158c6897971a8c3b786ab0369033e0a480c5034a062c02d8bcb1792021478486950d361db43a286750d222f3405380cf17e609e6019806c819f031405680b100b601b4016802f170e033c04f8c1104f23b7a5e6c1ab182e0dbc78e8c109797052406281a503163ce45fc8bcd1d562f1c7888f3517953aae0a480c5034a062c05c805b0c52074c7388eab05421c8c5ea86bd1e792fe60c58f3917f20524062805b1e121a543b686751e6e2e2c017806c9e73052406282931ce13cde02d814903163c2434d87450d761a543b68675018a02e43148f371ce201b4150800300663ce479ec21b1e7714642d84f39986e3c446064f378292062c0628f35853239c25fcc05b0292062c79a8f090d2a1db433a869b0e8a1aec0a480c5031602e402d86291ce201b414982990542000c0198bf9043609d428c85b1186d3cd60a480c5034a062c05c8e7105260a645e6827517953cce02d8e949e630a6c1488c3e8a6f14dc2d84f2f86de0b22796c0b90c523cae29885b09d7302e405886291cba085c75c8bda9ce3016c75587230d7a085c00380031ce13aae02d867d0d3a3aaa5c7cb8f04393ca638d8bf09e4f18ac5288351143d3c965f68e1717d51bce3a286f29e4730fc18f8bb49cfb00340538e7d0cb93a060d3832e97f318a45fc8c25011e3a0278fcf1f17a93c460ee8f109e4301940d4847d02713c7e19c8c368e131bd43844275811618a413a825c9e3b18a471e8c231e370aac38d4ecd9d9a029a78cc68d014d3c5e6128339187d3c560478e769e273bcc1bb4f118c52023c138825e9e1f3a0c0d9477d97821df2786c35112253c2e72c86849e13039c08e4f0785520d9a77cc08704913bbe1a883709cef18a477746e98eee1b1e3b886e88d8b016c062818f0366047456186ac8d131d14362427d8d8e1c8c34440cf8116033c13e8e769de71d8c37c4eef83c60ab41304e1391d22fbe07f88448ccb1c8c3324bc197822ea40aa8b50978305340a58b548efb2f045f7814916f51c6e2df85ac8cdf19bc38d47638eca1d8a392c693014d1c8639087250ef91c5e3b88716964b0b9c18141898c52062453645a98192384a0c4c62903120d341ac8ac0831318a452f8351146506162f385db0c523bcc6fa8b25030a3bc45e781891df2068c1b3833305ba08ac5498a8d0b523bba0c2cef3030a2f3a3f7c22f065d06166fa85e70bb618a40c48331144606147838a6c830b18a43f7862b0c6218b40c24b259de62c945e781891bea18c42f385db0c5a18a41c1833114da288c783c35718a93c1616485b30b4d3c0e0d383329de72c947794f018c06191a779cef318a93bfe17383009dfb06947304efb98da10c46394ef99de23bde0d1836a9deb17e430f4ef3979e0d2c3148ef506b20d3456086310c5a3bcc1c24ef583120d2c77a835103120234318862b0bce176c3168629066228cc0c2c3850332061277ac5e70bb618a41988a5e9de70664730418983420622592cb25179d3bc615b82a90a353bbe2c78c649ddb0bb41ac833c9dd7033474d47738eea1dcc7214ee9979615645e94ee78576146c772c2b71dc13b8e29785b09dc318a476e4edf85220a4c6074ed181963b42729c0ad0162394a76ec5b10a8216b276dc24b014e39f43604ed98c5618a46188e17185d3b0601780969d7b017c72e821d0a3e30ba759c75d0d713a0e3568e598eba19e235fc05f0d7d39362ac8c1c9c7b18ac31484310866307470b8c1a9c1b01740538ea302491b9e3ba86e698130abc7424b178c5618a470b8b16957f18a455c8abf0b1e2b025cace3b0c3d2c960d18e608a371f6c28d8e8f1d6527360228e0c8d7f00c403646679c7a187a28dc7db18ca199c28d8e4d18b6147c60a465b983a147c641451b8a36196a341c76f0d05197e72c82c68cb71f6c60a451b834e0624333851b1d7a3a746048c650a3e075c02f8c3b052e320c59289cd04961afc360865b0cbe1b3435b8e5d06360d8c1b682c301862c5a4e6cc650c56164c2128e8313992c96632851f1876099c58bc4251729146e6328ebd034e199c61d87db06962c947588c1b0a361564318862f0c5618a458b81eb04ca0a144e54b2598ca3af42ac81a703123a743338c3b069614747608265162f18ac3148b270b1e2c8c2a78549164a2c5c2868e431d8b37543934ec183ae017c2ac82970c5618a412586bf0d82196c32f86cd0d6e397418d836306da0b142c78b269cdb174473687269d7b069c3338c650fb6303c28f8eb1185d199e0d38eb10ccd3ad600584109c9b18a404782af04ba3b041fe8e83034e0194318862f0c5a010c065823f01020a140af82af1c993a86043805f03ae3adc1258c798d6e1dbc3604c09834e3ac25c7cea10d7101365f9804d0d692e2602f8eb68dff022c35ac0d1013d)) (q (ReplayFast.packedGroup 6 0x1ac2f385db1d3a37a426c8c211d620cdc5d4877d0d8a06da610cbeb190a05540da43cf8c56033c26b846909a6016c79584d918420f3a0c4c18908213ce63b787109e5f023c15280ba8cb7016c053868b0eda19d403880030e350f3e1e183cb079e0e341ca8f2f0cb6323279bc195010a00241ca817f06723ba279ac6a9036d3c8e073817a9d47029c751811e97cb18ac5f24edd8c520a3c76e4be59bd22f92770c433078618ac06784d708d2134c02d8ee1071a0e54797865b1e460f3a797c62b0c5239a2794ce4f01753b86219862b019e135c23484d300b60f2c1e883e70a3e3ca25efc31f0ab2288a5edc62b17bd2e0e3158de917b609d45c14421812218ac3148421073a033c2698339048a0d2c318862d0c5e3b042128de909b210ec21a8289070e3b8463e8a7913560afc5324c7d87ce0f9463e4ee198860f9448541db856a076a645c36f14d901d631580cf09a6065402d83c3085e19e47918de909b23b845f68c8b05560554624836f1e1e01d2796c6291ce13cae31580cf09ae11a402d8c871e5611ec073811f029a32425d6c05b17593cae6438eb117853a760ca80851d393c8e1f384d9191530861f38c9098370244315862908420e7406784d3081e0d2c318862d1db230b421983e5186e00746f4843505562f6c1c38c2506de247a5d7c0cf00b618ac60d8eb1175e135c073846908f6047c0a68c20980b016c7918c4d176a05340914bbd811e1a3c3ae86b90d161db436686750546033c02d8629188e3cac131825f004a07440ee8217180a0c6c18f8279177a050409b4f2b854618ac161836f1bd22faa794c4d91841383606e80ba985f0a8c042819500b6029c347875d0e06033c3158c31181e3ca46178eb11c1a2ec2794c0cf00b618ac1ca851f1d1b3a341e84e0d89ae039c18f84691c193c6e26c84d2986b18a461a8e71856a3caa61ac62b019e135c0ca8ec11e3a3c6c7938eb108f63b8c6078c351762053418f8e709e4f3c9455f8c2e9e4b10bc7744f1d852a0a7c6084f1b819e0654042805b0c52029c347875d0e061ae478d8f1d185e3aec1588f3a9e3b18ac26b8469032a02147588ee3181e3a745d84ee38c520ac47714ebb80b618a460d8c2f011e0ac475d4f1b8c56033c26b846909a6016c3148ee9072a0f441e5851907ce16c415884d918693ba655f8c309d8318a478d4e9d81ce0c7c7064a8d8a3e2a3213ac2a504e939961338bca98770244315862901ba30ec210424d80b6321c1268c809ca316244bf4df59cb21b0a00ec0910c5618a4210801d1bea16b25c5c0c7017e2e2a5f4c629011e098400d8be89beb02445ff4be98c6218bc314808f04ba098405d81dd17d131ce2348141027130ee00e80ba97ff10fc05d4be981a20a325e2c08f0c520ac413080290c5610825d6c5190e352afe31482b11db9033e0cf80ce955f18a42d681db0b7e311a067c0cf018a2f8a54acbc318e6039c19c817e95272eec5df87718312093a383cf151851105670b8c6d0ab21052368cbc308622efa320ced9086230da29bc62b0c52394220bc0a70d161db433a807082f7016c0a4811e819f033c11b817a830b06147748bd4849f156420b424d806a0f9403841db8c5214da0c4c339001205fa0bdcc3b019e3cb40bd87710312033c78a87db1d7205ec0d28e9d0316016c318862d0c5209340ed80a7033e1a3c5e28bdb070e1d7419c8a7314da1c0c2ac8640831305ec0c4824d833e2fc20c4c05b034a033c0bd87db1e2a3ae43b88e9d03160624126855903b6029c347875d0e0619041278ab08c83076c058805b0c5618a42c9819f17da385c2108beb071a0e741e683e517d1093e19c862b1509062674e8185031209360cf8bda8313062c19c8df50c820624360876f0d1a029c0edc19f1e110626314824f049a076c0ea82bf1526153c2a48a951bc22a220bdc0cf017218a40bd85ad0fb61b440bd80cf0c5202e42d687db0c5a18c40d683870e0e062478a8eb9034a18ac55f8aaf1e3e299a557c1a5019e3c5474e818b00b62aba55fc1a5019e3c5474e818b00b631cc557ce5b0c5216342c88ac08313315415f8629017216b40678f15034a2abc53681891e3e08ac55f4aaf857e18a405c85ad155e29cc2c58c64955f033c78a824718511c1e3168631035a033c31480b902f616b43ed83870c562abc368c36f18a905ee0678f151cca1f6c75c817a8cf31c1c643842f191905ee76085b3019e3c540bd805b006601b433c875d0da20b1c7978265185505ee0678f15034a062c0d48f1d175a2ffc5e38bf5067205ea78ec233019d3b7e34580a69d8306a40a48bb89d733cc414a8c2a9ccb3cb40674c6f9c2e31aa5eccbd905420a8c60b4bd998460a7c6394a2d8a3e3ada38dce6504311a4e314871a819f033c0d48bb8819f062c05c805b0bce176c08980cf145a2f64637834b053e0c7c19b8ec10d2602fc0cf8edf1d722e0c35c82750eba2f6c3788bf88d27062c18f829f1d82021405c805b0c52067c76f8eb90d7a1c8c34980a71e523c263158629086210cc7924edf869618c4316819f070e0f62760c1a515613aae31480b90e3531be067877097b3033c5ec8771833e06ac5f247558ee21d542e84bd9945a044c2f385db06960c7c19b8f269563067c5e24a2d819e067c5ec46c58c563c9c1a6835715090f663158a2d15620d6453340cf8356) (ReplayFast.packedGroup 6 0x29d4042805b03120b340008f151d72029c346876f0e221a2c3b68681049e31944e48c6d084a39945c8424f809a001453a808500b6062416680011e2a3ae4053868f0eba1c0c346876f0d821a8c067862b0c520ce45418a850fda05fc004800701c60924131826704ca09342c98e8c849b2e9c5cc8c0d00a21ad2026c70700010016796800194ea0624042805b0c5618a40268bd9014e1a2c346868f0eda1dbc3ae86750d9a1a8c36087110d720934002800118d6305c6328e1718da3adc1278519072207466f58c6880032f6453a80850c5618a419c8a8302fe001c1248267162e00047268c22800329d4042833902fe000406f862b0fd62a14067805b1cba3adc036831b0a6e050409b8a94800b093453a808500b601345ec80a70d1a1dbc388862b0c5200146358c171c2e31b40e88deb18d20e4420841d1814e1a343b787110a323ad438d4005849a29d4042805b009a2f64053868f0eba1a645d7824d14ea021402d804d17b2029c345876d0d9a0624166862b0c521b44047865b03a202dc28c8005177a14dc59385891652197c2a8826307b600a412f45378c5618a42c9858f18422a0a002c08500b6029c345876d0cea14dc64380051bd601c464083e107d20f7c6028c908da309340268c371db2103c61741d1811e029c345876d0d9a18a4368871b06360744362825f04c60b0a32dc08f031218a432d424d94ea021402d804d17b2029c347875d0d721a343b786c10d461a2c3b6867503120f0c3b8824d0672305c5168c64849b176c2f18539010a18ac3148a83150a1fb40bf8a81000e038c2c98249174e0934131826700a61ad45cc47718bb601342f183c30a722f6453a8189010a016c31586290ee2305c6158c65011e147c58e871b164207442c5825f04c6197a3b8c04d14ea021402d8bd9014e1a3c3ae87030ee23b846114771809a176c2f183c30a7229d4042805b17b2029c347875d0d721a2c3b686cd031218a43b8808f102616cc32f82c904c61b1412f831b03a2085a409c5db0bc60f0c29c862b0c52204c28f8b1f149d204e1e1808500b6029c346876f0e221a2c3b68675049a108c40b8c8c8ee30f0c3158c371d7a147c54083591641196e130877104b9013653a82cd010a18a432d8f31009a305c0eb8bad10250136042805b014e1a343b786c10d4606243158339150a1fb40bf80070492098c1338265009a016c053868f0eba1ae4345876d0d9a18a472e8bad06ae3c1232dca750cb62afc6358ee318552afe53a865b0312021402d8295014e1a3c3ae86b9171e3b6460785bb010a016c053868d0ede1c4431485a71d6a2eb253ac195031a2f9232dc65b059a3cc40c4808500b618ac053868d0ede1a8c3608a75182e0ce43f6817f000e0924131826704ca01360268b8694eb1a3c3ae86b900b618a475b8519102716ec2d3465b8312021402d8abf1dba30ac0ca80a70cb61a341f2876f185a1a8c38884231e6e1044774477183a2098c5f14189859a062428d8ee503130b34042805b187e06540c48c510546029c346868f0ede1d7435187110d32204c6238c3b14ea3c543b88c2494eb30fc0ca8bc11821204e1668c3f032a021402d818918a20a8c053868f0eba1c0c067862b10263c546128a7507ce3c6c62648139dc231420c4c6291ce20b3461f8195010a016c78e80a70d1a1dbc35187111026311c61d8ee303123092409c2cd187e06540428abf184a3c5c53a817f07ce0f9406f80e301ce31346218ba1176a05744094c3b8c5618a47564c2186a20b22602c46909023a745e14005810a016c053868d0ede1c44002841097c7021402d80a70d1e1d7435c8e5b042e0c6c3624bc1819e18ac26b848b08d211ec6024ba98a421d543994b8f8c520ac477185b10a323aea58fcec7163929d6042805b059a3cc4053868f0eba1c0c346876f0d461a2c3b68675048a033c3158f170fd605fc06f80090002039c1e5806f18e62ed232dc08500b6029c347875d0d721a343b786a30d161db436686750c52303c615865b00e2146400080030b4e05fc10b85b3069a0b22527c62b0c522ca45918593163d0b3616682a700ce033c31580dd0f4a02ea4e4c395049d1056635841518c9205e1ca84109027014c08442cd859a0aa40678e4f0c5618a440980dd18763b0405d8c1d18ca023c40b8559181d204e1668ec118ca0aa40678e4f0c5618a44098c5b1c2e037462f80bb011e205c2ac8c2890270b3415480cf1c9e18ac2f185db07863b0463285390a3e204c70648119cf62f8a368cb8f014d0f3e14c8e5c859b033c3158629079e03743688ec11df60b3463746d1879e037404280cf00b618ac5f2818d1d82135c5ec82cd08d2029c635868f1d621d745dd86991e450b366328c170c56178c2ed86290786147c29c881110262c745408b210176162c1528b1f18560b3412389c8879f033c31585e70bb618a40ca83cf09ae3b0453a86791c2e3ac423d83370da21b145d48e3d063e29442cc8a4e975301ac3158f2b192237a434a8bc117e21db479a46798c56033c26986790846136421a8c77190a0fa449a4a758c56033c2698179078610cc33c8c3b0846136421a82a518fa3c7c53a43cf832a021402d8ec117b2029c347875d0e061a641e78ee1175e0654042805b019e3b045ec80a70d1e1d743818699079e3b84345876d0d5218ac26984d708d2))) (q (q (ReplayFast.packedGroup 6 0x1d3c39646698eea19a2367c7750e711b263ba87308d5f1d14357465d8ede19722e8c75b0ba11b163ac85d08cd31d4c2e8400d8cd20032331c66300191986330800c8cbb197400646598cb2003234cc0c500b61a621adc339032a0a6c1ad43cf80be0f3a360c08f1c391afe06b8de48d7b036c6fc43158bea0c5218bc5f5062d15b6314856c845b019c1164261811e098212cc08f04b1096e047825a84bb023c12e46b9811e378a12fc08f04bd15c63148570898b18ac26243db80d20f6a09bc065026d04f6032813c827f019409f408180c6020204fc08b013d04ee032813a8273019409c45178be6145a2b7c6290add15ce31485728ad718a42b543138bea0c4a18cc5f506310c462fa8310830702340c14187811a061a1eec06907b90f7e03483de8d6b0e8c70346a780ce3732000c00116f51a8e0008b648d3b00045b6469b8b0218fa34ccf0f00d91a560cd806502b239d2349c50100551a36032868c8d231d3c364468f80960422346c1a9026d1a2e06386be8d130d1c33cc5850509199614a80c906de0b0a32fc6cf0d81196e32a83451bb9190626f8e008a6f009c087442189c2111220ac19f1dad0f6626984d5089e13121c4c6890d4d0e0614f805f032a2fe472e86b90eba1bc21bac3890c6e0e0219bc6f50e290b4604180c304d600e404a40079dfa001a166c00d0cca1af213ac0e102860472124c027002610041e04007979e3a3c0034235846a029a0c2c19b0175029e0008b68800f31543168631030a0e1c0038f150c52029c6248bed18620dbc19c8a7314da3cb4646858b0b2629bc2a08a6a843f04a407c421987360f02053c007030a18b4318838704723c540008b651e5a029a0c2c007000208640038001030a087c0038235049109361ea848e84933c54000862b0c522dfc5b0855906722a0a10fc007054e1a4a10cc23516d9061611a8b76803b01246f3400798aa0074003412580be0862053c0010c522dfc5b08b550ab20ce4645409982be151404040758d22029a003c6310bce176c316832f000d0076314801d016202e40c5807517a22f4c5e4808900be0a7c755818517aa3c4413a825d08622f1c5c08263007201340608ab080eb026462f812517b200740cf80751e2209d4120808500022d745bf8b5516b22d3c02f8431031300e40bdc0c11da901d62f385db02f60cdc092807482f706a400e41259d56007204cc00102f501d6120800116c20ce4126401d803a18a404782a504c2006c706404d9d9a026200ec01d1d8206140ca819318da30ac6328bbb1d62156403a401d800206247608185049205ec2f385db066e007431586290672013460e8bbf191a017c0eb80e7063e289c5118593043e135c35e84690e461a74092404d8672179c2ed83370c5618a41668a83009a156418f8c22859b0ce43158a1e849f23c41ab8908849b00043148b5d16a22f7c5bf42499d8206140c4801d000218ac5b08c2b181e2ec402f80e7063e135c23481250d361d1435d823b17ea074c10b418998523b040c4818483b70b3c05d41d185a202ea0c4c2410002178c2ed862916ba2db45bb8b7f067215647588539151a2dca00ec01d05360a6460b401d803a30aa0bdc24116d902961b781b2809b02945e14001809a00045e740cf89b6123a052c559176101360678e60803b0a7c60740059cfe19d2000c0cf000202f4002801d1716022c28d82b71e5100760028001018a2042002c001018e03145ed8237009a033c00080c7017e001406280bd0c5618a400e8b9118ca022c2128c6d0ab2205405d82cb05a20b3c4e58b23155a0dd437d86fd0ea2374203acc1718ca18ac2f185db0c5214e4635851f163900760678001017a18ac02683390fda1fac05d85e70bb60072026c001018e03145ed8001017e03145c1401d859e0cbc12440059d8200040638c3f0c6218b4002800787060922002c0cf1d8200040638005187e0ce431580bd1716022c3f580bb056a179c2ed832e80030b34000851b1dca000600082cd0c6218ac3168629000e0074026807506722a0c54285991bd20e1c5f8836f14cd01d6000801d0c5618a477d8c651c2e10cc33c401d800e0004067807500ce076c15a801d014a31ac2178c6c814b18a42d680cf0c560ce43f68bfe80eb001c00080a3014a033c02d806b0c5601d40c48c1718d6135c5f28de9091611ec2348bbb0efa039c0bd86950d361db43a286750d7601b475b80350a3207420c4c0750312001c16680cf0c6218ac2f385db0c5a0ce46f483870492299c19b836f1d622faa03ac0070002033c315842f00ea31b4269842309b210d463e893480eb000421080748313000416680cf03120ad4557801d085e31220c4c2cd187e001c06786310c56179c2ed862d0312311c6f48eb1070e0cdc124c6c507b1062600082cd085e1084624400780020b3406786310c56179c2ed862d0c52001c0268c65086610c4320808f1cee37a433c83871e12385c758833718da0dbc1ec404d9d5e3142003c001000e30ac0268ed9081e30d2026cc1b1e49001e5e28ee31e4d001661282b117d1000616680010a363b94000c189059a0214067805b0c5618a453a80011e2a3ae4053868d0ede1a8c3608711000a013412784151d7229d4042862b0c520ce454187ed02fe001c07180e70492098c1338265162e093454985591d62320a127c04d000a) (ReplayFast.packedGroup 6 0x154c7564bc5978a0c42757c06700ca0bcc1994ead8a9e02ac2224df9815637e2398c731024938be0c981951c5d3aae0e982a10249032e02180cb01013aa614b80c31d853a9e2288ea3875617ba0acc15902713a8636786d69d3f239407f88409d3b019409c801f01753a5e3b087290a153a3e30b85ee9c2319547084e8d876e39ee274850a9cf3067460e4e77883a10b273ac4e90e4e1b3c2ad4e718b1213b42ad4e6f80fe05ca732c35706e529b6048808f14d939861c182bb0b6d39766d88cbf07ca36d272dcca31ac60f946b24e4f9aba359c2ac8d6a9c9b1c3c3a54e4989d214345e3cbc70e5d387670e87989c7b022c047858304120a2a70ec08b011e0b4c0ff82828f3b07fc18c47998f321e72700c5931a4937e62dd84449beb150c1164547880e02a4048808b004600442a383c10b8310b42e084448a8f02a42a384448f73129c63747998f721e626f3c1c302e137960e1838a8f731ee43c84de39baa19126c3c091011e205404580230022361a3dcc0910116008c008808f0f52378c3dc88151b0f15e46c34de388761ef405980b1011e155c1b587cd0b5a0d645f54ddd8ae215cc2ba85ae9b9b1d8436c8b249b33128c07f8e3e9b0f10b421a83c09a9b143466dc6d10db90936309824c999f0d641b24c9184d2099466d4c8d8ec21b6477f4c8b999e099c6a64c878c16389a294c5290bdd320e1a38c828ddb1c0c3764c8589d21432641c1ff051519c619186710ed5320611d838a975f17d45d74c7d803e02c409f87a518ef02440468c73889e1312608c02f182201ba637c60f0c4d2f661a28bd898db183c2568e2498d739bc08e41e583ca079c2f74c6989b6135262fc05f03a6196262dc0e7181d31460828318989b068c0c14c498aae096a623c6010c89310e06c819d017530fe06c819f017530ee1528271186f077412c4c35808e0202618c7730ebd30be2888c2d9bbe187a287c4e90a1d30ae5b4855c985316dc612c66d0ecd0cde5bd8dd2801b0cdc0064c238ab2104a5fcc03917f130867858094983b023c15780ba983715e42b64c17818e01b2608c6770d061c8a607c05d1d45303602a802a980b13f430a85ee97ff02bc2d6465f85220b0c32f8ef897f309ac04a8ea7058d2fd60d080f1027d2fc623d83de97db184431346f98db61be25f5c2470b16361a5f4c3591c912f96154836a97c7139c2864bdf8a462f6e364872697b30b4c1c54bd583fe0c425e9c64f0c7d0446075818282170444009810a8efb162c322464b8be2192c3be4bd18aea18fa5e7c3a307b52f2e387873c979317342874bc78dbe0c025e2c5eb0a2d2f0e1db850a867f0d4419f4bb58bf213d420e8bb50ad52f0630b8330977f0d0c1038318977b194431f4bbb80fe05da5dac5870c852ec6172835706452ebe1a1863e975b0bcc18a4ba786860c4a5d0c41d09892e6637586db16492e4630b812f06612e3e27a856a9717194c16e838a970f0abc1b34b838be61a6a5c0c4f909ee00aa5bfc5fd0c422dee779837296ef0b9c1a04b7383ba096a5b6c089010e2d825b4c7630e792d96169838296c313a42af4b5d855e3bda5acc08908621c321f9c39b07e6381a3bac0db0ee92d561e68b51800a01c25a7c4fb0ad52ca65948d9d07d23662594c3e507ce366a593c1a101e2060a591c5bd05c1289e04a8a27036903de07b8182963f065c18f811c8ea7031c14c81d70ea52c5e09b813f08fa05da55fc19903052ac61cd8aaf8916381a40ac57710291a4e2818692955b02e40e34a9585520b82379c3a7074a17ba1adc6f306b52a4e074815b02112a361798310950b15e42b8418580ca0612541c0bf005e01b20bfc339032a05fa540c2a9035638324e4c1ab13911cfe0ea824b0e7e07da53ac109022203b41884a738b5e16b4536c4fb0ae129ae1c783ca94cf03a409f4a4f8272009c7034a2d836a025c513c6830d55272e3a183c093930adc05d481789160f7a40ac4f50ae1204e2ba8570902314543ad474f9cb22b0c3a7806e84fb032401b827c8fdb0cd403647eb85ce0cea13ec26704f9170e2e1877d8b8218fa3bac4df03991dc605780ad06cd1dbe3868e788edb0adc2d7475384ce00bc3a943938726142a3b2c02502710a1e074813685070a1c31e82828ebb0adc1b3475b87360fd41e047598af218fa3abc02501e60c4c1074699831a00c434c4753849637d403647518af60a2213ec09504fa092a3a7c493023d1d1606d81c88e870e841cf85ee8e7f1acc361473985261cde061803904d61cd219ac6770d06025a196c32d0bc20cd229bc0170a6d1cd60418ea8809b020c026453380d214ca398c0611d3d1cb60c78e968133019404c4275831e09d2395c0691c191c8e0418bca8e3f0a64750407180b601c2036c05b00d901ce02d807280df016c037421780be085a125c087049505f6042817c82ff02140bf43cd80c20f3204ac0830129104e0448412879701841e543d180c20f4210dc05f0435087602f821c823f017408f412180ba0482091c05d0245047602e811c8823022420840978106025a38dc7650ead1c563b287348e231d9438f46e38eca1b8a387c7650e5519863ae86608d671d74359470d8eda3b7a32cc76d0cb11c1e3b687428dfb1db438746fb8dfa1bea377c6fd0ddd1b7e37e86de8d971bf436547038e9e1cfa37ac74f0e6d1bc63a7870c8da3)) (q (ReplayFast.packedGroup 6 0x1482109c58b04253a5e169828c95d72a4c5754e738b16392a40ec81d1ba538f636f8e289c631c0c3bd864484170efc10585168ec71d8c77a4df98b1e311a617c3b7185d36de101828c8f47002c3d141e383c60ab41304d7f83320732698c2d5051934861ac8eed0dd2191250bca170b26286a68ac58f199d33c615885ac99b317e42ff89f297d318145f44a278182289a58bc1a9162d2ed62bc8bb48eaf03a43ab473581861cd20b7c0c102dd32463008f1c99173244645429181063aa213ec29104f92f7e2fe8bde999b017c7944c438552310a665c0370129026606980988d33053c34c4097806e025a65dc6531dad05660cd8158996f0d5c7184cad895a31ba3bac19f0ee92e3e2bb8b8e99570d1c71e47b98c9a1ee235cc2ad0d71000e28f8002994302140438b7699370ac405d43f388f60fca137c1f304dd324e3b1861e98931d242db4c218026009c1e04a678bda0cca398c13d14ce05da332c2650cc916ae15885690b55000e0018730982f06ac2694bf380a2043a5efc495089211ca5c4c839093e212258fc6070bfa180c5a24ae995262ba42c48aee9527163c2c58ae28cfb00bc33e4a2d890a135a091ce7302451e2e0e9829f042d1e060228a928e0f069408846b389fe00aa109c5f904251a7e1cd8e068d1714bc1ed467d817e308403646738af2140420d856a8b3f00c460b440589ce2f8c2c78bde87a301242028080858f17ec2738e970c3d09d6784861e84e31a1435981f6842719cc321416f806e28b202cc18f0192303a00dc0b50156071a005c16f00c6002c00d8059028a051c65e405980361a2c032806319320f9c691401b8036002c0b780fb09b63af200dc00b02de03ec75e81411d71002e031806504261a2c0b780fb00363c5c65e82710d3e3824384827502da32743c084d900c6019464c818f0d16019c65183e1015601a402c84451bf2002c2e28e5d195a10cc064807484eb1a2c0318cb7071e3c5c65e806719460f8405a806909c237e472e84330a3e0f442348c6884e31a2c031801b04260f8478b8cbd04e21384055844500ce328c0328c9902de038458f8cb516ce029c05a85c306f60732138c06304261a2c00d8f17197a05bc0328c9901c203ec1f0816d193a063c08f846904ea3ab425e401b82de018c032821319320384345842b192600dc2118cbb085e0e5400d8697058e064c7938c9a8037020c0338063194602dc02c801b1e721a0c32e8f290826074c65585571942096c1318271012a030c65642c78426018c0b7806519320f8434582c701c2047c234846d0cfa32f2163c16f00c6084c2158c93006e019464c80e109be327413a818f012e11a43428ac3023d09d6031806504263264345816f01f605b464e8f0509b232f2109c213018e02fc34583e504ea362c2158cd884eb084c06280bf0d160f941f383e101561714222827508563c8c6d74275999a1384672421382de00c403682c7042619dc34186750e0e05bc018868b07ce0f8405b80ab00ce019400d842b04ea344c6918ccb09c211146fc84230b66171469280951a42345c219851f052e167c2ac82630aae096c68a42758cea3a640b7868b01c209d427084230f16047c051819317123c9c6984b898cea1bf476e478b87c211a433ecead096909d6031816f01f6019479642138cea3a6433b816f00621a2c1f380fb00ce0194031805902da1e0433e8d3f1a4635a42118275031e03846db842f072a084c32e467d80c605bc07d806502da13643c5421384261c32163c68b07ca0f9c6d784d90d160f940338d630cfa1b5433a87071d120f8405b80ab00d2018c00d84451bf216cc2e28e5d1b1610cc28f8297058e2e242cf8263189235fa345c16f07c202d4055806900ce01946788bf31aca347c0a28f3109c211146fc85b30b8a36d46c68297018e1a2c33e86d505920db40e64f3182de01945f9806301f63cb60b984df1d712fce0348d3d19e203140b7803100d2019468f818f17e53cae0c780c517e53ca604381d70cb9025e06080969e4f02d400c818297e705245f9806c9e4b1d9c3114f2389c234ea78fc2471b9d3c762c785208cdf19bc3114f1b8b1e0d5c6234dab9e2e32e41f48daa9e2f0f9c1f18cb699b70f946d7430783e60c1c66d851099eb0a645c4416f8f4e05bc67a84df00ca018c0ba8eba9e2b30c477a4cb187c632c21e2c29303a609ac0268095078a1a1475981249e2317fc5ca8e289e1f0064007810e99eb13643d34cf180c601a465c481d8ec21b64714416f82de01a467f416f87c205bc0558067088a37e46818cf70a3e150440e416f9e1e0f9c031806509b2137c6788cf502de05243c14f0f80c63252785c61d1e1319a43af4f05829611b43c4418988660a8404281889df717a42ee848e9df307ac0338063048505ee042817a9def1b641834ee9805e3a52772ce970c453b8e2fc86429dc310742b54edf86a2390a76ec3950821316e0c98c5a9b9b1b641804b5589ce142a2decdcd0c45002e1508293197e16f465640038016000c5aa4ed9889211ba76bc34505b20e2a75ec06500c63af276acbc717c53b36300858f1c353b1e65e814b19313af66798ebd192a01940318ec18286326275ec06519e6018c64e4ebb8032003c0844cf399e605240a78cee99e733cc0a28d0e9d7302d405581c89d6f0dc475ac6fb0efd3ac636c83029d5b) (ReplayFast.packedGroup 6 0x2c8a822c18f2029316e0428c5aa08712ec6305041808a02025eac34717a940fe2c385b4a07b0d1c31f503b8966189a81cc13f206f0bdc189503581b602ea5bdcb7b0c3d2b26564900ea067340465e81451a4540c62b686b90a7140be0458091085940b60468091098940ae09983329ffb29c47fe43d9811a024405883d8a05304a41995027961e124c57a502586a227da54fca9f0b262a82811c5eb0bba0cc280bc22303d13f961998331044e0d9a56ac49f092a2b5242fc35110bd2b16029810c95372a6c5624fab8c2e3eaa58fcb1f1fc92aae2498aaa9dcf0bcc6024ed78b4615b2136c24704d93b0624a849f153933ce6798c9d1d823252750cea10ab91a8e77386a29af716842b64d4b84ca1faa66ec6131dad322e6458d7a99af024480b4cd199a235f466e82691a9d3346668826504d6335a668ccd104ce352a4cbc35706a2265a810c35106790a96152825c9d1f113c747501f854a0aac2b6501d854a09626c4c34b06c906860d081389aa3362466f826b1aa1406e0ee825ea03306840788136a02f0e74015501581c2047a809c2af04c14046199832f034e04e27ffc0ad09ad16c615b85b093c73ffc4f14bb18c0a2ec254dca9b069a298a807c35106e540361798e8e8ee70d443b946718bf219c471a4a378c2a29c42f74a25944a28da805c35114392a5e1a68a96a01303840c78c0ea00f0e6c7f35005962e05b2801c333200303d42f74fff9692091c54d4ffd8c2e3b5a7fdc5710b4609627f3c2f505ee00aa538c2f914e102de03380b71fcd3fe60d481749fef04ac0b64a7185f600aa51bca7106b228da7f1c333065e0abc0d3836690ff3f8c43f4b3b8c2e114c17d85ee95bf2b7c59d4ff5825e0cb27f9c5ed065d2b7e24f8ade9fe3369c6c7836f1a7d21d61a68874944b0d5c1a88a248dd30d4419d86e90c913fbe07680ef0bdd292e2fc8a4a9fdb0bec1974feb833a0d9a7f4c3511bf13f9e03280b506ce0cb27f2c5fb160d1d8e3b18ee29fc30d5c7254fdf9fbe1284249889690f33f84250849310f13f8e24a84a310f13f8643b849715393f7e56a849711113f762c58e1a9fb708f41884fd986961df2443c8870942125c569487f9556125c43f445f88be30b2426c49f094621327ebc4950946213a567c49f092a2b3a563c49f092a2b1a443c887092622524e3c9c7092e215a7eac68d091d3f4e2fc85fd161929862fc85ff14c13f46135867c9f9f0b841214fcd854a090a7e5c39b07b93f2608c8d229f8f3ee41884fc586ae0dc27e1c58b185238d2754c5891d513f0615f8eb69497180c3028a4a9f7f39b45f14fbd887a02ea7b9c1f31ee53dc67b8850c8d67184c2f784fd89fa1aca7b7cf6f00551c8639084709f771d8c7bd4c318bf230c27aac11306593c96792850c978f194c7aa450f978e143a7dcc1fb040a00aa7dbcde11f6b07ac70a471b85ca181438d4e478c2e391a6e5c45118091b2e3658dca9e4b1b447924fa1840a0c5a785c5ff1e150c1617283049bbf18746ef8c849117128c24a888a9bc7378c3a3430589d2112433487270dae143c2328304967308cc1994b3196623e8459c4fb385ca03fc1814fb19d8a32127d7c1eb06213eb66fa82429c6338c47d444598052009422c4fa989d21572365cc850d961cba724c1f31c912b2637c8302910b3ea4564849711093eae22885ee9f53124c250888a9f4f162c7964acd8c022b327d2c2bf0b6d3e8e2ef84c49f4316245994f9f8c6a0e2a7cec58b0c0a190a7cdc7670dea148a749ce930cc53e662c585b48cd70afc3354f97877a145a7c7cf8f11413e5624f84a3110930ae615861e9f2718143224f9189da164c2ae4f8f89422b72337c66f08cd3e3605484449f173e2c24a849f15913e2e56e849315fd3e2617282749f0f17e42ff85fb14b93e1627685890ab93e0e7c1849d094a2b227c1c8850932222a7c0c5ff0bfa28aa7bfce6908593df621680d108893dee2c58ee29ea318547a84eb79d6e19127bccc291de93dde2c785b49eeb07cc2fc8f739eae3bd27b8c5c9178d3dbe30a84ff0bdd096e157825a9edb14347a4cddf0c39399e2c98f491cce311a335c66b0c3d30b66168e7a9ed73d247338f649ed303fc77b4f6780aa0f027b2c5930c02190a785c2e51e153d7e1e384991ebd3d8e38a85209ebf3d7c3104f618d921d7a7afc7670dea14826a6c1f309ce35347a54f5d89ce17ec6f04f5b85ca18243344f5989da164c7544f578ec21b6418085cd1bc13d5616e83829ea7185419942df81fe20e20e8c2df03a13d46115832e9e9f17ec30f4f4d83e63d2e17283009d470ea47514af9892a2be27a4c4ed0b26156a7a3ce670ab51f8600587e09e8b0aec14243ab875614127a1c593188d3d0610182849e7f183429c4f3d8c2614e274bc3451d2d3bde77b86209e770d145e943c581860f12404c00b10110cde1ab83369e6f009c00b810c9e6b10e405d4f3188a200aa789cf130c393cb630283570c8909d627685fb04e93ca61a88ef51c461faa71dcb251c763bd2793cf090ec71d8c3bc4f238b1e392a78ec0db08893c5e7538e689b6f0b4c6db4f098c02163c3214ae58b16164c5724b318b16164c5984f0581fe212a77bcef70ec13b5e22985ee979713a45e58e8c906f03fc41b4eb98e6205d25e9c5f117a538ae5bb8e2b1dfd2f2e5e5855e986330c43104ea9878e)))) (q (q (q (ReplayFast.packedGroup 6 0x24440a50b9868e07fc14250b78be617542e985f10aaa08dc29c40d381a630d26e6cbe30a4607ac1088242979b14e42aa4bc98e522f246e642c9979a0b22090c0e1024107660e981d906012e562ff8b951e9542d62e68300800b001482f4e6d9cda142a76ac1f31da942ce120838aa163074c857c293024942b633b90ab8d06025a854c22d0485429e0cb9014a14b070c5c54b7b8bfe2dea851c049043142862f98218a13f128c44d509d81fe23b284dc4a3113d3ec67d8877ca13315ec27d856c985713b42c48c2a9e8b0d346e78371048a3d1284bc2bb1b111b2e12386caa12b3fbc01550938e0e13127fec1f31ead09e6063827893773ff401542e985d20c0a4dcc9bd137237e44dd50918c5618fa390c6030e42191a847ce8d093e3d22846c35905da0cea7f9c58b0ab935ee27d8d7a960b1adc34182d08b4316845a748af960a125c457421d853e087275ac5df1fe5000e21980029ccb3ad47324271807209ac13882d0a1170d0c1c55089856e16b2369c6af0da53b1e76381550292348a743ce8702f9421e073811ea10b039c0be50838b4a095c2b6508183ca096283fc02f1e5541f60f286c09a1b0644686507b87e21a7a83cc395085e0f3283bc02f00dd0cf6176833c9327264c59289b2a0eb06940c15073835204f232fc1d504ca197a838cd65063e36920d0c0f103410436022810ca0df04f409d80ad0026020282dc57720b50c9602e805f064941b606582429fb303a409d4f71825e05d27abcf570b8e3dc27abcf570c3d3dce226865c9dcf3f9c0158103062539362fd85930c85271e7eb89c69bc317d47734bd38c5215e45e94c498b6a39342854099924a02646f08f7312d6153c4b489650c7a18d42c7906d05760b4c46485810af2258c4b38fd9189141b61c1906b869641a66fc8cd599aa1dea7b9cde112ca02642be8f2712d1378604c857d124a02646f08f72a0cf1e2c3be4fd98e763ea412389109ee725a42a18f730b02258a7b9c96b0bf218f431a8ef50ebe37547b988c905a615ec1c18fd912cd3dce4b585f91ee6238c7719051922223ec1ac8f149bc324940f5858112c641444b2854312d617e46f084e90af2259a828c63d0c6a39844b4905120cb153c4b54e618b1e2f8c762872906961d24730505197c61b443b38ef48f170d2c3c5504b83720d7c1ba4f79869608441974f638dea1dea771c343151933562c780cd8cda16d204cc925019a1d843b3875f0e5219b46ea80990a86193c4b2854b12c63b8c2a789690b1e37e45f185b706960aec1c1834519a93b8e06687610a96258c2a189650e52414204cc09912c615244b48ee30b1e14fc4b24ee3924a03347b1896a9cf30d0c65dc20715190266492896b019a1d7c6ea80991dc625ac2fc8cbb12d223247b988e31cf203343b086c70b0e162c2c7896712ca13ec2b68f7912213ede20f89549ef3091435c833b06960d6447d82f31dd718541974e798b9a0b8c7db4099924a32ec4b4896b0bf203343af86e11baa1d9c3b086c70db21ea43d3834505a639e474b8285048a3bac4b38255122202641b28df90fd6161c4b288e309f62d3c5ea8a8d06320b8c2f082f711f6012c190802b04220e8c29c4099924a0d2c1ac88fb06ea3d8c2c789650456090c196804301313d8e3af8dd51dc53bae2c58d889cf307ac0ff9064997703343b086d91dd623247b188e3197607ac77f891099773bac464834505ba1e9c74b828501360d143298cbb1cf20e0a7b1c34505ba194c0ff90490d120e0c546819d055e0daa775c0cd0ec21ca44b5854112ca194c2fc8f7317c6238c0f58e150bce2eba066cf7912d23bd44b585430a96154c4b28963126e139c2c780cd057609042db87490e961ca438a850b19220ebc1e18df11cb903367bc89691dea25ac2a189650b1e152c4b184e70c9e0334464904b20ce16dc66a8f630a1a0d0c397891111c61b7c77f4cd5919207cc135826511c60d0c70a831907060e2c17a8eeb0d823352833c7490e8e1ca46ea8be31bf207cc1a588e306860e0a825d04b12d23de62a78f78a097412c4b281eb0b1e3bd44b5864f0a96258c5f18ec50e5e1ca41a586df0e9216dc15d8383068641964888eff11c5412e2a18f78819b0d14169904b12c603340f58f791ec7150c327896507060d2c762854f12d13b166fc8ec517c50336825896305a60d141468ef512d6150c327896507060e2c30084e7069603340ce81c918da251c2a7855312d224dc6fc858f078e3d8c3bc504b8a963de677a896a9b1313a43688703209614321c3c58b1b120e1c15d8f78a0c718ac5d74cd780aa335a0ccc199011a40d2331c3910082198a20bc05b082d418604782ad0175417e2178395079541761f88ab084bb038c0c6817c83cf097412c81e70ad50dfe1bf837b0c7d33c62b48cf0a0b713d42b650599ad20c7c6d34071818e01c21a7c34f06e1415e2a287e4a0ab38b459247df86a21f7a407c617101d414e173833c9d0703140d98e8300dd41460f58be2984b309430f504f85ce19a265ccca30a3e32e2826c2ed069a0c82825cfa903d60914142478b85760e0a166c1d3059a1e2a6dbc3451b6d10163008404a08b050c8224d7b8aea35ea824c3431715082e2c2820a9cef15e473b4ccb8182332a0acc0e902b1411e308903b8c9a40ea1e2c06107891d3e0a3874e9c5f06347174b238556) (ReplayFast.packedGroup 6 0x3dc7108182962b129c307844f205a18ec318863d1742107426680f703063ab42f7801309ea272c73b827b013615bc58a84448c933d1c32451538c6e31ba100c345016e3b7420e8a7122a602741008282a2ab375465b5153970e078c196514d99f634e40a18d1aa1cf0a0c1218261015e020214fc23703c60a0a14dc29f05363572867c2cb05aa433a82ac6a7045a0ad482d4997a0aa3b7a23fc47f132d414e1a8905294c717842ec85e70bda437a079c0f3200129362ff85f91499292e525860b14c506d60c681b4a17b18048a65087853e439a76ec419217916fe2178edc86c303742df41178c9e045a194c32906c1420e06e8b2289ff13fc8415077817e41da830c06720c12c7e30d8b1e9887102462145a18aea16823a7c0e10e9d400e17d90029ff715d47fd4f5f8bfa3d7a5fcc0c317f11d5e0098756a01b17d48064e8f8c563a3a58fc5f9163d221e8a088869c67014471941b5818206d25b9c193210d1c8e13387228ad30ac42b48b7294cf177c53351358c9e44d28a8c34d190d3f261ac8f229e83067c26a4f378b0e1d8a643c2ed190d39f609c9047027d30a6614861e9b07163c1b24b4b82823cda5a4c22b0659045e3068626822b045c08a8e7c893b12747e44b478b060d141698f4085b30d1432982d89687360c67382671b212d065a08b430b262d1a5a0c58b0b1e2d025a2cb45169616245a450c5a18a32d2774c08300b602fc774514f9dce041471c514d89da164c291514b832230c28a4c41d2126115c0848053009639da8a3c4a3112d45162738f091ec632428a1c5710ad60ac42d74baf8caa2eba6f1cde30b6931262c78c48a283127c251849511053b6e0438edaa27f014c1e0513d891e03a47ea513b9a6e344c0a48ca2a273090c89bc2b3045944d61a191338622178431350ef837e449a2bbc57721dd44c617687549b9b139c3bb87790e521c546e64c258bf630942da50b583e61ca436c90b50a1944be87c912d8bd22e82895c351186132366468e349e030d44780512988fa0682893c2db071544960c781b4a24711f483945d189ce181c2e85121883a424a88fc64f06860e12803c069200d308e2188c229e6f014c79b83c0a23b1bcc703511b802a00940844aad815e2ab288cc0531395445e2c58fa886c3069c1598360a22b0d341ac8aa282ff02140ea8e9302fd2d461f28b5120bd3676245847d1b39073605480b10399444e1118e46a223091c7c24f3181de3cc27fac22706ba3fd2376c55d0dda0cea7b7c2f31bc23dba886c70718e53b965c0820922013b862bc8ee08cb7174c2ed865a9c5b00a412c825f056219ca621c16921992ef62be8bbc97a318a45e84b219e9638b47964b158b4602ea57bc3471fce0c5a56cc343063122661a18ee300a238e240dc2f3020a0c5240cc2f31721011e2fe85fb0bfe17e42fb8819162a2bdc5288b2110362b6444c812f095208ac6ed848f1c8e0cb41eb8a7100f2011c0ba8c4304852b6625185f90bf62c842a285f9221a2c6c2e38ad9076e3b92023c051008e05ca887c2f31c8d44362fc85fb0a7e2c82885c34703fe2a323f7c34305e63b8c3f78382a21303fc475503381fe238224bc4a3092d2bfe31a863d0705125e24b8afe9117222c4504c95a06632546778153193132560a681471929441e2ef85ed066144161e3852685b30b641c14ec789f613d42aa4c4989ce3122733c0dd088932767638c9c867305e419c84c5081e399a81ec5f52079440e2c485b49de33bc41b351018b06145a1c4d08d1dda092c0bec38902f919c61ac82ed0232127433850ff848e423287ec4e91e1543ee0d584d4a1f3107454250f78c6a43c637f842c90eb17ac2ee832e8dcb03ac372486d819243c242fc85f10ea0d5c1ac886ca1eb0d0c71c4c238722308a879c52f07bd43c614b8ec2a1df13d428b442181b616ec2104f6187363d82876c2ab1c1943ae29885aea1d3136426850e7863e085a872c579169d438e2978bf0a1c303140aa806e8b7f16fc22250df83ca0982210c407084140060d3813e9f2b03cc8004f8f83220a543864c0d8e863032296c1a9027114a629685289ec30fd43454d0f9f2a3e3a534c3111c722886028810893333d3c7b090de932f296455b834d151511fe23f8a2f06b229a223fc35706a2288223bc47f08ee17ba440c881133226a41ac89bc9103265c4d3834d136921d642f88751101217e42f886a993b34fc64e814d1a1d2a6e5128a9aa1bf139c29250dd94e22f0286dc82f01fe22ea331ce090cc543660cd8138982302fc60850d78096043a86ac053021d42860d180f8809f013c85050d3908603fc473485f90be2182782cf0511dd3cfe27d8f3ea1a30d4448850cf89a60f6405d50cd81ae4102805c35720152b363018acc820f014c08348138122023c409480b892a202a711cdd31c46373a641c08b011e320a3d4c43b0f5136de27d8a8496cb160c6db436b816602c41b58b649ccb399465b50cb803e004408447518116023c3a843d98c560f62864c08b011e18d431b828aa18f29cc2b750c59a72052468d50c3828a33ea564c2e715913e8e048808d1f4543063298baea17f10dc1e04ddd816602440478ddc96cb022c0478799068a0b4c41386350511209e1a28b648fe71f5c41382470fe542f6013845520eb41d426250bb925a24c46fc89289e933d2473d4815811e)) (q (ReplayFast.packedGroup 6 0x1f8c19682430aa20d2c2a6854503d63d5c41188251b0620823f1c06700c6090c2a6854503d61f8c7ae87e490031f042ff861f0ec21b641728ef906011ff60058019001e19540878109068637923f4c00b00ca018c0e1816c8fbf03fc72047c98afa43023cfc00b00ca018c0e184b102e91e2625184950f1106de2c48fa4814317ec2c48c2880370284037400b80161f0400d87830f4e06dc3d184b100c601940ba87e90f3e06b43e48e650fbd1fa60d6879f14ce2dec3f441b780c601943d187a7096205d40d681b70f3e019c1968eaf06961ff4533880e8ffb12545bf41b780ca06da3f0d0591a45006e0a0801b1d763af200dc141003502de3288ef2801702dc2a7854b0fc2154c3cf80631012181400588070ffa200c796877b0cda16dc15d85431b9a2002401c06900ce161c2c7858b10023cfc40148098aa620223f0c5530fc132c627383c70a162f6c6484caf995e32c46594ef38afe40f2760c4e71f353afe1198bcc94c715ac2b882b1210106c61578a6282af06c478980c702ad3ac6319863b07152aae7608aaa9d5b02c41b34a4d8c2e123c77d85e50bda222a4ddc5fd1499222e7d589ba892f125c4454de180c210cc75f4d179a360dbc68b43a981220ea48a744578c5617bc22ac45708aa00aa1d4c3a91bc13a565f990d50a2d03360668766985717ec6154d2d89ea0952688c345068e0604496898912323ca44754d0d83ae0a641254d0b9a16064c0c781971a59342e685818d032a3442685cd0d1a153a2e353856c9afb430c65a479d868e1e7259acb31166905160a28ee899371ae4731832e8247065c18f8123210d2f0e0478c9a81ef068c07b4b91818e016c14b84331d290bf60568444849f093c17e891c96d339145b48f84968b018c02290948ae7140420f8572968301fc2aa4b2ba212211a2b1c5e90ac6131250fc457021101b601880c5029e01b237bc23f06311b165a08b448303060437b8a1f12fa1b144ba8181165613a44c185a1083a257a595c6c512ea0edc0bf895108920d1c476891b05ce35f47364a1f8d8a25d40c0817f12a211241a388ed12360b9c30384e70cd21c9c2a88bc312811b162a4818182fe25446be896b0302257a12ac203220106064c38d9d128205fc4a88449068e23b448d82e7068a24bc0c08975076e2e4473684e509d2260c77085871bc6262a0c0c7c10f8a1b1427281811656260a0c0c20b1dba43e412a825300563ef422b818117411b160bf8951130e36744a08449068e23b448d82e70cd21b143a386f5143e260c27a8d9fa07e3b8250fc9871d52287a6cec43512d535f6301898a9a9f0954281901697230d444c54b2b89d213b44ba8a1f8a7e25f2509c41d21c927b688e8538932f161c77046f78aa225022e4c5c91d610a068058a7c8307196435881f682ff05fc0c1895482ff05fc23086f71d5a0a0417687b903060d1c4cb8a1306061b5c6ea8cb71655265e37b8ead05020d1c4cb85ff0c3e1d7c6ea8edf11dd265e2ff82ed0ccd1bde75683470dee060c0bf87b9143e29444f68461132e241258ac08b0505299e1b98ef31de91bde1a28d4f02fe124437b80fb025e1dd40b846f7830625841a28d4f02fe124426583470dee299a564c3451e0e2c52533cb9105f6299a37bc2811d5a353c31b8cad03060d1c0d6835115920dcc37b8dd51c86284a6a7c17f1a9e35f442584a3131535f61a3818302fe3ab41408d4f1afa38841a88e430efe1bec8078151107935f61408ead068e060c0bf8d4f1afa284c25188309afb265c4af4d4f8c6e05fc2488c6e9a3317ac2f48cf9826603e2331c6170cc506de007801900c606da5c8c12f02e23dc4022810e94cf2e4472382b306cd20461ed8efa8da716945a746ad9fca1ab2331c48f220e0acc53342c3816629c474542818306243a13fc0551021093e17e824e82ff060c7a384cb1cbe12a40bf8d32836f043c0b9417f9e8e12a48198ce51e8e12a426f8d3f031a132c0a08347068a098c045842504f60a0413f842b01a2367c031804301760a3c16190d702e204bc1b18ff1036e33e46ce8d951afa353c6cd80e3007a01841c7817e85870a3c0c6814108d2009c06f812b02e203b474583631fe206dc68c805d0cc506de06482c30da606da6cfc17502ee04ac86b4663810a35f46a78d9f1b3634640ea866316e53f965618b7285fb0bf47f28930a067137c7a384a9028211a484e90329d17185c74590dca13b0d1c0a08263025634fc0c68a27005a00dc0878d00a067348c5b98ac30d5a06d469f4fe586b223ca7a3cf47030618dc4b08fe5069640cc6188c6f123540ce7a3863703062584756912b18de257a7f2c183068a3d1c4b0890f12460d446d34f4783060d1c4708347094e060c4af883d121e011c8198e409d5b060c1a289228307131c0c14e21a13a2122639c9f51dda279a0c1c96d03060d14492834711c6244476f82e722561ddc36c8461060526662fd89988307060c4b54b15970e0a0a19ec34d067912b689588da85fb0d441a689068403434449241838a960d141a3855322a62c5425384ad0396042c23e8edd0c1e113c31d86310a8613347568183219e31cc1008e2119e6032c11f82390506079428290e70bde004c17e4e21889e183c8a98553162a150c26686310c76060c639840f095a3882100d02d068a08047f24e21908621147b5884a8307) (ReplayFast.packedGroup 6 0x18743b586fb058226844488a89076e26ec6434a539122261457889768f1739cc3c58fc291231264252889710de218c427888d11220bb41ac82470b1613a4376489d9446151430d8ad31f0626ec30e87610e522c6c44e8a551d1a294a44ed06715fa2a1c338889c963726ec30e87610e522cb47468b3695e326ec30e865fa2aa1d82160ce350ec21cec2fc8e730b163f0c23f88811f520b046ef82bf048e197a528cadd0f2606ac5f24a239c86151430d8ad3093e288c71a87610e521cec5288901117a23f45788c8494a3419c519cbe9122d288e51184c714a1288e2ff861d0ec21ca48a984c7163526865118a3313412a2623f8e7315112a5e2ff861d0ec21dac8aa86fb13ba2a5c56051558e523a328a9ce8d1309390e28c8e43229f039c8a3c955068638748678ebb9dba02aa721c5450c26146430d8d0f11f617fc30e875f1baa1d843948955089e31dc3158963097e17d407389111dba0d0c75d85ef099a0bd417b813710460c645a2914710960d6472151478d7a3272895c20500a60c627a4c61d0ec213a47a4845b0ea9449e1eb9080946728cc88ec2bf1ddd2a5e15f83711f8a2a5a88bc3511ce5445676e8954a0cf17fc30e8fd78ece19b47cc4fb58b161d243bb90670b6d3aee27285eb1f6a1432643c61f0ed61bec3af86e1185a24ac75d8c87122d3aee7cd8ea91fad321e2ff8c871c460d348268ebb06e1442601580bb03763a1a055ca810155039e47d8925122217fc1a682ed0c3e1d843af86c70dc2373c19e80e72099321e82c834d118a321c417510792ee43e62c58fe081572dec01280aaa1db164c7f04a17942e23a2873c903130223444968f1f123143760e1879321a33ae40d38174a19f08140828ad8a18712544a44893892a128c449509d892a23da84bc1c302ed42561a282d315b93a1e0bb80e902e933d668d814d1969039e67a83230326039c74386b6a0af1a9c1424a5982163a7c68049d38bf6415a0d1c9d314b103de07b81a302220c4a840c5ed05ee3f526e6c2f51b991ec617687b0a0af17f42ff8a46951713b440ed0571039274e55b8b3f13a62a2c82cc2471c4536662ff82e51b31415e22e8f0a95132fa4544503f82ce0e1281ec0e90a5940d67f78108a067070c56e880390060e12797c3bd1e5d2ffe5ff8444a06306ec0b6502982e205cc03e8d7ea02f32f4680814f1a7d204627b8810887f10fc05d500b9c3e3fba6a5ce350ed61bec3b086c706a232346a58eee9fcf128c24a888e9677387c59d4fe582b20cb27e4c1e70add3f1e7d583329f7f02b426a4fbd82c20cca7dcc17f05153eae179813901d20c4a565c4951595216624a84a310b13e6e24a91469f2b06ac05d418781d6061a526ca69223604cc5264f6f838a0b6c1ba4c298c2a08ac7a385f51e6230a27a3c2fb20511be677f86f91ddd3c4e17990f51e2603a41994f3f825200aa79ad00320213cc6102881a9e5f27244454f1390463b8a1c3c65503860e1a228c4510d653c3e0e291269df723d44a1891f1dcf3bd48aa875e9d7b06743a681c89d2f070c1ba4ad395a6379621d89368fbf128c3ef4af5848e38c2578cfc304ca445a570c2d320da3a5a56ec6551bc92b4e49a8ebd15ea2b845788a4114f618141ac8add0dde2b4a56ec77f0c8a37e43be858715ce284c5764ad386b21814776908d02f2091456e84c7225e2b4c57684490efa13a489887769d7b24d47738ebc9df3131c5684ee79786131c49b4ebd92163af44a14ee589f643e275ec8f5127e0d6472585871c6a1d7c6ea85f91f921df449d8a1312793aee15f871e9d5f162c3d14ea9857e3f12752c5a501750a061408a2905024454532428185020d348058a4283cb079412f4e65848e3ea25b0c24716c139061658e3385aa02ea6fbc0af1bed38360cd813c9bb30b9c72449ed8bd217b44f64dcda2360c5a0edc2db03b52f0e4a084951265002e0058bc2949b002c52644578016115a22ac00b08a9222e005888a8753002c1d44d83801638ca161c00b0585335e005914e83a3002c0e84af780162bda659c00b1dc930fe0058f3089fb002c27e46b380161aca614c00b1edd30760058ea4981b002c6064be38016335a5d7c00b21d928de0058a369703002c5c041db8016076a5bfc00b20690666005819896f7002c7734a8180163f9a538c00b1f7927260058a70904b002c79a482380163ee2410c00b1e5d203e0058c3e9013002c60e480780162722401c00b150120060058e0c841b002c10640bb801602ea3fec00b1bb100ae005802a8e671cec39947e98bea2ef23f2cffd11b91f0627386071f7d1ec612386ec8f5713ec81847a78b0a3cea3d1c66d212e16da3cfc579083a43e42b784fb0ed91e0e3a48fa48d2723740f98938816b002c34940ab80163f1a032c00b03f63ee4280845680c703a409c40199f2a04e2005c7a30aa6002a007c4ed1d51002e0058783001600640078109015601940318c95082a3af2033c23d0631002e3d38067001602d411e879f1dc62f943c9479f9e1e1fa23c9c3430f1319540e1838480cf1e9c3c987c100ce1e8a034c581175d019e0058655068601a4033806500c615342a282430f3e1ec41c581eb0ffa0c4c2f685e1019e1e2430e87610e521eaa3f1c579175d1ec62fb8eaf0fc51eae3d58be30f611f8e2ff85fb20ad1e4e3c987c10f462004033806500c6))) (q (q (ReplayFast.packedGroup 6 0x1bd43b0871713e221a43f38a5b134603fc27683c91ebe0f1c0f681f102ae119c2cb8bdf07620452417ca3b133606dc51f48118a7e152410186230ece1bd44e98a5314c228ea32fc61b0d12204432f85549023186c25d854113a620ba2cac689093a374c3b3881110ee006443e8595115a253c528894a915b374c3af871d0dc21d9c37a831d115a43e44bf48ad915a4544547431d889217fc18e49ab935629da43ec3b510ed165649f8595127521de408849d1ba61d9c33686f50bfe186c34484bb10ee14fc0858d011656434c0db8a5f21b521de30d8689097617fc41748118a92374c3af86e10bfe1a24525908f102120be0858a591a02423c16fc2df11b91a2624e8689105e00644e9861d0ece19b42a8887711fe22f40db890290ef1544417801913a618743b38689068e16142a688ff120621dc47e487b9492291c0db899c905f1544344810b0cbe20cc48188ff11ae162407f85a71a051a26344883b0d12127441785510a9a00646e987670cda21ec4a5894f036e231243dc3470b0a253c4a5894910ef16243d1485b85da19a2417c6891ba61d8436c8fb311bd1a2624e885b003221dc2a8854d1ba61d9c33685ff108e210c42081b7185602846ef882f048a0aec0f5868890ef17fc238c1191ba61d7c38e844908e1216e22488770a8a153443d885b21fa229243dc4ed1e1620c242ec8ad1f12217243bc5510a8a374c3b086d91f6623ac473859594d2374a24ecf810c3a1d843948a6f093a28a47468a2f0a7e28a45158f810c3a1d9c37a8a31001e152451a449d8c363e0430e876114de12ec39485950a7e292c43b849d1d1a2a9243bce8d10f516567c0861d0ec229bc3b3866d0e52165454e8aa71d1a2a942a48a788b2b3e0430e8a6f0ebe1c743b386f50b2a21f443b8449063b13b413a83c70a4a0c745ef459594de186c25d849d8b2a41bc24e4a6f8a8a29ba53cd103155129be2a88f81125224b430e8a698ece19b48814595893a04f47ec819b202d0f26276859507921482530c523147d297630e87670cda3e942c58a5c935726ac0db8a7894bf080c2914a55850a0a34353906c94a7240c47b800f11fd294633686f50b12003c7d288c4902321044a4892722a2244a291c4ed1856162405082450a460aec141821120d913ce27988109497186c5694a338c561d62511c5fd14951c8e05f87228fc718a43f1439f873e380a4d0c64f104d03ce19380f2822b017408a42cd80be0b32457c2f314d10f1601c83c48e9f00c43a7489d806a2d42448c0c91f1d21b67f388ae900b39ac83e40038542000a3ffccab1965003e303800e8fe30ecc275850a8cbf151400c810b0c3612ec680853f1d3e384c77d865f0c451e3e46d88eb21f223ba3aeccdb19790e960258f7e8583014c53a429f9fb204ec17b8ba683630b4c3ce81ff053e29d2073c495094621ba00cc0190eba039c5ea879d03fe0b4c34481e30362090c0b2837481cf1d7400c879d020a0d1c2c28c83015607fc04d8bd50bc217b4885851905820f5c07384a9091e132c3c0878d01750b062a28019221614fc30d8ad3093e0064885875d0a7e186c569879d020a0d1c2c28c8301563b7448788f9137615045ea82e30c3a1d9c33683a5048a1e3c16089728f1f07fc34482bb0b710e9630e87610d8e42346e783a48f1b08a416582428137161404d8d30853f012c022829f04851d761da80188777184c2f5878f15010ed62c281ff068e1e745ea82f514ea0274146828b059609821d2cab71e922b021c3c33b121d0cde77a8eaf0ecd006629f854100310bc62fa91191f42272a00cc01905e21d7419b83431dc625a411e8adc866f1d741d282f18eba1854179822b066622443ae82f30c2a08ac1978333034e00642fa8ef105e204e479a80e909ca2eb40f588931fa63db44b942f18a8a0e1a177c61d0ed61bec3af8c2d0cd20eec1da82ed05de0bc453787f10cc23f8419b8fc50b32452c436466989d230b422d86688ebb0064530861b12e6151456982c1a11e26020d1c9191302240c46890ff131100662a281a30c2a0bcc11583330032391c79883a506863b8c87a81fb02b205740ad82c100020ea42fa8001139643dc11e908a8583186c56a82c11f150e96179861504560cbc19981a7074a2eb4783815b04850e9630a822b05e60cbc1d2875781663ab21d2c2f30c2a08ac1978333034e3bc47a38f311852208c27e83a50eba14e200cc1a305e61854115832f06660d2c2a28019113a0d0c77187570f1a30c23c7c3d70a711e3677181eb05e61854115832f0666069c1a18fab0bf20d2c4d087ff094a1e3c7d8878c8fff20147d887fe93432264179861504560cbc78984fd07ae422479e489d80320bcc30a822b065e0d2c1c3914118610e1e179861504560cbc19981a71de23c1c3b88367070e02cc338401985e618541158333003222461a18ee30eae29a23c5c62b18ee113c359401985e61854115832f0666069c77885f51e0e1dc41b380b3070e07ac338801909ca450479289768ce30bcc30a822b066617d40998dcb10450e1e5d690410485068e2a285190c362b4c51186710f16068a160c387159d068e0d1849f058228cc48041a383461e2e1a18a51229d068e4dd849f03462a5c8478a5e8ce3288c2a28519113a186c569889114a626841a186550f1624044a688450ce2245a4d0c9bb1122) (ReplayFast.packedGroup 6 0x45602c82ef0a7626ec30f875f11ee235c47888ff0892045218ec01911fd0bbe177805911f90bbe02c8209093a0bba18bc43d013d0bbe02c82ef0bfa23da177c059041230b41db843511e9082602c88fa830707ac7ab411589da413a05bc3591bf1016605b85ff00b2187c3af8dd5196e261205bc92b00b317fc05b81830c3e1d7c6ea805908de045202cc05908be060a08ac5ff0c3e1d8402c831d0d8e439a02cc0b7022a05fc1778209016e060c18b85ff0c3e1d7c6ea805908df3e9c1aac4c712c1016608a8141016e060c18e82ef0bfe187c3af8dd508d2016429f859680b317fc30f876b0df61d7c3708dd50ec21b6471480fd0f7626241ab8fc514ce3cb45d8859b0b32016218bc58502fe17fc30f876b0df61d8436388e306aa2442177c0b7063a060c2ff861f0ebe37542c2831705de11ba18bc17f062d11be4b98fa712ed117e46485ff0c3e1d843638f1f12210d561aa8b94863b152418e428b811e022c145431d887617fc30f875f09e2258a18bc5ff0c3e1dac37d87610d8e1ca44b1891106aa3212104ccab0412041408187ff077a02aa104c2090b0a0c5c18e85eb1f2d0c761048cab062e2bdc2f5820a8307060c2ff861f0ebe3754237892c85df423c21a8a4a830710ec49240b78c3602dc0c18435093e2f0a0c1c61b08e217fc22f8af8816f17fc291861f0ec21b1c05b818321ce43e448e905911a243e446a41838a9202dc2ff85230c3e1d9c33687610d8e1d7c0c186a10cd20bb48738dd1117d060e21d831c816f060c2ff85230c3e1dac37d87610d8e0d1c05b82090b063d14177891d21f22462177c549016f060c18e85ff0a46187c3b0873b016e13bc22486a109d22db4898891d21f20bba05bc651016e3bcc4878363069a3152277c94f21f2254a18ec1830a460c74277891120b22322277c5810bfe187c3b586fb0ec21b1c1a382091e8a244218ec5ff0c3e1d7c277831d09e3216c48844ef868e16142ff861f0ed61bec3b086c712c624446ef835583d63d1218ec91320b2273a0c1c355030613bc18e849f092a281a18ec53d063913be0c185ff0c3e1d8436c84611c5111c62a68f8a83070d540c1853f063b17fc30f875f0e3a1d9c37a854d11be237418e88e683070d543c7852308e210d429f85ff0c3e1d8436c8e29172a060c3f38810830703f401e85ff0c3e1d7c37082e5064a141c22e8f0b04ea13bc27887b3030520462ff861f0ebe1c743b386f5129e24fc18e897a8fcf17fc30f87a38ece19b46e8478f91c60d542ff861f0ec21b64714875f0a7e2594276845d1eb511c62a4835586aa11c43c7849514191e3e2ff845e88e311c4861457f893e2b2a1aac52306aa15fc21d878e8aff15fc21d86a1a20e25ca1aac8e30afe258a08dc35502360c8a291c6a10a9a14fc2ff861f0ebe1c743b386f50a451da627487290eaa32141718fae8d43249c27485ff0c3e1d8449085ff089244c44844523923e248418e8928822b04542918495107e20ec344c4c71079197e24a883a88e317fc30f87610db211c4714452389460452238c463185902de31580b682af12fc7ea411582ae11c408a849d898e23e2238c15711f507b61a88f42836f03fc2de415783da06dc2388157003217fc30e875f1baa26044c28f1b12f111c621d81b712cd055e2ff81b702ae18720f8d00b021107b649581b78bfe07c400c849d0c3a1d9c33681ed0a4611c487c897f036e2352237cf7b126107b624e81f1003211bc2c1852308e243e44bf8b6903da0282291c115124a131c49141f188de1a840f8849d0a7e17fc30e875f1baa1d9c33687610db2197c87c897f0d1206dc45d41f18d4217fc30e87670dea1d8436c846f022a080c29f817f03e21da487c897f0a9a148a3b4cb2b1c5223aa350c5ff0c3a1d8436c88db106e38a2344c2e51c523ecc22e82751161197e2cb8e291f66117442e4597942e3cb450d45958b4e36e224ec54908df17fc237849d0c3a1d9c33685970b2a00644938973119606dc4b745978bfe127430e875f0b2e15fc33482ed0f1e006423890f91239165e24e865e85df17fc1778a98893b12742ca80190d12249a24ec5ff211e1544525446f8b2e006424e846f0d1325bc87689768b2f12742cacdd30ec21b6474f8e2911c912762378dd30ece04540bf85ff211e165400c8a4b0aa2161424e45958afe374c2ff908f0ece05fc46e85850aa223ac3d185890a8a239a2bfcdd30ebe17fc2ca446f924e04540bf85ff0b2e006432f82d70afe154430e87610ece1ca46c48e8d08dd197e4969067126107c62a881f08b2f17fc30e875f11b616561728668893b11c487c8e510f4511c64c490ed12f511be54f8aa287a7178484083d3150107c616b857f14a9045608a8901022a253408a884503e200644e9847083e3045448081150c46055e3b086d911d22fbc7144115893a1a242ca81150032274c30e87670cda055c0f88549105e274c30e87670dea294a1e4c4490c3a1d7c38e846e83e3055c08a801913a618743b386f50ec21cec2ca86890b0615245298a3b147e02847c281ed8576091485c4157822a00644e9861d0ebe1c743b087290b2a1a2447a8e8d148a3b6452b41158b2a1a2424e86230ece19b432f853f0a92274c408887b105e055c4f88869022a3da20abc6230ece1bd40078a5d133d045622486230ed21a843af871d0ece)) (q (ReplayFast.packedGroup 6 0x31341d4cba112a907f611f8166837f024420d80aa82cf00041a185f5105e06fc0b38001068607f422f8ee31b9a0b041d485770aa9117e000820703fa0d0c5e98554829b35a40a68d12875b15e4339850110d215c21cecdab08bd0b2665383e3194907f600087e302ce000427d8629073a06fc78e874d06e906fe0b3800106860b7411e82c10aee06fc2aa91350fc612da0dfc2cf05b60b743f182fd06c230748724167868607f47718e1505ea059c32982c882cf07f47718e1d1c2a0bd4000834302ce090c1d487ff037e06e439990550aa90ea632785430d9d059e00090cf03fa38547718e1d1502059c86e83a882cf00041d681fd226a07f456c8167219e38547718e1d150200042a1911f0eda19ca0fec001068617d40fe882f8ca62f42399c22901750eb63f184b487530d8433941fd83fe07ec10390cf00020d0c119823d15ba07f47638555096a0ea40df81b9105e0c340ac8f531c3a02ac7528672875318a41a1837507161ffc31a83a90d8215c20fec343047a2b74000864f03fa38942bc90631c0907f60008343219e08f403382330e6638740558501004e07fc32783830a862b740fd8167062617b41ef86c1075a07f454243ad800214047db83ac90df16bc2b6486985620962431c841109220cc2ff8c2e90bb37c4069c56d0ade024405a40678686193c1c540018686019c06980012092273418c42c985ba150436740d38592019c1a1800101a62e2a000c85d00ce153c2be80670592221c00090c08e8b138c3a2485d8592019c2a784ba8593019c1a182c9047e0c640b28b8a8593019c329834305ba15041648ee310b7385417a86ce8593019c8678653068643bc0ff809f0466153c85284b51f160b740a0836d059120be71c885c859316cc2dd82c88fcf352466982691ab911be4178ca884b72b3c584849315d9019e033825b1c2a179c431846f00d21e3e3c7898288df1f9c033846e8fcf0d0c12d8ee31c3a433c05587e710b5218e033896690b71e3c42d425b86da0bfc033820704b5217681c817284b71e3c12d485b85fe019c1b6825a90a3009c00b81088f2729d418c406780ce1e4c1a1878f040e2efc53a80530b022f12427c83310963e74423482f9aea0f946bb4811815e20423a6c2fd0e9a1112408c0b903911ffe1a18add06ea12d4868479386861e4c18c8105151a019c3c78e1d01561f9e2c083bd17891e4e10380670f1f186c00c85548b370bcc0e7439d868617d42cd41fd97c60e740fe83c08ed339d4642475d806200bc66447339c6e0bcc3088fbc8b332ba42cc46cfa2720e0a350c6a3070519a61c5860d9d7a0e0a2cac6551e1d14f644a88b9144611c62c58de28363074c58290ae80cf0d0c03384710caa06c4248888717da44d414f86270bc218347ef83130b4e0144084802707ba08fc29e8ae51a4a36d465f846d029a220a29ec53d0b2a32fa29ec58b0b26124c58141b18362250423881b10976195429e853a8b3743d445786151fdd14f61a1853f0a7a0bcc30a87ef06be08ac7e3453d853e348c33489050232254222fc53d1b5d06c62a181b10b36117c14f85a715d2349441c88f5023224ca0d8c1b10b3519a641d88330892182c35088408363150c2d3854b08be0a7c1a181b10ea619a436789488cd3152c334873311f919a6224854b0232182c6918bb91a4a18942c4858b0cd22cf23a9c75d112e1d4c431835910dd1d7622482ef0e66182c35046cf9d1a1c9c367894b118a44444864753911e213c431886f09da16243d847339d1a1c9c3648a528cd313a41db8d1d1cda0b8c17842ef85de2144452866910e11a8627483b71cda0bb441a46698e6644422cdc94f08be0a7c42389030232150c4c485a71c0225ea238c59b12d6221425b83430c9e189c89985e10c1a0c4c2d3847115d236e22cdc987110a12dc1a1864f0c4e44cc2f0860d0626169c2388db90b332b945794597833e0722033c0670b32165c3c9859b0a7e0d2c1a18951131625d4224858b0c0619143b487768b371b142d38c6500d215522ccc9870b2f0d0c56e8655208e12cc899823b21b9019e4b583430c9e019c7129135022e17842d383130b2e2cc46dc8cbf126e16561f483e71b623f2c6da42c99b7232f46c78d6919ca0a8406382c9150513c62c48ec880cf193c1a190fb207e019c1c1425b91d213c412d41cf86220c4c02881ce87ab0f543099081091e0c441898453144114ee362859489e3154c4c1425b925613c412d898309220d0c3278c6d1c4a38dc89a85e10626165c86e8adb09262bf212dc9830a76096a2cbc165190114f665e83e51b65096e1a18e250bc20c4c08291350c9e05048778bd5047a08cc11f81fb013e363c1c18d69197a33943a9825b1b0114ee25989668a470edc2248e6c89e324ac237898289df014c89f8027021111be237896685830b0418c41b1868606c224ecaeb15dd11c60288109004e0f746d9854b047e0f043ae446f9302150c2d387b908be0a7c4a68901108a26144bc81190b1e349222fc3431dc643d41798611115e03a459c43c9893e125477c8ad6863b0c744d5858b1f4a26bc00789ac863b29f453f8a91001e2a62177c8a9001e2292104cedd1391045660284fd146d016602c890100b2082424e820900b2045421a909d11ee23d42fe83c90639045602c82ef022a427431187670a9a14fc37a8a5311e9) (ReplayFast.packedGroup 6 0x203dc579047601ec0338e1d06860c643ce90cf0ae602aa11dc07b00ce38741a18319219e1274055407b80ce433c1a18e1d01561404014807b03fe08ec24e83830d82133224ec5011876133211dc07b093a0c340ff8067219e0d0c70e80ab0c5200042fa86350c9e08f411d8ea30a8a186224ec30d00ce433c1a18e1d0156009c31485f508a215e40ff8067219e0d0c70e80ab093a15ce0df823a893b009c61d885c80f70004033807f068601ec16985450af6415c121407b80020d0c03390cf1c3a02ac24e807f00f61404014901d0999127670a85e10bda019c86783430156140431485f50c6a06fc53143d384b221ba033c067053f10d400041fd883e41d203dc343151a00042a2876880cf00042a8800100f6154c03390f503fa0a7c1e9834b0a8a125c25c823f192a12721e9c1fd00ce08f416dcf4106e907f6000834300ce07ec0ff8207040a01ec87a83130f322a041e98553092217ac0f581fd0d8215143b682db0ae6305a0fec553092207ac0fe854505b725ac7c383d683fb07f42a282da83fb0b3c0fe42db84b221bc31a8aff070a0b6c20a459b847a08cc7f283748b2b3774445453d8c52169c11e851a845f16bc069407b80ce01ec1a1830d039e08bc29e854786be135229ec06704660cb2266c41b150908be2fa8067040e01ec30b830d0686073c199822b115e08bc19882310d46083459d449d9142227c4518f23113501ee000855100f50f5625188a2847714042b585710562127203dc23b00f63d0487d8374877714f445b423b80ce07ec70e834300f619a400081ff061a073c11d83d512aa1334441864f0c5a18d42fa823f2292406c2d388250e8a0ae464e834b12d6151c1dd909f184a3b342c488b48a8f30c442543d792c6377c4b343bba13622da11dc407000101ee11e806786860c64033800100f629d2033c0011c2a3b8c17a8067048615144414067859e00042a98ee31c3a203c033420da2922552033cee3046e019c14f84b9193a125c25c883321f61f82033ce151dc600042f0840707f24202000c067000103de61a8081008a0c62033c5e70c5a019c1a18e15062608ec4e6908a8003019c000823f1dc50006000904900ce0d0c4e686f6800303dc0338001068617d470e8dd7040e2efc10685e10bd627341dd816902b6123c43d85170c6a42ca1ddc045206903de1dd8067000217d470e81ff17aa1e742f085eb008a0f5c07b43bb80ce08fc0338001068617d418c8e15008a17842f583bb07af31b481a43bb8f3203de70a806706860c6402289cd000208e4120855507760dd415b8e54819f059c5a188c280d335f468d40678686019c32a80690d4201a41a185e71fb501a60348e7900d2000430b82f300ce033c07b833306862b742fa822b115e1f8c59d40f786862b742cd40cf800201a430b80670caa033c1be87ee819f01a40338001019e12a47b840cf8c2e0bcc7718343039e08bc19940698686019c3f4806903fe01a4033865500020d0c3cc854715ba0e2c0de887101ee0c4c2f685e105ee033c00087b9040e208c1eb855481ef019c2a3879900d201441a18add0caa0e2c0de887100021ee410381fb187e155430980f68a8f08f4034c0670002151c16980688a8f387470a85e10bda0d0c18c865507161da434a80f78e66033a034c06701ee1f8c03480670002131c1a58e1505c61ee42aa801915a61e3c48d88f912ae151c19d86eb0e1e3a322a3c9e3048e181423889de81ef0b3c1a180670b2a387432a8385037a02ea033c0a700020d0c07b8c6d0c1e019c77181e185e622b2033c00101ee193c6378c6d068625542a384cd00ce2044407860c80cf229403340f783c2442c07b47c994da1d3207bc00103c20bcc44c90f51dc603dc8248dfb10ed03de3e481e100020bcc44c90f51dc60d0c2fa8cbb03f621f459d88af10320d7c07b8f8d111630fc1d584c509a521f6000861705e60d0c65d85f51132272c87a85790c7e43dc7c68bcf037e21f242dcf8d01691f260f08ee300020d0c338822b003e443c45741e18f92399c0f0885b177e155242dc88f040e15520f0cf8d03c200041a183d710b60c6418982f71045216e00081e11cce1cce2fa86b300a20c340fd852b0e651ace29a824283c31acc329857d20c6078482447698686216a359ce1d0d661da46eb85548ed3000417b85e10bda055c8678343222a02aa359c54100020d0c46281fb040a1acc18985eb150200040ff8e2d03d614fc3098ebf0b0e1da45428bfe8ed33b7429f840f0836006458c876912b51ace30985f5061a30fc3598103097e44f2462c0010c260d0c18c8e150bda0bdc0ab810501563b746f748ad839e2ce2452cbe5223d225653a801707b5223e70e80010686385412185ed0bc20bd42aa913711062bfc1ba810501562f141cd8dfd0d2a123a441d13703fa08b243ec2f30bea12fc526487ba256401a43bc617167121c634a9037026d21361db88a88fff12845c4474d8c5213ec399ccdd08a200aa367c84d0942215a2ccceab024a0a4c6d0449d986e15c431a8e9115fd117e298824283fb20441ba41678b321272000c167068607f418c85f51c2a17ac00086290bc23b8c70e82f5168a106c22f81fd0bea38542f580010c5217842f686738af2298a22fc34303fa0c640b385f51c2a17ac02280010c52178481a89cd05ee17b4169909506ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133e212805688ef407c359407d80ce11dc03e82b5849e0d8c2d3856080fb1e1c26782b500fa111215ac02d08ee019c31e83470f0e133c0828103056a3e3405a879984861e4e80f877a8f0f11dc016830b068e18c431b863d00ce17d43c3854b0c1e32b488c885122361e4c28285ef206a113c1d24793a19a1e3e88d82c1a2920b023c3c0670f0e0c4a3acced10eb11e1e01684770c7a1e1c27a91430f1b10744aa42b58d4e0ad23c3c4770aa90ad631e885b01a60ad4437447780ce150c23b83631f1612d41278da688ef019c01685430c7a0c2c1b183470c62093c18986130bea14fc88c806708ee1da408287c909fe08943bd82431da201f421682fd18391dee06e82e08ed3343c6d3447789f6184c25f847702d21eac1b0845e8eb309046a840d5810203546a8422f816a08bc04780d28e8b407c12143a7979e0f6c1d391428d9336146ab826919d10c661d683188ae71f8466889a486330c642b982b5048519ce65a8d391a3641fc66f45758b5a023c1b188290fb21fd4416882b15362faa2b3c4e70a422f6c28645619b52127659a8b31093a2cda266c2070aed0f6628083b59c5a13321d6c0af0b5d08be2d380b50ace1584059822e863b14042ba431985560b82055ccc10cfa33a2016c02d07b22f542f385f50b0a1372016c02d08760f62016c02d07b2019c18c81bf00b202ac2a58738815700b41ec81bf0632019c33983ad0f72193425983b50aa6189c0f585f70346255c76e8fa30155068e1278745190a1c9c3948dd50dce1b243a490bb03463ec418e89071e3e23523a2c98513023b144bc43ad80ce016439c41bf863206fc6c38311015607ec1d646738a86019c016867300b20c6439cc95f1dba1f140554673863206fc27d831103f615aa1ecc02d0632255476e83d901550c661028c50862318a418c8311020a17b42f085eb0ce51cce0138023083e115483a470f840a07ec0df856b0a023e345bd456b8af22a14434856a8d431f6412387f48ce717d40df86728d3b33d46d340f7916621cc45b885717d622e2016c02d086a03da346c84f108903de07b8553005903de016855101ed1a2624b8da689a71f847f888f281ef019c32b85f501ee25aa189c05912d50b06269820d817202b42b941ff9fe235646758d6f0e72365207bc6f700b100b601680f700ee08fc3c9415782ce36a2016c067005a004400f80a90162071c084820c805b019c1b181570bea1c3c0168bd503fe1e742f685e70bc20bdc1da88510d1a0b046d3888709963f541ed878d1c661aca160c85f1536327402c857b09c500b63878157005a0c4c2f082c10957193431342c1805a0c6418982051502179c38781570bea2ef4033820706c612ac64a885f058219a64438da689570bdc09d82c18d3a1552016c70f00ce0d8c428802d0a96081c18882c10a9217b42f0853f0aee0f6c02c85a7227a2a6c36288871b8900b6033870f02ae00b42a1854f076a12ac119823d0eea193431385f70f720d8c64e866910be3f7c43c86470ef6211c3368de31ba2163c429402d80ce1dd40ab843b00ce0d8c38786a1193a217c0ab8733005a1a246a18d271e563312399cad314ea07ac43146898d12221a387c4d902ad0bbe44682ef11511bde31487588d47169c02c8a9b0d8a36a21dac64d2265055e03381cb02ae02a407b90cb041b31f4679878682af08340ab83b48d3b1784893420d82ae083434e8319062608fc17b8067107e072c58b8c9c8d3b1a8c03380590d3a153c68783631b4e28944b6469d80ce0d8c02c81cb0bea1a8464e885f12d61a742a585430b4e1bdc10281091c3e3fbc30788851b8a25b44b3858b113d1bde1888a750bda178417b801707b63f5417e84d48d43446c03381cf1fb20a1c2f0830d210202b4350420d841a0c64189820505ee07ec03d8954841b0834351c045047e29d2106c1570d4608142fa8067097e152c08484b70c1e083481a85431c3d1a8e34a84bf2236399c2228243015e37d2350c0b907ae1acc2b944aba236019c0e78287061a02e405684aa841b0d8c127869c82af055c106879c8d2b153c25f415782ae081411d8313021203bc07583a884772a04716823a8aeb15d47fd856a8cd33fc43f0886087af02e405682e082af18a403381cb0bea0c6418880ed0bda17842f582f506c629d416080450aee0f5c2ba8a630a9e2b4c25f8d0f02ae3f6435a8c9d10be36f4306ccc507ca37020abc54f14ea01140ab88950d6640746bd459b817202b412c8d7b183608b45918242899f452426743d7863229d4022806706220bd42f583d7015a452426943d7a2920f5a2b9c2e121510f5e1eb84d289570b847d643d7817209641708c1b21d6090a14fc56d0d72090a11dc5eb099a2a02033c29f0002154c033896a80f73b741ec802a80cf25542558067068608ec54681eb00f600042a98e79219e006458f83d70ae63aea255c06704760d0c5468233221d12762c78b2e8477451c033407b868617d44178067068601ec71c8103151a07ec00082f3219e08ec255802b011e02cc2a2823d0466127411781591f3d15ce405881e895708ec1a1807b151a07ec71c910b09561b042cd44ab8a02133224ec3331ea617746ee423b80ce0d0c03d8e3902062a340fd82f3221618a4867800100fe17d42558f7110323fd40dc8abf0d8215142ca822f0ac6134a03dc07b0aa2) (ReplayFast.packedGroup 6 0x272c1e085f71dba068c4ab40ab80ce015c03b820700fa15543dc824f06c602ac11f83df030d0626016807706120814103805700ce0d8c1a386310c7a17d41d3879d049e02ac11f81878442061c30640ab89b201f203bc07d005a18dc03b80ab03fe0c542f08627096600740168067068e015c03b854b00fa1ee40ff83150bda093c2fa863d0c6e18c405585e10bd60bd431384b3041a0d8c17b813b075e01a411281890e4e3754346420d94c60f4c20e87c883ff01f403b87b900ae02ac2a58067005a0d8c1a38053227e093c01488511dba12cc18b820d139a08e412081ff09262512106c20d09ad089617788a6831339ec5aa88aa81eb152c1a380f4824f0f1c24d8db2815702ac18a807d00ee00b431b82248157015c09385a700fa01dc3dc8067005a0d8c1a3824f01563b444e68c4307be0622055c0670eea02aa110cdbb19820f9c6de40ab80ae01f403b87b900ce00b41a383630a96093c09386370476189c2ef870704b2446c10684d7098a10947ec90c52236097c11080ab076e1d4c4b842599ff23ae2110d11b1fb2097c86282208477019c016834706c6015c03e80770f72152c12781270c6217d4259911b10a23f6412f8505218a189481a804b10820edc055c6c90155049e03e8077005a18dc0938315044b178411241e786323a2c121412780fa01dc02b8067005a0d8c1a386370c7a0c2c12781e71da210b44e68ed1179e049c62181898472090438381ff03120f8c6d241899b7636fc6ab8ce91a6a35b46a080610311049e0488045075a15940938081020608a61da802a83cf08a411d856f0d723f340f3423b8632140c8a14229838207942ee822589b2189a110c855109a1b220f2c56d0d721e620e0c565024e0c6203bc05700ce0d8c03b86a301ef03dc27a8057005a18f40b4c4232285049e67885af044207a207bc0570aa903d61ec913e80ef015c033802d06c618f403b80590b4e1b1454d8dbf0aaa145c2f584f7062a03d41ed8dc281eb0f941f18cc71886371203bc057099a155202bc54300ae14fc569405780ce01dc02c854300ae081c10280f701ea0f0207bc02d068e015c102863d21e2015c11f805703f6019c016834700fa150c03b80f7040a079422a836320360c2418786310bea05a476e843d1046070411e85290572049c53841e580b2257a0b4c02d00ce0d8c03e80770a86016454d8057068e0c2410280f70c6217d40f284c70d6a10f40b441e59c2e39a421e802708a205a207bc059016615d202bc0670a8601dc02c853f00ae108c07b913f01eb3b744af40578a86019c03b805900ae03d407bc3150bda0bdc83a895e81eb015c016863d00fa150c033807700b22a6c1a3836301ea3b4421640f5861618f42a183470c6217d407a810521e103d607a804b085903d688d825f021203a407782290a5203da02bc54300ce01dc02c809100ae03d418a81e500f209620f2c05700ce00b41a3807d0a8601dc02c8ed101ea0c5406b85ed0bea18c42f081e505ee0d8c04080171cd2131c25d88870276090411c857281eb00b402b8091081e14fc033854300ee016454d83630bea0c2c0228c43219a040c27e823b12be3b74015822503d209146d3825b09262f2c58040578122150c033807700b203d418a842500ae0966540841912bd03d6048802d00ce01f42a1807700b20d1c18580f50206041427e895f1dba00ac11281e9054a090a11dc6310c261e2c78b40f580b22a6c1b188511cd2131c7ec80f504531a7427090c481eb0eec459407780fa150c033802d06c60d1c31e85f514da13ec29f8ad300ee0c3c0fd820506121b4c3a686b5049e0ed441183c1087a05a40e080f500ce093c12c41c1845208c405d8127824e40c207ac077047e019c016836300fa150c29f8ad300ee17d418481fb0c7a29b4102874d068e1b4c35a824f09f60c3c1da83c1087a05a44118631030e07042ef80f513da05b481885a516fd070631e86d3083a13ec3188529183609144af892311f2388c487418787d20f8c66141698976221c3ec8c350c1901de29f8067005a01f42a184fb0c7a29b41a386310bea05a418a85ed05c6178417a82f714c608ec03b8079200a06ec0e08ea5017611dc3d5407789f601dc0c386b90a6215b212cc3631b45061e12784fb06c6061c213804904860f5c80f8df3026e19ca0c3cad3049e10742ab851906c6133c6b6806b1da21c7c12c82b1070d01de1d784cf00d601dc11c8ad3049e10745368363070e0f140c3438789f6306c29c824507861ffc1f6870b0d8e0e1a1e2c4cb1d49061e25d866882d314fc033802d00fa150c56984fb0c7a29b41b18347049e0ed489f849d0206041401584ff044a1dec1218ed10f0227340b48e77085a061c5388da71a16132c35a8da507c6355c6748d6d078a364a24ec4fb219a127411486b90ef6158224ed0cd0e8a127238fc6c90e3e36123ecc4bb110e36f23e4c0b909ad1b4e27d86d3186e15c224ec77b219a090a03ec06706c601f410382050f921f642a185a7049e258c3f08955093a3b741e08dbe8fc30edc49b41578b4e055a3ecc7c900ce0c4a3e4c02d00fa0c241028207068e18c42fa878d0f3b272c1e085dd07691e3637f82b59cee255203ec07d0f1a019c15a478d80ce01643c3c54312d501f601683470c7a01f418a85f50bc217b42f586310f1a298a2b0c45f0ad9)) (q (ReplayFast.packedGroup 6 0x1e0409681d1048501de0c28812803300b417980670bea01dc30a822b1ea6006419781a70c5213ec2f781891e6a122429c85a506cd062603380190c5208ac30a85f509f6400c179832f1ea6069c7988e470eae04a441180650de614e47ff8ea482530bcc1978067175a3c1c0e640d39d8a3de4202407781a6019c0168189025201dc17985f5043e07ec0d182259dba1414747421f80ce00b40c4812900ee185c069849105e617d45d68a8d2236214431885050bde3a3c4aa84cb090e28b433181e79d0a2f02094c12912aa186c0f341fd892a127c5684129805a019c0fe8129003e02443ab907504663ad2094c0d303fa07ec0168187163e3cc40c4845502523b74411412983d6019c24882f3020604a410f8e6f02e640a42bf8acf15aa08c4196834b1f620f220fec02d030e034c79880670c3606241798bad020607f411281e7101507f611181fd045b0f5c1528f0710ea07a2112cedd0055034e30d80d312aa079e21a8554837f004c0998bc105863a12069c02d01a604ea03bc61b1f36039c43f89c7112621b47f4858f00ed034e0f38225061e034c0df895483cf08940fd802d1e6206242488e390c7a079c1178ddd076a208a112c0d3005a3cc430d8067175a2a34081863d045e08841e9822312aa07fc2aa4221844e407c0fecb410485034e0168f310312124411081fb03fa0c3c0818225011a023c04880b31bba158c53980d2844b3cc43998cd683fb07ec7988e390c7a079c1178ddd03f611540fe882283cf04a40f381730bba08c41e9832d056e0abc2b64221805a019c79882f30bea2eb454681030c7a08bc6ee81ed0bbe083620e907483ff01fc2208fce83db115c1118fe303d1079e0948f47046205ca0f2c4951019073619981c18f02090a0c4c02d05e6019c0c4861504563d4c00c832f034e13ec3ab8771170e3a9460d413b85e617d48a4841d062a07ec2b585e90bba2e84593813a8313019c0c481a3921e248c463895d12c20d442fc866a831306242fd85f912fd0626033861d031207344bf89290ebe37540d1875f1baa1d9c3368edf038107360c480670c3a1d9c33681cd125a440c49541cd8c3a1d7c6ea81a30ebe37543b3866d220626147f481c08313019c01681890c3a07343b0872905e6452420e831503d607ec28684e50ad507363af8dd5124e25dc76f8912838322fc484891d122a163c7d24189805a0bcc03385f5031218541158eeb1ea6006472381a70c5213ec2f787570ee23a942a289ec80fb248c463895d00fa25820c4c1890c45068e4c48981123207b44bd418980ce06244968989123206661a88f1483131d9c336818912623ddc49441898ebe37543d188bf11aa3fa4466418780ce206488782271d0906162f4902c82af10740fd856b1e620bcc2fa806508aa04a409dd023100a1e7a095c33d0156373a07bc2450c0a4234377877f0c8d02ae1228179225d01f615f8eef121d01de70c8fa480af45244af402d805a154402b402d80ae10ec016854f00ad00b6033831300ce00b41a3805700fa15241278ad300ee0d8c318863d0bea150405580f703f60814184879d205e1bfc216841b005608fc0c384b50256114c7fb80f91bee066207bc067062a17ac17a82f7076a204c01580790b36074412186a71dae08b203ec0570a92019c189802d00ee01f41a38ed1020a0c2c31885f50f3a0ad203ec0570a92019c016834700ae0c3c03b810502060c2c318863d0bea0c4c3ce902f00f902ae5e783db00520c7203ec0b50b76171414f407780ae154402b854f00ce015c21d83630d2a093c3b4405780ae154c03b843500ad01de033836300ee1a8c02b806706c601f407b80ab00fe072c11f831502ae0bdc11c8241092e04ec269415780ae01fc18a85e107fa4202055c0f700fa019c02b8363049e02ac3448bbb02e607346fb80db030902ae03b807d015608140fd80f700ae00b41a3863d00ce055c5dd8173039a37dc09580b507a5055e03380f70396055c64e883e82af40640ab85e90751055e01683470c7a01dc03e80ab061207ec31885f507a602e409b8453091a17ba07bc40700ad02ae01683470c7a019c0f3407d80ae102c033802d068e01dc187807d002a0414160407d805a0c3c18580770c7a0d1c033878f020601f4281818880fb08bc0d140778a8a015a034d01f05c1015e033802d06c601f402b8077050201a405580d502ad03d625984ee81ab03d43dc854b068e18c42fa80d5062a08143ce40d5868e18c431e85f50bda17842f582f5041902ae0348067005a01dc1408057068e03dc02c8aed02ce2b9c4e18a4114f613b43d8406980ce00b403b828100ae01f41b183470c6e18f405580d5061e07ec10280690c4e17740e085a702ce36fc68284631b8907061e980af013e39dc49a4069896608fc41c828106c6448c03440d580ee019c140805706c6055c03b802d068e02ac033828100ae0d8c06a88c30eb218dc31385dd0bc218f40c4d1430382079206ac07d01561ee4033802d00ee0a0402b8363068e18f4259818920de035418a85eb05ea0f4c556914d1071035676888c3008a03520c4c07d015612cc03b8057005a0d1c31e80670312079e18a85eb05ea068e1e9901f03cd06268a489348157019c03b8ad3040e15dc02c894080ef015c03e8067005a0d1c31885f500ee07ac1038205061206242aa87b90156) (ReplayFast.packedGroup 6 0x361ca800d0b7d006601682f3009608ac00c8613065e019c3ab804b05e6019c309822b065e3d4c09a8ef10ce204a200cc04b0a86012c03385f5005a0bcc30a822b1ea60cbc0d38ef103da00647988f4702521d5c0fd8455022900660f68067009600b430a82f304560cbc7a981a71de20d2c00c85f51e6a06842f484e509f6131420785411316260c324858b130d012e025802d030e01ec03280570096183c03b407b80ae019401682f30096183c0e0822700ce07445464065805a0bcc88580570096153c3dc854b0bea019471c8bad0c6207ec102855316763e3405a404b81aa00b402580cf01ea040c02b86110aa63cc488582f30a9e152c2fa8109044608cc03d8a8d0c7a18c47c681888213015c30885531e62153c179910b0a96019c2fa812906660cbc0fd830f02ba1d5c29e8cd705e22fb475190f681eb00b4067804b00ae154c09d40cf8096015c016861105e6442c2a580670bea38e45d6863d0c6208142a98233065e1dc44e58131013e08c2025c0d500ae00b4885861105e6326c2a7854b0bea411c326855317da12445f885a702ae03ec08480f52236070431581e5046e08e40f884470096033c0c283b708ce1c643688e8d04b506162d38e5d12e213c44b9415780ae184482382f30a9617d471c8bad0c6208cc11481e681ab015c2a980d5005a442c1ec80570c22153c2bc813102763cc40ab8103061e216c03e81288277184425b81c117da08cc0e6413180ae18442a78e39175a18dc5f68f8d034612da06ac02d2216019c02b86110a9e0bcc2fa90470c9a1bdc09d80d5061e446c0e08185044e08dc491813100c60ca4729895d12c2231c48782bf06a2322a098ce8506610356016910b00ae411c2a785530c9a04ec2bc85f50dee0354817861107b2019c1798bad0466208c199832f02621f241b341a384663d1c41141578e1e0c42082c3c1205d01de11981c080af015c00c843b12d5015e01682f3003217d402b810500ee07ec103822512bd01de03b802d020a185c02b85f5151a04a431e8631044e055c42881cb03e2068c02983a48397041401686170252089c0ab801905e6019c2a6895f1d0a2f0423e84c70396343c11b8ff1125d055e10f802c820b006402b8077020a0814187895f0e72055c4c54105803204146ce8554820b00b403b801900ae442c17980670a9a07b476e81fd020604140e787c50055073e11184f9045a07a41218e63039d07f644384bb0a75055e50f9093081e25f47b5898280ef015c033802d221600645d681eb040e07f2032c02d0c2e15e431482f30bea2eb403281fb040a16542f4822f1a3208ec72f40578af2019c016910b0032055c03b8057020604141178ddd00fa0ed441182210aaa07fc4b5407782ae15e4314802d05e6442c00c80670bea081c26684f5102a01dc2ef912112bd055e016910b175a07ec0f6813b083a15ac2f485dd205a055a11dc13121420cc20c4c9cb031200ac75190f0831300a40c442319d4610b205ac63d111600ac05a83ab074243c20fec91b125e25d44c388d30d96260a0f6c01912bd079e3088233202107963159093075617ba0e8c63717da3a1423e8bc083470bcc2fa911b03a101960168c77175a081430b82f300ce17d40d18065044e04cc0f341e1878e159a0e7c7810659073631b8a8c838300b4179812906660c3c0e741098c22152c17985f52236214470185050bde18c4546861103c101f6111822707a501a605684d080330064885802c8033006429f8019040e186c033802d19760bcc5d6863d00d2153403e85490a2e40bc2ee84f7031204a411382371d0a0cc40748b811036070479084c71e3a343c7f8892480fb0064103854d00d200b41798bad00ce17d402983bd00fa040c0f2854900a604240e685e9205a2e020f2c12f0586087a0e6c053021208c456a81fd039a177c0f68f2703c908c607d83af02122c7c30e87610e2e0734223846682132c7c563861d0ebe37544ae8961121e248c7f49117163901f600c85490032144c033861b0032081c0168bad00a60bcc08480ef0a9a32ec31885f50bde40342fb88870c3a1dac37d807d039b108c84941899efe012c37f40698032081c0168bad197618c431e82f300ce17d440a84cd09ea152402980770c2e062408180b5044607a4034815b037f3024196406984ae088c12185af00d23b847ff4189a23645243e483d280ef014c7f780b504461e4c0e640198032150400c843b046200642be8077005a08ec2a881890c2e0bcc03385f5037e38e45d6825f0c620814753874321e106fe428911b09de08940df868f1efd097e2fa8e39175a18c459d8822831300440c4423b8bea00b417980770462443c111822512a908c600c861b046210ec2a88f8a8463006421d8077046224dc11d87610e52259c746896284b70edc5aa89788477187472285fd15f508c62a880188453387c79a421f80ce3a1440c41d19d1e0eac886407780ee00b400c85510bea081417986290f3a10ec3c641a3840a07ec31482f300ce17d430b859506660cbc28081330eae208a03bc077005a2eb400c9149034504a617983331d0204a20e0ce850a5a408a03bc02d175a0bcc00c80670bea3cc40818077034710ec4aa4189804642fc81740b5816a08a20c2c6b90d8240740e0832c80ef01dc05a81ed0bbe424c20f802b044607a412b8e85065a))) (q (q (ReplayFast.packedGroup 6 0x96e2638de90caa209c6c3843b1ede0e141ba863d059e095c09a80ba84af0cb48118b4900f9093e0d5880884770d2c4d04235848e3a84592423186a20b9c2738df90eee1ca43aa845b0a1508be85a8782845b40944ff42298eba01ba113c48f089e37b20eec1dd0032083a112c6551705088e29f807789ea160403b42218892174210fce3d0e5d0876243848d03bd081e56a9026838b35146a383e5193d05ce30884aa820b222445883c7112d0146028854d00a2152c08285490a7e12ec085817321a63c147938b2a820b01442a584bb110e042c7108d0080a3041421a805082e734040738f9b1c762162082c10b00a205cc2a2824100a2154c25c84971a0207140828553092e0d2c2a98e211e0a392c2a881fa820b0dd4082832c838b08e40b9c0510aa60f840b982d3038a042c24b84b9197a0db46808031043a0df469f9017040e3a0a10ecd6906360cb46d381a11a660e0434c8d811a7e40740cd8764838b08dc0b9d0fb00a2154c0b984970972369c6c78d23032e042c6918cbd06363254680859f01c231aa0b9c375020b066c26a405180a2088410e41038e5614e2028c21f020a19540e2821d06be040c02883791005014632a8bd90c2a05cc115824303d6083c0098051027233cc4248b89106a212c6468830843f08740828103043d08861af835d01ae02ea10fc35f06ba155422180ba838b041410e835f06ba071405d421d820608741ba82dd059e20040d48b490aa9087608281bd043a18541158b491fda04e210ec105037a3dbc10e8081002604e411c832c843b04140de8103043a0b742aa421d8caa209c7b7821d065a090c09c80250026083a10ec2270175081e0c7818d1a46068469941058206151c7c584bd020a155416e82da820b08ac6b4861502e614641b6831b1b4e2d24082821d03420b4c80e86bb1a660d6c6c041f986be0d74538410382060d7c1ae8a7103f1040e30881f91c6e040c11b84db06e907ee5958f050b1e434a0e7c6a1105100ae2f983bd077e144c4e4802b11163bf40e74079840615342c182d316ca02741038ae103f6090c0e88b8100f1081e5a38223044e09842f9862909ea34b41058f2e83f7185c0fd41cb8bfa126430e875f0e3a1d9c37a83c71e46163c23981cb0a4d073e17d81ce80f3160403c802b077a08fc28b420589763884443810b0d8a169c68441ff8c063d947b18f5883fb13d477041cb8696072a0fdc2fb205507e625b8e3683cf0be40f341e183e607820f8c6071d1a2f6c7ac41ed8d6a1a7c21641e9825a06ec0ba41e783f2353a0f2c57900ed075e1158f52802b107473b856b002a1bfa0e8c2f9222506163148184839f114c67c41cd811e022c14441cb84223d520e0d01303c60cba082c22b0c2a0dd45a48fed21b1008e00880230209069e0969030834704b40b8819d065905f60478b1482e7009417c8223202104ae32a90328237194c1a281ca813300640d1817302fa070404c85ff0c3e1dac37d875f0dc237543b086c7172a07ac78882e504c601642bc8557049e069c0e6812b1e8a05fc08d41cd996e24720d3c5ff0c3e1d7c6ea89311212069c85d41c18132093c78a890682fb05cc1318099034601642ab8cd90c3e1d843af876b0d8e375437086fb02fa070446c8dcf067a0d3482682ed1c5e0dcc1b8805f03ae0a640648edb11de23ac2c88f2c8383016450289f518e628040e08179225905f604c8cd90c3e1d7c6ea89e713e63b7c4f241738132068c02c81730c3e1d7c6ea817d1ffa220445e81cd196e23520e6c9bd135226e40d3c4fb038105f60d1809902e6187c3b586fb0ec201640be81a71402026412788eb0cd622ea0d3c6c711b604ac4fd898f1d5227f20bec9e713e627c44f2911d1319046e48789451b9e0cf4826811b1a1a038c0be41a38876255404c843b00b210742d08f870c3e1d7c6ea87610d8e068c02c8ab311f604ac48e41a3834632dc47d41a3813224920b9c5f90bfe05cc66c40998032068c04c896c8347068c0d381cd013242547828f10839b026448341cb883a28cc2eb85d5098a3b840d285a3087d069e04c81a31ffa23520d1c09911dd05ce7fe89a6813300640d18099068a3bd43b3858502e63abc3b0872912d2141c21b8e8d1495068e0b98099068a3bd43b385851d5e1d8436c843b212a068a0b9c01902e6259c0b988e901323bd43b086d9120238a484a8bee813305cc04c80191dea1d7c6ea85f9034e072c1ac81cd119e1df44684099887602620e6cef50ec21b1c7ba88e921fe235a0b9c17301330db404c41738c5215e40b98e110baa07343f1909511f223846cc883c834723ac4818b2b1c5105ce21d81a309f61f8c0b981cd9e6e3b820e5c8bf1eea23620e0cef50ec21b1c667908d0b0e091460d417382e623820d1c7e3034e141c0e08b951ffa3b3c0d18d15117d070647388d91a2a23aa0d3c8bd1eea235a0d1c43b11a1061e1228186831305fc1a441878b0e42620c2c4fb146d05ce7fe88c682af18a41b1822b0b6208d43ed413f87c22aaa09dc5fd0bf62032007c00f12fd04c6224904e8253163c4c24115821e05da084cfef1d29040e7f6852d065903d609784a909e50356169851a819f0dd40d584d6816b042c80b407b82ee05cc0cd813e80ef10748a140679aa633941388d8e80cb100c25a405783a609c2025c651212100b61e78c791a19) (ReplayFast.packedGroup 6 0x15e02b809b12d1015e02b858712da25542c7858b12ca284c4b3405792aa18ac02b80b512c602644b5809d124a23ec4b680b912ce1e9c46489110c0a0d6457a409d816a258c05c896709d225b402b88fb1e5a1ddc3bc80a70d8e232407c834702fe238c488894705ca1c6c8108179013903e64b6805711f63cb405388c90c0a02d44b180b912ce0d5c71882450032238c5908eb703d60aec33c40b980ae25b44aa88fb01562442053c7770db202d44b1805711f63d3405340ab8c0a0d6432287770d8e42340558eec816b015c47d896d0c0a255431580b901f225ac3d388c912220d6405a86450eee1b1c8468eed21fe09140bc912f12cd02d64aa896d0b0e07f44b3858b016903e64b6805720a102e64b6805711f6255449283570a9625ac02c81fd0b0e0d9204ec05711f6182c4aa84470b96112c2268ba1098a259c207855b0e7a1d0436d86e30df61bbc02b88fb05ca0d144928911069a3d2c19e8e2919420c941b981f503de3a4c12e409b8172015c04c906480af25b44aa862b00ae026c325896b013a232400c88e31eea02e62a48962813b255431580570136192c4b587a912da3bd404e875f023637544888edf124902764b38955013618ac02b864b12d63bd43af8dd51c9a25942a0809b92d203e44b5809b12ca3c9c4b6409b8032238c02b896901f225ac29f89631ffa23242c2809b0172259c19b896c813714fc4aa801911c608ac07c896b00ae258c7fe8f57119207ac2c282d3051a026c0be82430a8a027404082091c8e412c26a40b98b0a02e207cc54b12c625a402b89550c560064471854301f224943d38bd3122223246ec896681f325944b686010462244202bc057014f0064471405780ae232405389650c6e03e409d801f0a9e258c163896a8277015c46486370276007c4b1413b81f2029c4b28057119205fc4a3860712220b9c18d84e70aa224dc1e383b90766153c4b5861f1eba3d7c4cc876103de0a8402f82170d8e1d5435b8ca11ee503e6053896500ae23240bf89470c0e24441738637003e258c07c855312d6199c23282c681f324dc053896500ae23240bf8947078e18dc4b4801f12c645144b6405785fe015c1b68263069102d62a4896880af029c4b28925068a015c464891112da03e44b58f751dea258c3b081f90a921cec05a40f9814e24941a2805712220b9c46489650a963b544b140b592d244444b340a7816a24941a2805712da029c4648f750f0d02d605a88c9122218f40bf836d0a8625ac2a0854512d23e2c05c8967222e25b205cc955083a2d3c2c3896d04020d9205ac0190a86238c4b58ffd014f14fc4b140578686238a00fc0570b06007c0bf80070be618fa00fc54d0a96007c033c4d90969007e29f854d003e13d42a5854900ce169c3b182071b71019e29f854d003e13dc1ee851309ea15240b3806704820e72033c01f09ea13e42ee85eb0406019c1418b6503820162033c20302fa14fc00f84f50a9a15240b384f707ba144c2ee85eb0bd202745c0839d019608e47a38059068a209c5ec8add168e2d744e68dff01f1007e10191010856007a006c06101120032032c3c71b65015e2f98583000e18fc2a58180803f14fc101801f0506019c35391010486007400f806700ca17cc2c180070c7e1524053853f04060a0c35383452202152c2c185f30a0e02d411180590b4e0d8c54d86c51ab6365c67680571ae102d60bf84d702fe02e40cf81a9016a0e7c26c8170816b05a486f40a78a7e019c2f98583000e18fc0bf854b0c31019e0328203003e0a0c880853f0a9a17cc2c180070c7e05fc2a5854900ce12ec21e80a70472058c127832c814f029c121406780ca080c00f82830be6160c00391010c7e0d140bf817d077a082c2a5854d0a9200640338887087a02d486a80e9004a04ec12182ad221104ee11c81be816b05f405a82390346202405d832d04a23cfa05ac243034e4182033c2030506440429f85830a0e019c6a981d31ad2029e0b481e280cb080c880854d0be6160c003801f0c7e05fc2a585490032098c2838f8b00ca019c6728d5303a635a411c8cbd0cfa050478e80b4803f0a040538157171e0b5411b82032202090416582d305760ef400c854b0a9a14fc2c1826307b608147208821003e022c74a8fb905321f14045805902760cb430f8e9d0ed605040bb86fb051206b41bb87fa8533022c25d814105121ed2102c54d05aa15242228281014e055c5c7823704820b4c2a5854d0a9214fc00c80070be61a6c0bf877509b206a4196817500b20812140c1ab0406160c720808b15920a2a0abc2cb0a9214fc2d740a78406108c88040078b06179431485db0bc6179c318853f0a92080c2d3828102ae001c213828d0482029a0abc5e70bb60354778836302ae3c0a144c289197e19f46734289997219f4670851f19a50a062f985170c5e17ba138ce9f01323882130ca9b013211fa12fc3e107bd096e2fd8ec11e9d095e1208cbf0a3e08dc65141f989ea04b42a4853f03ca2552096c1f9025a195440a825704be10ec12d425f868a1d4212dc12d06ba15e4048808f14e63f2212bc01905ba0b4c1bc87ad0f7a1e5c3c887cd03e63dd473087c50a861ed20fcc1f9025b1954413825b04be1e2474b863d05ba098412b812d03b5098604780910ae208dc43a425f80320144010801f012202c409c90230ad5)) (q (ReplayFast.packedGroup 6 0x52c0048cf7016a359472d82290cea39fc74c8a6b0146405406a40f38846052c03480db01e60f8435a8e5a81e701a4004814b084633dc06d8ca31ac600fc07940db82d6036a0a5c1470846358a0a3cd690012118c67b41438482357a09ccd4904d604e46af413b82c6046a09cc00919ee00dc05a8241194602fc3f640f3816a03ca099cca31a9202d47e88d5e8237002467b80b51a26063c0b74111801233dc82290ab0d2d03c621280f119a61a143438ac30d5e046c0888d2e823702d40da4111801233dc0d284c321d211a423e90451a2503c60048cf7084a03be04b8cd281db118c6b140a581920292074d07b01d103ae05a81a9033e344c8928d3681d3358c05cc00908ca33da057c00919ee358c01dc4631ad10026022811b0012344c01d8aaf1ac9011621a8056801300ec6b280091ac6015c05a8045004e03ac69780af0172328c01a80f10cea3a645b98435017902e602280ef01da009c01d8d65182630541fd8532815f03bc0768027007635946098c1507c214ca022c0091ac604346b480af07d20112057c1130e0e34bc05480af008b011465140af9a6e00246b1810d1ad202d403580af02ea19ec35781b50d1e334a054c4df00ad011602280a8815f00d4870403b8076334c05780e91a2502be02b810d1ad200246b183e308da02bc21a8932815f01a401d8cd31d36161402b8c13182a05fc26e403b821a35a40048d6307c6015c05a84350076344c2368933098e132c26f86e51a6e34bc35681b4807704346b480091ac61e0401d8ca2801304346b48057016a02bc6b2842b19a6108c6b381330012328c83b80050cf611b43578d1309be06a469b81b5022234ba004c133015e35942118d67085e10ac669810d1ad202d420080b9139a344c69b80c1001104ce0578d650856334c0868d69016a0f841f38ca30172273411f82411a2634dc6a48d5f031e00e41358a268237006429b40af823602ba08fc42b19a5046e1cd83f501de03b46098c150a65043626c805681f314fc10c4009831e449423680090d5103de6b582971abd00ee01d80b507d203ce83b80bf066903a6074801921ad03c665180b500e5002673f8e990796002408f40bd88d2381a05cc15b003900161f3800520ed02d605a8d3701e602f4651814d1ad2054c67b80b900d205040cd80f1038d02e621a80b881e702d469b814100d21052078c001021502f605a8d37028201a405e80db881213840e4869505f902f620580bd1ad202d469b814100d243340408cf7002600640a382df1a2612940cd81390f72388205ec141017a33dc20590cc817b02d469b8d69028e37fc68940b9816a34dc0a080690b2d02d605c8d130282050c67b80b519460114034814b017a35a205cc0b51946050403480b919ee05446b48f21002602f62068080817302d4651814101d2006408640b5829e33dc0a08019021502be02980a98032043a041c18d031e34bc6898163225101a606880d719a6328c0548a8300d235ac06b80db1a6e034466980dd1abe02f433b8683010642b467b8ca3005e02bc72d805305a202546a4826304ce14540ee8d5c815f02b46b483e121c502b61f483e71ac63d846b240838cee1a0c05480691ad6035c65180d119a603746af808318220b4413182671a9215a46ae40839ace020c0578d64810719d473f80691ad6035c651805b01a2334c04180db1a6e03746af80ad085e417c83c889108d214646b0876d08861352057c0691ad616ec29783ac8153035c65180db1a6e02b40a081552276053c6b48cf708fa018a034c0d719460344669802f01b634dc05e80b5015235a40578e5b00d201bc0a0913b029e11f481e8cf680d302bc6b2843301ba357c14b80d71946016c0688cd30106036c69b80bd0cea01a4386818d1a5d02be0548d6901ba357c14b80d71946016c0688cd3005e036c69b847b07ee02bc35a8d67086205ec6978069150502be06b80db015a050489d8481149d02a605e80d701a2334c06d8d37016a358c651802f07d20cd487040698cea03746af829701ae328c02d80d119a6020c06d8d37017a01a4448870d1ac2063c68980f1189901a606e80d119a6036c69b80b90cee1a0c05680af0152304c60a8433086235946b383a3098629c421c809700d22f3c7078cf7090a14ac7f78d82817319dc34180f71abd02d606e8d5f052e035c651805b01a2334c017808301b634dc05e8c13182a02e46b28433016a35a41f390e10cea19dc73f88910e1a1a0c6b0818d031e34bc68980f301ef0b446a440f381e2035c06d80a901e605dc58b81a10c2e0c9c10e8c0c81e703c405480f308d2123424383cb071a360a079c0f101ae036c05680a90e6203cc1958c0d03be130422c40b5816a13647df40b581b634dc05a818f01ab11f468940b58172359421980dd1abe0a5c06b8ca300b60344669802f0106036c69b80bd015a02a46098c1505223c6472c86831e6601b40a0913b016a0b4467b8479090604cc6a481df181a0c3456240b987e60fc406e8d5f052e035c65180d119a600bc04180db1a6e35a40aa8ab11a2602e421884231acd02e60c780bd1e6502d669b8ca32276053c1438cf6815710742bc83590156161c07b856e814f091c2c5833b0dda1bbc2e3877f0ef902762a1854f1342169c06a409b85ce0d44300859309da311c37687770d8e1d5482984470671) (ReplayFast.packedGroup 6 0x193c31385e101f62e9c63788de8017015c070854f1c6e036c3278c6f11ee045c00580eb0c4e03b42a588fc81db17dc21a865b11ea078445e40eb822e38dc47f40db81f6036a074c54b13dd038671b890681b7193c31385e1174e38dc46b40d5803223aa062cc8511d103065948cae813b027479d40bf8a9624e205ec54f127d02e61ac8f92814b0644052409d8c52027201dc5fb007502d60c99084815f200c1c540ad83a61662053c3e10d9d028e49c80978a9602564a189410a7e152477a875f1baa24d45da81670ec5024e49c8a430a92152c29f893f14823c9c51d408d8c12163c1ab8fc081130d64053403f83e613a417382471dfe38ac28786dd0dae00fc34887030dce09bc136855d0abe1fac06182a308620654769408385a60d14040cadd00ad01be326805680d3026402ec12d00ad015616f90d3078e20ea021c4b104b100ee3008607161d00de0ae8106806310ec02b402992a20f1c4a0401b8052005c107400b9206163c47f400986a20d92002c009000a02e41fa8d628013002c00d8d63000a002467b847b0075002e0058d37033e137c26a401b800a0e6c05e800501de00140498d671ec235ac218801b1946002c69b84df006d006e002800b1a6e0fec00d84e102d61a5435f401b800a0fec0578deb009203e2002c00b1a6e137c018800b1a6e006c0cd80931ace35940048cf7016a01a46ff81c9194605846b4800519a610ac0764031801634dc00d819b08d2135400584df1a6d006e6b2800b1a6e01a4689801b006211b406d8d68806335940498d6700621a5c79c85be8063024c6b38d651a260e54217801b001233dc0708061011202d40908b73214e0c6c6978d61047e352401e803108261c4c33081d516ba3572018c069011a201c0498b5d1c9d006e6898d650126359c0048cf7016a328c01880550086006c82f404380aa010c6518d130126359c6b2842f001634dc1f083e71ad2138401bc00919ee03840058d370126359c04480b500d2304c60a86bd085610a401b8cd3017e303c62d81971a5e35841bf8d7e80ab344c6b2800b1a6e11a42368d69033e31a2021c00919ee328c01880931ace359405a8e5b0b7e1c4c72c807280371c143848e090cfe006c80a40378b8a16ec07b400b835a024c6b3800919ee010c6b4800b085e10c46b28d6b00aa00dc651803121c219d474c80971ac60fc4558839b1a2602f48224037835a010c0498d67001610bc6b2800907f600dc05740559ad2002403483e1015a328c879868b0916005c0b88080806f015400e400b806e35ac0218d6900ba02b4651808307c201bc6b08191035a024c6b38089001201a404a8d63003a05c40d48ab1001635946ae829b00c21c9436a823f048235243328d5e812b00dc6b580431ad201740568ca307c201bc1f18d65012a43cc669846909160444689405d806e35ac0378d610322010c6b480931ace02240048cf700d201746518031018a438406a867b05361abc075800a80bb01bc6b0808300ba028c14a814280bb010c0308d6500ba344c6b4800919ee417407640a380de35840c880931ace022405a876e806f01bc6b08191008635a40d680931ace02240048cf7016a161c15180971ac6028c6698037018203a406a8ca3003a05c482e8d6500c20e546f08b5904ae1aa40528d5e81ab016c06a40e9801233dc0518cd30182025c6b1806f1ac20a8c0c880431ad2024c6b3808907c203a4651805b07ce3b0c6b2874f01df2ac468940e987c2028c669800919ee030404b8d6300de35841518191008606b40498d67011201a4024808102e241746b280611e321a0c11f81391995035672b90e08147025c2158d62812f010c0a3409587c235840218d69035a0024065824102e2357c1ba848b102e0dbc2a1813e810703240a1406f808635a40048cf701da01bc65181ab00d220246ae8093047e09046a48d5f010635ac2dd82b70b5a36dc3b6408383aa024c6b3800919ee156413e811e80df06ac03488091aba010c6b480931ace02240048cf7016a031403783e7015a35946b5907b20ba0a7423490091a2501be062800919ee00c40d58069101235740218d6921c219dc341842b19a6025439187e7047a357a02acab102e1010e03784070126359c06a8d65072a10bc0308089001233dc0348c13182a136422280551cb6020c2e285bb1abe35ac06482971e323ce43418413012e393c66980430b8609ec04f4055880e136403484450126359c06a8d65072a10bc0048cf70856334c04b86810dfa104c02a813b07a101560498c13182a17142dd85c30266393c02a851504ee0772037c00919ee02d405180e9194600c4062806f0cee1a0c21580ee81d301a405183d102c610ac08d8cd28147101c0498d6701aa35941ca842f01e20f3426c80a3018a03246af836104ad028e0498d6701aa359421783950146358c07486ab0d2e19dc0048cf7007e018404480b500d201bc65180831e320a3c0798d1301c204740a5808b1f2a35841a981b2829701a4049840709b21702079c1a902c63a72078c0931ace03546b28395085e1c04074cf39012610446b340a381aa35940498d67001233dc234847d20be028c68940d588f603a2049c0931a6e03c40a540a39c164112049c093084a334a049c14b012605ac27084090d2a3c72049c0f30126052c65180bf08f6328c23484231ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x160449c413b8a86025205fc13f017e04e400080971272282c52182e51c9216144e240bf812a02fc09c813b000202542a18a3b141218141728e4908e208ec4df413b8b1618f431a860102760d2c1c182bb0b6e1d1c6ea86428277180423841398b0a0254308800101c204e43e780512076015a09cc13b012a150c0708acd0a9624e409c813f1526000431e8635028639840f988e913ee3ed439d8e64828702542a589390a86000409c8ae314ee376450440e181c2002a09fc0bd012904ee04a80bf000204e45058aef14fa37644e24139812a18f45e94095928204e402b80951272250c04c811f0ece19b449e8f99087624fa09cc057128204e4525812d128200c400c893f0276250c46e891f12163c9c7948009030e24ea09dc941027224e400c87e5118504e62a484f50a7e079449a41338032231c4708ffd12ad04c604c88fc825f147c00241159d0e0452093c1db03520cc2090c09912ad0296303813080eb064414a80a50d5e01d208fc6231dea047c56a861f0bfa17ec2a28b06823f187c2fd8ef5023e0484599411f9dea0d5431184911dea186c56f811f07a9048677a8354823f04bc6ed824c821317cc084411d94160d644fb411b8baa17cc5e64085810a2e4208cc0851121045e04282cc8223021420b4107810a317a07cc0850cb903de042865880eb021403a40f3810a3b0a078c0850cc103b6042872c81d3033c63040e1894e015a06dc01911c1033e2308ba2812714bc2aa406da15a01b2043c6051a4100fe042803e800f0d140038224810b006404380851dea1f7431187f708c2024a043c76100321e543638086816714fc0f2408799421e6a042c7cb01661e843cd80cf010a021c19f86ef0efe3fa43d985430f85033e3dd854f0f8502ce02b87c3001612bc0008795001612cc3c280ff0f36024e5cc8ca08103042c138802480f7023c04880b3218d01266c68da506de34f2012cba3174a18fa005c54f0032012471b800b01d201ec0248e37001627cc012864f18de27ac2a9805513d1002e2a980490c9e31bc00589f9010201ec012835920d1002e04080db004a0124005883100ae07fc06788e881030124477400b8092009400581170c9e31bc71b8553012628440408a0a8127024c03d40db80922372049c0250b1e193c31385f719aa190a040c1410232036a03dc0190126020402480250016045c3278c6f1c6e27c4418811900f6036e1e3849b04be34a47ec8d06812700642a980490a96285407088e91436020401281f1127d0206024864f18de006450740498c9e31bc024854f129e153c0248553127e124c01280490a9e154c49f83c71b66193c2a9811718de0f7a03dc553127d0126012800b01b60ebc03d8049043e2d52024c0490c9e31bc2a58948809300940248f090ef21c54388807b0b1e036c2d9864f0c4e17dc08b8c6f0aa6152c7e58939220a0f1c1088c910b9611d4838876d1b6901ee2a9804901b60ebc0128c490c9e31bc08b80db1f9601ec0128e370126152c4328127148901ee03d82410102193c63780db0aa6152c610807b048203b471b900105fe0dec077d0d502e103b674b805680f7193c6378e3701b6152c2a98c2100f60bfc86a40498aa6015c3278c6f01b6002c31385df009203b412080ef1d2e06ac26b854b0492108c83a40efa19a3402076c0490c9e31bc08b80db1f96002c71b80ed1a023f646d9810509be3272076c64f18de38dc0e182588093036c17f864f18de38dc2a580ed0386096461082410092043c74b900102e103b63278c6f1fbd036e71b80db120e152c01280db0016193c6378e370aa623f4076893320d20d2c413899d076e0c1a076ce3701b6154c47e88f500aa009206dc55301b503ae23782c907d20f9c6b940db822e193c63780db01d6152c17280570c9e31bc49980250c4e24e417f84490f821a4c32d88c281d70f7c1ce40db8c9e189c2d980250a960b9400585f718de090411c823f000a085407680db0b1e162428e80eb16162bbc2918b3e81db002c08b864f18de38dc87980ed139a33f46808cff07c624cc2368cef02be3832076c76d06e903ae2a582e500160c0c012864f18de1b7436f86f101d624e4110893281d7009432785b30472001428f858f00d631bc1f68fdf01c3033c02b40db86da340c6c88d55139a2f64768873719cd009602b854f004a045c4bd40258a960092067c64f18de38dc0e182590c4e177408b81e50482033a012c5b3004a0bfc32786270bee177408b8c6f1c6e038406d865b11fe252c4bc8ecf0609038608b896e81b707944ac40258032045c473400b804a002c07d864f0c4e17dc2ef811718de38dc4bf80570876070c6f3909717ea09040678e97098a10741a5897b08e225e2012c00b0c9e189c2f080fb174e045c869400b804a036c070800b05ca193c31385f70aa6152c4a1897709ce148a070c64f18de254a06dc0250c9e189c2f080fb174e23ba012c02501b6193c31385e101f62e9c2a785530a9623ac46e88e500ab0edc658402581b6112402b800b0c9e189c2f080fb174e17dc08b8c6f05ca03fc2a785530a96009442081fb00aa139c5d440258c9e152c2a9854f18de38dc0e190971bce425412083750696400401286c1019e1e7c8348973127e07c44c040db80ae03ec3278c6f01b603fc41d81c3212e193c637854f0482253c835837481b7) (ReplayFast.packedGroup 6 0x2df45ad90b103621adc5a68f39011603442128b7518462d7c1578f9480472d5c0088b630be618e42158023169a015c168843d0d0a06ac75980bb21620acc5ad401b800604340008027004a302c1f48c010036014c08e40258be617c4001810d0022155428c80270a6a14bc0108033004a006c027805308c200bc5cf40258002008408685f30be2000c2aa8519004e14bc29a803307d200d460c90b11d1219d4012403380b600446258c8f183e031c14b80ad03621adc7598b971e720344212804f191231ec6118431186603cc0c58808804f0004021806318c100865b38027080e00dc0138021000600cc01c84d90d7a17c40b684be807317c401c84e11bf900e600886b30022000401c814108be01341f28c58809b01840268c7480c300440308c3d17ba313c5d98433054603b2030c05b04f219d40268c6717ce31fc2198118809b17cc2fa8102807317c401c4033804e17c4019803989b212fa019c001006e00cc0138021000600442ec81411ea205840ae86b308be00e462c83e518ce310463f8be70322021201cc5f318422c5a01bc0270042000c00885f517ee2ff42038295000200e460183e51802108c2158c07170a10bc0268bab006e2e6c030814102c23ba40c88bd680c317c425f84e100da2f5a026c01117ee0a542f985f5032e05147748b4b173500e600886b2804f00842a28027000600040218c610002000c008806316c62dac5b8829500c20f8c5b7842308562dd45a6842f0072030c135804d03221af45a940638002004431d85f10c720fa41f38c75188a10ac1468b9304d619f40a080a680872d5c60183e7181500d60088b6307d23102013c027004100be5ce81b11991009e00880030d6500962508278804317cc2f880b6800708cc001401b8be61d6a001c02118ae2d9c02d80111872031c2f985f5000a0a4c1ff827f000600047b38c59084602341f3801b18ba00bc6308263085e108433e804d17c206bc39a402196ce00842f88233000a000c1fc800107d2318423d80668007004461c80c718c617cc2ea85d30be23afc62c83e1000500860088233002e174c2ec85f518722d9c0028c59006a0a4c1f2838f000201c42a284070cee1db419780210b56309c66680df17e603a2010cc6116ce0f9401a80111872031c2eb8c5d085e22740888469031611b45db873117ea131432040178be617c41fc80928023028c008800100e60fa40318087004a17d40108e411c0e009c00b810f05ae399c03580810376069c021811480e7018c00880870c7207b40278c5680c73164008800107ca01ac03180210b8a42dc5d780730cfa023662b842b1719020600880870be2410a039c14101620272031c263004b009404380111c0e005c06e8639013e07b2012c021002218ec31985c5216e2ebc01290828087136c802402586c206f40574021802217cc31c8022802318ec31c8025002208f41454011804a023c31c85d5012215c4045801100420aec2f985f10bea083c6138b8d17f615442a281cf04d21fcc3e880a10fa50096043802500c602040398042810301fc0124073859e15442a2823700e6023405f4073804a01fc03180870087015c258804303d21ff2031c063004a05041f0808700fe08dc11e8b67000a2fec0e9803300e619d4744808118a6421c5db816102b203a2040c2a91fd5018e01281c30372021c26a4025810e17d4012806300a20202031c0d90162071a012c0a30bea042c31d86330be218e403188491062009415d85f30be217d41388e9f1e0a047c7ba876721b619b416b85b91655018e03585f5021633cc04381a900c502765b38be10c7618cc31c85f5029e02d2031cbe10c7618cc31c8b67013a053c03180248163174c2ec819d03360cc404040a384822d9a043c0d3010d02760518bb6810f021c04e836b03b5027605e854501c2021c0588081013a0bf2040c5f30c7618cc2f886390bea020208ec4611735038616e8087817a150406985f30be2038406e8a95010d040e29b913e81c3038406981ab05960da2070c0d30be617c404340d381a604d405e85d903ad034e2e985d901a60aa4153832e81a702f411585450be618e401185d50ba62ebc08140bf8baa174c2ec85f10c720aa480f82ab065e2a6c3628c70817b17c42f985c5016f01142aa408d8baa174c2ec86390552023205ac10b0049028e5b3814917c1027631d812a812f04a44c040958f021204074408da03e0cbc02c408784c2314a037c60306b2389a000c13b1276250c037808d0002025400c89910a9e24fc04e822d20d101be04a854f00de242c1ac82e5011a180449f858f016e021c3bb87790db21b1c39d86e31e962c943f5832506420c8c01e80e303aa08540c980b507121a942768e7101e20e64898406f80de015c47a809509b22fb2037c06f0129023604b8de5127e023404a80a31daa07cc17182e7143a1844069409780322372046c08d012e24e427380190c0202546f2893f0b1e35344ff811d13ee038462382ed12661ddc2248754811b025404680bc8003006446e813f012a02f42c280bf138a000455190b50e92374205fc585000202fc4db8579154239241738a64817f18bc04a863d017e192c49f40bf8b0a230c117858b0af224f2000c585017e0254000863d02722f4c47441398c7a04e404a8543017e160449c8bd3147a27046a68ae2827f)) (q (ReplayFast.packedGroup 6 0xbc01ac41d000d00be30d8009013201140188057000601a40098015048a161408f87670cda141c44384bb005e0a342aa90e50b0e16d4688402f806218a402280090b0a032c13d842b0086011400080030132047c3b3866d0ec21b6400482630a0e186c2aa851921ca08ac297858701d603040e285b503b20a4c2d48124802b0a0c2128ec71509004e004858505fe186c1658013031209cc863841d006a243a009c0090b0a011a001c0190132047c00188e90ece19b401888eb1f3223ba001c03100321e5c00c88eb002a026400481e7023e1d7c6ea802f007a004c4708455000623644778f271dbe280a01ec11f0ece19b4470820d0bd2367a017cedd11c1005600c809900b202640048019002a23ac1a28585066e23ba00ac3450b0a0b4c0e68bc706be0d7421f400980ae10ec0178099023e1d8436c8729003200540048e7b08ca264a004c02f001200544f085f90faa1f5c00c88eb0132047c3b386f50ec21b1c36c875f06da276c4d989931dfe00f40f78579009e084435c822b00fa275c27285eb0bba096c292904f0b3a03941cb80f701e21b3436182c504963c546bc834b024d013e18d8005005a2ddc3f5803782f20d2c75a8ba1000d0056017805d006e277400a89b0806f00bc04c811f0ece19b402e80370b6a1d843948ecb0a8a00e67468000806f00bc04c8519007200da00ac04f0132047c3b086d91dfe07d40178b2500ba1b1c394875f063617e400a8fbb006e08ac002802d16ee1fac071811680bb01a4004404f8012026400c802f132a013c02cc05d11d1013e04c8fd7023d00be0048099023e1d8439d872900ae42d40278059003204b447480c51cf6162c2c68589143208ac00289fd1d562d8435b8391005d016604c811f00b21d82027c099023e1d8485a80d50132033408f4027857a0d3a00ac4eb0726413a004c05700320d2403080190692009c00a81f3000e18ac02788c111aa22fc46788d10b160022013c0190132047c3b08729004e39ec03188e8804f005400c83490132047c3b0873b0a12018c47488e10c56013c0134063869201862bc80478c52011a00ac0190132047c3b086d90e523214286851109ca17341d7830111d20054003405b803223ba02cd0b501a90156249800080a716140264051823e0092001c0030309012e001804a809f000c5de404d80063842023c00309b9010e00184e2806b141c08580350132010a01ac047109220c408f80350b7a1d7c41b87731e09011e0238e2111da2c9436b8dd5125e2544780898a808f128c0db84ad11dd010e1b18e2104c233ea01fc03f046900e6534811e806f27544ed8f2713b900d608f876b0df61d8436c861b01ce21fc7cd8b25201e054432f403381fe172477b4025803600940198223000d00ce00d853f1f0e000424f861d0ebe37540128033120226144bc80970172245a019c019004a006c29f8001093e00cc109890712fe13b440e88ee806723ac4c08903151625ea013c8eb11de22ec46c82471fe500962a4801b8242026400d8057098e15fa00dc131013225dc5f48912802f0afc37c40078036257c00b8057208e23e44b08007196e001c4b0835700ae005c25980db0eee1de43bf86d90dc61bec7148bb106e603ec08981ad02e1008e00d895e802f005c41e4021876e000200dc00712c2066448740178032238400b80470fbe243a00bc95f002e154c0004017802e0064470895f008e129431087610e2e006c07f8e3f0b9e119c1db853f12ad006e4ac801712be011c00c84a50c421d9c33688e101fe3bdc33381eb0b9e19bc1d783b712ae15242bb895d2206256a00bc0570f72005c4a2849b07c2150c1ef806512b1005e02b84a7128a153c2a5854312ba255c4ac805512c1001e49180570036008c003801712be047c3af8dd51ef6258200dc01b0042005c099895e8047001c096895a8043005c4af89611e2a0d2c16c8021000615ec3148e1100ad008600b895f12c23c541a5802300422c42011c007002e257c4b08f150696047c3af8dd51ef62c4c010c655104d005e02b80070016411c00c84a70f4a0142003c007002e257a003c0210242001c02b4021824225842fc80210032231c47088f905ca324c3758779121e022484680b9048a161c82d895a8043005c4af8121003715244ae4017802e002c02b84a71289005e00580570966258406d88f9107a3ecc17286d70dc201bc4874011863602644938ee7063602644bb40038006006c3c08003002201fc0118491002e174c2f885d707fa151411c8c6318b2123c097886c8037033c01140118002008c00b80030022318c61c8297003631641f18021047e16cc5fd8bf90119006e00180d7002230e400b8c63004a000400d8c57047e08e45fd8005004e0f7c35a8e070a3231741c690b108621adc017cf390821009e0088c3917f6000c0118239000a074c0a08491002e17cc2ea85d90c7617c431c84691c8e02540748bb702ca048c7588c53035620242b68285184e016413283b713a100960118491000643340744023821a3182010c0170006174c2f882390235005e00b80568037000c2f990a2802f10d4001843b002230e42f985f1000208fc00b855517f6316411c8519000a06c404683e309b23182001c03100ae10d40108003002217cc2f88001021a155428c801b16c62de45ab802316de0f8c5b8852f0a6a) (ReplayFast.packedGroup 5 0xa4017402b8b0e07f40154003800625d2019c00311a500a60018028805f000c4be402d80060602015c0030d89009e00187be804b000c4c3401f800624ba00dc00312350056001898a8027000c476401180062542007c003120900264c180038022004c2a680010012129402887670dea1d8438b86d90a9214fc1318025000603fc019800704460c0c17485cf05d6119c02083b103ee1ac407b81070f8e1edc85e87ae80130044009854d00a21d7c6ea801f0c5a152429f8583001e0094004883d0446212c42188450036026c41a4013805a003e00880190c36004c2c1854d0406007c00a85490c5a4324007861703a201e432b80f504aa0424015400f8022004c2a680510ebe37543b3866d0dea00940008015003e18b42a4853f0b06002400382230036003c4a9894b129a026c486400f8892009c4c2800f1311009e01381cb1f3225e200dc93112563dec49640138026006c00189271e1a3c5200dc00312ed004e041801180ae001c009801b0021004e0088015002600442a4802f122e3eec48c402f80263bd43b086d9002215240128b250a9a14fc000849f08ba001c01384c7042625e40e5894c804f3bd43af8dd512f639344c0401b89ea152405940138022005400885491312004c48e801103f2047c3b0873b0db200941738b2508ba14fc013897f22222612009c9310026006c4da4013823e1d9c33687610db2004401282e7164a14fc009845d1ba2009e4ec827513b9004e008811f0ec21b640128eff0b0214fc59281010ed61bec01382e70d8e1524001855709ea004c03e873f0fd600dc1a0401b8f46047a008c0570022009400189771c76244a008c02f005a000c07d89771c6a232c3b0873b002200e4493812d122625c41238f911f76006c4b740398006009401789771196000c6a58912803715044b94011800623f400d801100fe12c484b402f80ae127c21a8000805b00940018977108217e43ef8912804b006400188e5003214fc2a4802509ea07944704025803223a402d85491f7623aa00ac54d0049004e27a811f0ece001c33689971f49003606480748013013402b40038006026408f87610e52011401c4003800602647ab81ef03ea047c3b08729008a00043f88007001a1b1c36c831b0012098c0098b2500ae131c4a6801512f208ac002805f043600b435b8b7701c603e200ac0030132047c3af84e70149004e48b800d8006060c0098141008a00040018099023e1d9c37887610db20024131849f076e2f241f583ef000e07d40f7867d083a005400682eb01fa0c0a00acdad0856338a009c0090062161403d806900ae0114001861b002600541298a710996))) (q (q (ReplayFast.packedGroup 4 0x2c341ab80351b49012e0258a48805b005c018802d00ae01041ef80390097002402a8db2808f010402b40038006015a011c537004644fa001c1730005010e73e800280831ee4001403f98de000a01ec64d000500ee30780028017002c55c40398016248201bc00b0ff100d600583628067002c502402f80162ad2016c00b157500ae31380028053002c51c402780162b02012c00b157900562bc80148047144c084401f8c12162427680091751006e2a580028017015c0058002802332d46d38001002236947e58da2801f01240078ff0802f150c0014015806a450a009cc991a46000468f400b89b2002a000c3e7000100461f48000801f0f8c0004009878e0002003c4c9000d000e02b8023002a18ac0018053001e009400f801b06a20024834802e8013008c0088009002a000c02b801b0c56014c00f801305ce284c7728587048a1ba2008c01b00060054007802500ae008c3158053003e0d442388603098e0042007c0570046000c2c2802d0095000e02b800308760092001c0130052000c01981f3002a008c02b80270012006c055800f025a005c00f4027802a162c014800309d200cc0098027007e006a009c019002500a62a480250a7e015c01185b3005e15340158077001213b401484c70076148438a874b220500a60118057098e) (ReplayFast.packedGroup 3 0x18d4316800f1bd630840028137088a035c0118176801f000401f86350062010400b8013015200c4733800f0021004e5e78f7c800b00ec1138444800302a400b83df000a003c0008013003a0042009c00101ae00c4222801707be02a4002800f003600640088c2101de06a402140119b46362c1b78d3a800302a412c8005005a41cc0548ff1002e0f7c0248001001e006c64e8105002211b468b8c968023252c624888c800b090411b801707be00b4054825920e632740088013000a0c7c4358ecd10cd00b60168056809700246d9402d8062005c4bd8041006200b4004894e805b00c4020801707be012c0168db300aa)) (q (ReplayFast.packedGroup 2 0x371c219800c8013000401c8055002e0f7c0254005800200e400580090009002e01e802b0bee1774000802d002e00c40128fdd002a002a002c03d005617740008039002e0f7c016803100323b34014803305ca00542d380270b12007c6e4846b1a55000601a80a90036005c0188019000200ec020803f05fa) (q (ReplayFast.packedGroup 1 0x11c02b8007007a00ac2fb80010072005c1ef802d0152006c00281130e62010c09e82410492050402a84490012009401780370e42008470d8d9b1a8a) (ReplayFast.packedGroup 0 0x15c26c80450006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27978 : (runProg 6 (evenMask 217) (s27978,get4 s27978 0) p27978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s27978 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z5344 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1857 104),Z6370,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3029 57)⟩,⟨⟨Z189,(R Z4837 u127 127),Z189,Z189⟩,⟨Z1119,(R (R Z5561 u45 45) u93 93),Z1119,Z1119⟩,⟨Z2224,Z6628,Z2224,Z2224⟩,Z3372⟩,⟨⟨(R u42 Z460 42),(R (R Z4962 u14 14) u78 78),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5805,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2550 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨Z638,(R (R Z5051 u14 14) u78 78),Z638,Z638⟩,⟨(R Z1653 u92 92),Z6040,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7648 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R Z5425 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1923 u103 103),Z6436,(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4887 u48 48),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5594,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2257 42),(R (R Z6796 u28 28) u92 92),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3437⟩,⟨⟨Z517,(R (R Z4982 u14 14) u78 78),Z517,Z517⟩,⟨(R Z1363 u28 28),(R (R Z5831 u45 45) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2634 u52 52),(R (R Z7251 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3722⟩,⟨⟨(R u71 Z742 71),Z5218,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z6128,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2852,Z7729,Z2852,Z2852⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4745 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5452,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u104 Z2074 104),Z6502,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3229⟩,⟨⟨(R u7 Z336 7),(R (R Z4924 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R Z5649 u127 127),Z1198,Z1198⟩,⟨(R u111 Z2334 111),Z6848,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3519⟩,⟨⟨Z546,(R (R Z5000 u14 14) u78 78),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),Z5864,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7453,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3809⟩,⟨⟨Z802,Z5254,Z802,Z802⟩,⟨(R Z1762 u106 106),Z6220,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7778,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4800,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5507 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6554 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4944 u14 14) u45 45) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1232,Z5696,Z1232,Z1232⟩,⟨(R u104 Z2498 104),(R (R Z6994 u28 28) u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3572⟩,⟨⟨Z579,(R (R (R (R Z5035 u14 14) u45 45) u78 78) u127 127),Z579,Z579⟩,⟨(R Z1600 u93 93),Z5984,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2746,(R (R Z7588 u28 28) u92 92),Z2746,Z2746⟩,Z3859⟩,⟨⟨(R u65 Z847 65),(R Z5311 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R (R Z6310 u28 28) u92 92),Z1818,Z1818⟩,(R u121 Z2957 121),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4510 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5358,Z908,Z908⟩,⟨(R u104 Z1862 104),Z6380,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4848 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5573 u93 93),Z1126,Z1126⟩,⟨Z2230,Z6658,Z2230,Z2230⟩,Z3378⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4966 u14 14) u78 78) u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,Z5812,Z1319,Z1319⟩,⟨Z2570,Z7169,Z2570,Z2570⟩,Z3651⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5055 u14 14) u78 78) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1657 u92 92),Z6056,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2826,(R (R Z7688 u28 28) u92 92),Z2826,Z2826⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z5431,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6456 u28 28) u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z318 71),Z4891,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5622,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2275,Z6814,Z2275,Z2275⟩,Z3469⟩,⟨⟨Z522,(R (R Z4986 u14 14) u78 78),Z522,Z522⟩,⟨Z1384,(R (R Z5836 u45 45) u127 127),Z1384,Z1384⟩,⟨(R u116 Z2640 116),Z7274,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3776⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5222 u93 93),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1703 65),Z6176,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2873 u127 127),(R (R Z7740 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R (R Z4096 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4749 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z5478,Z1044,Z1044⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6512,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R Z5673 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u111 Z2431 111),(R (R Z6891 u28 28) u92 92),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3531⟩,⟨⟨Z551,(R (R Z5023 u14 14) u78 78),Z551,Z551⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5871 u127 127),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7491 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3827⟩,⟨⟨(R Z806 u78 78),(R Z5287 u45 45),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1782,Z6244,Z1782,Z1782⟩,⟨(R u57 Z2941 57),Z7829,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4118 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5515 u93 93),Z1082,Z1082⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,Z3327⟩,⟨⟨(R u65 Z415 65),(R (R Z4948 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R Z5701 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2512 57),Z7001,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z587,(R (R (R Z5039 u14 14) u48 48) u78 78),Z587,Z587⟩,⟨(R Z1604 u127 127),(R (R Z5992 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2761,(R (R Z7593 u28 28) u92 92),Z2761,Z2761⟩,Z3863⟩,⟨⟨Z859,Z5315,Z859,Z859⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,(R u121 Z2961 121),(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4630 u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5389 u127 127),Z917,Z917⟩,⟨(R (R Z1893 u38 38) u45 45),Z6408,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4872,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6700,Z2242,Z2242⟩,Z3386⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R (R Z4972 u14 14) u48 48) u78 78) u93 93),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1336 u92 92),(R (R Z5819 u45 45) u48 48),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7193,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u7 Z713 7),Z5196,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z6068,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2833,(R (R Z7696 u28 28) u92 92),Z2833,Z2833⟩,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4735 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5438,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6472,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z324 71),(R Z4897 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5631 u45 45) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2286,Z6832,Z2286,Z2286⟩,Z3488⟩,⟨⟨Z531,(R (R (R Z4990 u14 14) u78 78) u127 127),Z531,Z531⟩,⟨(R Z1390 u92 92),(R Z5844 u48 48),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u116 Z2646 116),(R (R Z7356 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3784⟩,⟨⟨Z775,(R Z5231 u93 93),Z775,Z775⟩,⟨(R u42 Z1714 42),Z6188,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2877 u103 103) u127 127),(R (R Z7747 u28 28) u92 92),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,(R (R Z5487 u45 45) u127 127),Z1050,Z1050⟩,⟨(R u121 Z2123 121),Z6532,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4934 u14 14) u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1215 84),Z5677,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u111 (R Z2449 u103 103) 111),Z6955,(R u111 (R Z2449 u103 103) 111),(R u111 (R Z2449 u103 103) 111)⟩,Z3547⟩,⟨⟨Z559,(R (R Z5027 u14 14) u78 78),Z559,Z559⟩,⟨Z1557,Z5964,Z1557,Z1557⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z7522 u28 28) u92 92),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3832⟩,⟨⟨Z811,Z5301,Z811,Z811⟩,⟨Z1791,Z6260,Z1791,Z1791⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4236⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4820 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1103,(R Z5519 u93 93),Z1103,Z1103⟩,⟨(R Z2212 u47 47),Z6598,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3339⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4952 u14 14) u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),Z5705,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2525 57),Z7049,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3609⟩,⟨⟨(R Z595 u92 92),(R (R Z5043 u14 14) u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2770,Z7604,Z2770,Z2770⟩,Z3875⟩,⟨⟨Z881,Z5324,Z881,Z881⟩,⟨(R u104 Z1845 104),Z6348,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4409 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4646 u45 45) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5411 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1902 102),Z6418,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z270 u38 38),(R (R Z4882 u45 45) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,(R (R Z6754 u28 28) u92 92),Z2250,Z2250⟩,Z3425⟩,⟨⟨Z503,(R (R (R Z4976 u14 14) u78 78) u93 93),Z503,Z503⟩,⟨(R Z1340 u92 92),(R Z5826 u45 45),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2613,Z7244,Z2613,Z2613⟩,Z3712⟩,⟨⟨(R u71 Z733 71),Z5209,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),Z6100,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2839,Z7705,Z2839,Z2839⟩,(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4739 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5442 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z6494 u28 28) u92 92),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z330 71),(R Z4903 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z5643,Z1177,Z1177⟩,⟨(R Z2291 u106 106),(R (R Z6841 u28 28) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3501⟩,⟨⟨Z541,(R (R Z4996 u14 14) u78 78),Z541,Z541⟩,⟨Z1461,(R (R Z5851 u48 48) u127 127),Z1461,Z1461⟩,⟨Z2665,(R (R Z7444 u28 28) u92 92),Z2665,Z2665⟩,Z3801⟩,⟨⟨Z790,Z5242,Z790,Z790⟩,⟨Z1728,(R (R Z6196 u28 28) u92 92),Z1728,Z1728⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z7765 u28 28) u92 92),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4108 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4790,Z88,Z88⟩,⟨(R Z1070 u93 93),(R Z5498 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2131 u106 106),(R (R Z6542 u28 28) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3317⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4938 u14 14) u78 78) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1223,(R (R Z5686 u45 45) u127 127),Z1223,Z1223⟩,⟨(R u111 (R u104 Z2485 104) 111),(R (R Z6982 u28 28) u92 92),(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,Z3564⟩,⟨⟨Z573,(R (R (R Z5031 u14 14) u45 45) u78 78),Z573,Z573⟩,⟨Z1566,Z5976,Z1566,Z1566⟩,⟨Z2735,Z7535,Z2735,Z2735⟩,Z3839⟩,⟨⟨(R u1 Z825 1),(R Z5306 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u103 103),Z6300,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2953 121),Z4248⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4829,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R Z5529 u93 93),Z1108,Z1108⟩,⟨Z2219,Z6608,Z2219,Z2219⟩,Z3353⟩,⟨⟨Z436,(R (R (R Z4958 u14 14) u45 45) u78 78),Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5796 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2542 121),Z7124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨Z599,(R (R Z5047 u14 14) u78 78),Z599,Z599⟩,⟨Z1634,Z6014,Z1634,Z1634⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7633 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3883⟩,⟨⟨(R u84 Z891 84),(R Z5331 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6360,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u57 Z3019 57),Z4449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5347,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1858 116),Z6374,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R (R Z5562 u45 45) u93 93),Z1123,Z1123⟩,⟨Z2225,Z6632,Z2225,Z2225⟩,Z3373⟩,⟨⟨Z469,(R (R Z4963 u14 14) u78 78),Z469,Z469⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5808,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2551 121),(R (R Z7136 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5052 u14 14) u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1654 u92 92),Z6044,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u126 Z2816 126),(R (R Z7651 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R Z5427 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6448,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),(R (R Z4888 u48 48) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5597 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2258 42),(R (R Z6808 u28 28) u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3443⟩,⟨⟨Z518,(R (R (R Z4983 u14 14) u45 45) u78 78),Z518,Z518⟩,⟨(R Z1364 u28 28),(R Z5832 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2635 u52 52),(R (R Z7253 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),Z5219,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R Z6130 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2855,(R (R Z7733 u28 28) u92 92),Z2855,Z2855⟩,(R (R Z4074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5453 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u104 Z2076 104),Z6504,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z4925 u14 14) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),(R Z5651 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u111 Z2336 111),Z6849,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3521⟩,⟨⟨Z547,(R (R (R Z5001 u14 14) u78 78) u127 127),Z547,Z547⟩,⟨(R u126 Z1539 126),Z5866,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7457,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3818⟩,⟨⟨Z803,Z5256,Z803,Z803⟩,⟨Z1765,Z6232,Z1765,Z1765⟩,⟨(R u116 (R u104 Z2921 104) 116),Z7781,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4804,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5508 u127 127),Z1076,Z1076⟩,⟨(R u42 Z2151 42),(R (R Z6566 u28 28) u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3323⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4945 u14 14) u48 48) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,Z5698,Z1235,Z1235⟩,⟨(R u104 Z2500 104),(R (R Z6995 u28 28) u92 92),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3575⟩,⟨⟨Z581,(R (R (R Z5036 u14 14) u48 48) u78 78),Z581,Z581⟩,⟨(R (R Z1601 u93 93) u127 127),Z5986,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2751,(R (R Z7589 u28 28) u92 92),Z2751,Z2751⟩,Z3860⟩,⟨⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z6312 u28 28) u92 92),Z1820,Z1820⟩,(R u121 Z2958 121),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4596 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5362 u127 127),Z909,Z909⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6386,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4869 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R Z5576 u93 93) u127 127),Z1127,Z1127⟩,⟨(R u111 Z2233 111),Z6660,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3382⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R (R Z4967 u14 14) u78 78) u93 93),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1320,(R Z5813 u127 127),Z1320,Z1320⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7173,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3653⟩,⟨⟨Z705,(R (R (R Z5056 u14 14) u78 78) u127 127),Z705,Z705⟩,⟨(R Z1658 u92 92),Z6060,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2827,(R (R Z7689 u28 28) u92 92),Z2827,Z2827⟩,(R Z4022 u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5434,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6460,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z319 71),Z4894,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5623,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2277,(R (R Z6819 u28 28) u92 92),Z2277,Z2277⟩,Z3470⟩,⟨⟨Z523,(R (R Z4987 u14 14) u78 78),Z523,Z523⟩,⟨Z1386,(R (R Z5837 u45 45) u127 127),Z1386,Z1386⟩,⟨(R u116 Z2642 116),Z7277,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3778⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5223 u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u65 Z1704 65),Z6178,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2874 u103 103),(R (R Z7741 u28 28) u92 92),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R (R Z4098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4750 u14 14) u78 78) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z5479,Z1046,Z1046⟩,⟨(R u57 Z2097 57),Z6518,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z4931 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5674,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 Z2434 111),(R (R Z6907 u28 28) u92 92),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3534⟩,⟨⟨Z553,(R (R Z5024 u14 14) u78 78),Z553,Z553⟩,⟨Z1553,(R Z5872 u127 127),Z1553,Z1553⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7508,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3828⟩,⟨⟨(R Z807 u78 78),(R Z5288 u45 45),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1787,Z6248,Z1787,Z1787⟩,(R u57 Z2945 57),(R (R (R Z4119 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4812 u127 127),Z141,Z141⟩,⟨Z1088,(R Z5516 u93 93),Z1088,Z1088⟩,⟨Z2193,Z6576,Z2193,Z2193⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R (R Z4949 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5702,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2515 57),Z7005,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3593⟩,⟨⟨Z590,(R (R (R Z5040 u14 14) u48 48) u78 78),Z590,Z590⟩,⟨(R (R Z1605 u93 93) u127 127),Z5994,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2766,(R (R Z7596 u28 28) u92 92),Z2766,Z2766⟩,Z3864⟩,⟨⟨Z864,Z5318,Z864,Z864⟩,⟨(R (R Z1839 u40 40) u52 52),Z6324,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u121 Z2962 121),(R (R Z4390 u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4632 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R Z5395 u45 45),Z928,Z928⟩,⟨(R Z1894 u38 38),(R (R Z6410 u28 28) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z3058 121)⟩,⟨⟨Z247,Z4873,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5581 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u42 Z2244 42),(R (R Z6721 u28 28) u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3388⟩,⟨⟨Z493,(R (R (R Z4973 u14 14) u78 78) u93 93),Z493,Z493⟩,⟨(R Z1337 u92 92),(R (R Z5820 u45 45) u48 48),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u116 Z2589 116),(R (R Z7217 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3665⟩,⟨⟨(R u7 Z716 7),Z5205,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),Z6074,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2836,Z7697,Z2836,Z2836⟩,(R (R Z4058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4736 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5439,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1996 7),Z6478,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z325 71),Z4899,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5637 u48 48) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2287,Z6835,Z2287,Z2287⟩,Z3491⟩,⟨⟨Z535,(R (R Z4993 u14 14) u78 78),Z535,Z535⟩,⟨(R Z1391 u92 92),(R (R Z5846 u48 48) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u116 Z2647 116),(R (R Z7358 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3786⟩,⟨⟨(R Z779 u14 14),(R Z5232 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1715,Z6190,Z1715,Z1715⟩,⟨Z2878,(R (R Z7750 u28 28) u92 92),Z2878,Z2878⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4779,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1053,(R Z5488 u48 48),Z1053,Z1053⟩,⟨(R u121 Z2125 121),(R (R Z6534 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z365 71),(R (R Z4935 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5678,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u111 (R Z2451 u103 103) 111) u127 127),(R (R Z6961 u28 28) u92 92),(R (R u111 (R Z2451 u103 103) 111) u127 127),(R (R u111 (R Z2451 u103 103) 111) u127 127)⟩,Z3548⟩,⟨⟨Z561,(R (R (R Z5028 u14 14) u78 78) u127 127),Z561,Z561⟩,⟨Z1558,Z5970,Z1558,Z1558⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z7527 u28 28) u92 92),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R Z5302 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z6272,Z1793,Z1793⟩,(R u121 Z2949 121),Z4240⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4824 u93 93),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1104,(R (R Z5520 u93 93) u127 127),Z1104,Z1104⟩,⟨Z2213,Z6600,Z2213,Z2213⟩,Z3341⟩,⟨⟨(R u65 Z427 65),(R (R Z4953 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5706 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2535 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨(R Z596 u92 92),(R (R Z5044 u14 14) u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6004,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2771,Z7605,Z2771,Z2771⟩,Z3880⟩,⟨⟨Z882,(R Z5326 u127 127),Z882,Z882⟩,⟨Z1846,Z6352,Z1846,Z1846⟩,(R u126 (R u121 Z2996 121) 126),(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4648 u45 45) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5416 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1903 102),Z6424,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3071⟩,⟨⟨(R u102 Z289 102),(R Z4884 u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1143 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,(R (R Z6769 u28 28) u92 92),Z2251,Z2251⟩,Z3427⟩,⟨⟨Z512,(R (R (R Z4977 u14 14) u78 78) u93 93),Z512,Z512⟩,⟨Z1341,(R (R Z5827 u45 45) u127 127),Z1341,Z1341⟩,⟨Z2625,(R (R Z7248 u28 28) u92 92),Z2625,Z2625⟩,Z3713⟩,⟨⟨(R u71 Z736 71),Z5210,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z6114,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2840,Z7708,Z2840,Z2840⟩,(R (R (R Z4067 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4742 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5449,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z6496 u28 28) u92 92),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4921 u14 14) u78 78),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1182,Z5644,Z1182,Z1182⟩,⟨(R Z2292 u106 106),(R (R Z6842 u28 28) u92 92),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3503⟩,⟨⟨Z543,(R (R Z4997 u14 14) u78 78),Z543,Z543⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5852 u48 48) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2693 116),(R (R Z7445 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3803⟩,⟨⟨Z791,Z5244,Z791,Z791⟩,⟨(R u42 Z1732 42),Z6200,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7769,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R (R Z4111 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4794,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z5500,Z1072,Z1072⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z6544 u28 28) u92 92),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3318⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4939 u14 14) u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1225 84),(R Z5689 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u111 Z2487 111),Z6983,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3566⟩,⟨⟨Z574,(R (R (R Z5032 u14 14) u45 45) u78 78),Z574,Z574⟩,⟨Z1574,Z5978,Z1574,Z1574⟩,⟨(R (R Z2740 u54 54) u61 61),Z7538,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R u1 Z830 1),Z5307,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1814 u103 103),Z6304,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2954 121),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4832,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1110,(R Z5530 u93 93),Z1110,Z1110⟩,⟨(R u111 Z2220 111),Z6614,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z4959 u14 14) u48 48) u78 78),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5797 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2544 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3619⟩,⟨⟨(R Z620 u14 14),(R (R Z5048 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1635,Z6016,Z1635,Z1635⟩,⟨(R u126 Z2807 126),Z7634,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3884⟩,⟨⟨(R u84 Z892 84),(R Z5337 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1851 104),(R (R Z6362 u28 28) u92 92),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z3020 57),Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5351 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 Z1860 116),Z6376,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4842 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R (R (R Z5565 u45 45) u93 93) u127 127),Z1124,Z1124⟩,⟨(R u111 Z2226 111),Z6640,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3375⟩,⟨⟨Z480,(R (R Z4964 u14 14) u78 78),Z480,Z480⟩,⟨(R (R Z1312 u28 28) u58 58),Z5809,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2556,Z7144,Z2556,Z2556⟩,Z3647⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5053 u14 14) u78 78) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1655 u92 92),Z6046,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7652,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4690 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z5429 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6452,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z316 7),Z4889,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5619,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,Z6810,Z2262,Z2262⟩,Z3445⟩,⟨⟨Z519,(R (R (R Z4984 u14 14) u48 48) u78 78),Z519,Z519⟩,⟨(R Z1365 u28 28),(R Z5833 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2637 u52 52),(R (R Z7256 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3763⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5220,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1700 65),(R (R Z6132 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2864,(R (R Z7734 u28 28) u92 92),Z2864,Z2864⟩,(R (R (R Z4092 u14 14) u45 45) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4747 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5475,Z1023,Z1023⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6506,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4928 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1204 u20 20),(R Z5652 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2346 u110 110),Z6852,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3522⟩,⟨⟨Z548,(R (R (R Z5021 u14 14) u45 45) u78 78),Z548,Z548⟩,⟨(R u126 Z1541 126),(R Z5868 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7464,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3823⟩,⟨⟨Z804,(R Z5257 u127 127),Z804,Z804⟩,⟨Z1771,Z6236,Z1771,Z1771⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7793,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4807,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5509 u93 93),Z1077,Z1077⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6568 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3325⟩,⟨⟨(R u1 Z396 1),(R (R Z4946 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1239 57),Z5699,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2507,(R (R Z6997 u28 28) u92 92),Z2507,Z2507⟩,Z3579⟩,⟨⟨Z583,(R (R (R Z5037 u14 14) u48 48) u78 78),Z583,Z583⟩,⟨(R (R Z1602 u93 93) u127 127),Z5988,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2757,(R (R Z7590 u28 28) u92 92),Z2757,Z2757⟩,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5313 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6316,Z1822,Z1822⟩,(R u121 Z2959 121),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4604,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,Z5384,Z910,Z910⟩,⟨(R u116 Z1864 116),Z6400,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4870,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5577 u93 93),Z1128,Z1128⟩,⟨(R u111 Z2234 111),Z6672,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3384⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4970 u14 14) u78 78) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1322,(R Z5815 u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7179,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u7 Z707 7),Z5193,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z6062 u28 28) u92 92),Z1659,Z1659⟩,⟨Z2828,(R (R Z7690 u28 28) u92 92),Z2828,Z2828⟩,Z4028⟩⟩,⟨⟨⟨Z35,(R Z4732 u127 127),Z35,Z35⟩,⟨Z969,(R Z5435 u45 45),Z969,Z969⟩,⟨(R (R u102 Z1975 102) u110 110),Z6464,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z320 71),Z4895,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5628 u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2278,(R (R Z6829 u28 28) u92 92),Z2278,Z2278⟩,Z3471⟩,⟨⟨Z525,(R (R Z4988 u14 14) u78 78),Z525,Z525⟩,⟨(R Z1388 u92 92),(R (R Z5842 u48 48) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u116 Z2644 116),Z7298,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3780⟩,⟨⟨Z758,(R Z5226 u93 93),Z758,Z758⟩,⟨Z1706,Z6180,Z1706,Z1706⟩,⟨(R (R Z2875 u103 103) u127 127),(R (R Z7742 u28 28) u92 92),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4772,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R Z5480 u127 127),Z1047,Z1047⟩,⟨(R u57 Z2099 57),Z6520,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z362 71),(R (R Z4932 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z5675,Z1212,Z1212⟩,⟨(R u111 Z2440 111),(R (R Z6936 u28 28) u92 92),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3545⟩,⟨⟨Z555,(R (R Z5025 u14 14) u78 78),Z555,Z555⟩,⟨Z1554,Z5954,Z1554,Z1554⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7513,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3829⟩,⟨⟨(R Z808 u78 78),(R (R Z5291 u45 45) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1788,Z6252,Z1788,Z1788⟩,(R u57 Z2946 57),(R (R (R Z4120 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4813 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5517 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2198,Z6580,Z2198,Z2198⟩,Z3335⟩,⟨⟨(R u65 Z421 65),(R (R Z4950 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5703,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),Z7008,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3594⟩,⟨⟨(R Z593 u92 92),(R (R (R (R Z5041 u14 14) u48 48) u78 78) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1606,Z5996,Z1606,Z1606⟩,⟨Z2767,Z7597,Z2767,Z2767⟩,Z3866⟩,⟨⟨Z869,(R Z5319 u45 45),Z869,Z869⟩,⟨(R (R Z1843 u40 40) u52 52),Z6328,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R u121 Z2963 121),(R (R Z4392 u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4634 u45 45),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5405,Z935,Z935⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z6412 u28 28) u92 92),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z268 u14 14),Z4874,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5582 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u42 Z2245 42),(R (R Z6738 u28 28) u92 92),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3422⟩,⟨⟨Z497,(R (R (R Z4974 u14 14) u78 78) u93 93),Z497,Z497⟩,⟨(R Z1338 u92 92),(R (R (R Z5822 u45 45) u48 48) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u116 Z2602 116),(R (R Z7228 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3670⟩,⟨⟨(R u7 Z719 7),(R Z5207 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6076,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2837,Z7701,Z2837,Z2837⟩,(R (R Z4059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4737 u14 14) u78 78) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5440,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6480,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z327 71),(R Z4900 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z5638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2289 u106 106),(R (R Z6839 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3498⟩,⟨⟨Z538,(R (R (R Z4994 u14 14) u45 45) u78 78),Z538,Z538⟩,⟨(R Z1392 u92 92),(R Z5847 u48 48),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u116 Z2649 116),Z7362,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3787⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5234 u93 93) u127 127),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u42 Z1720 42),Z6192,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z7753 u28 28) u92 92),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4781,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R Z5490 u48 48),Z1056,Z1056⟩,⟨(R u121 Z2126 121),(R (R Z6536 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4936 u14 14) u78 78) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),(R Z5679 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u111 (R Z2452 u103 103) 111) u127 127),(R (R Z6972 u28 28) u92 92),(R (R u111 (R Z2452 u103 103) 111) u127 127),(R (R u111 (R Z2452 u103 103) 111) u127 127)⟩,Z3550⟩,⟨⟨Z564,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),Z564,Z564⟩,⟨Z1559,Z5972,Z1559,Z1559⟩,⟨(R u116 Z2713 116),(R (R Z7530 u28 28) u92 92),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3835⟩,⟨⟨(R u1 Z817 1),Z5303,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z6292,Z1799,Z1799⟩,(R u121 Z2951 121),Z4241⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4825 u93 93) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R (R Z5524 u45 45) u93 93),Z1105,Z1105⟩,⟨(R Z2215 u47 47),Z6602,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3351⟩,⟨⟨(R u65 Z428 65),(R (R Z4954 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5707 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2538 121),Z7078,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R Z597 u92 92),(R (R Z5045 u14 14) u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6006,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 Z2800 126),Z7608,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3881⟩,⟨⟨Z884,(R Z5327 u93 93),Z884,Z884⟩,⟨(R u116 Z1847 116),Z6356,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4654 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5419 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1905 102),Z6428,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u102 Z292 102),(R Z4885 u48 48),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),Z5589,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R (R Z6783 u28 28) u92 92),Z2252,Z2252⟩,Z3428⟩,⟨⟨Z514,(R (R (R (R Z4978 u14 14) u78 78) u93 93) u127 127),Z514,Z514⟩,⟨Z1355,(R Z5828 u45 45),Z1355,Z1355⟩,⟨Z2626,(R (R Z7249 u28 28) u92 92),Z2626,Z2626⟩,Z3716⟩,⟨⟨(R u71 Z739 71),Z5213,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z6118,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2843,Z7714,Z2843,Z2843⟩,(R (R (R Z4068 u14 14) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4743 u14 14) u45 45) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5450,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6498,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u126 Z3208 126)⟩,⟨⟨Z334,(R (R Z4922 u14 14) u78 78),Z334,Z334⟩,⟨Z1191,(R Z5646 u127 127),Z1191,Z1191⟩,⟨Z2293,(R (R Z6844 u28 28) u92 92),Z2293,Z2293⟩,Z3505⟩,⟨⟨Z544,(R (R Z4998 u14 14) u78 78),Z544,Z544⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5856 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2695 116),(R (R Z7446 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3805⟩,⟨⟨Z794,(R Z5246 u127 127),Z794,Z794⟩,⟨(R u102 Z1744 102),Z6208,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 Z2911 116),Z7772,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4112 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4796,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u93 93),(R Z5502 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6546 u28 28) u92 92),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4940 u14 14) u78 78),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1226 84),(R Z5691 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u111 (R u104 Z2488 104) 111),Z6988,(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,Z3568⟩,⟨⟨Z576,(R (R (R Z5033 u14 14) u45 45) u78 78),Z576,Z576⟩,⟨Z1584,Z5980,Z1584,Z1584⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7568 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3854⟩,⟨⟨(R u65 Z843 65),(R Z5309 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z6306,Z1815,Z1815⟩,(R u121 Z2955 121),(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4833,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1114,(R (R Z5531 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u111 Z2222 111),Z6616,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3357⟩,⟨⟨(R u42 Z450 42),(R (R Z4960 u14 14) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1282 u93 93),(R Z5798 u48 48),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2547 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5049 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1640,Z6026,Z1640,Z1640⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7639,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3885⟩,⟨⟨Z899,(R (R Z5339 u93 93) u127 127),Z899,Z899⟩,⟨(R u116 Z1854 116),Z6366,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z3021 57),Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4502,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5354,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6378,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4847,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R Z5568 u48 48) u93 93),Z1125,Z1125⟩,⟨(R u111 Z2228 111),Z6652,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3376⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4965 u14 14) u78 78) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5810 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2560,Z7154,Z2560,Z2560⟩,Z3649⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5054 u14 14) u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1656,Z6052,Z1656,Z1656⟩,⟨Z2825,Z7659,Z2825,Z2825⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z5430 u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1957 102),(R (R Z6454 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z317 7),Z4890,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5620,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2274,Z6811,Z2274,Z2274⟩,Z3446⟩,⟨⟨Z520,(R (R Z4985 u14 14) u78 78),Z520,Z520⟩,⟨Z1379,(R (R Z5834 u45 45) u127 127),Z1379,Z1379⟩,⟨(R Z2638 u52 52),Z7261,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3775⟩,⟨⟨(R u71 Z748 71),(R Z5221 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z6168,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2872 u103 103) u127 127),(R (R Z7737 u28 28) u92 92),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4748 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,Z5476,Z1032,Z1032⟩,⟨Z2083,Z6508,Z2083,Z2083⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4929 u14 14) u45 45) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5672 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u111 Z2428 111),Z6855,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3524⟩,⟨⟨Z550,(R (R (R Z5022 u14 14) u48 48) u78 78),Z550,Z550⟩,⟨(R u126 Z1544 126),Z5869,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2703 116),Z7470,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3826⟩,⟨⟨(R Z805 u78 78),Z5283,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1773,Z6240,Z1773,Z1773⟩,⟨(R u57 Z2939 57),Z7799,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4117 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5513 u45 45) u93 93),Z1079,Z1079⟩,⟨(R (R u42 Z2160 42) u58 58),Z6570,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R (R Z4947 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5700,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2509 57),(R (R Z7000 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨Z585,(R (R (R Z5038 u14 14) u48 48) u78 78),Z585,Z585⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5990 u28 28) u92 92),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2758,(R (R Z7591 u28 28) u92 92),Z2758,Z2758⟩,Z3862⟩,⟨⟨(R u65 Z856 65),Z5314,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z6318,Z1827,Z1827⟩,(R u121 Z2960 121),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4618 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,Z5387,Z915,Z915⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4871,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5578 u93 93),Z1129,Z1129⟩,⟨Z2239,Z6698,Z2239,Z2239⟩,Z3385⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R (R Z4971 u14 14) u45 45) u78 78) u93 93),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1331,(R Z5816 u127 127),Z1331,Z1331⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7192 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R u7 Z710 7),(R Z5194 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z6064 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2830,(R (R Z7693 u28 28) u92 92),Z2830,Z2830⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5437,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),Z6468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z321 71),Z4896,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5629 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2285,Z6831,Z2285,Z2285⟩,Z3472⟩,⟨⟨Z529,(R (R Z4989 u14 14) u78 78),Z529,Z529⟩,⟨(R Z1389 u92 92),(R Z5843 u48 48),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u116 Z2645 116),(R (R Z7322 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3783⟩,⟨⟨Z764,(R Z5230 u93 93),Z764,Z764⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R (R Z2876 u103 103) u127 127),(R (R Z7744 u28 28) u92 92),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R (R Z4101 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5484 u45 45),Z1049,Z1049⟩,⟨(R u121 Z2121 121),Z6530,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4933 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),Z5676,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R u111 (R Z2448 u103 103) 111) u127 127),Z6950,(R (R u111 (R Z2448 u103 103) 111) u127 127),(R (R u111 (R Z2448 u103 103) 111) u127 127)⟩,Z3546⟩,⟨⟨Z557,(R (R Z5026 u14 14) u78 78),Z557,Z557⟩,⟨Z1555,Z5956,Z1555,Z1555⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7518,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3830⟩,⟨⟨(R Z810 u78 78),(R Z5292 u48 48),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1790,(R (R Z6256 u28 28) u92 92),Z1790,Z1790⟩,(R u57 Z2947 57),Z4208⟩⟩,⟨⟨⟨Z163,(R Z4817 u93 93),Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5518 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2210 u47 47),Z6588,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4951 u14 14) u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R Z5704 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2524 57),(R (R Z7043 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3596⟩,⟨⟨Z594,(R (R Z5042 u14 14) u78 78),Z594,Z594⟩,⟨Z1614,Z5998,Z1614,Z1614⟩,⟨Z2769,Z7601,Z2769,Z2769⟩,Z3868⟩,⟨⟨Z873,Z5321,Z873,Z873⟩,⟨(R (R Z1844 u40 40) u52 52),Z6336,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u121 Z2964 121),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4636 u45 45),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5409,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u45 45),Z6416,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4875 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),(R (R Z5583 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u42 Z2246 42),Z6749,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3424⟩,⟨⟨Z500,(R (R (R Z4975 u14 14) u78 78) u93 93),Z500,Z500⟩,⟨Z1339,(R Z5824 u45 45),Z1339,Z1339⟩,⟨Z2611,(R (R Z7238 u28 28) u92 92),Z2611,Z2611⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R Z5208 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),Z6086,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2838,Z7704,Z2838,Z2838⟩,(R (R Z4060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4738 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5441,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6492,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z328 71),Z4901,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R Z5642 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2290 u106 106),(R (R Z6840 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3500⟩,⟨⟨Z540,(R (R (R Z4995 u14 14) u48 48) u78 78),Z540,Z540⟩,⟨Z1393,(R (R Z5849 u48 48) u127 127),Z1393,Z1393⟩,⟨Z2658,(R (R Z7413 u28 28) u92 92),Z2658,Z2658⟩,Z3789⟩,⟨⟨(R Z783 u48 48),Z5235,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u42 Z1726 42),(R (R Z6194 u28 28) u92 92),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7755 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4105 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z4782,Z87,Z87⟩,⟨Z1062,Z5494,Z1062,Z1062⟩,⟨(R u121 Z2128 121),(R (R Z6538 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4937 u14 14) u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1221 84),(R Z5684 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u111 (R Z2453 u103 103) 111) u127 127),Z6978,(R (R u111 (R Z2453 u103 103) 111) u127 127),(R (R u111 (R Z2453 u103 103) 111) u127 127)⟩,Z3563⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5030 u14 14) u45 45) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1560,Z5974,Z1560,Z1560⟩,⟨Z2719,Z7531,Z2719,Z2719⟩,Z3837⟩,⟨⟨(R u1 Z823 1),Z5304,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z6294,Z1805,Z1805⟩,(R u121 Z2952 121),Z4244⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4826,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R Z5527 u93 93),Z1107,Z1107⟩,⟨Z2217,Z6604,Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u65 Z430 65),(R (R Z4957 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z5795 u45 45) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2541 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5046 u14 14) u78 78) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6008,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2803 126),Z7614,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3882⟩,⟨⟨(R Z887 u20 20),(R Z5328 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1849 104),Z6358,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3018,(R (R Z4419 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4668 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5423 u45 45) u93 93),Z943,Z943⟩,⟨Z1914,Z6434,Z1914,Z1914⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z4886 u48 48),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),Z5593,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2256 42),Z6789,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3430⟩,⟨⟨Z515,(R (R Z4979 u14 14) u78 78),Z515,Z515⟩,⟨Z1358,(R Z5829 u45 45),Z1358,Z1358⟩,⟨Z2632,(R (R Z7250 u28 28) u92 92),Z2632,Z2632⟩,Z3719⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5217,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1694 65),Z6126,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2848,Z7719,Z2848,Z2848⟩,(R (R Z4070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4744 u14 14) u48 48) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5451,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6500,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z5647,Z1197,Z1197⟩,⟨(R Z2294 u106 106),(R (R Z6847 u28 28) u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3517⟩,⟨⟨Z545,(R (R Z4999 u14 14) u78 78),Z545,Z545⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5859 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7449 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3806⟩,⟨⟨Z801,Z5253,Z801,Z801⟩,⟨(R u102 Z1757 102),Z6212,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u104 Z2914 104),Z7775,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R (R Z4113 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4799 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u93 93),(R Z5505 u127 127),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6548 u28 28) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3320⟩,⟨⟨Z387,(R (R Z4943 u14 14) u78 78),Z387,Z387⟩,⟨(R u84 Z1227 84),(R (R Z5692 u48 48) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u111 (R u104 Z2489 104) 111),(R (R Z6992 u28 28) u92 92),(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,Z3570⟩,⟨⟨Z577,(R (R (R Z5034 u14 14) u45 45) u78 78),Z577,Z577⟩,⟨Z1585,Z5982,Z1585,Z1585⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7578 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3858⟩,⟨⟨(R u65 Z845 65),Z5310,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u103 103),Z6308,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u121 Z2956 121),(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4836,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1116,(R (R Z5558 u93 93) u127 127),Z1116,Z1116⟩,⟨Z2223,Z6626,Z2223,Z2223⟩,Z3359⟩,⟨⟨(R u42 Z456 42),(R (R Z4961 u14 14) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1288,(R Z5800 u48 48),Z1288,Z1288⟩,⟨(R u121 Z2548 121),(R (R Z7130 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5050 u14 14) u78 78) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1642,Z6028,Z1642,Z1642⟩,⟨(R u126 Z2813 126),(R (R Z7644 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3886⟩,⟨⟨(R u84 Z901 84),Z5340,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6368,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u57 Z3022 57),Z4492⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27978 ok27978)
