import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 1116976278928293912) (lf 12013838499) (lf 12013838499)) (node (lf 7047159879) (lf 981890278997311552) (lf 7047159879) (lf 7047159879)) (node (lf 13355938164155175485482) (lf 1130531062570352702) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1400971) (lf 98959939239947) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 7084369478396991160372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 116556689129556) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8560262102494514708488) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 954868683447631936) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 1035926877456089140) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 1130534357481406472) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 91270471270436) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 9150359763266782461976) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 105560230330426) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 1130514567882424352) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 14898937926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 83566776221703) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 819749697295401004) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1035933475868033088) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 138004682096720) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 1026919677798285323) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1035926877187293236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 9150612004428334268512) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 855760900383555596) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 112159515033676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 1035927976698921014) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 1130534357749841932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 7822239225953552613400) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 116555346772026) (lf 4362592289) (lf 4362592289)) (node (lf 9003074085041039229092) (lf 16845684774) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359067) (lf 882809985938522174) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 1116976279800709144) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8412580083304722071596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 1008918473831350348) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 87970057289736) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842271574581133446) (lf 864791188308672523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 8043699249423435006004) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 9150666049822886068324) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 8560009908611962896406) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 1117012563684425818) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 1130500273559961622) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 11409080362) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 8043645190834743672856) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1035953265466703930) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1130525563669954602) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 972885277557702724) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 981879282806915083) (lf 581639) (lf 581639)) (node (lf 15637733513) (lf 9150593961442522431532) (lf 15637733513) (lf 15637733513)) (node (lf 990904631520952460) (lf 8412697198885266473044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811091) (lf 122054918258696) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 125351036928011) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8412697181293080428596) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 1130488177992351752) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3219847) (lf 104463939911706) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394327) (lf 126450951569419) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653868811560468630) (lf 1026920777712959542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315872) (lf 1130500273828397082) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 7231979457584931782704) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910169) (lf 954846691000483864) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840311429) (lf 8043699256020504772672) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789404901) (lf 2056262) (lf 132506789404901) (lf 132506789404901)) (lf 3408241)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 7527082324569524437036) (lf 15235080355) (lf 15235080355)) (node (lf 7047094341) (lf 8486511185782886891584) (lf 7047094341) (lf 7047094341)) (node (lf 15906676941) (lf 16844980294) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797105876965343236) (lf 918833285130780679) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 783720904639398026) (lf 8412535051706494795828) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7583965263) (lf 8855446081551400173658) (lf 7583965263) (lf 7583965263)) (node (lf 2040053) (lf 93467883945996) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190675) (lf 1026926274868150283) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 1080962874132480052) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 1130493675819008012) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 104464611000356) (lf 3326221) (lf 3326221))) (node (node (lf 10805797013) (lf 7084360455804573614104) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672799) (lf 954875276826345530) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 1130496975964553252) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 118760812511306) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 918817891967762439) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 954857684640153644) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 1116998269160849472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324271) (lf 1103512766159634536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302673) (lf 98965107064884) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 98964502691892) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1080987063388291168) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 87970862596116) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 1117004867103031372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 100064014319670) (lf 12282388627) (lf 12282388627)) (node (lf 9224362949183415074970) (lf 1130500273425743892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 11140726822) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 918817891968040984) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1008926169741606970) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 137999850012710) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 972881979022819390) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 810742500255236140) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 9150449846254446313516) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 8855464088253328293964) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792259289136) (lf 90169080578056) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288473613) (lf 1026920777309929483) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 918833287144243252) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1117019159479009382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007261) (lf 107762206408726) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 1080987064931844192) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 8486457137089800208438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321435) (lf 1130511268676403222) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 7231979454286396899370) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 864774698452910104) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 125352782102586) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 16845766704) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 1044942872669454404) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 1026915279751708683) (lf 1122313) (lf 1122313)) (node (lf 15637815433) (lf 8855464070661142249516) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472097415308) (lf 9150593983432754987092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023669) (lf 855758701360300040) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 9060565050) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 981883683269722164) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1130496974085505032) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 118757591285786) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 131948912394251) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1130514567479771162) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522871) (lf 12751339582) (lf 3522871) (lf 3522871))) (node (node (lf 12953329809) (lf 8412724187497681911832) (lf 12953329809) (lf 12953329809)) (node (lf 1026932878448541828) (lf 8855355995265201438784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 16443441240) (lf 16175145191) (lf 16175145191)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 83571943604235) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 8412526040109193527340) (lf 1351717) (lf 1351717)) (node (lf 7046995977) (lf 1008911878103760960) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 138004682096710) (lf 1957999) (lf 1957999))) (node (node (lf 13758505101) (lf 954862082686615563) (lf 13758505101) (lf 13758505101)) (node (lf 95668988559498) (lf 9150404814656219037748) (lf 95668988559498) (lf 95668988559498)) (node (lf 7584096337) (lf 1035947768177016922) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 7969786150348663422988) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 105562445267008) (lf 12147957909) (lf 12147957909)) (node (lf 12953460881) (lf 1080962875072053300) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554264) (lf 16442818572) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260687) (lf 118758262374436) (lf 3260687) (lf 3260687))) (node (node (lf 10805747853) (lf 8412526029114077249560) (lf 10805747853) (lf 10805747853)) (node (lf 864796144030826654) (lf 1035940071326974010) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727339044) (lf 1130507971080994852) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490125) (lf 15972810832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 1008889885857349643) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 1035922479140782124) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 8855392030659290234956) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 666607517010395144) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433739) (lf 1080962875944468532) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 8265006135112823734324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1080987064327864416) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 104463537258516) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856606773254) (lf 1117009265149542484) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557072917) (lf 8412580088802280210486) (lf 3557072917) (lf 3557072917)) (node (lf 1810651) (lf 1130525562193559572) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 130853024677926) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 1026904284635545624) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 1117012562409111610) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808136231) (lf 1130500274902138922) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 8560199081786545356862) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 94567328596012) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 8265096202707324796972) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920055308) (lf 8855473095452583051340) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990184) (lf 93467615510536) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5435957257) (lf 112155286781963) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 1117019159881777254) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 127553416003606) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233365) (lf 123154363039840) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 8486484158687564480566) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 1130522263792844822) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 972870983906541610) (lf 3162411) (lf 3162411))) (node (node (lf 53328528744465) (lf 7822338305145354944536) (lf 53328528744465) (lf 53328528744465)) (node (lf 5167947781) (lf 126452293746746) (lf 5167947781) (lf 5167947781)) (node (lf 7047274597) (lf 1130525564072607792) (lf 7047274597) (lf 7047274597)) (node (lf 3391851) (lf 127550328799302) (lf 3391851) (lf 3391851)))) (node (node (node (lf 684626317392527492) (lf 94565113888779) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127554490237064) (lf 9150620983040286703660) (lf 127554490237064) (lf 127554490237064)) (node (lf 6376005711) (lf 9150611997831264501844) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7969876220142187741192) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 131950724382778) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 8855446060660679245876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120901717) (lf 1130507969201946632) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 107762877497376) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711134356) (lf 131949851967499) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 483373) (lf 100064014712886) (lf 483373) (lf 483373)) (node (lf 123709958095008) (lf 1130534358689366042) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440961) (lf 13153910852) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454609) (lf 1026904285038542872) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 8486457142587358347328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 16846225512) (lf 16712016101) (lf 16712016101)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 774702701744422919) (lf 1597573) (lf 1597573)) (node (lf 10773348927598900822020) (lf 9150395803058917769260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159817) (lf 9150611986836148224064) (lf 7047159817) (lf 7047159817)) (node (lf 62129856929839) (lf 134704670638160) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7527046280383705464964) (lf 1008905279020367879) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 954862082686664756) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 119855224012890) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800679) (lf 111060070252556) (lf 8523800679) (lf 8523800679))) (node (node (lf 12147925125) (lf 1026932871938015243) (lf 12147925125) (lf 12147925125)) (node (lf 8855301943827497320592) (lf 954863182198292534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224209946) (lf 1130514566540247052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 1044925280483409956) (lf 3195157) (lf 3195157))) (node (node (lf 120957017735316) (lf 9150395792063801491480) (lf 120957017735316) (lf 120957017735316)) (node (lf 864796144030826654) (lf 112158642372666) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 1130534359360454692) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 127558247841886) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1035911486239457304) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 94566456180780) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300426) (lf 981896876067078220) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080995317645164718) (lf 675614715594063880) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 98964502642699) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 8855301945472603127860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531270608053633044) (lf 1035953267077333092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437736) (lf 1044916484390305812) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282175639) (lf 1008926169741606923) (lf 12282175639) (lf 12282175639)) (node (lf 134152566751380) (lf 9150449851752004452406) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832804045) (lf 1130491477466808342) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 1044926379995037734) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 1116976278525132824) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 123152416636986) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 138000118366250) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473761) (lf 1071961172301447230) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 8486484153190006341676) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 1117004865827848268) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506990739632) (lf 9127378952) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 9731940489) (lf 119852807700491) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 8855392017465150701620) (lf 12819243183) (lf 12819243183)) (node (lf 14967054487) (lf 1117024657439916144) (lf 14967054487) (lf 14967054487)) (node (lf 1720444884026638398) (lf 972859988790263830) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88520954929301) (lf 1080989264223535204) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161190) (lf 1008906379203444790) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 1130491477735243802) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 11811733552) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972919787536) (lf 9150503878454858579992) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 1117024657037197370) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 16443228222) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162479) (lf 999910174259544138) (lf 3162479) (lf 3162479)))) (node (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 9150666019036560490540) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1044909887320539144) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 8456192011) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1026919678201331764) (lf 11879702701) (lf 11879702701)) (node (lf 6510288921) (lf 137997836746760) (lf 6510288921) (lf 6510288921)) (node (lf 3211529) (lf 127554087092256) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 7822194189957278826520) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 981890277923356730) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1130500274231050272) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 127556503011396) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 9150620972045170425880) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 954868682575216704) (lf 4765294601) (lf 4765294601)) (node (lf 1630363545429098570) (lf 1130514569895690302) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473785))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 6715425585324827770924) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 8855419045659984740416) (lf 5973270537) (lf 5973270537)) (node (lf 16175177957) (lf 1130534361105285182) (lf 16175177957) (lf 16175177957))) (node (node (lf 1663115) (lf 98965375107124) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 7527091336166825705524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1080980467258097748) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8781695088973470040072) (lf 1859763) (lf 1859763))) (node (node (lf 10182836929063844724740) (lf 1008911878707740736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132504104607919) (lf 8855473082258443518004) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368537) (lf 1130485979237498892) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 93469494558756) (lf 3244301) (lf 3244301))) (node (node (lf 14698143899) (lf 774702707247513624) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705583) (lf 1080969471201902650) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 137999447359520) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 15570108486) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 83566776221707) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 819749698637578284) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 1080969471202246720) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1103509466550960216) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 1026919680415924276) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288702989) (lf 98963160514612) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 1026943868799320160) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 82473304375316) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 1080976069815566412) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 100062672142390) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675210) (lf 1130491477332590612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 107763280150566) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1080980466318344250) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003056068993060733092) (lf 1130507971215212582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391835) (lf 8560172060188781084734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 83571339624455) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8486367059599694495788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 720650711867850760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 954863185889493046) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 1080989263351119972) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056429) (lf 90170020102166) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768341) (lf 1026943869403299936) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 918834386655871030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 16442900502) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309861) (lf 11409162282) (lf 3309861) (lf 3309861))) (node (node (lf 14966579355) (lf 8265006119719660945432) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 125351439925306) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999206) (lf 1130531061228175402) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391845) (lf 1044942872669372484) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 981879286095626284) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 1008900882987483180) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 8412724220483030745172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 127552476479496) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 125353654517818) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 981883681927544884) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 1130491476527284232) (lf 135254427451542) (lf 135254427451542)) (node (lf 3227907) (lf 10335338522) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507017) (lf 1080990361923141643) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341803) (lf 8855464076158700388406) (lf 4228341803) (lf 4228341803)) (node (lf 12986944728738332016672) (lf 16845586458) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473717) (lf 855780691592855600) (lf 3473717) (lf 3473717))) (node (node (lf 10805780625) (lf 8855392002071987912728) (lf 10805780625) (lf 10805780625)) (node (lf 125908377182341) (lf 8412634137495366893632) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 16845979722) (lf 136904835916005) (lf 136904835916005)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 7822230229749414133804) (lf 12013887651) (lf 12013887651)) (node (lf 5436383241) (lf 1008911876761583680) (lf 5436383241) (lf 5436383241)) (node (lf 15906676909) (lf 138003608223814) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 918833285130780683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 8486322028001467220020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 1008926171754922074) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 765688907164893196) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 1026926277485690944) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 1116991671688314932) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1130494775330652172) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 107763145932836) (lf 3162383) (lf 3162383))) (node (node (lf 10805797005) (lf 7527082313574408159256) (lf 10805797005) (lf 10805797005)) (node (lf 96111964126363120197550110) (lf 981896874993221690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1035953273856082082) (lf 1130500274499485732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375437) (lf 14496235600) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 918817895927611416) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 981879282807029804) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 1130534363923857512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 98963160465419) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 7527136372163099492404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1117015860944126048) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 720657309608706068) (lf 2039929) (lf 2039929))) (node (node (lf 10256524826167014998022) (lf 1008922873824018516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 819754100241744018) (lf 7527136373262611120182) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305051) (lf 16442884116) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 118758396592166) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 954846689523875864) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 1026940568519524410) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029942616135) (lf 1130525563401519142) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211615) (lf 999903577189695550) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000375941) (lf 819749699509993516) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 864785694911365164) (lf 15503515811) (lf 15503515811)) (node (lf 12248998395249496195084) (lf 9150611993433217990732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107241) (lf 91268592222216) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 105557411708939) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8855355988668131672116) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 126452293779558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 10066903062) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233367) (lf 1117015861950873696) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 954863183674900534) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195727) (lf 137998776188950) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 855777393057972266) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 8855301930079440338968) (lf 1318945) (lf 1318945)) (node (lf 6778560579) (lf 126450951569466) (lf 6778560579) (lf 6778560579)) (node (lf 1908841) (lf 1130507971886301232) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 111056043720774) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9739988966106397196292) (lf 1026915282369413164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 9150611975841031946284) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1008922873220038740) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 7969849198544423469064) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 7114014731) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 8412724202890844700724) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288981) (lf 1130500272620437512) (lf 6510288981) (lf 6510288981)) (node (lf 3318163) (lf 7969903251635556663322) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 136348770959466) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584834533905444192282) (lf 9150620988537844842550) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890961569) (lf 137999044706330) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 118760007204926) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 8855446045267516456984) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 918839885556187200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 16846094424) (lf 16712016103) (lf 16712016103)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 8486313016404165951532) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159889) (lf 8486529200181396406336) (lf 7047159889) (lf 7047159889)) (node (lf 62129856929895) (lf 138002265931850) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11610988677) (lf 954862086377865268) (lf 11610988677) (lf 11610988677)) (node (lf 1417261) (lf 819754096684089396) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 8855473103149164445786) (lf 6510223377) (lf 6510223377)) (node (lf 8523817079) (lf 104463000387596) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295441557) (lf 1116998270033264704) (lf 14295441557) (lf 14295441557)) (node (lf 16174817457) (lf 1116991672091082804) (lf 16174817457) (lf 16174817457)) (node (lf 1794139) (lf 16845471756) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 127554355527716) (lf 3293455) (lf 3293455))) (node (node (lf 14832378005) (lf 8486313005409049673752) (lf 14832378005) (lf 14832378005)) (node (lf 105565935550638) (lf 112157300195386) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603336999258325028) (lf 137999715713060) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178833) (lf 122060286967896) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 1008889888743620632) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 94565114003500) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 8559955857719852957704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695883) (lf 1116991671687872523) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 8412580087702768582708) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369477) (lf 1117015861346893920) (lf 48933972369477) (lf 48933972369477)) (node (lf 206716307046488) (lf 9932685332) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 100615582834835) (lf 116556688949255) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 8486367065097252634678) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 1103509461987557396) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 7231979452087373643814) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 1035911484024504344) (lf 6375596055) (lf 6375596055)) (node (lf 12953452704) (lf 119855223881786) (lf 12953452704) (lf 12953452704)) (node (lf 65427854647335) (lf 16845717546) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375457) (lf 972881979022901310) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 864785690750451719) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8855392013067104190508) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 9150621000632472748108) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085498367919587504) (lf 96766150443016) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288604689) (lf 112159514787898) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 8412670159695316156468) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 1117024657037197418) (lf 14967054547) (lf 14967054547)) (node (lf 1720444884563640414) (lf 882787995034877974) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945329673) (lf 1035953265466703883) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 981884782781349942) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070927) (lf 1130525562327777302) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 7969903260431649685546) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 8265060162915189489688) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778691653) (lf 131948912394298) (lf 6778691653) (lf 6778691653)) (node (lf 66528037642343) (lf 1103509463866605616) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 999917870841004102) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 1138699) (lf 1138699)) (node (lf 127555161342088) (lf 1035922480751755308) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449747535) (lf 1026937271729553492) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 8560172030501967134728) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 136347495383051) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 9150593965840568942644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5973385241) (lf 1130511267736879112) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 10737991712) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134344) (lf 6641602569237720039448) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 532533) (lf 1116992771602710582) (lf 532533) (lf 532533)) (node (lf 123709958062240) (lf 1130493677161185312) (lf 123709958062240) (lf 123709958062240)) (node (lf 3547567) (lf 111063828348996) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624741008) (lf 8855464059666025971736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436399685) (lf 954868681233039424) (lf 5436399685) (lf 5436399685)) (node (lf 16712081641) (lf 16443621486) (lf 16712081641) (lf 16712081641)) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 774702701744422923) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 810742499382820908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532535098593296452) (lf 1026926276613275712) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 69826572574823) (lf 138003608223824) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139275) (lf 1008905279020367883) (lf 139275) (lf 139275)) (node (lf 3020251173) (lf 981883680853540916) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 1080983765792981082) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 9395896332) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 1026932874555457612) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 981884780365168694) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 137998105182220) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 8560262117887677497380) (lf 3227925) (lf 3227925))) (node (node (lf 120957017735308) (lf 810731504266543128) (lf 120957017735308) (lf 120957017735308)) (node (lf 105015575691422) (lf 1008922871206674490) (lf 105015575691422) (lf 105015575691422)) (node (lf 130307766132933) (lf 1130496976098770982) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424597) (lf 130857453863016) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 1035911484024225803) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 7527136367765052981292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981896882577490058) (lf 981896877409255500) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 675614716265152520) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 100059450884103) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 9150449850652492824628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522401300) (lf 1080989262411546724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437720) (lf 1044916484390387732) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159251) (lf 1008926172627337306) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 864791192469504054) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810645) (lf 1130493676490096662) (lf 1810645) (lf 1810645)) (node (lf 3211553) (lf 96768432144426) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 83571339903000) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 1080987063388209210) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 1130514568553513002) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490145) (lf 8781623061066245931070) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 918828891312324652) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 8412724198492798189612) (lf 15637733541) (lf 15637733541)) (node (lf 121509793800333) (lf 112158642618444) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 111059801817096) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 119856096297018) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 9150539922645040398388) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 1130480481410842632) (lf 16577716375) (lf 16577716375)) (node (lf 3162371) (lf 1044917583902015510) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 1117018061242564708) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 9150593966940080570422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018385) (lf 1130493676758532122) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 11811815472) (lf 3244337) (lf 3244337))) (node (node (lf 10805829785) (lf 918817895323631640) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 131949851967546) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584161893) (lf 16845881406) (lf 7584161893) (lf 7584161893)) (node (lf 3285391) (lf 999917870841004112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1080958477025542188) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1035944470984310868) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 972852292208951304) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 9329164346) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 8855464075059188760628) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1130522262853320712) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 87966299504672) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 8043555118842196099096) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 1008911876090232890) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 16442982432) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 13556596806) (lf 3408201) (lf 3408201))) (node (node (lf 2886000675) (lf 1035911485635477528) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 8265123235300205346880) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098538) (lf 138001460625470) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 810742494819418156) (lf 11476983971) (lf 11476983971)) (node (lf 7047012361) (lf 981890280339488832) (lf 7047012361) (lf 7047012361)) (node (lf 16175177933) (lf 1103509465208782916) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 8043600170231632674868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1117009264277127252) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 10182981044251920580612) (lf 1008911878976176192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953460909) (lf 9150620987438333214772) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1130488178260787212) (lf 16711950553) (lf 16711950553)) (node (lf 3260685) (lf 7969759141945038684196) (lf 3260685) (lf 3260685))) (node (node (lf 14698111123) (lf 6715425574329711493144) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705567) (lf 1116998268757737530) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 1130525562998865952) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 15972810822) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 83572212318232) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 864785690750566444) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 105561572851776) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833839) (lf 1130531064315183192) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 1035926877187244043) (lf 1187979) (lf 1187979)) (node (lf 3020201997) (lf 1080962874132086836) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 675621313334919188) (lf 2023655) (lf 2023655))) (node (node (lf 30238247673875) (lf 1080976068271767563) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 1080963973643714614) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675162) (lf 1130493676355878932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 11140644902) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 1117009263874179130) (lf 4362477601) (lf 4362477601)) (node (lf 9003074083391570215076) (lf 137999849930790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 8781532989073698357310) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 83571944439832) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 864785693569187884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138960) (lf 720650712538939400) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1117018060370149476) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 91269531746326) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 918834387998048310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 16845553686) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 118758665027626) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 8412580072309605793816) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 1080989262411497530) (lf 15235375299) (lf 15235375299)) (node (lf 1108013067185963174) (lf 1130534359763107882) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3424613) (lf 909834882237677636) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1008900880973791243) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 8486529189186280128556) (lf 15637815461) (lf 15637815461)) (node (lf 1062970472097464460) (lf 1008922871877861460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 679987) (lf 7231979435594699227144) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 126450682773515) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8855419039062914973748) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 1130493675550572552) (lf 135254830153878) (lf 135254830153878)) (node (lf 3252619) (lf 111061009776666) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 1117019159478976523) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341787) (lf 1026920779055136822) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401054597152) (lf 1130507970409906202) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 107764890763326) (lf 3359031) (lf 3359031))) (node (node (lf 12953329817) (lf 9150539907251877609496) (lf 12953329817) (lf 12953329817)) (node (lf 1026937276964839618) (lf 8486421113790339317824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15638257893) (lf 2007120) (lf 15638257893) (lf 15638257893)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8043591158634331406380) (lf 15235113123) (lf 15235113123)) (node (lf 7047159877) (lf 8855446067257749012544) (lf 7047159877) (lf 7047159877)) (node (lf 15906480301) (lf 134705744511046) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797121270128132100) (lf 918833289358835764) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 95669055742090) (lf 819754095341912116) (lf 95669055742090) (lf 95669055742090)) (node (lf 7583965261) (lf 9150612001129799385178) (lf 7583965261) (lf 7583965261)) (node (lf 2007253) (lf 7969759128750899150860) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 105560230330375) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607917) (lf 98964503085108) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493337) (lf 1130496974353940492) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211535) (lf 11006427172) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 7822230218754297856024) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 1008918473160097850) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 16443015204) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 14898937936) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 954846689523597323) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 1008900880973905964) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 8486457149184428113996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 76974940848136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 98965375500340) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 7822284277342989189172) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 123153758896224) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 8560009907512451268628) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10256632912558071889926) (lf 1035944469373550603) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 16845537300) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 122056931524646) (lf 3522841) (lf 3522841))) (node (node (lf 4228112411) (lf 981868287690752024) (lf 4228112411) (lf 4228112411)) (node (lf 12953567408) (lf 119853881704506) (lf 12953567408) (lf 12953567408)) (node (lf 61029942616103) (lf 1130531060959739942) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 1044939574134489150) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 94561892663303) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 8265060173910305767468) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104460) (lf 1026932873683042380) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192074417) (lf 7969741112153366380552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731785) (lf 105562444922938) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 9150503893848021368884) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 9150666050922397696102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137455329968348) (lf 10066984982) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 48929945346057) (lf 1117015860944044043) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 8855392018564662329398) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 1130514567211335702) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309863) (lf 8560145027595900534826) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793625) (lf 9150449835259330035736) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704884293) (lf 1080990361923141690) (lf 5704884293) (lf 5704884293)) (node (lf 62129454243941) (lf 1130514568956166192) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 999910174259494982) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10268778629) (lf 1035922479140667403) (lf 10268778629) (lf 10268778629)) (node (lf 127555161342116) (lf 1035922479409578028) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436465227) (lf 1026937270387376212) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 9329000506) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 8486511179185817124916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 16442785800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 91270202834976) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 8456585227) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532539) (lf 1035927978309894198) (lf 532539) (lf 532539)) (node (lf 123709958095064) (lf 1130525562596212762) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277119) (lf 127556100358206) (lf 3277119) (lf 3277119))) (node (node (lf 15101075617) (lf 9150593950447406153752) (lf 15101075617) (lf 15101075617)) (node (lf 1026937276964839556) (lf 8265096213702441074752) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905372803301) (lf 16846143582) (lf 136905372803301) (lf 136905372803301)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 810742498040643628) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352457) (lf 1026926275271098432) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574827) (lf 1130525565817438282) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13758472325) (lf 981883680853491723) (lf 13758472325) (lf 13758472325)) (node (lf 26941055131685) (lf 864790088797077556) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965201) (lf 1035947769519194202) (lf 7583965201) (lf 7583965201)) (node (lf 8121147495) (lf 107761535320076) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 981896878281670732) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686353) (lf 864791188308705334) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7231979450987862016036) (lf 3326223) (lf 3326223))) (node (node (lf 14832377997) (lf 810731502924365848) (lf 14832377997) (lf 14832377997)) (node (lf 105565935550622) (lf 1080976068271767610) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603338648727093284) (lf 137999715794980) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 127557845188696) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 1026904284635267079) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 1080958476085575724) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439491) (lf 954875279644983372) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 82472499068936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 1116991672963498036) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 8486367063997741006900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 8855473108646722584676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905775456473) (lf 9932767252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10268893331) (lf 116556688949259) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 864791191127326774) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 1130531059751780372) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 972868784883286054) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 83569997725720) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 1026943867054456890) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1130507971483648042) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 999903577189777470) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 864785690750451723) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 1035940072937799756) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507124990128) (lf 104462731952136) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436088337) (lf 116553870163979) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8486457135990288580660) (lf 11879702699) (lf 11879702699)) (node (lf 14564352151) (lf 131949851967594) (lf 14564352151) (lf 14564352151)) (node (lf 1720444884563640382) (lf 882787995705966614) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48930482233353) (lf 125351439925259) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070879) (lf 1103509462121775126) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 8560262121186212380714) (lf 3309867) (lf 3309867))) (node (node (lf 10625612834976808763408) (lf 8412634115505134338072) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042086981) (lf 136347495776314) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161895) (lf 1130531061630828592) (lf 7584161895) (lf 7584161895)) (node (lf 3457387) (lf 1044953867785797702) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 127555161325704) (lf 1080958476085968940) (lf 127555161325704) (lf 127555161325704)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 74772159971336) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 136348770959418) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 1008905281033994292) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865689) (lf 137997836664840) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 10738073632) (lf 3383707) (lf 3383707))) (node (node (lf 972865490711117960) (lf 774702702684110872) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 532525) (lf 918839882200645690) (lf 532525) (lf 532525)) (node (lf 123709823844512) (lf 1130494776672829472) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211591) (lf 13153992772) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 9150611964845915668504) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 8855392024062220468288) (lf 5973270597) (lf 5973270597)) (node (lf 1117024664621465828) (lf 16846274670) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 810731499300257799) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 819749694074175532) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098593296392) (lf 1035933474525855808) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 69826572574799) (lf 134705744511056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253969) (lf 1008905281906409524) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1008905279020417076) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 118756651761676) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295670933) (lf 1035940071326973959) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 1008906378532044854) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1130522263121756172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 93469628776486) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 819738698957897752) (lf 120956615032972) (lf 120956615032972)) (node (lf 1581121) (lf 1026937269984591930) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 1130500274633703462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 882809985267433534) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630618117) (lf 1080947482513244184) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 8412724216084984234060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 8559964864919107715080) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 864790092957876276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 1117018059967381604) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933528) (lf 87970996813846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282224791) (lf 1035947767908483083) (lf 12282224791) (lf 12282224791)) (node (lf 134152566636692) (lf 7822338321638029361206) (lf 134152566636692) (lf 134152566636692)) (node (lf 1810637) (lf 1130494776001740822) (lf 1810637) (lf 1810637)) (node (lf 3244321) (lf 7969786166841337839658) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 7527136356769936703512) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1117015860944044090) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 138000118448170) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 8781695118660283990078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 954857684640038923) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 1008900881645305900) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 9150666036628746534988) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 9127460872) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 123154631229498) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 954862085505450036) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 1130484879457419272) (lf 135254830153938) (lf 135254830153938)) (node (lf 3187075) (lf 91269800181786) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 125352782102535) (lf 119307280507029) (lf 119307280507029)) (node (lf 1107986125593821334) (lf 1008906380545622070) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 1130494776270176282) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 118759067680816) (lf 3260721) (lf 3260721))) (node (node (lf 12953329823) (lf 8265096191712208519192) (lf 12953329823) (lf 12953329823)) (node (lf 125908377247941) (lf 136347898544186) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121032805) (lf 16443277380) (lf 8121032805) (lf 8121032805)) (node (lf 3309935) (lf 1044953867785797712) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 94567329153068) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 1116987274044571692) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1080980466318524500) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1044909887320621064) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 954868679756480519) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901657) (lf 1130525561388253192) (lf 8120901657) (lf 8120901657)) (node (lf 3260681) (lf 1044923081460072480) (lf 3260681) (lf 3260681))) (node (node (lf 10404368998033136959498) (lf 8264916047727113371672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956091) (lf 1026926274868150330) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806339) (lf 16845635616) (lf 6778806339) (lf 6778806339)) (node (lf 3424585) (lf 655430) (lf 3424585) (lf 3424585))) (node (node (lf 11208532131) (lf 1116976278525526040) (lf 11208532131) (lf 11208532131)) (node (lf 7047094343) (lf 8412697187890150195264) (lf 7047094343) (lf 7047094343)) (node (lf 1630363545428901930) (lf 1130522266477199422) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 7084360466799689891884) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 8412724209487914467392) (lf 5973352517) (lf 5973352517)) (node (lf 16175177901) (lf 138002265882694) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652990688889487364) (lf 864790093830291508) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218878664867) (lf 8264961099116549947444) (lf 96218878664867) (lf 96218878664867)) (node (lf 6510223439) (lf 8486511200076538052698) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056518695862450) (lf 91268860657676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268876947) (lf 1026926274868150279) (lf 10268876947) (lf 10268876947)) (node (lf 11879686289) (lf 1035926878798266420) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 1130491476795719692) (lf 15101272217) (lf 15101272217)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453))) (node (node (lf 981871590588432522) (lf 810731499703140376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672815) (lf 105561572507706) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1103509462792863776) (lf 15504007363) (lf 15504007363)) (node (lf 3293515) (lf 13556645962) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 864774695634010119) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 918828887084318764) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 1080969472141819968) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324303) (lf 1130534363252768862) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 98963160465415) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1116991671687921716) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 1035951068054077536) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 8559964871516177481748) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 1080976070084001868) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 1116992771199549494) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029609626) (lf 1130496974890811412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 111061815083046) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 864774695634288664) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 116556688949306) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074085041038983332) (lf 1130514568285077542) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473755) (lf 104458973921342) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 810742494416699403) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 8855301941074556616748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1026932872340865100) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138928) (lf 8560009900915381501960) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 1080990361923174502) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007277) (lf 104463671476246) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346069) (lf 1035951066443415563) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 1130507970141470742) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 127554758180906) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 8486367048604578218008) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064244931) (lf 1117018059967332410) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365787996326) (lf 16443113520) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457381) (lf 972885277557784644) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1008900883859898412) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 1026915280154820652) (lf 15637717129) (lf 15637717129)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 855758700689211400) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 126453166161978) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 9150566944242804670516) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 1130494775062216712) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260675) (lf 10335420442) (lf 3260675) (lf 3260675))) (node (node (lf 119307817394325) (lf 126452293746699) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959775259) (lf 1035927976967716918) (lf 3959775259) (lf 3959775259)) (node (lf 123710025212121) (lf 137999044624410) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408183) (lf 12751257662) (lf 3408183) (lf 3408183))) (node (node (lf 15100813465) (lf 954846692342661144) (lf 15100813465) (lf 15100813465)) (node (lf 954875284410613892) (lf 918839884214009920) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803303) (lf 2056272) (lf 136905372803303) (lf 136905372803303)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8264952087519248678956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973254153) (lf 9150593972437638709312) (lf 5973254153) (lf 5973254153)) (node (lf 1080994217999302828) (lf 138004279394374) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11611021453) (lf 954862082686615559) (lf 11611021453) (lf 11611021453)) (node (lf 94569476931722) (lf 8855256909476329340980) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 1026940570264436826) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 96766418878476) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 105560230330379) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 9150666023434607001652) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930329) (lf 1130500272888872972) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244303) (lf 11006509092) (lf 3244303) (lf 3244303))) (node (node (lf 14832328845) (lf 8264952076524132401176) (lf 14832328845) (lf 14832328845)) (node (lf 106115691372703) (lf 1026932871938015290) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727339076) (lf 16845668388) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457357) (lf 15570108496) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 1008889888475185176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1026915279751823404) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 954875278302806092) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 81372987424776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 1080962874132037643) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 8043645206227906461748) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 91269397528596) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856673923078) (lf 1080980467862077524) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557187621) (lf 8043645207327418089526) (lf 3557187621) (lf 3557187621)) (node (lf 14832853197) (lf 137998642053140) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 127554489745446) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 1008889885857628184) (lf 6375596059) (lf 6375596059)) (node (lf 12953567392) (lf 1080983764853276730) (lf 12953567392) (lf 12953567392)) (node (lf 57731273252903) (lf 1130534359494672422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 1071961172301365310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 94561892663307) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 918828890439909420) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 1035940071595622476) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507057856689) (lf 6494019600652427411464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473609) (lf 112155286781959) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 918833288486420532) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1080990362862747750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975227999) (lf 118757322850326) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 18143619751945) (lf 1117015862219309152) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 954863185017077814) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 137998776270870) (lf 15101321423) (lf 15101321423)) (node (lf 3326247) (lf 8781505956480817807402) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 864774699795087384) (lf 53330676293663) (lf 53330676293663)) (node (lf 6778626117) (lf 1117019159478976570) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755045) (lf 138000521101360) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 118753162035270) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10268844169) (lf 1035922481624170540) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 8855473077860397006892) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465223) (lf 8855464092651374805076) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8781505937789120135176) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 131948912001035) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 1008905279691817012) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287332377) (lf 16845438984) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 104464342564896) (lf 3482023) (lf 3482023))) (node (node (lf 7969714099905612644488) (lf 1117024658043895920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483381) (lf 1080963973644107830) (lf 483381) (lf 483381)) (node (lf 1013431976714764448) (lf 1130531060154433562) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 130854635290686) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 1008889887871205400) (lf 123708011454617) (lf 123708011454617)) (node (lf 6912860231) (lf 8412670166292385923136) (lf 6912860231) (lf 6912860231)) (node (lf 16175145189) (lf 16443572328) (lf 16175145189) (lf 16175145189)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 123154362793995) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 8855247897879028072492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094281) (lf 8855464081656258527296) (lf 7047094281) (lf 7047094281)) (node (lf 62129856929871) (lf 1130534361910591562) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13758734477) (lf 981883684142137396) (lf 13758734477) (lf 13758734477)) (node (lf 3288703019) (lf 918833285130829876) (lf 3288703019) (lf 3288703019)) (node (lf 62128917192721) (lf 1080983764853407834) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 9395814412) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 1026932871938015239) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607889) (lf 918834384642457654) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 137998105100300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 972867685371658276) (lf 3178773) (lf 3178773))) (node (node (lf 87971266199692) (lf 8855247886883911794712) (lf 87971266199692) (lf 87971266199692)) (node (lf 105565935485086) (lf 1117004865827602490) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108474425541) (lf 1130525563267301412) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375445) (lf 130856380121176) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 1026904286984699928) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 1116987273641410604) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 8265123241897275113548) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 7231799291609604079624) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433735) (lf 98964502642695) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 864790091615698996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522515988) (lf 9150621013826612281444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521933528) (lf 118757188632596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671562903) (lf 116557561708628) (lf 10671562903) (lf 10671562903)) (node (lf 134152566751396) (lf 8855301946572114755638) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843421) (lf 1130488178931875862) (lf 1843421) (lf 1843421)) (node (lf 3326235) (lf 972868784883367974) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 1080947480969297944) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1035951066443415610) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1130511270018580522) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440993) (lf 1044939574134571070) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7231862348606289805445) (lf 864785695783780396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 954857687458938924) (lf 11879637157) (lf 11879637157)) (node (lf 112713566560397) (lf 1080976068272013388) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124957360) (lf 107761266884616) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5436219409) (lf 116557561364538) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 954862084163272756) (lf 11879702695) (lf 11879702695)) (node (lf 16577716441) (lf 136347898544234) (lf 16577716441) (lf 16577716441)) (node (lf 1720444884563509310) (lf 82468741365782) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10330573015638421454856) (lf 1080989262411497483) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 855784546461073558) (lf 8486511180285328752694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008928926708908190) (lf 1130534358420930582) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 107763951239216) (lf 3178801) (lf 3178801))) (node (node (lf 10625756950164884619280) (lf 8855355973274968883224) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289283) (lf 8456585274) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121032807) (lf 1130534360165761072) (lf 8121032807) (lf 8121032807)) (node (lf 3506539) (lf 1071984262045827142) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 1080958477897957420) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 94566456573996) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8855473099850629562452) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 972852292208869384) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 8456192007) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 8486529193584326639668) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8120967257) (lf 1130514566271811592) (lf 8120967257) (lf 8120967257)) (node (lf 3178761) (lf 118757993938976) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7084324427007554584600) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 954868679756480570) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 1130496975696117792) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 118760409858116) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 1026904286380720152) (lf 2617548835) (lf 2617548835)) (node (lf 7047012421) (lf 9150539929242110165056) (lf 7047012421) (lf 7047012421)) (node (lf 61030076604459) (lf 138001460543550) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 810731499300257803) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 7084369473998944649260) (lf 12148056227) (lf 12148056227)) (node (lf 12101532535098593280008) (lf 8855473088855513284672) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 69826572574767) (lf 138004279394384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647185) (lf 1026919677798285319) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 1026919677798334516) (lf 3288703013) (lf 3288703013)) (node (lf 1745107) (lf 8855464099248444571744) (lf 1745107) (lf 1745107)) (node (lf 16712130791) (lf 127552744914956) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283269) (lf 1035940071326973963) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 1026920777309962294) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1130525561656688652) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 96768163708966) (lf 3293461) (lf 3293461))) (node (node (lf 120957017686156) (lf 7084369463003828371480) (lf 120957017686156) (lf 120957017686156)) (node (lf 4362592305) (lf 1035944469373550650) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041039229124) (lf 16443031590) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 7453367415764194721854) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 1116976279532273688) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 8265006130714777223212) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 8486511192379956658252) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 84671522357256) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695919) (lf 864791188308672519) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 125352782151780) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905574121688) (lf 720658409120333846) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6715326495144419672198) (lf 1080983766665396314) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8043699250522946633782) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 104465013653546) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 7822284261949826400280) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 123153758814266) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787996386) (lf 1130522265135022122) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539297) (lf 107757508804676) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 954857688331354156) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 8855446056262632734764) (lf 15637815463) (lf 15637815463)) (node (lf 1062970472097464516) (lf 1117004866230616140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974899) (lf 118756383326216) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 125351036928007) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8265123228703135580212) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 1130485978969063432) (lf 122060287918230) (lf 122060287918230)) (node (lf 3195139) (lf 93468823470106) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 125352782102539) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 8486529194683838267446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457315920) (lf 1130496975293464602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 127555160834096) (lf 3309873) (lf 3309873))) (node (node (lf 15100813471) (lf 8412670144302153367576) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098345) (lf 2007110) (lf 8121098345) (lf 8121098345)) (node (lf 3375473) (lf 1071984262045827152) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1269899) (lf 819754091852234763) (lf 1269899) (lf 1269899)) (node (lf 58827831861283) (lf 819754092120686644) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 1117009263874359380) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 8191327221019652587528) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 954868679756480523) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 1026919679543509044) (lf 12953460911) (lf 12953460911)) (node (lf 15101272277) (lf 1130531058946473992) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 1044923081460154400) (lf 3178765) (lf 3178765))) (node (node (lf 10404369013426501148682) (lf 8412490000317058220056) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956087) (lf 1035933474257109050) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1130507970812559392) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 14496235590) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 9150666008041444212760) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 8486484164185122619456) (lf 5436399625) (lf 5436399625)) (node (lf 1630361895557480490) (lf 1130525565012131902) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca870cbd10c2a2f2a86fc0650d8a437c038815f02b6066286fc6c51b6f010c022819c90fb37d46dc847d038a1bac863809d21a619cc33d85c900ca372416386c30d8219546de80d70c86324c5e690d107f60fcc0558dbf1b6e058c43e50dd88f211f470346ed8ef2028c3768714a1b71d240d786e521b31c3c05150d780fa0b7c14682ab04d543460e286eb072e0e6c1ce833f05ea1d5c36e870b0e8a028c12290d0a1ab331c5e6827b05e1434e02f80611b4943460bc8d5ca19b07d4148507783f6090a6f8c67f0ce60d741d983929b2b0ee41f84a7b83da155a43ec04900e1059602281648dd701fc83b409d9bea0b8c04e90a121a21bac0d08397073609446e4839d059a01e468982990d86195443786430c82387c12d90cd1b2921be5378a7b14e91bae6fa90d1013a428417180670dd606ec1cb839b06a209446e48d13073a1b0414c90cb08d611cc23f886f018207c42ab8e1a90df21f4439862110dd29ee3108a7a8dd70b8c1d98393072e0cfc1a881c90382372416680791a260a640648ded1a8a11fc02e80a30e161b743ab82f10c821bac1308df0a19701e414c80c92195434604e90a120fa36ca867c0e501d6423c6af40a18142028a866c0c90076430604382ed217b1c0485bc8010eb1027685b82e300fa42b46fa809d034207240e281c103760ecc1c9833f04b2351485e8dc8a17f1d7c05150bda18e1baa179c2f3014542e63f787248fb3309c6118621183d1d7e39287ef0e1d1bae677805d058e033c6be8d632172052407582f38e22406c094409d85c642bc85b807d215a019c6fa8397073603041ce83b306a2062c85e82930139028638982f30dd61d7a04ec46b0d861b04866809d014242fc86082ed0eae1b743ec8d370902195486781ab1a9e353432185f717a605e464b50cf9ad635a46b386430bee18ac12d85ab1add34de8678d6d036634da867c1ab035e354a866cdc9218e11ac86582592185432e163907300ba43260308d4aa18f01dc03c8d5ea187035c0678cf8a17b07f4026807d0d8619fc33e867b0cd602640c8833901fa08ec80c825b07b2167a85bc2e300fa42b40338df5216e0e5c1cd839d06a242bc1d980c1031642f46d98d451b92358c16681ab218543163108a12a18701dc235805d20e6035c6f350c19ac206ac6a050bf9abe06ac69f50bd9b9242ee6c782951b651c863ff8720a16f363c85b8dc8a0e3017401b80cd029201ac05190710ded42de6fa82e300fa42b46d981bb038a07240d08295216e034c06b8d82a16f0b3403c90b70eae1b7438590b99a8a37b402e847f014542de16682f1216b190c6f347338fb61cca859c39321630e6c0dd83b2a15f02a406d9068a15b081414850aba03e0bb2854c2c300be028c839870f073a1b941c98749067e0902853d079073a0cfc1c950a58ffe1d12851c8010e5d428636182b9057a020416f909ca13f0af484ec1ff0521426e051872f21332004386509783760b641d48396a12b1ce40eb509381a6075405190710e7141b633f867300ca019c1ae906ca123028c38786e50e4a04aa847c1c120bd4236076813ea117090439387db0e95422639087ff0ded421e4008718a10b034c839507d810241f280ac0832029420e40487d190061f42840c0d503a941fe3a680a30dd61c4a83bc6c120ed41f616f828ca0f701fc83b507983f6090283bc0f5030d41d60f28070a0e70bb4051875720e31ffc385506f84ca0eca836c0b5016e0e6a835c0a901560e6a3f2c80d0c8e1bbe37787e4a0d30ecc1cb506781b201c2832c6930daa418e7f586aca0c308c419b505f8d823fbe03f8186872b1a4c7f74393872a02ec1c9505d85ce18ec05e8396a0531b0c3b4c3130cb11bce27b84910bbe40a235dc6f30ed1082634685010d75081e10382090d0d40be29e902ea0b712442af5059896e415e3cf86b10de31bc43fd46f58dea201282ac13906b9414e0488468a0a31a542eb86aca09f1a4c36b504d8fe61d864018760a0971a3c82546f58dea1fc4358504b86420ce2824ca4106da28ba823c6a30f41411634485f30d71179e34485e6a0871a4c3585041a02e00ba81fc79b096d40ee344849f0a0240ea81ec69b0dad40ee08e84ca8ecb201c3b250398abe1e6440187b4a06f044c0cc50358d1a127c281853b0226132a3d0c6890d751e6e3fb879a8e571bc439547978f2e1ade40387a08bcf179c35b431783da15d2181c3b1062e0c0c06050338c961b32818c0290056162a817c1e90122066a144c2df051140b616e828aa0571b4c3228805100e1f7a814c6ad204f157c812c7f50fee1eda811c01500560f9a19bc68f066d39d673a8e7b07fa39da73ad01d1cfa100473a502185e2407e3a287ff0ead407620983fb1cf1059603180df02ca01c280dc7db0e4d406605980b9005d405e10082030d0d4056240843ca02718143068a68a023194432c82db201f1214060500d8d3e1af2805c46d0931402606f8063200f05ac038500582ce1442801c53508d11afe30686cc89cb1a2435f44df89ca19dc26f500199ee145467e4fff8d1e08c42d34ffd8d2e13ec3584ffb8c1a19be33e866f1ff314f43664ff785c20a327fac6af0b223fce3f987c390061f0a7f8c5350d993fbe3578fed8daa3fae3f88fe9900e20127f3c6970d613f9625184a5005d3f8e10282dd04a93f8624684911885) (ReplayFast.packedGroup 6 0x43ae875837b07023092875cb7106fa2cd2874c6eb205219fc339835b21d20c1453b90eb144143a633f867306b640a48748b35184a43ae1c08ddaa1d319fc339835b2052376c1be837b16e140a633f867317ae28cc18282f9170240a46b186eb06b643a2814c3970382358a474c67f0ce60dc45eb902911d242a46b186eb219e07041cb835d062609445e98bcb0c66429a474d02906e223a46b150db86fe2c8a474cbd70cfe19cc375835b164623a486d8b8091d323a447686c1175a2f5c36286c3075e0bfc1898311036e2f4c0c580c103da2ee42a08ded090211946f3848f172540a61b890291ac61bac5eb867f0ce60eb41ad8b8121d32c8c86dc37f1bb5435e0f683b0a05340a46b150d5838a0d72814c29320fa40a46e450d19bf211e470150c380fe430a867d0a9219707041cd50c3851e0a3401480bb20bd42ce2e78ff48dd706fc37550a985ce0b640d150a78c3637d2814c1c10dd619fc33982e903460b9c1cd839706ba09441d98633031640a412d8a7a900b201c402904e8e331c6440086f8a0d3357c2fb8d68a00340046704df18d86121432c8636813f0ba40d182e7216641f405082e903460b9c33f8673067e0d740e28397073a027a6e1c15f008e01c204fc6eb218e37c48698dc30186027c06480d71b7a41a40598483090a430c6d48d1b1ad6386c7098e0920f2010c04c83b90a2a1d3421f87af0f0e10a2834c67b0ce618ec31b85e90b8937c616082c31b35370e86982ed0eb61fbc3a48df11b8641e46d04dc3a1a6366c6dc8245048216bc0fb8dc304ce36226f8c2ed0eb61fbc3a490d31a6e41e48714d379b4a339c1ff8da885ef12142ab40a185d2068c1738df1073a0ecc0dd839b067e09441a886330c7618f4814848504b60984861900705ee1d6c3f786e30e4a34dc16080a09a6f01746e090cf036604c2050c05d05ce18ec242848300f2028469b81b3211e382c67e8d971c2a03940fc80370772003a803cd4f1a960ffc66f4df18726094482e4d93817a18ec31b8d518bd21962692c0ef211d342669281431a750286319863b0c7a11ac0504a7b94f634246864d498fde1d22667c0cf0192336a53dc2a10532362237dc73d0dcb1fbc37d46dd82920752142c05d14f5068e04e8df51b92068c1428da508fa34f402e8ccf058e19fc339835d1be20e4c0dd886f073a02fc16f8d931b3601e4051870b1b521b74321875705e90a160d18df51b920274360867f0ce641b41ae8df120d621bc05880bf05be0a1421e801900560ef484786e51a9635241fc83f519be401c6a846e5a18e017c1638db31bc2358c0fd847d0b6206ac12187490dca1c3c6f38e1f81ae028a142c2851bc5383e05e839a8fb3034c0678ce28ea330743ec861b18491b860fd805f05061d443a986dd0dc21d5c3a390a705d929ee051870f0dca1c9409842ef8ea642dc17842858346351404e81a31be221bc05f81bb0ce619fc1ae8393050a06cc3608a7b1bd90a1604e81a31be221bc16f86730cfe0d741c9839d1bea11e46e48db32196344c0c58d631bea02740d18df110de0b7c6d985f705de11e403d8dc9058e1b0c32a8de701ae190c1424d09852a34226c9c6c1036629ec6d5486f8cfe19cc0dd835d0735068e04e886f034521f66d385b11c0d068e0d182ee8c47200438042ef813a36820d1cdf5013a071437581a31c3e21f48638df50b6207ec02f8dc9058e364c31182830ea21d4c36e86e10eae1d1c83c833f07260e7417786431c11188e6fa85b10c46184c3108dc90d861b0432a8e0919362f6c06b81792151364e6fa85b10b5a383c6e482c70d860a546c982670caa382486184730c860a14310827b17b50a160fd805f0d82325c5e9828502f21b7405187570e1e0bd4372839d0e920e4c19f90789c3f35742d88d66999f035c6d442858e161d440518179050929667f487c090fb068c6fa809d1b3616c46dc486f81020b7c146829121ae087413690a1038a0194361804301b2099c03882b702be0b7c834474583da0eca0d1cdc910fa0a5c43e809d21a619cc33d85c9038a1bac6fa8dc9058e1b0c0d18d5d20ee1d1436e87570caa35ac06b864321a9068e361887d04ee21bc15b81a300f2027486986730cf617246fa8dc9058e1b0432a8a5921b6333c321864121c236a47048e1f03f641dc23e82670e8e430c37090a90ea605e414186151929333e03e81c50dd60b1c3608cc719262f34667808f21be025c31390c3087202fc86850db80f21b0470990dd1b4e035c32181fb2152324c0bc8bcc94b317dc1b38bca90df0274339867b0b9237d4361886e834721f404e90d30ce619ec2e481c50dd637d46e482c70d86428452c90e903460a64437c65510dd068e03c8d0b1a0a341c83b80d3034641fa52ccdc91bea436c52c90e988e611f470450db81ae032468d4a59a14221f403c809d21a619cc33d85c9038a1bac6fa8dc9058e1b0487480ab015a0e5c52c81f10532155c86d50e9a14221f404e86730cf617240e286eb1b9237d4361865510de0a6468b8d1b07fe437c66d486f94da29cc30a886ea1b701e46858d051a3e436c83b4a59858e1b0452c8a3114da29cc30a90d0a1cf068c051808921cb1c2c3ff86fe90fb21f404e90d721c733a46dc83ff1b79435e04082df051a435c850487d838a019443e808105be0a3414883972142005c06c807102be)) (q (ReplayFast.packedGroup 6 0x22ee1b488bb1646454407581310e4a1fbc398817a9b8b0d046a58d5722a244aa6c4cde119ce337c89d8d009adb1e0c83482450f5a37846748db51b3634fc02f80eb068204c439387db0e96098c68acd8903ee09023d5c67b0ce636e42e48dc506cb0d945904783848a19cc33e913509cd09166d9824520d235b46f0867b0ce6339c6788cf71a020da42fb85c9225633d2122d133048a038c6f0878321be33823c1c4851bc637b4869846b048a038c6d987ad218e1e0c400870d0f56028c86f8d149aff17143194d158a2a11ac6f08cf90926151a3c1c515090a11ac05980e30d8a1e0c6bf815f20ee37ec6fb83b9085210fc2218d150086026480483050ada07ca6bfc72f0a2a37848a28cf0848b1eb46bf8d6b1ab2035412291329aff44cc6d987ad090a09146bf915922ae361406a8dfea2b3384c06a8d80a2af0da470086c50ae21b04339867d0a2a2ea426e8163135a07442498d829aff37ec06a8d7ea0ef1cbc28a91449c03378467180d519f135b607090de8f5b1eb416582c91b451eb66b68db4848b434c242846b218e028c3d683af048a358c23590d301461c3c3f78749090a37848ab8cf11b4637dc13490770b5e38028abc33f165e378c8aac5151bd9091623590d301461c3c3f7874901660b6c8aa82451ab9455623590d301461c3c3f78749090a19fc339835920f2368c6d38dab0a2a2cba875d0eb0c651eb638887db0f5a11ac6dd8d5f1b7a37046bb85150aba151a38ec7db0e3943f61ae90fca2a345446ab51539b9a36c42fb8dd6a22715a42714dcb9b96444c6d851518bee34fa6e2cdc50b62366a6b6c2cf1b35354e0d881b51aa61bac6b651039b4637d4360867b0ce617246fb85b11921407e02d901e9aa31b0c6a84b2fa2062cba64dd1231c0d324e3608c9b192e18846494dff890a386a0d7c1ad035e37fa8a7c30d051945363ba914b90021e0a8a4c08105aa030221cc0830871451e040828d061f0c3c060514586d205fa685cd9b21ea342a8a1cd1521ea36d28a0c351073544fe360843d810610f2870d0e1179944f636286c3010a110c2328b93173218845c8513b868244e62fb8b229a43371487a8d20a26306b403b9130842b08541b982ec9c0f44e4703846d1c1144e623a846f1c2544de16282cf1b3944d624291338cf619cc16d86370c7619342e2513181d60d04142512f8d86190c32a8bdb0c422f4a896c5ab179544ae2d88bcaa1eb0b5487a4de19bce0ffc6f05129812e11a2893ce170cf619cc2e4887d17a1407e17a901f20f1449614a809ea24702041708291005a1b04241843ca2430b746d947158e2a028a88fd11d01d605ea88ecd530a2a353288dc7ef0dc5446602d8149025541a605090691ae1445e19f8284a1bb437470884751c2d445638580a2a227372c1628db4a223431c6af81fb20fd380e05d80af03ea07ec88842d39c060b441698da29c0736bc1678e02a0ff41fc1215111852235da3f6c8030fda199a887c74d0f5e1ca4098510d83fe0af2885c53f02464412881c6c122060dec1bf8bb2965f1b045978c0507022de2884c05b22110e2e1b4838aa21300dc0354d999b8a43bc6cc4dcb85960b046e54d079a0e0634691510787460bd2882c6730cfa139a866c0bb015e41e412090cd1aed440e3608b5306fa2c6a53bc6eb036e34e40e08d470746070c6a99103034202ec05190730e160a4c3ff90c30eae34fc17a827b0c7a29dc5c3510388f6352a880c477014543fe6e583411a8143f616c90caa133003c05190990dbd1d563d78754a1f7020484e50f9a1f235c2877c1ff21dd43e61b48dc4a1ef07fc15c47798ede1de287ac07d05520a32872d0e5014543ce38680a2a1e30b6c32842dd81020b72877c081054e0a3a876c6fb03a943ae33d86730b8943a63728702a1b70da414050cf838242be16c8396a15b01e414050a786e641b61b68aa2a0530b54148502186de35be1b98b808ed7200c3b54d618eaa1ebc3834cd58a821bca3b8c7510ee10b7610282dd052132fe3d786e894ef1bac05e81c30c6e354c3688d5694cf010c0cf48e9893a13d482c46f18de21e7a3fad0250ac11e8e34986ae8f33200c3d147518fee1fd2370c713014519ae4018798814319ac0508d631bb61bac3a886e10cfe19cc1ad47518cfe19cc1ad839d21d6436c5eb46e1875a43ac5c0424580be41e412090cd1abd028633588e92152068c3a88d610142357402f82c30dc20e4c1cb905d067e02f40dd85a90c6e3564122863d01a64082370c66b11d21d446b080a11aba0b0c02f809f214201f40d190a9073a41b485783b303760e6c060833f090635a46b5807b01ae1b841768d5f0eb60a443f781f50e920902050c09f214201f485490ad01411d46854867f0ce601fc37590cf211e00a41ae829101423722335c8e90cfe19cc3a890a90cd6358c37590cf03820e5c1ae83050626094453a8633214e29b2335c751215219ac33f867b0ce61b0c53b8309060a33541c983970382071465f835c8ea340a4335867f0cf619cc36190e91aca299c184830521d61d441be8cd506b232fe12b825f04a235bc2d08ccb0b9a32fa3a8d02921d23594533830521d60be4184867f0ce61d4412883588ea318cc3a88d7094cf43a46b290290cd619fc33d86730d8629dc1be8381148a28841898a7506b2095c12f82511ade168453685cd14cd) (ReplayFast.packedGroup 6 0x30ee1b486c11b9237b428a8a2b052a363a5d4d12102b52da60ad8b5184ba2d166f08cee968304cc07e4b3f81a6031c687417981023fda0adcd631bb605e40ad86c30caa19fc33983ad1bea37241ac839f216a2e0c6138381166d06be0d7837d168922ee15080c920e521f63098c948e5f0504038424380be090a140c0810d86427c146417982f20a046f141798d86056c0bc82e11b250a06361815b02f20204170828d052207fc15e828101b6007c060848522aa22ea1c5c67b0ce61b0c32c8d7e850305e41708081051a0a4c0ad9137035a01dc1408da71b9a360402f83a301a6326c839428182b61b0c0bc82e11b261b0c04082e1051a0a440ff82bd03ea007c1499137035a01dc6f08c9b0502121406080d90e5e33aa140c3b10d8a1b041c5857121a621f46d48d75050236aa43ec077035a44dc43e870f0fde1d2438587ff0eae090c2d486330c7a2cfc6c280d3220d1cbe6f08ce719c61f6402f83a320e50e2e36286c11af2374428a85711b9e15745fd8ba906fa322a0bcc179017a02ec31d863702b635420bcc1791bc50d96031807082ff175481541799b42056c0bc86c102fe0d9424285570e5e0e2a3d5c46d1c3d1cbe02180df00c6079c038438b890a1b042ab8569226e1b1436182b908ca0e2c1b4872f1b9e346c14c8a331456108c513472f8e5e34741fd8d168e5f11b41b480df00c6032c2219131144e0a6414e8d411b86362a1c5cdbd1b7e0fec6dc436580be44dc0d6838b0f560da459f8e1b08da01dc6e880d701461c34400872f03220d9469847ab967e37021c5c6c50d821b0c15c846507160da45a087ab1b9e386c14c851514552d0668f8b3f8a2a22ee33f867306b20eb459747ab8d82110c5138b8b053214546e8438b8d8219fc3398d0d1b8236f428a8443171630ec1c08359167d05fe0ad817900c644dc36286c107621eac06c804302fe12142ab85750a0e01c20bfc05f035a01dc1c5836910fa1c34400872f0e22447c0bf487d8eda373c6c18e1b01a644023b6c46d0146035c06a8d788e23036486f438b8d8a15c43608db11aee37046de8281874614542ae8bfa82f344dc0d680771bc2339c67c8ce919d6017c06b846d06d207ec051870d0e2220043ed872f0ea61db4140829919b605e40c88cdd06cb03a40bd417986d206b46f086c50d82338c1b283a3090a155c1c585750682136466f415b82b602bc05d81a102f235946b48d5d00f6017c167887d20d235c487790f5051a11e46ad8d05052600ec45d8245019635aa45dc4431ad521f66ae82cf00be35a403d81a1017a02ec057863b1ad616a423688bb21ea0a4468281f510f922ee6b48d6b08da02ec05e863b0b5235746f08ce1034202a405a8b41019603546828d59008622ea5a0c2cf00be444245dc1db00e121f6065907e8f571b140cd4783868236821b2c6c50ae23784360900119fa33e4671855d175106be3608b231636108c58b41799bb619cc0ad80bd226619ec2e480bb015e19fc0bc8da71c2e21f43c180bd2266385c36281b9038e3854368912706d22d046dd417982b602f489986730d8a19fc3d58361117606f45a88b410ce619ec2e48179035e09a41b28da51b3636b41b485f722592d46339867b0b9237843628d011b5e355c7088269068238ac2d78b2121f22d0687a819a917744143d5c67302b619fc0dc81c706b20ebc8aa8b2e8f070d846a6834116422d9c5b6836906fa18546dd8b33229e2da21b2c3411b8a0da469f41af8f560da489c41799bc233a41b48d8882b7358c0bc827706ca450c8778d910076368c02f81af21a237d46fc807701020b5414881f51bee0ee42d8815b1a8e03ac00786df10021dd46ca415b8ce63784678817901020b541488029003e43d4362867f02b50d960d68077035e05e433f867b0ce617243c183611176369c6a68e1710fa0d041b248bb8d861b1487a846501020b541468293052219cc33d85c921a607d413b88bb1682368436186c508ca0d046a78d031a96110c89e85b1070231525a0d0f504ee2d046b68d0b1a4236a25a0c6c116822d426b6c5b11c12345c690c443168618845a24b4196ce108c5a048bb80ee355c7108d211b3238440758dfe8f0719cc0d790dd21a605e404082d5052200a400f828d052643d487786c50cfe1e0c0adc359027e056c0ce41af82f2020416a82911bc219cc33e8d6d090a06bc45d8ce0835f05e46b6848501020b541488de10ce619f40d78cf1117722ec2734d6d81020b54148801f228e18da0d7c077035e05e404082d5051a0a4c14890f521de434c89a8e070f0622ec6b68da71a9a384c68c82cf068203ac142c0cb050935b689a86730cfe0d84869807721ea020416a829103ea0a3414990ef1ada03ac6cb8515060a2cba6cbce1b1c16365c68f8dff877200ec22180cb011636d6007911b0e0535b636186c508ca1b0488e8d4f1a06110c5c58c3b07022cfa3c1cde10f0633da45dc029003e19fc339867d06b204fc0b184dc8f0737846738cf919ca336c167803b0886032c122d0e5011505e633d8673048a06bc83481ad1bf2368c6da8df50bee17246fb91030b6205e45e541af835e359489a8d52835f44d40d74245a18e09143c190691ada376c33f867306c21eb41b488bb1b4e353470b805f03f603ac1a08b29164618848878246917719fc3398361117637ee6d083411a89))) (q (q (ReplayFast.packedGroup 6 0x1b8e3f786e28e371fbc38d47818ffe445236dc7ff0db51dce3ff87808e5b1dcc39647af8f7a1eea3d4c7bd0f511e7e3de879e8f231ef43c847ad8fce1f523d5c7e70f991e3e3f3878e8eff1f9c3bf47958fce1f1a333c8070ccd1e2640387ce8f07201c3e5476f8ede1ec23b6c76f0f291d0e3d787dc8e831ebc3a1473f8fb61cfa36fc8010dbd1b9e40087408ccf1fac333400f8dce003a371c6e3001d1b7e36f800e8db71b6c0074425819a016c212475f8a7640ea104c6a104111d4e040902c85130204144474d8c12404a3a4c6892019026603e80988b431a2c2d0433b8d1e0cea21bc083086d10ee041843a84ab019c12a429181020a42145c08105150a36040828c851f020414744cb8d1a132a292c6c10a49149e36085268a531b0429445238d82148a09fc065027d167e345859e8b4f1a2c2d345a38d16168a2d2c68b0b49134634684d0899b1a3426644c98d1a1322267c68d099d0ce63478338867b1a3c19e46b98d121ae235ec6890d79056e210815a8bcf1a7c2f3472f80924022394c0671fc51c9e6f08cfc8e4b378467d47139bc233e2388cde119ed1c3e6f08cf48e1b3784679470b9bc233aa380cde119c91ba66f08cda8c9b3784670446d9bc233c2235cde119fd109e30486cc884b43b40354361837201940ac908c85a701940dc815f027d0a1685b8752848f010c0319066835f155c253852882b701c433f867302b61bac87e415b80e20b640d7839b017a0e4c360867b0ce6056c1428c99168a0c4c1348637192e17041238df4850b056c050807105b206bc142415b9ac601c40d782d907362d1405e83930d8219ec33982d3062609a431b815a85a701c416c8285873607248aa41af968a01c484b86c5035e066a123c61b192106be339867f0e220d720c3c76f0f11056e2e08df51926185443e407180e2378a051d07904f642aa038cddb00e2056c0c4818b00f605dc33f86730dd60d6c05081af075a193459784250846028c16e8dcb1a8a01740d8818704b229ec6c78d2d1a2600fc0648244830f06bc6e440a382b605dc33f86730dd60d6c05081af075a01c40c586c50d8637ec23282d280e3376c0ad81af168a01ec0bb867f0ce61bac1ad80a1075a2cbc212807105ba09646e580a31b9637246be81b100ba034c1d190bb20e5028e03d86eb21921c02038c15b02ee19fc33986eb06b602840d783ad165e10945a2807b00fe11b46fd9137048e01c405d80a90342061c6e483611afa427406983a320e6028c58a870f04f61fbc693872505090d86533815a830f1bac69c8d4101a629da038c6eb02ee028489b8dfb08da2cbc212872f00c601fc36286c1030e0394077819f01b201c40a08d45036204a43af846a850301d406482a10076021a123c3b10dd611b433f867306c201ec0bb80a1226e2cbc212842708461c040d8870d01760a046bc8d751ae60d0470190cd0e9a1ebc38986e90146032468380e7048d0a060d891370dd611b4140818d0e150a0659f82810e4e0e8c53d90728e4f343c6c58db1053a00ec122470d8dd611b489b870100fe1b040c380e501de1c346ba8d731a460d040fb803f0482003c65f874c8e1b1b0403f818701de06c489b86eb08da1c2e38680d30746028c839870b05261ffc861873903aa050c68482951a4d1c362368d9d1a52362c87f81f721160a12380c6eb1a72350469d81a701a60e8c8398293052a430c69f464d80f606240c586eb1bc233ac66f8ccf19b63374162805d036200e432680870e02200438687ab19f119366f082930532430c674446b80f61db40518dcf01a6360a142c0e7028604a20d7cde1035e09746774247807e003a0d7c15b0dd601fc360867f0ce60d8412381b7030e00a481487ad1bb601fc36081b7030e00a481480e3031605dc05086eb1bf611ac14281ae8c7f00ac00a83ea835f1b143618465035d11ae0db807f0d82061c5a28015003a038c83a42858d8201fc0c380e5003a05dc05086eb0d8a1b0c16d80c108ca11ac2428d5305a636ec6a68e131a3201e414242d38c7e2cba123cddb02b605dc375867f0ce60d8405083af048e43d436286c308ca1932123c15b0dd619fc3398361048e1ca413182d301c21d240a08de30dd611b40bb80a122a206c43c18da1025e1c9c3ed874b20f23452533c6730e5e1bac33e80ef20be070c1b2816909c11d261b2872f808a1cba0d7c1af1bc51cbe3628a66835f2cbc8a88423035e0d046cd85f71b5d1ca60ad86eb0cfe19cc1b0824701c20b6c13490eb0612430c1d7815b0dd619fc33983610f5a378c59780630dd611b40bb80a10d8a1b0c03d8425084636cc6a281b10f0606bc232818d0086368483c874d0f5e1cbc3898729014604a40738d2301aa34ba326cb2f1bc6108c6a28783035d18fe21181af835e2caa236c05d00be34f2123c17701421bac03f8de10d82339c67b8ce319be017c167807b034e0d041238d0108f217dc67490c321de43d416a82910526339466d8029018e00ec122905f0846070c5a986d119f9091e03d805f1bc20b6c67c8e0108da028c38787ef0e9218fc12381f503f60a44674463f85b637842d486330c9a33fc2d78cf482b7358c6ed815b05ba1b0c5b48ba906d22d141308259056e378c61d8659191618fc36186590ce619ec2df8df51bce44bc870463f9baa454c6eb8dcf0c7e2f4a645c2e51be1) (ReplayFast.packedGroup 6 0x37606e80989b630ebc0c986cc9b5f14f404b819e9b5b0b641cd4d959fd21b4a6adc3731551353e55483771471351e54e8d3b86ee28b269cc1ef0a6615d2698c1cb0ac1259e2bc859092cb16dc3c187c092c715844b0c7af101d254e18283b2928f08a419b493d82220ce208bc117067124b629986cc923f14cc26448e5894e1492436c6150da9112e6a7886d127a112c4b288e5128e247c280892c923f259c2a084e900f601dc28c87990f6a157c3d2879b0896259424e84b50d4212441e989631a9a254a472c44b0a0a2592436c44b12ca1a2436085310d9a21b44b1896700f601e469c860d12c2247c2fe87d70f22356a436c86d0a621b04472486d8a621b0422589650d1221b46a3896290db14c4360844b12ca1a243668d9510da251c6a28d3b123d21b66ca844b12ca01ec03a8dad125a34ec48f8d31089e21b41ea860b12a536b62858d3c9b2b259c03d80790f161e246ca48e588962594344807b00ea23943664dab899219dc3d04da98b1e369e3d887d287db1b0436643e587ca00641f64da58cf61b326c1c04f08ae35ae1de83e69aa71a0c2d24d4f889625946a0c6a10f4134f629684a10995112e22587f31a81112e22589530fa234f241dc66b0f86163c33084b4889720ec6a087f30f32112c4a38d531ad6247c6a787d11b06354634586cc9a9f01dc03d86c11aa224f41ee8d4e9b2312842674d6b9a821fcc3e88d6b1b07259c03d80790c0636544b14d6b9a821fcc3cc844b128e354c3c6868b107601ec03a844f07921b346a8c07700f619f436084cf1aa1112e6a087f30f321e3441d844b125a35ac6c183cd123d360e6b583c900f635043f9879900ee20ec3c6844b125a347449e8d910a5e34c4894886c9ad701ec6a087f30f3220ec3c6844b125a13b43e8866b00f2360c25a444b92ce01dc03d80751ad6146449e852d099e0f241ee891f0916112a6d1c3dd099d35064b386931a82251c27b86b09b3b1e343da4d9b8272365e35484e686b71aa41ad4d9192ce01ec03c86090c06247c4b189611a8a36442fe44cd893e13326c2c231067935064b386931a821ac26a5c6810b42167c02a83bf07cd350641d84e909e224b42998d23893e132a452c3dd0b4920ee6a588a5127a03fc08e8111125a20ec27a8d88914b01ec03a88a51a82258c472c6031a46181430389530fae247c43687911b2d22966c2894711ca14ac360836f114a366634786cc9a8336144a3852b12ce1a4c03d807912c218542fe87d30f5a1d4440686d30a7e36642ec8d409b331ab4274856c9b2f113c1bb83d5114a04744964d9592c217f630a85fc9b2707b41d74d918f121e2a6c7c7b50abd36166c2892d023a352a6c5c585005d14662a085189ad701dc03d849b094235aa6c4c07700f6347424e903f0f49361607f84ed12ce1a4c6bf807b00f219ac3e884b71b0719842ff89609b030c4c1d94d7f8fe61ac2213c68b084d35f60e985649af3046c2674d778b0a160c0174d7589da12d41e484689ae712842914d6d80f601e42fe430f85fa0c3a6b5c51b127907ae0f581df0181351e6a386cc9acb047419d4d638226132a6acc7d70f2235626adc07b00ea3566246844c9aaf13fc2b64d5380ee01ec29585331aa324f46a7cd1d125935362f686b89a9722941b788e49a8f181c69c4d4580f601d46934d4192a6182c69c4d3d92c2348603d80791a4134ee3068d3990da34c61b888e49a5f1d443e94d29860a0eb2693c48f0899348e03d80790c06254c4b08d218af617fa68fc11d09950dae18f838106d5347624e851a9a370b7c8654d1780fa036c0604d158a7a40bc060807d0335344e29785288e77075439d80869a1f10e421e83bd2005342e39086fe9a1314dc0cf4d078aa6129c2914d058c1a119a681c4d50a4504a60d8834102513406253852b0a92148a67fc13f09b205d2141c29503f20a0a67eccfd08e211ec7e54cfd9fb211bc7e64cfb8b161a1a67cc68d0d9933de29d86cc99eb0b6418c4cf391760f9a678c1950d9933be24f84c899d70cc40814ce986420cda673c4710f0133960e3813e99c71c8484a4ce18c0a1b3266fc369035a05ea66ec6070575336e0e48c98999f03841b2473b8c461cea65fc8bb07d5326e1aa834d0d0d3266173900e8df71bec0eb4c97887e0f9a007c12b2036003a649c02d07d1322e34486cc9877042c10f802e97530acc3664b698a721b325a9c87d0d992cfe0238364965f0714076813e85df06ac075812a85070b041778282965706ac0954a7b8b3a0faa35bc6b70a2d1b96372806a94ef42e40954a67a11201aa45dc3c1077e1a1a43ec04d0566117404c48078f5e157a401c121100314ec0cd47ff85861d2e064803b05421fba1afc74b203604c21abc3570cf20d7a3fbc293087e0262051c05f01451fbe03a90c08fd701d445d424580ea09123f3c05f20fd1f7606390e68fb701141b247d58586407a3e7c1a520e11f3603c90da8f970b1488347c78b9639d21c5c0bf07151f160d291188f7b105480e406b80b601aa0bdc07702f5090602f8240811701d4045408d80ea0232141c079050505f603b817c810f01d4043442b80f610aa1f8c06107e104c602e813082570174095412d80ba04b2097c05d025d04a602e8128885301ec214408980ea02223ddc48f089110b603d842c8efb1fdc3be47b18fee1f123c6c8030f19)) (q (ReplayFast.packedGroup 6 0x3dc2872c06700c6392a7e9c101097539fe0318e7f07fe3f4a41ec82f092220f2870d1090dee08fc3c050df8d424376032849f09c5363e6c78d40a1b7397c0a58e349b1f363c7c650d19d524344717806500c6434e0a18e34a1a3019475480631c813aa67548149029e3a8a754cea9028a3af2718ce3b028638c26c7c50109ae363a866c0631cb9432e0a28ecc900f201c36b50c98d421ae2403c807101d430e35186b89d4b05240a78ea496d318145b447198e3201aa860c5310d9942fe03280631d9639640a48ef2a17b182c11a8d539aa60cda6c7c6b9004200442f883eb1b1d42ee03390b78b02171285ac5f107d5363e0318d619cba1f367be878787f23dd23a1d0671b1d1cd63408685041d1cce298819e8e0b0b44121462b8242147e29d84c886d30b8c8a0417b815a02ac31d400d8a3e3fba003c42b0c561d0c3c3400586d20a64003817b000a00346b040078e6a1ccc3aa87050f9a001c0434d6185823582855c4a9078a1a1a84fc05307d104c60d88130a13b14bc2188d06a12b1a3c35f5091833634240778feea11b120c1e28436a11707ac82650898fe61f0c2c7507f8d2a1ab283cc49f20ef1aa434346638cc60cca83ac3d320e315ec2c7504d8a6e15c23b1c3cf0bba163a32fc5d90cbe1e542c8865b0cc61abc82683328cbf1d8c3fc83330cbe1aba6dcc5411b72198432e85f921061b4a6dcc5411b72145a834c6930d59419e27585db20b30f4c41d503f833606640258098a07717442bc858f08921e443e44d6b8b42167c02a8d6aa05f1aa426e502d8c2a36a62bd8da90bf140a6192810f0675407e0178fe5021a132a28bc5410a2d4076309857f0bf1404e30680970571403e07f833ca0030eb47ecc2e90c8d386e7258f2307f23c9249fcf1d1e4e17dc79847e38f621f8a49dc8db1049245603e80810c1608d415d48db80fa0204182885b84520ad2428c229067921263428336904b212442888f5117a02c4057839b104a345446e482591f60ebc0e581e5104a3ff427d87fb0f5e158429f854110b5219e7a38e9f05323d7a428c8491f9a1a8435c85f310a223c446e849100fa020474d8f4305320a747ad82651e1d216e29388da9093216c7e6884910f5216e424885b10f5218e1508e8890b73f640408e1b0a7a3f8c439885b10c624ec49f891504f6123c7a1485b81060dc4433887710b6123c2118f8690e70dc44394fe38d42411270dc6a10d721a2470d807d00fe067436690011fc540362468644a00302c4057864f07360eb27f1ce1b0d121b34041807d0f4217c43078fe3098a1182293c08300fe14c42934ff78d3e1ae27f1c08300fa009c0098fe307d611827f1c08300fa18242324fd98a6205727e6c5051a8121261b888489ea714d47a941ef83de0eca7e5cfe90da93cfe3cf84b490bf180c366484b8a7a1192424c84b1092217c34b8d1510ce3cfc24e8fcb0a62218a79fc4ed010601f403f86b10fe61fec33587af1e7e12dc25a81cb01fe15940ce853d10b6111c2208e98909314ec03e807f033a04741b788489f97020c03f849b093a14a44314f538c0a388279fc07d00fe066c0cb853101fe230c4314eeb80fa020418688929dc31b2c15c4d1580fa01fc68a4e758a6613fc6914e2b87020e52710c08300fa119270fc57b0b21386e05880af01060e6c0384d158a6e07b40cd49058d060cea469c4ef1187127425b487b86e221ea401c07d0046004c03f8803032d2276365819a912f16e434348938c0e0ae23fec6cb010201f418282b88d7708a415d43458d2e0d1435886bb0ff9220e13183b28db707ec36d43678f3e12da0aec08300fe129c294401b9106008c057813f02ba234c46188d3004602bc09f815d206a220c05980b1003601f403f839103ca3454463819703360444298836f1126223444e889709da22b4041808100fe108c7a983671dd5230e46181e5075d230e70d9035010201fc46388c31e7e0d9c77048c780fa01fc29b81e70335230e46384ed12020dec46148c7920a0dec4634e1b810201fc7748f4506d23daa469c023015e04fc0ae888311a607946a088d786da244a469c023015e04fc0ae807d00fe065c0888d4106de22d2441c023015e04fc0ae88831a8223d2441c023015e04fc441836101fe40d446b88bd00fa01fc34b819b0a6214dc46d88dd093a13b482c4883804602bc09f815d206a235c03e807f032e07940f388cd11ba01f403f819d0a7a14c446988db1c360ce41b988829c37020c33c87a111ea23b427684231f11057603e807f02ba05840cb4e178d4214243d0420d809e0262105c20b041a1a1a370c07905821b8270ac47507720fc48a6842c9c27017c0fb86da9c2310dc21e852f11c9382e16781b521b1382608a833c9c0f1a6436a4e0383760302700c0e31bff06f40604dfb9eee102c7c54805900a1fc26fccff30d5d37de03284de9be314dc27f8d1f893e347a2c9c57b0b2537b669785fa9bc7191c6ebc6ef0ff137565468373166926161b98984850717dc1414d61853235826e8c051024135860438d612159215e42b837310911b9637287029b9f43a40434dcd865a0caa6e5c0cf00d503e607c8fee9b9301748484dc58b0e1a9c343428585820bb414290ac9b8742f417842f58c860bd26dfc1a5217e04ba6dec1c105be0e426dcc7a9101e1e9c3d686150bf2196c3694db38562) (ReplayFast.packedGroup 6 0x375c3d14845908a16ce59584030acf0ffc7c544c788060ffc2028fdc806f29ec01b8567128a39fc1ff83f9080616cc2638fc68b67251473f8567080610141fc83ff1bc23f7470c8fc70d9a34c42cd85b3102d39fe2b3894516573dfc4b7c4151ef925162b38844925720143d144c780420044263853507cd21160318e591cbe0fec72e47cf8c0e1b32393c063128a1c2a2d9c72721be17d22b3c5b300c6398453d80370b662114031856712560fcc3e7850d168a33b472b88170d991f3e031802100222d143e78e569293449487149458172019c0318021227e056e0ad8710925716cc8664845928616ce2d9840b07921f322d9cde1006e008400885b30ace24ac286884507d6205c6a8492b94f6378401080110f9e21168738f74902f008400883eb0c120f9a3e7c4c507d60f9c304896e8b673e041ff8f8c884f008400883eb084e0f9a249c68b025f18247fc403794f600dc6c7894b025e16cc27487cf128a175c34a86ad0fe619ac42283ff07f2124c2748503102d211601b8d8f12961f3c4a285d70b6613a434a86ad0fe619ac0978a7b00c639741f98e57098a205e25d892a8f9f16cc274812f006e363c4a5881714f6019c032806300b200840088b2b108a172c73f84c521ca38d4802851107d61a9472081410bc2165c4a485c91cba1254308846f0f9e41944a84e7f94f604bc2d98b2b00c6393672b83f31cb921165958d8f1296018c4228e6296570ffc2028f8f004200446ca84c5165536561ff87cc8b6704bc01b8e7f1c9a0ffc20284031b2a019c2d98f369c9b39fc01b8d8f1296018c7268727128a175c76c8e809c9b39fc097803700ce018c2e58ed91c9a16cc6cac727128916ce6c7894b0b6616c435687f11b2a254273fc12f006e363c4a58063125613c47a88e7f1ce20fcc73d4e7f806e363c4a5892b09e2018c7a883c90f8e39fa7a8c0371b1e252c49584f1025e0fe4202892b1cff39fc3594ef187fe3f1a097c12f1ea139de7788e769ea3018c79ace591e2f439c7be494380c63962422c5d70bba177c4a28943108a2522778cfc108163f3a097c03714f63df409784c51db23dfa097cd8f129624ac2788f7f004200441f5881700ce01940318059200a396485f8f251d963bcc0688417034a3e0c10c8f0d22121bdc2f785e50e4225244a2812f0912438276cc0371b1e252c53d84fd022620ba764cec9082a105c7ea4ec99f9e10647e84a7b94f63aca73fc7f30cd612ea6e6c5391b7f127c2674a7b94f6368e1ff8eb4965717941f54a7b80c638ba01bc559006d299e2c085a0907f1a0433a84e2806f00dc41f496f803a004409089238d1e3fe241fc063001639723eec0770fb91c9e35290dc8b8f0fe47e445c38b8e19d42e144d78a72348a01bc00b1d6a002c01b84d702ce124a26bc00b1f16002c269c4031ef9124e6c78492806f363c0328037028213e485f83f909a614442628ec902923bc2269cecf02923bda01bc00b1b1e0194031803702e620fc27b8f8a806f002c6c780370927144426287cc806f002c393806700ca008400e8011003e140c7be83f9080a37947c68f291d9a3bd47ba8f8f09ae134c06681a507d608642c685971e1e00dc34342198042004453d400b8e4e363c033806500c6008400e8011003e124c41e8ddf1cb23c947658f81082a105c8738f7f1f06002c75984c50a2240141f5814109ae134c779858d0b2e16740d286871e1a00de01b910903ee1bdc37c87210dce04bc10c833f1b99002e41e80631cb20194765848b092603fc0a280e712461bdc37c87210c4625bc74b800b02da062c5958ee2801720f40318e5900ca3b2c0a280ff001525be0318e59006a0222491c0631cb200d40328ecb028a01aa372c6e5011120e622e86cc906f1a2c36686090c06248a415c59b0d991f1684486b2890f299c3e2400b8816105c20a883d090e122c2498d8f107e20ac35987f30fe21fec3e18fe90f5e158441c883712de368c288800b1f81368e24f85391b4525be7ea8fc307ba1442422c5e10d4a42ea41cd0eb107225bc308884519f31a4c369496f80ce1a942e485770b1d1f3e1a082cf1b7d002e0328ed9034a019c79a801f0b1a167478b8037221207dc37b86f90e421b9c3e2812f042e002c1a082930f9e3ea416482891ea124be3069128907b12446c783fb07fa0ffc1f98cf912de1acc3f987fb0cd61ebc41e892f0976158407f81cb1cfd1bb637683f09cff01940318e5f02da144241ece7f07fe0fec031883d1cbd39fe1fe83ff00c6398a67cc3ff07fa018c67c8e629a63008400886050c060fa267cc3f307fe018c67c8e5688530ee42144cf98042004467c85ef07d533e669883fb0e4e33e473f868d0e4e02e405a855721a314b43664727817202d403186c10aae1c9a67ccd31098233e241ec3f307fe1a340318b451cae130441e86cd1a63008400886050b360fa241ec3ff07e6018c72b84c500ca38d471784e90b9612446c7896f0d661fec3d78d31107a050c2b04d3180ca018c698816ca16b1ebc2b05099816a029c0a081f321312056031807500f6205471684571cb520466e485031021363e6c78d412192140403180210022434472c90b521cd4346031802100220ffc1f990d0a1db018c72c83fd1cc543ae2bc858ea1d30c341d950d1a16a395a84cc06500c64342092c127024a4262873c3ff0816)))) (q (q (q (ReplayFast.packedGroup 6 0x34843eb8791079e113a40ac07b00f222ac40a882b8bfa22e240ac81511561f443f086470c2a22e240ac8151142182c423881786e2220240ac5cb0b9a17642258ff71165204e2f58ff689af03b400a802b07d6135c1f448119a5e1ac23e7c6830b891f1e3248dd70d6518d624182e10c691ef624287b38392155a3b8c36f06da26223aac3d50b251d4e2ed85d50bbe32da39ec3ff1de5131e26387c68e77131c73e87bd1d01131e2638ec88e3f31e41ea8c528b6700cc2d9400d81f60032167c06301b23262120c1f7059e0902382c4a10a491bee065847304891bd634388bb0dc31624017463395fa0dbc5e346318d26418c3694205840a1d4a2d9c0c51b9e01aa2cdc4810a42155a2b5c5370f9d15a601a8dca88b71a942df41fd83fa0952229c631017e18ca164c57912ce186c4b242ab80920d92153c6950af2422435742198af21ed43d987c31fd2163c2d586d2842f16c438241d78a7a067a0d9c539099d031e24e84b4814f19cc366408b8dea1b4a02cc7470481002e0d2800a806f42b43aa86e08023031c39d400b81a63722001c03700c6000c008800b028a051c72f400b8022002c03280631c6a100c7674011806e000c031800b00ca004471a83ff2195004601b8003028a39340338063000600dc0a28e4b1cba022c72481f721da075c010801100b20f9c1f484c10b3606ca02cc003006e051421f881501ce002c03180590a7a06cc22e84551c5a396c0658089077236d2045c003006e051407f90ed0432022c73a9098811700440108003006e0514876859d07d210fc10c84c100c6029c71680cb0016075c0338e4b01ce02dc00f839d0366183422a828b1cb6099472882c90772022c72982990eb20bb20d9c063000600dc0a28ced084d029e0318003006e05146768b45014e06ca0ebc063000600dc0a28ced168a029c01c8041007e38b472b8e490367116c5a94003801600dc0328063042e38d407388451cba0fcc23790ed1cae075c0d982ab1ca60a9c2b4800300c6085c01b80651c6a039c72e800b07e6395c2b58723210e43b40338e4b19da2d1402c85b3102e086472481f70dbe0ee472d84530d9916ce03180651c6a039c37d456980c6085c4228e5d00160fcc72b90ed19da2d14010801107ce0fa4260882a800715ac3919087042e018c0058e5d07e6395c01b80651c6a039c0018815087e4012155c06300ca38d40338e4b0042004416180d71b92204464b881483af075c10b8063001639741fe884500ce01947308569107a363c4a585b3118a0d5c1bc82aa8b67363c4a5806300ca38d40338e4b06820aaa2b5c1d7042e018c0058e5d07fa211401b80651c6a039c0338e4b02520bcc7308569107a363c4a582ab925625420ebc21700c6397401b80651c6a039c72081a501aa3f1c53b81d6854f00fc1328e4883af018c0328e35034a1cf40eb408b80ea019c0318e4b016e016400f86230dbe3f040fb8e511c920a2c14982a701160324729421780160ffc2028f8f0556033c00583ff1eb6211400583ff0f9a0aac0628e9b08b600dc0328ecd01ce019c7948de5006a018c5a282651e1e07dc41c80a7004200441f48099200a1634149871f0e82085a22dc0210022116c7e442ab806e00d4035800b080a0ffc7c786f9055615ac01b800b07fe019476680e7210e188c01a802100223f5421f845701123a6a2b5c03700160ffc0328ecd01ce019c79486f9210e1bdc01a8f8700f60ee47098f0f0df60862243c23b04d50e9e0d2812b81ce04aa179c1b302550aae6ca800b92863c5c4a1800b020b3e0c20b8f7c801700dc0328ecb1286051401a8f7d01a23b644a1803700ca3b2c0a280e7090e16cc7be80d1001615a47c081b308e20bcc2b58ddf00c61c3c0828f59075234c4366410580ce3c940318059003e0ba4161878100f201d47a08e9704d60aac144400b928600dc0328ecb028a039c0058f81036604ac4a18037006a019476581451efa034407387232036421c37e8105221212c410c8f0c85e7019476580671e4a01641ab8f67059e0d0440982f28017121c0328ecb0b663df42e584e900ce3c9429f8d8f0016252c41783a706f20d041ab88c4874f3d640e58f670752240c1d387710d6520be4a1803700ca3b2c0a285b31efa14fc005882f00ce018c174826b0a0608622d9c5b31285401601080111fab1bec1f34fcf8542021a7e1c53b1b7d3bce779840b08223f42779cfbf082e3f0a698c0b7014e00840088d310632183430583e8890f121c77946fb89620412243c943019a00dc01a8065090e3f1c37d8eca9f8f15647e34425834a1092243c943006e019476b80e7029e033401a84869f9313041f346fb834a1bea7e3c55d00153f0603c81fb0dbd3dc6063808899c314d46704f518b3e1dbe34084ce806f1dbc01b8e4d80c6393472c4f378a7e15c2164c2c3059138ee1f98e3a9c9f375c32242c98592393a37dc1490df601aa3b7c76f081600dc3e64ed98dee01aa759c2a101151dbe3b780371ee139fe2c0859e9c331fe4359476f87fe0fe401b8f748a8f1c543b785469bef07dc12045b58c3616d2378c6f10d65368e30d837f1c0d109e5a286cc806f00dc0318427098a38bc6d18eb2884f37dc0318b45084d37de0108011006e130429e83e696571a1433c84e6881f39642078f7094f7100c1fa8e56806f00dc29f8df6928b) (ReplayFast.packedGroup 6 0xa2a8bfc3c7005d217e345885ea2fb0ef421b517b8c2a33e28bcc423105d45de2ef86b2a2eb393c8345141822645028b9c6a704a216042f285c08937126c26451719bc61e8a8b7c49f0a0213228b6c61b0ba619128b5c4910bbe393c3d1451b82ee146a3a4c5eb0e9145a61de843a9f8f127c7e351678bbe177465d5165827e139a888c3732221458e3028c8aa2c318443294fc78a023f1a89bd1371575457e35385890d0d45761b28274a2b7122c2af4fbf8bba13dc8ac859099df044c7a8441389d233ba206c413081a10047df51599fe61ab28abc585044216822f0c6030b0217842cf51558d4a1a1a8a9c4830cad454602a8051099d440e3019102a29f181488f514d8bd2195a8a3c603220610ea8a2d02720d137e66fc9070a27b0dd45055117a22e420c89e5123a24628528a1c3d320ea3cfe79f87c8a0a714f4829514183ca067a89cc373227137261de8dc8a27b188434c86d29aff0c743f68d7ea2770f5441d513986ee292289bc375143144d689a837306ee292a89aca1b06ea2af2899c6690cda16fa898c5350ad9442688487c88f071e0c3f850b38af21a54859469d863a1a743334d8b8b4e16841f08d8aa25f0c4c1d650f1a1e21962896c5ef0cb144ae353835ca25314242725127894e40ba892c3771481448e1ba8ab6a2430dd4508511f8626195288ec5dd20e9446e3519044a18b431450d50ff8d2a43fa88cc6110ca9445e2bf86210bf144561b98377147944461bb8a44a21f17cc32851098f3e12ea883c4dd09ce04e4288495590762552882c3c50b15440e1e283bd0bde167a880c5810bc2168287fc5cf0d5d43f61848658a1f7120c31d50f9845a0ada876d0211ae1439635285c8a1c30c1413650df89ee13f44f450258ac2409435650dd8a720f7c6bc47d38fa61ec483850cd817a04fa865c02900560a4405f843c90f307b443c50c786de2ee27a0c0bb017a3d0285fc1c1072d36561b78d94a17700ac00c8120a15b0db454d5099893a025c2768d750d6542461b68aa09acf2a741b68ab09abf357c1b78d66a1131a2c7fc507f86e641e61b78b7897670dbc5d9506586e6306a60cc3731831418e18e8332a0af0844698504d895200ba81dc37317dd23a608088e8a00f0c2415e50058d360dfc36a4fd58d2e1aba6bac53d0fe619ac6ba4fcf879219327e4c6a509b93f1e35084dc9f831e7c3e44f71878a0ef42cf4f41852200b421e48118d2a204480e480b8ba639243a8c75110153c5e28384dc9de7174c83f4ed98bbe1ab2765c61b0ba6419266accd515dd199633284b69d931fcc3574eb38fe61aca740d0ab087939fe2f18e7e9ca71f44728c7e10c89249618289249c931a6430d86d298fb392463e4e4d8d3e16fa724c61b18e938b630a86211949384e30a862118ed382e30a86211605145e24e85168e7712ac34344c7898e1cea3cbc49d1a3a1e5c25a4dfb86f224aa6e7c4ab0276365a6e5c3d310761fca6e4c05507d536e66fd8e5e9b6b120c32a4daba0ae12ea6cac3731709363e27684ba9ae341b455b4d69820226d26b3c37316ed357e54c836d1559357605d81f29ab3159481286b29a6f184c63d46018afe18843004d31860a0af267fc5e50b41326630a9064992f0f84629c2370b491d463a887a29877186c7034b53836e030253bc3e108d125a62f785a092cb08b42d249558fe641a24a8cda70b21252e3498ff4928743ec15e492f8fe61ab2492c22d0579246611582bc9207185471548c585c218da23cc6930d2e2a4a003c479000d21e629b9090800b0b1400241c7838e33fa43ac22f18751fbe06487ee8593173416442a78b9e0a9a438c0d31f9d16d634c85b4906f007441b486f879e40ea17ac0d705e921a602f8e0a8fab033c3ea42cf80fa0b3a432c03b1d6520be30a8db88fb31a3483c47cb81a61f2a2cdc1c30b351c9e01c8f708c9b14f44974369838a0da205cc5cd12cd00861bf903c803f01dc03d8d691ace01e46af82dd1aba448c6b8867b0ce620ba00ec01f016e0a4400e80b520be431c0328063200e1934075870f00421b0405c843d0e2211d439380671a6e0b0c0d5807110de1f6488b839a801b070c00647a98222412a3c5c7a90f161132430c48505c20302417c5b10b92112a3c5c37710c21e2c03d807510ca21d4301882f10d121963c5807b00ea182c303882f12ad21864b4860710e121761bc90d690b3123c2af485586e60dbc46547a9889a1ea41b788ea908b0dbc1bb884e907b0c141d8481590e2182c4aa47a986de0ddc3d4860b109d1ea61b7878b00f601d403c87a91ab217fa3ebc1ed20991ea62bd88e08f171e2c30586090fad1e2e3c589190c1a0ddc434478b8f161ea440a860510570ddc43a48158f521f5e1bb88588f53181c30689248f170ddc2ed86cb0f1618344388d210af61f4c3eb87d10ea21ec43d487af0fc241d42c7837310ba0f2442a881510f220ac274850b10ca124441cc5650c92072c17483b290571b2c6d5481580ee01ec35786b30cba13a428d84c9094e21823c5c36f11a1113640a883d115e20e4423844d1116182445088ab0bb62112226c07b00ea20f4457848d089a1e2c3c4882b115520e603d80750c16183441c48459a4215ec3e9829f0f621642415c83d115e01ec03c882a907b01ec03a883c902b01ec03a8815115e20f63028603107322ac44588a1105f)) (q (ReplayFast.packedGroup 6 0x3a46041929c9d1b440c8a9843c9d0b1b04958429d9d0a3cf4748829d1e0d3a16742829505423a32742ce8505323c12959c37f06fa2872958c0b720ed1c06385807112921c02957c11103e54ab67cc8f9b0da23db2919c18524654aae16a828ca0ef129c83b52a9a20610da953c37907294a961b68a38813f41f404f829921c54a8e0ff828ea54306fc07a813ea53f07047f7401d803a066c0cf807f211e03bc692805300e24a761de802ea53713dc2788b9aa53310ec2c183bd0b494a5e1bb836f14594a561b8836f14354a4e18682bc99fb11dc67e51c385be0a424a4d07d1291423e01680290d823fbc84780bd16d744fc03846d78dae40f45b544dda3861372948c2e70c754a069408a7c96e72f741bd8b72a51f13a426f528d9fde0662944c531095e0614944928ba38614a2944c531247e149421b8185203149260c185249b6b36d421c4b8786e20dd45c35139a49244e2003cf971f2a3d147bf8f89077216ac2fb8006a50f2e1c13d8c24a50b071c0b65283815602a41cb528199ae09ec5ee527f87fa105c72c473b8d521cea93ec5a10d060cda93dc5a10d06160c2c2833b24e7042c017526da4da12140e181850aad48d61918325005d40a61ed9028816f0c9c939406780ce02dc91a527994c213ac52a5277894e48fa93ac5510ae1441e3549106a4e70ca401752719f023e341ff8e60a4df48ac329905d00e13fb63498feca4db12140d780bb0c75496e3f987f10cd63fa492d86d51562492c1b780c716f1022e349808aa0530474814526b8a761284294818d1a7949a60e98c68a48349048c15139970a0e0459c4c69891615924f2d13913ca13e4634526586b249941ae50cf80e2425c8678198a4cf2e1c1b78abca4cb07141cb5029a0520cec191802ea4c73e443688f68a4c3047419e41818302041c0ed8196a4bf1aa425583290d0d496e36a925b0da5497629d901ea4a7494c8d4c4f12351496e802837d163a150458d5259812e212a92bc13906ad4956088833c9b37366c2884c0f89da2c625fbd1a517ee13ac60751a589e24692929cc8509d632ca928c1e70ae52dae34c8b6aa49f3dac7ae83a31ded49361bd89baa4972ddc1c08b2ca4930dfc1be8b269b2f04f46cb52478a6e322a078c0f101e61a1a922c0ad017a07ca921c1bb072d49060de81989a0b14f4682523f8a62148a91ecb7916ea476c5bb523b83e6065a91cc37d18752ac65588aaf15562ab491bc54123b548d603280b5072e0d5a919c4af0a4948c62a8813d09cd468e35787a3234548be2458acaa45b08b415d47518ea233e2915c5370d9948a630a902aa44f1194687842f2029484627e898c9dab13c427e897893c313c427e89e09da7008c9084e379daa38dc1ff8ed2a44b138c67284dca44715ec3b1522184ee10842ff521f8af617e290ec273167e09b290dc5d1199948660f68d80a327468435647bfa3261efa90bd205066d485625490ab078d484e30a8de320d148460098121231139463e18e50853f1734309829ea41f14ec26546198c324212866d1e7219948360f28d80a417185424885db2055482635286870dc3161c37051bf8b1246fa24dc3c9093547e630a91f89c3338642c85207858a035c8395205843e08bc01752038d524152900c60508d11d561ea91090ea947fe2548dc4a3fb0dcc54451fb81ae0a128fcc5d9053d38663ca8e18853f0a7c3f087c30fa2387c14d91f08fa71f4c8f851c7a38e1aca01bc2c1006d35fe34b8d7ea3ef1ab48e3cff31c3d3f2e30786cc94430dd451046b78d6e1f02716cfcb0fbd025604a81d6996338b48e38cb08e8713ac3a147b18f621eda8fac5011a45258e4b186d6a2c714f48b15083a3e2420c36c4951823a0ce214fc57b0c8e0a5c14f895123e1464e1b991928f7f1efc55c51f386e62bfa8f8c57b0bf547be2e586b88f7f0ddc523472d82ae159439687be8e8712443a151258922176c8338e509d03120c7404d9d9b3a11222f3c5010bcd44868928373224144968928ab2a247444489151ed81fe12ea8f5ca3b06ee2aaa025c1990336012c0904fed9fda1ac280ec421203947a68ea855ea3cf120421c51e58462168a8f1c4a90d0d478630a9170a3bf10841e4845ea3bb046411c833aa3b70f3424584eb23b340e406351d78f4a1e6c06351d58f5e1fa28e9c0db23a3013c0ce51cf8c2a40128e6c6790d71472e1758646a39317c435c51c78c26329a8e2c6150d361b4a8e1c481086d47068b68dd71de5234e08088d2a37f092c2e251bd8b02168a8ddc603220146e624e842309d60f3424584b508921e3c3ce51b7879a031a813d0270d61036e0cc819d01b602628dac48f2367185432251b1802e00b41f351af809209ba8d6c5ef0466169a89ec3d90b4944e627989e49bdb37b43575137a27244da88ad115227a2ab253bc53d0c12025453b51ab892245b28d4c4f718d5469e30a8394a34b13dc5f651a38d2a2c1a4f6c9ed15e613ac56d49ed89ee13c456849e593da13ac4f251a18d261a5c34a8b6ca33f161411085a4a33b15fc30985faa3370dd450151998bbe175458251978b8a16fc1278636a32b14ec8b74e4f891a393a8c9ca1706ea2ae28c8c1bb0331463e2ef8b08a31b1854318518b814a02bc0f98802a31301fc03e819ca30f1614107518583e6066a866c439219a139a8c1c199033a036c0f9518185aa) (ReplayFast.packedGroup 6 0x3d747888e9d0ffe3caa003c6030bde001c118927c804701fc03e8f04800f180c0338007012e08b4803400780ce14f421f85ef0c7a008c41b80068047180c87886510bc243ec22f40078c0617bc033853d000e3d4c32c831521e21944345876907c2455c1ec802f03be061c2a7862d1b9e056c01141df8c0617bc32c83150a0e15b42ba81df2021056e32c831521e219447a9853d030e120c0ad418783d649d4060400780ce0f8429e86030bde455c00383dd0d22167c34084cf021a03f40c0c003005d03f603e808308cd001e00180fd0ed217bc0038511258204d67bb8f9507ee3dfa003c0fd0a22019c3b483e10c0617bc8ab83d90302001c2c08599004604c609d883e8047008c055830122b903ee09d84e2804709546d2831504d9001e30185ef22ae03f4003828f00ce14f430185ef22ae0f843b483d9030212bc0c285291b060394011868b1d0a14441c992c11f163ba47a28e9d1efe3dac2378077035a337c16580cb00c2426a07ac13b06b9001e3b492c10c0617bc8ab806707c21da407e83d903021444345800709561a9407a80f701f503d625584e2800f180c2f79157051e03d403383e10ed203f41ec818101ca144421f868b0956001c076813b01ee04d41c980711f123ba47a28f6b0d0e337c26d87371f263dfc0c384770a2a10a2003c4ab0c0617bc2d080e5000e1aa427140078c0617bc8ab828f0c7a0e4c7748f451d9e3dac1658cdf0e6242e409883411e56095c12a8e8d05ca001a1adc0b70e7503d63b492c10c0617bc8ab828f00ce0f843b480fd07b2060429e843f0c7a03d207dcdeb0d0d03d607d80f50a22138c33986a90d4a0e4c8c28f451ed60b2c26f926d000d060601792b700fe01f405280af247503f6033853d0bde180c07e83dd19dd03f6001806707c214f430185ef22ae03f42cf86810cf61a0c2c1818106b600bc80c81af80fe020c05781af0a4d060630185ef01fa167c2c186830d02455c03383e10a7a11a403e802f020e48f430185ef0b3e14f407a85830cea1a04301818108bd0d6e08381852479060680a84e6826704cc1ae40fd80ce03f433d8603211104d629e813481fb019c301853d1c42019c1f086030bde455c1ec802f020e14f407e84af030a344c09acd83033903f603383e10c0617bc8ab83d9005e041c2d087690d1612ac09a8181106602dc1ad873b01fa42a485f48338a7a0e4c03886cc8303019c1ec87690bde360c746843d202a0604180826309060e5c9389135255a49fc93143e18c060f848d647698bde180c3b440678c0617bc87e80668df7036404c46918b060f6c2cf415ba4de48ac131825702b500160648004846714c467942218b4e16842c183e680cf180c2f780670cb1083e27b84fd1065019e30180672202098c5a286910a763542033d2ab0466019c2c2822104920c9c1074067862a180c2f78313060208cc37d820d0d2214ec03383e307b61a2c614810d20324aa4915801d212e01c2614c6030bde0c4c18082330df6019c348853b0c061a2c91586c1228e433a37dc5a70b3e095c932406784660c5434885ef07c6019c08984c506ca131a033c3e307b64aac18a8313257e019c05b86fb0b0a0884124820e8df714ec1f1820d033e4afc1ed86030d16407c39784268467180c34586fb04c62d1491586fb044208cc18986910a7617bc30180031852167c3408583099e0434089918b005d30a637d83130006098c1108233062a1a442f783db1e7630a4274918b24b930a629d9107098a30a2883c09901b6067c0db81f29e7740d434846fb86020c5434885ef0c06169c2d083e3041a1a042c282550df636961b282708df714ec08984cb033e1cbc13846918c0644b43018691235a17bc189859f0b0619ec8cf868b24564b0400186fb0a624ad2348c5ef0c061a4432c4d6b83da3422348c6910bde180c3458da50b32098c12b8d6b02b648aa4cec37d1339369634885ef0c061a2c2d0867b2455352e301912c98533e547bf84051cbd1a46301912d0d22180c2f78d4b06260c541808c290466166496083e71ad6009c00186fb19e748fc2948d070386030237dd135226e1bec1ba8f3a98531a4430185ef0d1636942d046918c0617bc32c86910c0617bc6a5830119e6166412b8c291b371a9c2e24c299852441a679c3010d22180c2f786c51a961a2c88085a10d0619d46798c290092366c26346918c0617bc32c86030bde1da429886c50d164b0c96091350d2218443284691a0460f9c016832b19e61a441e4913724b6410a961c3010c0617bc00b82330092440412a8270a58327b41b98bf6a0530f8c81452bf8a764624089918aa57b161411285a0a4cb1a0c33a92649abb02ac6ae52bb836e3fba95cc19f033603bc6e852b780a6048295ac15d251200ba614c651090a18ea5b9cb7318514ac6877829105c2195a94ec4a9078d48f609a80fc956316cc72a40b580fe3fbc05a802e8df72ac41b78b7b16f2150491e403d807a1bea8f1c6a923c5475e0bd865485fb0aec15e82fd052146162cd84de8a2f475c28b4f07833e066c0858f06a2a70c846e2510389f630aa869c36d14093aa62a488e48dd33aa472090d31c5d027e385809f0dd13cf66da80709e77410c3f88fe91e760df41b7904f141e15045064f3b86e62812783c07f005d3c0e0dd928303e5218e79d88631e053c1605280af2309))) (q (q (ReplayFast.packedGroup 6 0xdb451b51398c0e0c249724bd1996e0dc41ba8a9496672ccc5e8837b16d944a65b28c1b06f62f227fccff916620e045be4ff986fe0df458f4ebd96660dfc1be8b20939f273c50f8a250702292a4e7d2b314460dec51c49a5933a49344e7499d933a2692720cef71c82053475e4b73a2722dca7fbcfe716c91b7606686dc9ce70db45144a6192f2298209ec13d0d52138266ec531249132de1b9837706de28923b8c771134e0dcc4c3471f8e3e32da443c887057526764ce899e835f155c0d780c0924b2d3c5d3837b17f122f635088bc90ef0ffc1f98e728d77005c01683ea87231aec43b839112171aac00348e3893e455235dc3910bba1aea451c11d19b91aee35d88a311c60dcc48548e38d76228c43b8eeb06ee21aa35dc8e310ee1aec1b8886a90ef21dc49248e784a209ca43bcff7245a239c43b4ff78bbe0e4266ec53b2311256608891889127004c012823b110e224a492c3910bba177c4ac4913891e1592476c69310d903f630480fc90e721cc47646bb80fa020430386ba91f701f404086ba900301f403f880081fb14e41ee80fc919b182c492485790ae01f40408cdc910f004c01288cc90af215c1bb8375110d0a1606b828491e30dc447148e786e223c246dc0b1015e4be2466c309047506be36080b3035d22f628086bc90f718347fc439187224bfc43d439191b644a405880af004a095449d83911226233447388fb117a498a489d12912760db484d891291b7172c7fb887a91af19e434185be90f744a447a887b11b6235a43dc87b11e944a689488b506de23d2449c07d0102224a982ceef02923b1a758c1451d6122f61be837f117944a62e591291006172c98280af014a149c0f95305816202bc86192f987364be2351c6a30d7948b6305807d010248b23e7c6790f9d4c0e052801306c94c0646b88f4a5ff172c86152fd893e13fc27152fb898a0faa97ccd2910494bde12885c50d060d626c5c6091b154bd6016802b06554bce304859ea5e3094418485e904d94bbe1149254a5db181c64552eba2b241c2974c5dd254d4b9e04b860d061a3fe485083aca05b11a423283c9084240b2886c1e5022636ba0c1c0970c1a06140c1802f25ce443480952e78c1a0bec21884649aa3182c6a84c538c160f8c62952e584520ada79dc5db1e754b8e1ea9070a5c3037c59f52df8b9217d2096c0e702594b763e18594a5b707b42b752d983ca0eca96bc2c304854b566ef83ff1bc906c60d8812aa5a713c427e85dd13bd4b4618086509bdb15fc30985d31bd94b3e174883299ef1a3467b451d8786147421e52cd862207a41d952cb907624ba7e2c42308763f12649c01719254b262468f74a58f0dbc4d752c58c160af2961c22d0c16168295ec53907ba13221adc35b005d0c06242830092ab0f342ee8954a56b0e8c162874aa55b127c354813909c5434634686c121a133e62a08cf89d53143426846fb8a763aa2021c0430df54aa65b583bd00e11ade24e857b07aa163c21186b6a54f44742789158a4eb39d429984ff24e3014c264526f8c2a17ea373c4850eb908563a38d490dce1d6c10a526d8c12169a932c53b099d40ae2e6861b0d3240aa931cf670b5e3c8292dcda5140146fe35291bf203e00ba599cc2116fe0e0459942e185c20a4291ec25104d948ee1e7858e90cb17cc272474190ca1922383c7410e0d1d7617386368e7f1cfc3ae50dba1b605540a48ece9d77009c1f4428b84160a2a75ccebb07fe3ae2919c29905820bb2144c20b051146b600a91aca40f285c8e6c36f14690a160fc8295050946b601583e8a30b00b4015832b1175460e06f81b903e545768c181b90331455e0228120a2a7037c0f94cff88fe11cc2af43478b0233fa02fc05d00be0d1a8a3c24704d544de30382b6a25b18742a186d2a20f0ba43244173827205ca880d01f016e480a87dc36f144d43c602a823aa19f18b42e0509b8b96432284bc231239a0cda844d235005e042419c501f8b0e1712808c11d209540063608531191525e6800897d09da25e2530ca5514c213bc4c0500189f613d45284fd98d1e454a7c9c61b0ba638aa79dc48d079e1f8e32287e30b1d3c165da838116a93ba630a8df9243e11043224deb8c3637aa754cfe5099111c623881b5240d3a360f0838f07553a161bc823d06b120363d5880c9ca708c46744deb8b9a02e46d287c306f21f848004da59876296405c4d63902617c48618d138e5209b2682c1e5075533f606b847120e520ce2bd87950f5a20cc2c84cf38c2a4a9c1d882e922e133be72985f8992f01547484c6586e627b2614c7c30cd6165419884b88e0b14b438249699e560d047b5423f847e16da452c53b1ac51fd627b87f520a121c63778fd890cb375c3574837828a050c7234833a3e2084413b82b68edf182c3b785a4900b082c14842c98d320b2239dc03910e10bd616382f4874f050c1d345278d42149a39bc53f19f91cc604b8d048bc3183464b45998c122292167c1c9059d15b6064886488c714ac75444618a6248ca13ec60b2579049602e812484331a6410c40a384fa028a185c4630d96118217dc30b05f60302293c5050d79136e591836f151912ae02983e688ef0c9419c4467842216521f0c60312d10c0616d8e00859713c427b8c6483d73adc72f81451d9d077e4029068830f02ac056863682b702ec05e863680cf) (ReplayFast.packedGroup 6 0x1c4e1d28d588d7f1b0486045e38c2245ca0c1c1831ae10fb63038cf687a314ec81b4183901a33641f68b0b101e1c4c58483d1161a178c57184a719ba49dc219853d0a4a427445488ad0c1a025c17d89190305178e349876319a913961c08eca87db2a8c34483d10a7a1c4c584876315de082456b83ed0792265457c86090d9a39fc3608b0108a62c3457186990c3615042728e2687db1d8c577871316121244344853d07da1dec20f8de10d7d0fb63b18aef0cd6419c0638af915c618241f643d195920f445858aa30ec62bbc3898b09091e2c343c8853f0bc6157c32d86990d361ed45808a8d0f86333491d8af88f232c3456483d116161d8c57787131612123c3c88ae30a82476c7ed850115ad1e4656483d116162a8c3b18aef0e262c24247927708423f1c56b83cd0f7636743c881cb0fd2441a1e8c76315de1c4c584848f114e22ac55b87f30ff21fec3c686ef0f5e157c2b2853f03522c3466c85410a860a4c86d8ae3261e192493b861f01a6108487987bb1a4e188c1e88086956f1c4c66c90db0d652a8e389933b161126561e483d3232a2b5a389c76319b2181c1868aef15462b5c93389951b6a2b24245903519ee01c485082470e25201e2a0880695472a8c7f18b0a954720344858af90bba4164759499599b21a34973480d8ec62bbc27b84f9101a2c2a35fc6bf19b1203e29f8b0d0d26178a3a4c60521a1178e2f184e50e924c3466c4749a246178c272860721f9178e27285e90bc617cc58545e39602172c3b18aef161a13dc828863103be1fec30887af22b62b248a78ab706fa2a8a272c74915f213945858b090ec61bcc57744e596122c342f185f11602392440787af09ca1d8c57784e920b5178e35085810bc642dc72682e520d9094e129906c901b385c4ca474996122034580876315de12443798b0b0e9213a4280855f15ae419c3da480d961a173472485792056203440487c307e6163a3b1c7631f9a2c2a3b1c7631619378e3068cf6942b378c35747638ec6463c50a43178a6e0c5a836c4850c6d2856836853f115222b4495837915460df455b81ed07620dc450a90f90aa20bea87cc54f20d9436e58490db0bb243e2836d06d0fae2ada99ed2b905794cee2ea881316014b6e29b92daa44f186c34c8e2ca20f441c1d951b789e246da6abc5331aad43e61a38af88ec735c43b187d69f833f042c749558a6a15c23b1c76309d24ce458584f126762b5a3b1c955267a19442e59339161643e43f987c30bde17a457c8b010af21d8c564858f07a6489c56b533da6722c2c29f86110a6e4cf4274808b16194cf630893391616255429f88a9115a15d496885cb0ea22c3299dc8ad11522554299857525a2172c34693391616153c24f8b0d09921e8c585853f0fe23fa4827837925521b32913c9550a66152473a84ff244e06442ba53398be6149a4aad339161a180c57c860515921b2c99d8b0b0aea13a427f895515ad4cee36585050ae94ce630381ed224543e68348b0c99b328541b88aa299af182c18290f8999b178c8614cc9999233343108cd29993185430d8cc899a3334466c861319ad4c169828e54842b07dc15080c90076085299bc55519b916262c48290901b15e4724880d0b69394630a8e5120e138b67168644a66b186c3f152d1a5a21962999c53909914cc626290baa5f7014c97d40e381c607ca997c4e301da4892090c053098a408c090532d8be2430a995c6030b414ca6135932785c6095236cc61b0db14c9610890b2946f0dbc51b4f09863e1fb25cfc5eb173d055e02e805b02ad3b0e7808f0906823b0a991c20706554c7e1e984b898630f4c1e78c30a637000c98d931f0fcb0c441d946d98fca1b62990cb0f06de2f628bfc11b098a45fa98fc2e703920e5a98ec48525214c6e0e482e719b601fc1cb819b1a2a14c417b44258292109285dc05321760faa98cc053197d4c5e8e28a5994b241c28f8c61523e14c5623d83f0a09b09ec8ce40f381e64132933c60721a1486e6bb823525f13046608837315e94156352825120aa04e434284e28ea71d4c90d85dd0bae32d290dc753243633026cec48b1b3a31a22a6c54d19b9486e2c687532435456693385dd22b14c4e016828ea62317641ca530f891e1912331c7c30ec2198c2c850078c0e08ac803530d8c0e0c3432c530ba46a0cea482c9050b450f7e1ea858e83670f7c0d9530999d2014482545bf8b0e16fa25bc65d096d2ece5d98ae89d4708a46744e358c1a0af26ffc083090237fa717cecd1d6a051472e41eb97b60dbc588415383863fba0a3c1eb028e3a8c0a98e34828f05340a38e2ea60f27444e984ed13b11d2e163874a9beb1b9c6fa47e38b9a15e43f150db9602174c5844e41a1b6390295ec49f25794bfe8548396a5f3182c2d24a5b976a0dc452d44678792119a053c669014d4b961b88a9ca5670dbc5df52678bba1652931c3d724c949663069258868f182c11683469c070b9c70149a588ae45a24cec99d134a0dfc1c089a699cf0354673524d88ae0832178c29305e1492668d83aa84830d0412041a7834e0b143c051138b5e090a28ec4810a391fde06b84730c8612643fb82f09de3444c27348978b7a225a73dc08f033d39c673d8ef11ce139ee1f983f91cf527964f289dd89e213f427b89dc9ab7499c1b68d5aa45b0dbc5bb515589ea13ec6314a499492)) (q (ReplayFast.packedGroup 6 0xc8df42fb80060bea7f2c00321110c0600183008467000c1194fdb800649ea748c0031d213c1e0018f069fb3000c92e4fd1800648d27e3c003205102de00180b69f63000c9024d8b8006362a37ac0030de93e2600191489c03000c700430f80060c3a68bc0031a2d21d6001887499b7000c66d40c1800603027a8c0031fc93d3613286549e7f3f3c8384ef78422387a779c003017a422a767c27705d2404a765c2111cf138d67e7883a8bb3176471a4ec1822236ba75dc66107bd3ade3068c8a9d630f543b1865b0cba3cfc2c748718ff221c41d84eada27624ba747c4f51c69146e04b8731033a108428d4e79860a20ba73bc60d012e0aea323c6ef259e191a6d4c4231b5139c61148305067a09d4727c165076538d689d8eb29c4f14fc3eb4df58006485a6f6d1d5261d364695d819e9acb0f5c9994d2f800604649394cd380524aea668ced90bbe393a633d0b50f912d4e11a860b24f928a608e8d650d0a499250ac0390021049e09381b5068925a63028d988fa709ec3e9487d8a5a3642430c5d310c121de3058cf690c31a543098a14905f025c71a47cd92d23b3a39ec11d24ca1a1419c47338c261912390c5790b9a163a38ec05323a1045e28181168b8f1c6473e85c71fa1045e08b868511491c6e12d92de85bf0b7c56b47198e7a21dc73c4717891612445ca46fd8c120f7429c8f508c2f185c2448644810f021c32246f79f7a3ec42fb8f4c8db70b7415b45f9a2ce32f42ed8cd28ad301fc5a9428381ae0a0a269c4d31d36035c74744d38192032c7ad44b786de28a2257ccaf09e2319a256c09d00e110061f583e706b7182453342d386de2f3214ac6a909c620fc33e868523c60d6a144cca1198a330465e882f191900be3608687095e12b401741fb87863f620e3cdf500e1058633584b682531abc3f987d1142a0a542fd41038d2a37b2074ceb11ca9033e6588ca8813702044304087888217e2032cfe71fd64012031cef31a5e467202dc7530bea3e52026c129032d010619c8325067a412c75a832d00b61c5c031804d05a63b3407380651eea0104081814125c1019633c86850e5e138a031c05b0e2e1bdc19e822920963ad41968de71dea018c72e8267010e3e3c06c80430a7a06640328ecd01ce050c08180411eea21f44914065a542058c7c584011ef9018e01a80cd029e01aa02dc339064a0cf4100904b1d6a0cb40318ef500b6397401a80cd029e01ac37c90870206039c0748ecd1dce01940df81c724ee325c3e6405ba14a0cf41148339064a016a031d0a5067a08a419c8325009a016e031825904ce098c0438f291f1e3d6c03e82c3240a4c4c7a181fb22263df2026c339064a0cf475a832d1cba016c01a804d1d9a38bc07381030e2e1c7437e806b0ad2026c06280031eb63a6c877825700fa3d0c79486db24090136825804d254205842698f8a809b0ce4192904b1d6a01340a08cd0809b412c00d80651d6a3b9c0748077006a016c19c8325067a080419681030e2e0a2406280cf1d363d6c026825721de00bc7948f430db70ed436d42899d6a0cb401a8ee701d21c6408140879d360ce419286790d0a0cf48258eb5065a0a24043819705a63b32144ce9b1d6a0cb4825833d06721a1433c80871d9a0b4c094c733037d021e1318f5b010e05040a192e11de9021e07380c9007237946f381030e2e1c6c3908703010e0a647a1820505123ca40948f6899a3053c09f81b91de9073e7cb8f111f163dfc0e78f2a999333246684de18d0a128c25292051ac9370e1ea910907bd36760e1848120be00ac89f45c18cf21a0c2e04d738c1a11a26b8c22d25f135662e88579247534e6241843689f334e427c84f315a134e64c784eb13193376247864899b3082c15a4cd589da230a666c0131d7530de1848d4a827b154409e4bd180fa0ad25b4c5dd17f9087610e822b005d2c3606982ed0e7e076248fc49f123d2c2e75688371d812c265c484ed17192c0627a910295f3305c1b68bc495df097c16e82b495cf305c1b98afa95c73fe48944ad78cf219c433f868510092b2634186790cfe1a1410582dd05c2170255bc36f15cd2a8e3468b68951b12442468c3690ef0ff443b48e38d1a238a53dc0c924651b760d286dc8a6b00a429a41ad91464afa002c1ad000910a623a84288b7f1a942df499582d21f6a48cc29317a1027e850809e915b0c3489b48ab82be460a454c5032559229e352901e901f120c46247f78c0e4a4a3f4c52d1ae51eee24f9274837f06fc83d474f8be2425a36bc6730cf61714229464383fe4ac2119c4a7046515d682786d685fb181c17e450d8a1a34e229ac015251111f6360907688af1aa491842f5864e457a178c05120810b4612390351b05085e29a8574839f085c0e78e9c842f07dc10b82d107fe397c1fe8f95042a09a47ae41cf83ee085c1f98f771a921d6c1688211047a073c7c484570f763d7413580d70c860bc402141cf83ee085c3a785b107e63ddc027880f1a921d6c3b6874705a211f403083b907fe1eec72f8f5d01b2091c06b82f50fee1fa43f381cf1ded203e2d88611047a01d403d844b1d3a3e242e185e51f160fcc7bb880d809e0ef422b83e88fd305940af8eb71d9e00fc07386de8f770ffc1fe8e5f04d23e523c8c0c91b86021a207c40f14f639c2207c40f1ced1dee08d810d0dc11d8e1ea84ed2595) (q (ReplayFast.packedGroup 6 0x45fe3178ae70b964196347822922722b2419b4ae795ce17748bf4ae795ce4b4c3498ae70c5e177482187f30cd641942ef89f315f631bc08083730666305c1088305105e3f4c881c3cd1891419683283090c0e172c90491bf22062aca8dfc373237d41960368a8906de2c7a573c62f15ce476c2ee85df198648248324ae78c5e2b9c2ee92710bbe13c463752718bba482485784f106e62b4a857c4f117dd2b9e31785dd22c242bc2ef8ae6a15f1774317916124e2172c3038309220618bc2ee9161237e42ba938c06d2475458618292d8a2074584032462f8c5e177403685cb2206412492ed12f1b020c4c0dd921d873646be055824f243941268d79048a207177c534462f80da177c2ee85cb24ba29a40f0c3931b0207841cd862f2205497692e925f8bba41242ee91af86ea46ba92ec5df0bba44bc534ca6924af0dc45e24e8d89fa13c44ef4a118bba28bc50883711d1928be1b78377145d48ee8fe8b30a46b0db4559523384b20d7290bc3db1fb124162eb8bcc8dfb0f6497942d387ba4bca036c2d3242e01b472989050bbe48ca2d1c2310b450b4e2ef82d28b3f14ec2e586090dfa49b4086859e85a7175c90b82d3120a01b2919c5d7160548c61828744a437284c1b88aa0a39b0ddc1b78a309b9f373c85bca1706e22a926e7c3772399241635485cb0ccb094485b43338d621fcc33587610cca0cca2d1c3910b96168c48285830b0a043a348c48b224d12be27b84ae8b3f172c348868b0722167c340867b0cea373a09ec49f09fe04f290bc90b00d903ee35480fa8b4f0e442e585a70b420f8c6bb52098b964c32902c503257940c681880f0a3c7457c89f51d5956a0dbc5bf4a4394860dc45bf51d1a062497a8dfc36f16f946be1b88b7ca26f0db45e44a4193d213b44ef406d8bba01b41b9836d153e3a8c1ba8a2e80db01b45be836f15663a8c520513184160ada867c36d06ea28c248fc373160d14ae29586cc80db44dc90c806c8133005404c406da26e247c89890cf00da1aac2e58313071a1aa48d7863b02f6121481b8351243946be2e58313071a18ec0bd84850a2248741a884dea263483489b50cfa26e172c8815037893e139a5b4c4a7266d247e89791368fd302a405685568cb31a3436084a10d0d18b6099818089c30db454c44d786ea28b208fc685069e139a087c11f021d132e29d86810ef6132a099d271099501b689b85cb04a201b4099831304da239c231d2e1076504ce89b813308c642bc1b68e8c826701b40994463a26e01b42e58251114e0e4423184e906e6433c27d84f523aa19643dd891f07d218148989037042d118e2e582510b860dcc3f4913700da433c8e890430fe23fa434985cb04a2229c35383910c2218b436a808b06f214fc5b5846316d223a432c868d093e1eec27f891f016e401426b84e08cb317745f744638c5e18b429584631a0210dc2b88659062a15a23f4d1d10b9609443f485c2a24f1a4c2a09026a19f17744e247e9a3aa44dc03690430fe23fa43558611011633e429f8b69224e1fa42884ff98f7613fc1f4891e9b9f0bc426747e9893e18b42e58251114e0e443f484371b9e43747f5406f80aa46ba036c2510d4e0e442e5813924063fe492b806f0b8201b43178271248601440b650af8bba2aca746c5dd153d04ce12886a70b9642ba037c5cb0626239c91e804704a21a9c1c88133237e3a3403786e1071a433c06050af864242ba8edc5dd15fd47562ee8c06a3a3177460d50af86b20d7494181c5215e48728dfc6a70b964bda89bc5dd226d463e8c7919d86e60db4552519186de2eea8c7cb8306de2ae28c1c549224d043e0878180a2ff2bfc8b9c36f179104ce1948132a07740ec569454b8a961f5a89bc5df226e2f14751837114d144de2ef913715f5459e0868180a2bf0dcc1b68a9ea2bb2a7c1b88a10a27f44fc5be4a4186e229028a4cc1510da306a89fc36f156544ee190904b227603b41ae513b9f6233a289bc36f1789372641792591b921932894c4a9200907c60f887e4a247024c1f45113850a1912883c1ed19e544061929100a2070c4c32b46598c0a1962877c4ff123d347e29d8d1e91cb14c487788e4a20314dc0f38d090ad6338402192850ae143e64518de0a1df144495084dea1b7025c29e819aa16b18144915089823a2142268c305228e34c2252c4d1012e1292323c6150c8d15ce0f385490ae5146e29e851a82e314dc0f38199037e05c27b9c20b051d3a0624f9004897b0be418380c088bf14e434686871d0212f422f4d3d869609aa252c53b1a7a132c2528d90888b11147b9844308823a527b9cf73088e3a62222ce9b1f0e11147ba4d919b220672268c53b1a7a132c26884a509460fa4844804f1b21429694f83b0839b0b1c0e690a183a241ca84bc501208d422e8c283e8a1131c741f4507b838a139a83bc5f520cf09c4667826ca0b709c41368049199d4146054820ca09f4a848ae5041848e0ac413740af815e3bce05d8ef2813707048c840038006026a2b4c0030ad10a560018294805f000c01742f180060bc26f0c0031bc10876001821c8ef7000c3bd503780064b42815c00322fd40a6001930aa03f000c90d4dff800637fa079c00301e51b8600186e0a00b000c9044ff980064402181c0030605325e0018c969c07000c7014d77800635da0d7c003035d1bee00186fa9fd7) (ReplayFast.packedGroup 6 0x24f434288a509e224121b3c35b022e0d9c52283430f5249548248a1d04221a5c8fb4367a5de0d6e3558617120e0d6c2748d1f14c224141ba837109da2dea1adc9070c2e045c5228de1120a0d6c7298ce92096412410880ff1c3e47dc3e4865d06cd0d6e30b8a1d0d2e185c4838117148a378448286ab0a224a9c82485e50b0208c41ad91bb23ca3c6c8d88a67051e3f747aa8491091a0a6c5264de1a02206b408e8de1143a499434b83c925d641241188fc6920f185c4838df1166139ce1ba836d12e92cc676a8375121313c427e89be920f185c08b8a45120e084411891c72091241e30b8df1120a045c6748a1d0d2e1ab43f9866b20b241242f2858123ca12ee1e4900f09752416482890386ea39ca30cc5e52379185e3558903211227944818ea304520d1c7e79137180e0d1c59889c51ffa1fec3d787f90dde1a5c60a890712120a4c08b921d182e124430b86f30c8a19242b281a90c3144de7e79089022e3acc08b87c320b249d49118f3f17bd3f3e4818229068e045c1b686b30ff61ebc7e78bb51362074c2b28347243a444e2488bc49f9f045c1b686b30fe61f0c84489031f9e045c8388f3f14752cb61b68b2d20e22ed44d89269171d2cb61b68bb9136a49a493d49039d4608a490e927d222644dc278836d022e49d49398b2d12062fe289bc4f109fa26aa889d27d045248747518347226e444c5988c170d2e3f9c3f88fe92291444e08b8ea322261fcc35690690d2e2cea89bd27d045248747518347022e0db435987f30fe23fa493f8bc3163e2f1434b9136a4ff3a8c08b9113a0b2045c93a911324e549f675186a51cea127c27f932e9f9f0db408b8bb924ea3ac441d8fcf17253f1e4518fc6948b49f45228371170149f61ba836d14650d6e2f2835aa4f72f9c1b68b92a4eb2e841b68bf2a4e72e8c1b68bf4a22749cc5fc9113165949ce1b68ba700ca2c62938c6ad0fe61f0c9759059244628ec1b68bdea26f2b8c8a4886d226d48762f4921c90b70c141a3908907ca1d14288885aa4bf1a9434185c8a4a30af492882baa4bb39dc417925185f20a4242dc8510232216c130840e90b7251c114826b048e0d9442d80ab15ad492e3d186470ff148d61e983cf13a148763038309170507862f481e1225d47fe6f0926316ed41ee8978d8103760c4c2f4921ca05f13c427e89e694770f4c1e78b888c5f18bc51d4925924a492c1bf836d163109b6955826c895f1aac257446788ce1cf2802c55120f53ec6674821f2612412c079930906421a9c12883590dc240bc37390e482bb1b040ae84a720090d7619086a704a20d74347813b23fe3ec277bcef724a948261178053067946fe191810f03663f42889c6970d5a1fe437787f30fa247dc2bd8c990c2a484c937838122254526571914884733f4411c5155885e465a880cad906de2e8a505c37106ee2a9225bc4b714160dc454c44b786ee12da87ec373151d146e1e4851a9fcb14ec0cc4df5849e32ee0ad906d22c9019630a806484733f940148df4844f047451492650472089a65accbb196a330c869c62100c9355e2a48d56a19f07246d640dd855a0372704c22f1c11424618281ee8cef19dc3409196829b3b1c0a68e54a0cb424455a5007a46a2a7a5bfc36f06e62dfa75ec093200d1b6e36d826e96673af45994a43a19e290a4fdcc7b09ea27ea520d155148107f6189827504e607f417183ac9fdb0dc45bd4d4fa52a353a501cfed06e20dbc5014a4ba50e292a5bbccb7045e087c5bb4d5796d2129c23091649a5f1a141929224996f0cdc19e81191fa12dde6978fd106712d4e5c392a5149529be517915c860702ac05480ad03d20e6c1814a1d94de0dd41b68a1c94df2c541b88a1e947b32dc48c90d3140d241651e837116ed18be1b88b748baf0f545f54117822e355c35587530c5e172c5a98d57022e177c2eb8a6f06e224126abc62f0722172c6ab860304623f6c995868323b9355e2ee81170bae18bc6ab8a6594ca0dc45e04d5780da172c689d13904520c246894af98a92355a2cfc3dd0b3d18be08b85df0bae18bc581836f120918be83281170bae168e8e6921a844f089c7a842d38b020b4a08bc62f068e045a1a1c23124a9045e3178343022e0e442d18d8520c20f6c191810e822f177c08b8dce95cf2a3c1b78b248c5f045c2ef85dd0c5e2be408b85df0bba2f1408b85df0bba172c5734117822e419630385cb21f92e0e5c182bc9d031a347404db3a4fe39742028f7c9707091c13a4a1195260ddc51141179216045c92f440196620db458f411794220d0c08b806d0b9649721a1c343068e100483285df14cf299c1b683751469299e5238371170510068808343237e08c42e591bd14ce1824811840100320ef40f68d930e8a36cc44e8d01253d46fe88083430462440435585cb24aa0cdc19e85110f9e131c12e8e4ea2ff056c1cd435b84620d6a6b5c37f10d912ae29f925088031004255804f1ad5440683285df1b9d419648583429fdb29fc1bb8a1c95cf39c41b78afa8b831a3c49e81110cfe44021a1c62f15ce0d0c2ee85cb0bbe13c48328c6e86872b9c31785cb237e0d0c11485dd0bbe330c303920886871774573862f00da177c8bf8b6304523f9c3f8876500da2d8c34985cb178a0c7c1c08fed0686184411e85c1066d48261849139057a091c8edc2dd04dd46fe31792ef15cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc43778fe909760db45908b250c26331c6688b16897722fc4608b3708e22cea258c68f045215ac18486070d8220bc1c98f3c8803018c50e84b100c601941ad811704523c6c184882f234249c420044b180c6045c032835b0e7a0f24113840123424baa032c06300ca3b3c2c08a8080cb018c08b84b10d661fe43d58065097608b4305834717ca0ba487e91a1149a484c5b644bb822e018c258923b0d661fcc2bd837319cd019654a806523f912c60318297852e2a02238c615242632648bd84710c890a5e1b78b1480cb15ec70c8211243a3d52031c4b100c6019408b86970d5a1fc47f4829706b60db45eb8bd31b462f2a258c06500c6308c14b835b183a30942728b80852f018c0c18063204101960318065148908fe63a8d59185d01960328309022e1a5c0318a95047e0d6c114882f06da0a5c1f0cba117863ab45c942978e7a0f245e182a7179508fe0328063214d0196031806506b643b2032c063152a305460e93251ea9018e258811707c2018c11f835b00ca0d6c38640658d2e1ab43fc86ef0462089c34b829700ca36ac63d8cc70c26403461a42978462089c34b8dab1906434c63b423f947a018c08b83e109621a5c1b68347045a1ab43fc87ab06e646745268aa080c7045c1f084b112020d6c11f8a671486018c4308a4b052e3e4c512423f844e08c434b86ad0fe23fa43fc86ef0f561fcc33582930c1608fc25d8d52847f1a5c5fc8bf511fa23fc5f89213193245ec1c4823f19fa1cca481c6791a5d240651e81170d2e0f8435687f90f5612c411683470d2e463c52691d487c312c42f7860312023f9c3f9866b165a08c47ff83e107921a0c8f6833a920312c454a8901165a089c48149018962180c2f78b2d0462089c1f089011bc12cb62588a3d152b08b41a38f54896312c47e79048863f0c7c54a470d86da0dd452190d3147118be317836d06ea289a258c11718263f9c3fc86ef1f9e3f741ad84b1196a019465c86131022331c2108c45261e108c6518d01191d15f6288805a89633f74114835b1f9e304c2be83090c0e0af4123868f1fce1fec3d787f30f8612c408b882f07ca31141e6870d24562cb2622cc4d21a631127eecfcf18260dcc8034e078a2237a2609cfcf23c60d6c60981170d2e1ab43f88fe9183618845718e069fb71a5c9744fcf8afa1a5c08b86ad15931fcc3e1911c8afb3f3c4828ac91f9e045c2be8fdb06da2e727edcfe70fe61f4434b92eb1d620db451d457d84521a5c5f7857b0d5a1fcc3e187d120e20f242be4fcf9592045c34b90890d5a1fcc3e1873d079241c48244fc78c264c3a76ac1a300e12b2651e811715923b5434b86ad0fe61f443e18bef0af641c470f83c9042215f62be8fb1a4462f7a564cac9022e3ec48af4fc5892230f27d8c6970d5a1fec3d787f30fa21f0c8388e1f1d620f241b9821121de3ec490e922315962b0c248898b1afa2b0a7d8ce1f04221aac7aa85f524463e3c565849115852b2608b86970d5a1fcc3e18ac91f62271491189bc9593045c56486970d5a1fcc3e18fc7022e1ab43f987d1105e48741748eb1182e484c60d4fb1822e1a5c35687f30f863ec41088e1f1f8a2f8a7d8c11715921a5c356921d1f622aac5bac36f16e93ec63fc86ef0fe61f0c9118c17201a185460d4ac98d2e1ab43f987c31f622b244e289bd1ab2271a7d8c6970d5a1fcc3e18fcf1f62331c79f8c129f9f3d547e3c2111c3e44fa7d8cf3f182d2b2634b86ad0fe61f0c56486970d5a1fe43d587f30f863ec45f18e1f042229347aa8be89f631a5c35687f90f561fcc3e18fb104223f1624f86970d5a1fec3d787f90efe1fcc3b091f71566418c07f92651cea0f24603848b18d2053c20f4fb1949a3d546ac8c169eab0c243038be49e3717bc6894dab867a42f407f83c91b5537863418de09dab3f9c3f987d10f861a5c30bd03b06e6185a767c37323353ac68fb857b25d639c61088e09879215f216bc2d704a937868ee8fda9b171a3c915462587921cf211fc57f0c4a08fa673c7d10f862a2470f9071244608441e4857d1505160e305822d0a764be43b7919f0b06046c8b342278462089a663c1031d9e21825f2c2b7057a1ca48a342eb998e0bac5364ac99826488c5f24a4d8afe040c309886104ee16dc17482b5047a451a49bc685237d17063d485c0823f19e408f490789da3ac2478c67115911bf637e8d8a844f3f1c45182268a6b00ac29a401d8d8a007237ec5830df92296251926290e71b0c92844bf897e40aa10ac2c3042921ae2898fc4834f034c0d3485b8352339a1b3c36724f11cc648a901e8c2f15ec8388e1f24464ba41e482110afa2afa2c0c377143d15f673b92210e610f2e1e5857d0b1d0d767bc8f8307e63e3a0f0c35d03c20c84128920286cf13c427b8a5083c30d741ad925503ca41bc0f2925503c2382449d8239114e16fc127825702b60e6c1d5435d86ba13a41ad8581062e27721aec61706b6412c08580ff19d208441b38e530b02045c355835d10e6216c478886a90b7387c8fb87c90cba1a4c3cf931f126d0d7612886a722760d74453851104ca1d1230bc35b12762ddc01585810d561a9425492250a221d146c982ff200a0e6a2c0c36706b6404408e88a323fe361419c867f20f6183c67b435d86ba3ec42f48e2486cf0d6c1828229105e1aac42d8e7086b70d6c1b384e925de) (ReplayFast.packedGroup 6 0x1f0c0b7cebb1851045600881170042308c031903517e6302c27686970d5a1fcc3fc86ef0282243448787fb0f5e04245f3860d012e35d471a8c15093a08846004109891e4c3c48988590c9233fc16381a921250086008869700c6045c355903517e600840b7800717ce30542788eac80430044031903517e6181c4888697022e1aac60584ed0d5a1fcc3e1802117ce025c0038d75182a198424e8c0116d24274187882f04221642010c69700221aac08b8063206a2fcc60584ed1d5a001c60a401180c6085c46081150022018c08480210022045c0318115240a08e40f384e10d2e0dcc1b68a99154a2a74276893683cf1a5c08b86af0fe60dcc3f88fe90cd60c7c0f38daf01fe0cec56e91cf15b10cee19d91cf110e2ba219dc88715c90c7e34b86af0fe60dcc3cc866b0d560c7c19d8adf093a27b446180c701fe146a19dc69706e60cec66384ed13090cee3068af121322b9218fc6ab15b227b431242399216085a11ac08100fa0aea10bc115042e3f6c824421780c640d448281158022045c0318697042e4bbc8f14021822a1d8c0104115863e018c0108697022e1abc3f987c31dee4122084c915046a0454084873107b208e211ac2350c1a0cec2b78683227915be11a8915067640a434185e0863f018c9778020842f1abc3f987d10f8612ca010ca3d00c6008408b82170a0e1a5c18f86ae844314f42b74217802214f410b82210adf1b046a84221822e018c0088021042e15bc9028347044115be9028bf5198e0d1c5f8431fa31e1ccc6ad421780c6004408b8697063e085a259c57b1bf239c470f42218d2e1abc3f8860d0442331c5ff909918110c7e34b86af0fe61f4418f91e30af637e475884b30fd9085e35787f30f8640d479f8bee804328f461b811700c6004434b903502de008430286af0fe6085c6038bfd21322fba10bc7d10d562fdc758416f8a0e085a010cb690e1a4274187882f04221a5c35787f30f86387c8f1401180c6004430b80210a0e079c29b81111a120664021816f037e138628385728043018c00886170042141c34b8117226a1efc39986ae8043004430b80630a0e1a5c08b81e70a6e15bc29f84e10d5e1fc47f480212269138635580070d2e47ac27091208c2f018c30b83430d3a23f434b81170d5e1fc47f48d5b239e463a47ecc370c2f018c9778616910f13c446146178d3a045c0088063133e185a386c607010201f438646178d2e1abc3f88fe90fe61f443e1850703ce14dc2b7853f0042185c443911d1899221e34b86af0fe61f0c97191f28e1b221c15c469d80c64bbc008899f0d2e018c08b86ab0d3a001c35785070fe619ac3e8870d11fa1ccc5f58bf9236e301247ecbf517d246dc60147338fe23fa425591c4844308845fa470d8a92129c7e4870c84432ae46018221183d1c36680918f203a475234ec99f0d2e1a745f192e917bd1a760088063133e141c34b811707ca13845f790af079a3dda270c3cf1bf10046270801100c640d4333c90509da135e47e836d09ad138603192ef0022018c81a84e10d563192270c01100c640d48d240118022018c27083430e19138651e801180c64bbc00842218afe127434e4011844200441b98697022e25da110c4e100c640d411044e180220dcc03190351fce1fcc3e887c30d2e045c33384e10d2e3ab48af44e189c22b12333d0350c2d00460318901068628f4480869700c6050408b90350cce08d4088833b0d061ab497c87f30ff21fec1e4877f0f5e1ccc335878d0526045c00880c717c226845fd4733846a044419d867f0c161a2c860401197da2f7c8ad848b18d2107c22881a900660042333c697022e1ab43f8890100c61ccc18f89e113c61274333857f068e47524f1d079155d278630589dd8d161afa4e4cd771ae11cce81a87329203018c4e489010e19272651e890180c6045c4cf81410d2e1ab43fd87af0fe619ac3c687c3052624049748c0717c626862458c6922b60f3422881a9142a363a4cfd03500c51c4e0f38ec08e1b045c3869048842f079c10b462595a218943894985868e24dc5764221845a180c2f78ebd044125de1b6919d153a1c5c38944e18d2e4ba4270493789221c4e389874092131854806449b8af6163c24d866692033ec45f748ff8702326247ecfed147d23061a18a3c8ec70d0c031470d8d2e1ab43f987c31ded1c1649b833889631284945870480c712c403189e109621c344e4806309d2347c85344b18e1a12c4031876309e226823b1c70d0962018c4cf84e91a3e2612258c4b10ec62cc403147638e1a12c4031876309d2347c1ba837312e51d8e258870d12ee018c27483771a3e2622258c8fd0e1a230434b81170d5e1fc47f4806309d21d8c68f84b109e2279c6b589e291fb018c27487631a3e2772460c06309d21d8c68f8908917f2634276898e90c313dc4c747638e1a1dc2399d22d15591c3627e8062863f0c7418f446788ce4982312c49115a11606288922489cb046c0868d76897719347489258880315fc7844065868e08b43058be480c7018c03284bb022e1acc3f88fe908020d6c5b38b6f166a2dc491c8b228977018c0328b3509762a5451044bb80c6019459a8b6114420c240318065022e10041ad822909622d9c4178b590d2a2d0c3b182a70c4a2d2a200c0631baa01960318a1d080201941ad8063022e0a4c8d091930ff2)) (q (ReplayFast.packedGroup 6 0x27a2b1cfe30a21153e350932e89c301c422981a304ca098c23544aba16627ea21acb2f0a361ecc27340f381e63fac3528df50b7d08ce5b484350465119e5e7837114e10ea62f08a7886172cfc1b280450679027e40282b4808301041858ce9013e412a185c041061607944419254861724ec5bb801900821e1c38342a59f1e101c7bc409f84c6393a020c041013e07c66c9838d071e07c204fc04120221ea48258ce9054a043c04f90c2854b010472980410d52404419093090d1e32fc2b740af8a22103a020c0411b2602bc02087451b260b640f8cd1503e20786060854f0fad0106020867f127a0ce408e810f21920cdc04fd06f0322099404f410f8a221c92020c93b00824bbc0208b770452251c182802d005612a4930867903c10106020874f00823614020822702221444481906081bb00ac35285808083209406e8041075a0ecc0f4851b1c06195c0208fe30b96037402083b303ca0eb41bc810f06721a1433c83250b020ce433c8685067a08440f281dd08ee072c68f8aa320f613a4273853f054a0c2c1d48cc50fea32e21d4c1df066b29ac1b88bc6861732840ef8ca2854b119c3e087c90f2a3fa43d787f90616158c2458575054a317c2bd91a11f7d0c2e2ba919319650a962ba8c5a821f0ecc0f2811d0326279428889690b5901060208339023a24f408790c90a22131a087c0410672046408e810b066e0374412868f019e1a841d98cbf03260644645887521560c2c30740cf8d1e17d48948b768083037496c83250cf21a14087804121921602020c5cb021e0c8c19286790d0a03744128b7703c2084419a85811a82204c1d983ad09d2072c0ee847706f20a941e484e70a7e033c6338595008229a2067c0cf14b616543e08fe90f120ea45318cad177e413465343a99bd640f45ab42a5875a146c10cc0190d0619e4342929d09ce166c2ab85310866036a0f0c8870b01043e19183250d0619e406e875f0a76047439e92611a3e043c1e483d723a6084427492a1206e14fc0e18fef1a0e07841399197264e1d4c22983ab0e26072c66491a1232645643fd87af14b629a4248856283c31d7c93086830cf21c6c2e5875f1a3e13a439e83d7079207843ae83ab039605b410c87b50f721f0c37784671982312c66289091979086663485631fc231720b6cb5b195e32ac659931719410376189882504320a9406e83390232042c49e868f16ee099489490c913ca15f206ec82504320a9406e40e981d23b1a020c491008104de8818c6e81bb0cd4192867905fe0c44132822f0d72267c0f2816d026e013406080dd213a14f494642a58a76047439e833924120f5c1f483bd05fe0c4419280dd0466364210cc31304310a6e63683cd188d086619b8679104a498492a8cb7067a042c4cf86b904be0c4417f88130b963504274832323021a0c34280ff05d21a3c4d081cb03ba0ea41b080c11b62139c240853f078e0f240c8821909c20a6c1528bb5193a328c1c086d8854b0a9452e837117710a96658862509550a6e5a38b550c4a2d6210cc60f019e1d343e98ec324ae0dc4152829b0ac22f345ed82191d151f4e5b18b6f0c4a2d323a6ca7514a618943a640cf993e033c5dd8a5f0fa632a24d0c3af165e139c0e48914933f19e43428580930b0d8477847338d8a1b04361807125521cca48ac915076525de24e91428e273f5c3898e8292df17d4376493799923e6a33ac675253924566d683ae92230f94208490f8d4a1b842e4447786c211dc09f47259a3e279439248fda19a00ac21d414f9dfe0ffc77e41499616053c0a48ea68fcb1f941fcc8fd07f2102c7d347e59f4239941ff8f9c8e0b1a6c3824787a5c21e1a383c7e506c902be0e480ae87af228c08e83d6843700ec15082810e0e086a486c6091245240629d853d07c920de41b8e3c91fb399c1f98e688acf42c41d6410fa412020c1de810e8807100c2b348c1918227ac24689d2886b10d406047ed8fda392a390ce370e4238ec71c410f9fa2043a460c48b0922275a2d6c3e51b7116ae2d585ad0b5e3e122d5cf250b563cc2223cf8f1ef2111c74f488790261c622b3cf7f0ace397a3f6cf2507fe3ca23c3c16506791e0e9708d808ec70f942b7473388d210e20f0c6ab03c217d2398c2e722fd1c8620583f91dad1c6699483ac813f027c1d645d58baa176c53244e189221382389c3ff1fbd10462088719082e102472b46ed9b661bb2382c6151c5915be79a856f0f0e39721ebc3d70e09100e2018e5d07f63962201c40312dd08560fb821525ad1bb67318f8f07fe3e0a34ec683078d043e08783388c4b0f4c88490748c2f09ec52a45e186e22f622b9c48b18b915be87383f31cad146e05f8e0e89c347a432444ab94a2318c3e98b9a88233e3c72e84111ee90eee8848720867735dc05b87d8863f0f8c08d887c861f1e0c35742978f861f4483891df243d08e625084b1077a14a210bc82f2026193492c81ff192e118486541e780c20eec376406386de060a008c1e70022018c9778a1c83cf004414b836d06e629fa010cb19163a2c7c4838b16802300440108a44822b13b42b2402180c64bbc0108011214d00860088063022a008438990ec8043004408a80630a0e30940108c230d2e045c0f386af0fe23fa41a38c1d095639220f3c01100c640d45f98be7182a4bbc1ea80110d2e045c0c186af0fe6) (ReplayFast.packedGroup 6 0xb411480dd053601041c982191edd0b5e63f861717490a7e2068e1318f90a767d28f9d1e923e7c7b08f330bee16c41758c1c85370104057801116e61d3c016822901ba0a6a114c22924b90a6e5718b33139e299c14f8a4481bb01342df8041009a02bc00885eb16e60e4c14d83d7077e17ac00c802b004e243c06e825b24a90a6e00c802b004e1f94130890e853319e449e422787260a3c11382990baa29a214cc5db0ba231446188ca509163e82113cfa31f7a1bdc14d83d318fa103210cca67148a184c5214179939e2e1c1b8837514ce135c522862f22f22de209ac0ff04220a62057c0af00820e4c09a80710022013410c829d05ae089c3a7834316e633240bc42d780820e4c09a807104321a3c16b429d8d1e235c83089470c1e0a7210cc0af026a0134020873d0516251c19b8339042208c407f85bf04320a6433a86bc853313a43aa4219808200446648b73005a0e4c1458fa5128e0cdc38f828f07520cd41088f4f1b4a4a02057c041072604d4038804d0d1e02bc14c874f04320b5e48083e5023a21447e54219826a0a2c4a383370432099c207428b8d0a1a7210cc04d015e0a6435a84e90e7a1d3c2e58135008200ac1c9868f0c1e1afc14587e504ce212410c428b85164a7407f868306710a66020801107262dcc2fa8cc9044e0d0c0bcc51113ca3eea057c5eb0b0e02bc2f283e506f6096c9304135809a0f141e381790e9e0ef439e83c3005a01043478299026a251c11492ef0cfe19e42be8270826b0e4c30782db026a108427486bf05ad0a661e18299128e08a4977867f0cf215f41de856e85330f1c1de83c30812103c133829888130f1c3a7860f077a1cf41e18421008200ac1c9868f09d21ad435f82d704321f921e3c3bd078a0134020801116e60e4c0578cc91f5e3ee41f98fa486f700640158027121d0b6e16d875d1f3a10247d342db9f5a1e247db42d795c624944e783d306e20dd45c384d70a2e2de214cc33d24aa153a145cae3124a2ccc1e9910906f508661339255061602a43f4916482f317ac72640af88b61cf42f286a50e36172492a8261015d05b64ac802282d708a49778f54809b01041c9804d02d601c485a888300820e4c0b58071009a14f484a8923121a00440bc8453030e2dcc16d8219079211741d4828b028224f408892550d0a19e434183251b2248fc29f8485232e172c133816d09223d2c7b18ea11cd20a642d9428b809a0f5c29e804100462ddc1df80dc8433086449e81110d0a1a0c8c483c716ed0866020802316ee161c94e416b809a05ac10c91630ce6411210cc08316ee00b4170804d02d644e40208011077a1cf41c9868f16e6086449e834324aa19fc39285f908ee0f4c7d1875d1f390866020804d01062ddc00883bd0e7a2dcc0b58605072614444f28dfd124505ae020808316ee0044219802b090618dc229818702b60b9410c816b0bd61a7c16b416b80820e4c5b9816b124508667f7853d08b222749578d9082d719fc36b846d04ce0cda026c041009a1d3c0b58865208a13a433c8947066e0ce410880ff023a1d520b5c04d219201342f58452809b0104026816b043200445b98393008224f434180110d0a49541a180710d1e11dc14583918e7a0f1c3fa8b7707223e8a23bc64b110e0a7648086cc8433013492a8343127a0a2c10c8452851740d41f242198e7a21d2026c219009a240c4a34219808201341c9816b00e208641458d1f000e0f9409a428b9a3e1a3c2f789e507ca103c3e6830b067a0cdc05580a902161a1433c828b027e0a7216dc2db063108660268d1f13ca08640c3830a843301041c986d901b700445b9404d8082036c5bb804d0452498428841f396720db459340db80224c02026c219003200ac0208511023a1cf429d90f90672013406d867909ce05ec0e1820d03e6067a10cc2190c22161c2c0404d88ee04fc828804c8b0301040088b730bd20e4c28886a5000e0474930853b21f21714827825909ce14fc07489fd130226e44fa8a0104f6420a10cc041072605ac038868f0a22089c29d8fca82d7160449e867902d61e840b585090b0105ae2c0925501062ddc1de87cd09d201042c09255042224f433c811125de0d0c0418b77077a1cf41e184830726086431c87870fca010c0b58163032e166c273488784ce1f923c3cae316e624941e991a122b118e62f48786843321d431c85f5017624440b1821890eb1e1c3cac2670add1e1e3ca89108eab41244828a450eaa18ba2c0c68f211a020c5bb8581066e0ef439e87870a221f36207826702691e1e1e183bd10ea1a8436088fc8b0319e42c08d2e853b01042078135048e1e1c134826104ce493c3e6829d143d160633c808316ee0ef439e83c3005616042b188839026114a206cc831a6e320209ac135081a0a9243ac6a1242920167368fab07fe3ed23fac7d30fea31c22fcc0110669164e2c985f885af161c8aa427184ea0b5c13847f5879a0f4c62547d3879e0f4c61947258e4a2952328cf4d0ca11f064ff89f924b627d20a6c14d1ed51e5612c87ce8f130fcc7d1475d87fa0fdc7d0474d88220f1c37085f48e4b0dc45d24477837211da295c6c10a550dee2bc858f1ab20f4c51d8b3d06f62f7a389cb7319923dba383c9cd06da26e236ccfb31cd60ffc7d445e1a4be09842df45ad815609522bec68f0616091c07085758156))) (q (q (ReplayFast.packedGroup 6 0xe460c182d7236a0b92019c11700360c9429880110d82217c1ce83c90d2e1abc3f987f90f1a1dfc3778d4f1b9e0e441b78377253600cc87d439183062424172437b803628f21a1cc53242d0c9619284e9062e0042192c90b0a6e1a2c192860b068600441add2990d9a01c43988349860a068a1a1c9e106490cf61bb830a866f0dc454d43358036373a192c01103da0e7408b86970d5a1fc43b28fe90ff21bbc485801b1b9e0c9418e805f06de0ddc4228d4f08e228ca192c18319e6353a191c53b25f213943b7431b8922449a18ac36f14550c2e1b78a3285d72b645728aa51606127420042e594120dc454b42db95b233cc56e42d7a5ca283a164c47915261ab46eb91b48547123422841e788f6079a10cca87151e2a0c545818304322a1214ec0e105790a6e18283470c161a2c496852b2532114c76a403399a212342288649083e0a8c01982c70fdd0a663228cd1151a12440638c2a85170b141d18b0c85073d9c7b483ff1ca909c627880c6847b13d47564231917608a2012c025004e162a117cc4b191a108c65e4229a02e33ea0bcc82d02122742088cb1b162e04440bc8b22843315fc10c4227988630cc27789d8843f2eec5ca8bc5120e2e8a10cc6130846123c67741f3822e0f820bcc423102105b60638c38815f37b4489401b8036204c0574135809e494200dc68f015e1d3c350875f008204d429e8fcd02da2ddc00d8321209633a40bc80190f52043c2b74179a08a4c641de91ef09c104d600d80af208e010400d8ce920963a8c72990110269043e12c810f06c905ae85f9243033502be00d8ea3015d05262468fc4809b013465e41199d4a38c205ccc931176162a057c041015e010405c8ea3002102e605c8e53029102e6020835b0292404405c410fa5060d6205cc04101720524036816b0232199c08741198d52181419080410f52412c19b8d8b023205e4328836520ba11ac12d8358821f052405c816b0c0a01b419086ab0f520cdc2b18923021e099c7124179862a475a0b5c149202205aa0b8d2ff00e105ae0a4806d06420104347816b0422087c3d4904b01fe1d548248b53120a199c5218a450c5e13d40b8862107aa39cc6d489c082e311f48828d0082d733a40a440b982924044020835b0292010405c816b0d520c8419b82111d1a12ac5338a431b4a3a14164416b8f5205220aec3c10b1502e6020835b02920c8419b821100da010475987c314ce412405c8a42829301040084111981e2c72085c6971d59022e67f8543011503ce75c8e3281bb153406040db829220dc71940af815e292205ac5930b2901365e3827b14d5006e020804d0d1e006c0088fcd16e60e4c2e080b50c0a33847a9852b00e211b45bb842f048e343a05ac041009a3f3405a823100222dcc6f8839307ca1fd47b240b5809a14dc00d83370cfe217c9308679208a0104347801116e63384915856b0d0a0e4c2e080dd11fa17e439283370d0a1a3c33f86791ee641141918683067a04649308041002218f41f283d31e2a3d247cf80db016a192c3278fa105ae0a0c7b040db8bd20e42067cf951df2052c768401b809a3f3400d8453008200441c98712816b09c483385ad061502be1b883751709006e02685370d1e006c19b893d0672087c117810b02ba02bc0678b77203202d403e819b0d4a19dc4c240cf804e03ca057c01b0672042c19b822f20c201346f88fcd0082099c057802707d61e52057c393019e00445b9846c80371a94026868501ba036c02686a500360134352868501ba02bc19285bf114e0b9465d40af809a036c020804d1f9a17942e58df10a6e02bc5bb918901fe00444b589311082256c2798624815f02bc020804d1f9a17946f885cb064a0c8c341831b0d0a0e4c35280270032240c48785e10e3613a411e833d130a1d8c92e801116e605ac08884e7260a14fc4d189fd13fe27d41fc9316822300445b9816b0726048c6728219022220120b5cbdd06e229f2088c6cf16e617e439281f320b21d9c1a440af8bca1a14352804d003602bc06ecd570a923c5a057c0af01b704442838170815f00640138fcd064a19fc34286a51be202bc06d8ef109ce15444918fef113a091c22e84590e99036e192815b027d006e19186850a6e2ddc009807d00363bc478340af87ca0a2c2418438809b01040578b77002601340b686cb002223ec29e8531035a020c01283e701b61d3c0b580dd102605e4113416b815e2ddc02081ad02da14c429e86cb11f60204009804d0022036c05283e70162020c01283930be617ac0bc831904aa0a741fc8e170615036e4b589411252253c8dc8930815f036c057816b128e44e44788d1282d70104057816b000e013406d801116e60e4c2df833504523ef42e8846682d7411406e867912a1037643290450532158a06dc0af009a01041c985f30bd2036c06e801102d614f430282db077a1194048829b04ce495415542db815e00b406e8041009a0a3c00880db0bde17cc2f483930e7a0cd416b82db07a63e743f28a430b62098479942db98fe31e43108c8485af3e947a783d305ad05ae01680af01ba0104026828f0022036c2f785f30bd20e4c0b583e524c2099c14dc2190453290c5228621170e29f210ccfaf1f720ffc737416b80220e4c39e83350fa63e947a492811486188452240dd8bd205aa06dc0410be6036a057c04d015e) (ReplayFast.packedGroup 6 0x10363d187f90dde1eac2bc82a722da0fcc2da4409858e4212200caf515ba241c56743f989e248421f0c9d5079a277a1ebc3130bd248f21e8c99b15ba3a3c567410b86ee042a16bd29705ad08ce0138232847314b411c43c78a5a12c21e2c4a31ac9027697f80bd072609449488b5101390f0e32c845e8783043425f43bf803642da159c2b320810ea621f886a8723096c577433b8f860e441bb833a87232b3c6ac8b06867729cc6ac8a4e864b41c48758cca86471b2c158819b033e03bc94f418f831e2b2a18cd0b314d9037668a854b01b90b2e1b78b8c85931e8c3f9813105470dbc5cd41318f8604c214ccd1b11390a563d187f90dde4c3c1ca8a9d07022a1a11ed11919f1083e568823d131d063e578890715b1021e30a808682eb14fc4724171a36a2f0a09cc377027105be40f881d132e04244c7416b9ab213dc8ad848b079e488c2a084491c2a106a09ec9071d5a1a5c5ae413994c6293c4838a5682630f540b7410b9306288c5278a5709ea042a07dc3d50b2902c635589ed06ee0d9a052c2c906b5026e0198347059500ce0ba80330d56001c058853b08a60294305887713c208d404d92990cf619fc0388323098a0d0c0d190a902d643d419240a581f61aac0198175014a02c400384530a7604c42748413041e127c35483db0722137403881a3250633d2098c6ab014a0a8a07dc1750162006c0898a3d013714ec305887713c24a6403890a901360e5a058c1750d56029400380330036045c05889e50a221acc3f987f90cd61bbc51e860b13c2462c8c78d5b02720f242d28131052902c60ba86ab014a001c019801b022e28f430589e101621acc3f987f9046a19ac377918f1ab604e41e485a5052a1a0433d86830b0a041c07d41398d260a6414f861b0c2a031c64840fb968235440c7925081631aac96040a5806604e40ba80a50c1608d419183db07c6127c354813d09fe137407d8170814b00cc4858139206a05d435490ef027a39d43dd84ff230645a40868171014a02c41cb836506324bf4038833b0fb2165c13a433b869e09aa0b8c3db02e20cea14ac60b075104e6019853702ea006c51e813925f219ec6a841398c16278494c85372362408c09c92b71b22024c1f383bf08ae05c46a841398c161a2c09c8507118e4944049829487534be42c28d7701264942165c17506f509ee1b68aaa83c31a04272926482eb09ec18281e109d209ec3558007062e00cc08b92ab059614ec0ba820f0826348c1f183db021a02dc7ec82eb1aee461c361825f0b410b2e35584af0596279492981e519e50cf627b833c8723127c07d82ea867b13f44f742eb87c60f6c19d427b83c213a413d853b05d6182c15e8d2303220eca175c53b03c213a401981750e8a083c20986a91a460f8c1ed810d016e35dc19d86590d864a6438092cd06c905d608981e5067a010c0ba427b84f6182c15b803305d634a213dc1e10066045c3558391059627941b3929b02e6341413d804320fa218a1c8c4e921ae4b6c0f783790a7e24ac817438f8a76005408d8d90867b14ec8a042c9a53e026604c887883c30b241828033063e078214dc33d030507863558007059200cc00d811706220bfc14d8d151b260e3c0f0435b83da14dc81f42db85b6060a18fc6a70bca1992164c0330592179491e42c9863e0b2430582b7057a0b741359035048d0c961249186863f00cc164860b056e0af41758d05048e0b7413542eb871a0f02164c6ab0e8a0a8e003801b022e0a6e35987f90dde0ea46e7421b85ba08668e1835882e713a44f281e502e505b666b830500ca079492483d0822340d443040338036045c355803302220044003816d0436136c573821906de2c5c58e8b29128a46d210cc2190545086e003829a843313dc54341118066006c08b821b121605b44f08ae7068e08641b7811116410a8e54182c9150d092e13b81028437004434585371216086c0b6860b06b5086e019801b13c2280a0b6c033010b006c50140338036045c3558697064a00cc3058011043605b400386af0fe61e341a38cd71a62236c13b808506460f2412582eb02060a8c563836f17210bae0c182a306de2e4a125c6970d5e1fc47f4824b05d60dbc5888e0b1c550bae5e68baf17762f6c3108cf88497060c1b78bd282db086c008839d0066182c14983250d2e006c08b834719ae1da46988277010a1abc3f987d1049605b497c857705d6040c93785ff063e108c64a42eb83060b2c1b78d7f174212745d6416d868e0a4c08b83c90fe619ac3c6839102d9092e08b86970d5e1fcc1a3801b095e092c1b782eb03050f0614891b1233d0e46081831f089e1144211848f190d0c7e22587f11fd21fe4377891d18aa30fc61684ed08e105b616582a302da30ba125cbdb172a2ebc3488bba84372784019c3250066004434b801b022e1abc3fc86ef0ed2086c6e7836f06ee4a5c1858a2b144e45e46a7421b80221da400d8117216e0e446a74033864a0044412839d0d2e006c08b858d0d8214c429a885f00660c7c6e786af0fe61fe43c686ef0752179430c83c907b606040fa824b04360dbc1bb92970e2e289c27b87c708a23c643ff8f3884370b5c17284910546337410d8f18806714c4360885f064a1a5c00d8117006618646e786af0ff21bbc1d4c3a906de0ddc94b91cd14663f1c51343a983060b5c1728fc72435)) (q (ReplayFast.packedGroup 6 0x3400080b103ca07a40488605154619bc86e8126812302c40f6810b0fe61f0c04883c920e20a6a048c001001a37340588191000214f4234800d0162127c0b28361021a209434686c302721a943bd80dd0122439481b86110a7e1c843f28e1b0ea20d04508413981621aac2c685f50253059420840b1801a02640584109a4562d1482983648163003400080b1021240d404a880106062a8c1b2833a8213042c08480dd86f2353c09483950536185490340b1801a000481a8095100203741e480b106062a8c093c365168902c60588ff3021503768d0800d000240d404a88010a7a104c35687f30f860374093830315460d9418983b112921c2a093c00d0002163481a80950d5617d409391a1000214f4006841302121ab2093d06b02230d94208409582360252084c29b1a9e04a4903861510e102c68759071064a04a45364091a6461a1a006c001001a024405881e50c1a025c6988211021604243f9410b8f461acc357869708a104263e18e1f0306198c1b78d69174102c60008091012e14f40cd80b11a360c1480940b1907a0242052d2b708d10246052800d073a079414d80910162353c6e78129042623fc50140b1801a079404880010c0a003414d853d0212468435687f3083a453a052c0a50536373c0588379234e353a058c00d016202946e7829b0d6621c430a8d4e814b000400680a50213181429e86ab241a17a405885111c4a388c36640dd9c3e060c1bb8318814b000430283130762146c948911e81231aac5308377117e13d427d8ad080430cdc506400d800214f400680970c1a07b484892b91a610036006839d00420ddc1b78a33042628e2010c00d03da11e40c192e905b5003600081ed12aa181468a8313223e435c66d8091263500263558b01260d00060068001001246a481a833c801300040048021159d002609c800d01ba000400480a502121acc3fd87af0ff21bbc3f9878d05260e740858859122633746a2930f06de11fc0d482c701a623dc839410b8272003406e800100124acc052410986de2f6a052c6b30ff61ebc3fc86ef05260e7445c88b715ea2c4481a885912263374987899b08fe0732004c139001a000406e8293073a1004004802186de2e62004c6b30ff61ebc3fc86ef027a320c499893518d62d3c42c891319ba4c3c084831d08fe049c2044001804213dc06e8009073a0a4c3d187f30f1a1fe437787fb0f5e008405287f11fd21a4c89680010eca1f0c1e5840d092219143a0810b063a0dbc02f88d10689042e1b78b1680130e7406e82930f461fcc3c687f90dde1fec3d78021014a1fc47f48693225a0004444888b02dd000642c891319ba35148da930f0a82151406982c705da41cc3ac80010012452c3f7842d1a4d029609c80a515960dbc5ca40a58f461fcc01087fb0f5e1fe43bf878d0f8605aa010c02101ba0034052810b0b1a13a425284fd02264b1a085c10b02820442052c00d02f20b2c09c800d02f2464405290c682f3003409c87a30fe23fa43fc86ef01ba0a4c1ce8af11132226c0b7c471030502963d187f90dde1fcc3e886931dd1008605280dd060a04e400692d90041022e3fd87af0ff21bbc3f9878d1a8a0422010c02102de13ec276836f135500861ce829302de1e8c3fd87af0fe21d947f487f90dde1fcc3c686930b1a022c1b7821f00420c7402f817911a211c40f941798bb233746a2930f10b2244c0d1817882df0b2416540a581ba0a4c09c800d073a02948b080dc814b1a4c052816f09f622fa0b7c18f0d2602943d187f302de416455f416f8f461fc47f48693225a1fec3d787f90dde1fcc3c685d919ba05bc6a2829510b2244c44781a3858e151485040dd9a9e003406e410b89fa263a06ec7a30ff61ebc3fc877f0fe61e343e182d702d603741bb90fa81bb1e8c3fd87af0ff21dfc3f9878d0f86115c1b88a08814b083c561400d801a026627f8316801b003418290d721220de43eb853f125640bc1e886b30fe641641b78ba6801b04e42c6860f001a33dc86887d723ce01c40e4906b0149003668a87d70a7e042c18882ff06b6068c00680dd0131042e0f790d71bf6042a0d1c1c31de502661ad80991fdd042e08583d0827304e4189823f24ce181c1f68db500e2146c85481a3083e18ea11fcd4f047e0c4c22c8a031c5618448a68e2b06de060c1b890c488b31e8c3fd87af0ff21dfc3f9878d0f86115c1bb8a332446289a22bca9d02d62a5a11fd20d062604e486b823f07da3af40d1906b0a360d94948833b8bd211aa11fc1390626435c68a830306b6070457c80a48273486490686ab0a2227942c683e502723af4386830306ca36e209cd20d06260cec09c86ab13ca1e8c50187f308ae38ac308914d047d115e349858d03e628ec6fc423f8f8641642d18621047d0cee90683131a2a435c22b83030a360d6c0e080c105ce0b8c19d85e90b850cee8d0833a88af0c4c86b83791c4e24aa09cc13908010cee19d902f125d114627b8b5c883b184414b43458c3e13dc24887a30fe23fa4349912d0ff61ebc3fc877f0de615942a286d101a61e0438a83450e721de436e93150839084e3d187f30f86387c2bd87f90dde1f4451a8a050c2a4784937821323f61912094c7a30fe61f0c1bb81830af6387c85b86930c2a04a2227c611223d10ce1e98270885f324c878441f8bd24c32207c3d50971) (ReplayFast.packedGroup 6 0x4ac39190b921460f2c0be82bf0a2a3cb40de8d17090a3cc416382cd1e3e0aa478e412b83560f647578245025505ee0bd8ec501963a1c7948f250fda0fec13e824682f705ec794855d01aa06a41228ce307b20e9c757427d82c63caa0bdc40b1e5a0764793807b07b23abc1228f2500c211d479480cb0fda0fcc1fe8e8704fa3c8c797824704d2099c0b18f1f1e023b14073817b1e420b3c79882c7001505ee06a81d91e4e01ec0bd84910f96069c3ab427d834a0a1a0eccf2903b209f2168c01b096d057e79580e102be0d9402483f51e45031606286e485170a8416386410f21032e2058f2901960f64757803901c21fb479283f31e461cbc15581d91dda058c7938ec508860e9c685808883b33ca41de8f2507b23abc07083fb0fda3cac02482d10e5e0aac28183e71d0e3bb40b1843f0e4e3b1438190b9074d05ee12280e1256a0e8c1458e8703b20a4c926817b0e71101e1fd8f2a87b3101c21e8f2307b23ca2203cf291e5610f42038f22887b038420587ed02d20aaa205cf2b1e4a0fec79443d981c2102c4ca8e4a848b091479443c39f861442164c3bd1c2109161228f230282038415587ec84fb3c8c122c3f31e4905ee793807b034d038679480e11e560fec79240e19e52030c3f68f2501c2036406f806108de0fcc1fe8f1f1d0e3bb47918f2f00ea09f437f862302f63cc416390f310b60b220bdc0e11e3e0184794846f01be3bb406c8e8700ea09f437f81a71e421c243b6877301860f641228f2d02f63c9c21485130f7a1b9c2ac863d201505ee0708f1f01be3bb406c8e8700ea069c7908d9f1b420ef40bd8f1d087a0f0a122c0e11e3e03647438f2901be3bb413e83d90e121db423780c30aba06a424c863d048905ee16f851d112e05ea21ec03b00ea3ca405682c10fba216c76e8f2d0a4210f21eccf29015a10fc221917d1e4d09f602483d9087e110c79383bd04fa0f9c2628eae87b315b41e1c2671e010916794846f00c209141e18f2684fb09f439d859d1e010f0e02480d91d0e01d406f8eed01c23c7c1338f0107861bfc14043c3877a030c6cf8da1034e1e0479082c11e3a34e431a845505be16f42dc85e5078632fa122c0d91d0e038478f8f2908de018406180ad0886099c780803b0542091416088c51e390b260d28f2d050f1364762427d87d24bec21f87271d5d078e69a8d330d99076e04b902c839f204c2068d2908a60d220b3c01b15a50566116809a827701b4495412f864a041e305867d0ce619ec33f86c1068e30dc11692c308a6119c04e8071134a029e15e82691689027633f867306924bfc1c9809d21a900b6305868b0a7a025c016887b1ff604ec053867b003a08b4233402d8c1600b40ed81e3020e08b429e8097033a212c73b882f1f1210c46699250820f00b40ac816703c6025c305884b0c9a0f6429e8e21020e08dc73b8a7709760a1c6ff81db105e3e24241827d251e073a052c22d24a100b6052802d0056006425d40a5803608b40528029012e1a2c439812e839f097c0e740a5812e182c42582c914ee14f423c84310c9a0f7480c80a519a6067223cc60b0d161afc68742c98592491404b868b10f63c0c39944779e82417a236c69b0a8248a2234cbcf06de006c58244678d161694361868688bf16741f2445b87ca3dd222cc16908af131495b44519322266c99a899688772bc42e68aea829f053c21d840507fa391221dcefb082e390a216c75306b9107608d8f508827045c1ca429b860a08b414d41ef8b9e202c30d8645262207bc8b8440d8be64c32204c1171295100608b91e087a3180c7b883d1087508de11b82250301053e0a78e4687a3180c4ee43cb80c201ec23a90d887070b0c6fb435b833e066c0779156868b17741a2413580aa04d21a2c5e9016209446cd801b016216341a2889307ae16344498856868b1a0429d877b099e0f2426584e90aee1f1219ece5b1cc2145471f433b83fe006c11d43258d160c9219bc1170d5d0abe0cf82af03390c963048ff0828b3aac72281451d7d09b6951826c806700cc191c3dd24d90c6624285c8851301b41ca422f845e0a22181c4a9253a139c240855685bb15fc677427d84fa060411b86fc85b7150481c88c285971b042978eb6859308b473c42af836e038a10ec21d056903d635480f4853720bc04d42138426365455341138a6e044c1ee8ea8852b13fc95e425b8abe2584724417f8c3605fa0f0c59703c108fe2bd86151e75087e3f0883884270db41b78aba841f123491340f5865203d20f9c53b02361c7493241ef87060e1467e41cd87a62afa0e4c4f31fa5068e30a86d50bb629620bbc32901da05da0c7c18f14320dc4553418f86ee28da0bccfe10ae632ba0bbc25122550146028823a82df382c0c1413d810201f415c41278b120b746cd40b784a2229c83380b7024e087209dc67f0ce221ea09cc093071d003629b87451b2607b400683231b320ab4692819a824f04ec895410b8a0e4152084c25b05ba22b206ec08117a102c604880108143025c29e8daf033603bc95b864c812b2dfc832409180360002006c1ed0d1e14ac15783b280031774000800d0d1a024488680970c1a02840f6892d012a007408440a182161fcc05883c90f8641c4000853d001a1a34048860d012e03740ce817701421b3206ec0ff0c1a025c0c190570cc502c6000864d0123)))) (q (q (q (ReplayFast.packedGroup 6 0xafe3608476821f000458740f9838203e2023c047021d02d62c680b4844f00b46e440098012089a153c06d0f4509de1b782448347092c5798d6703462bc416b8c3715d6107c153424b9ace068c578840d05ad068e0c18af50c2a068c575857b04963cec561424b85ae092c5798af503462bac165817c8497068c57582d70d56045c15f860d24962bd20d1c2d7068e2bb40d18d6705ae335c996827702062bca0d1cd6705ae068c57582cd15e60d1c66b824b15d90b3616b81a315d6359c1828cd7045a358a165c58d0c7a10ec4098aec8347359c0488af3150e176c0d18ac3091a0f3c7288af48347176c70b82d705962b7c166853922de2bd412283c907021a6c0d142cd811a13e44bb42a795da1aac15383c9057e193416b42bf95862bcc57a8693079e05ea153c2a715e50aa63598dcb096d0a8e08b8001030622842384245848a2ef4151801b057e2dec14d82d6848b0914151403384122ef415188dd00362a7416682a904f2078401942cd868e006c6a342a9845a4a5a151c01b176a2a7416682a9177a177417389af05de03fc15181e51b5e34ea177c37316f62efc3d183770fe628b4765866285cf006c54e82a305ce006c54e8d3b176a0aa45de82cd0c0a17746948bbf06f2113c1ca42e785522ef427e801b176a17741668a9d17761acc1bb87f9145a18345df864717710aa6166801b153a2ed41548bbb252e176c5dc817d177d0aa65da911b05510b3600d8a9d176a2e341668bbd079e204c5db82091ab202343e4879f0392385c4d742cd976a17745c683cf177e1a4c6fc8bb885533f8c15442bf80360dcc54e42a981622ef2151c37316f50a1e30d85d322e108e6250852d0a52115411c427d9956349c62c42798b32026a106c373019103861b780e083f3387c1b789b483eb0ddc07041ef86de26ca095c0c906ee25d2070c01b019100de34986ad0fe23fa489687f30fa21f0c70f812d23e245ec909886d23f2125c0fc83630a8a00da043c06d0d661fc47f487f90dde1fcc3e887c3073a15ec8388e1f1a42084467480c906ee04ac04380e113dd04ae414847113b503863fc86ef0fe61f440438843011503260648209025503264cc80e1132e03244c881f503dd04ae1068991131a04ac4c583d501c2265c1f292c8841b0834122c5f1219108364cc812b03df03841068996825709144c6812b132207bc07089971336449430a8182825700b40954245933203244c880e103ea265a070c27901c209f44c840e1848a038213ec1d901c109e613c8991000e076c45e40e181c209f44c840e181c230dc4b9427d819226642c6898d131e0f4c40989931fc6265c248845084f303241048998848b032499c899881931dc435580b10192264c0c1857b048a265c4cd840904220f5a122c0e112e6266c0c1857b022e1a4c3d1924b1bf21fcc3fc860d0fa21bbc043898a83df3f344c740c98306266405881ef1312266c31080c883df266c4cc90ff0ff21bbc3f987d1030615ec08b86951fea08441ce881f103a04ac31082930bf609dc456899703de261a106c2450ff21bbc10642458bbe1e8c4cd420d9316177c0c18909133507d60fa91770ff21bbc10681830c2a266a106c02d12e6177c8e58645131212444c7899b03da33cc0c141f589d24af41fc41db8bda001a0ecc0070bda149a0d8c4d91a0506ae1e2862c82fb14f430681da82d3091c1ad415f805a0562000c15f0002026c11690b680032bec0b4800115b213c435987f30f8644740c141698bba2bea000c1690f7e000457d815f02b105a60008afb0536373a000c17d000201b40b48af102be2b2c81a899709f61acc3f987f90ff61f0c3c6877f0f5e05ac588417d82be2b2c0b48af1157240d44cb84fb0bba1acc3fd87af24d105ee0c181171bf105a68c78a0b03da254c50b415f9622045c3d187f30fa21f0c349818302be2bec25983be82bf00b46e7412d8c2a45d2095c97301c30dc44c340c98192261a068c1e50a7a025c0cd83052492404a065c695061e16da064c37d0511023600d82a315a102260b484c5003642ec2f8851080732dcc777400382f63bb40658e87032a062c0018f250fda057c6db9008800703441ec8eaf1d8a039c0ec8f271e4a0ee423a806102f63bb403d812b0e46452c31184290856000c79685151dba062c74380390112032404686df1e3e0a4c0fa827923023c72001cf2503b23c9c76280d102561c8c8a584290a26188c851812d02f63bb40de80e100063c741ec8eaf01ce06ac76e8cdf02fa3c840f687bc835705ec77683d91d5e01fc0c583011d0e3c7c01c80c9011105f60bd8eed037a03840018f1d07b23abc0738cdf1e420b9c1cb412d9e4a076479383b908ea3b14068817d07e204ac39190870fda0f6475780e7048a16ac79782671e0200fc675412b83b23c9c7928ec501a205f41dc847507e21fb41ec8eaf01ce018403d824501c204b417982ef03620cfc7968edd1e4201fc66d85ab1e5e099c780803f025610ac3c286e303f2346c78e412b81c201fc66d81d9025505f61ec8eaf01ce076479383b908ea091407087750eee452c80d842b025a0bcc17781b1067e3cb476e8f2100fe336c095cd1b127d03467628f29087e07647938f2502f63bb4070844308823a1c791820d03163b7409580d11c961cbc203412b83560f6475780e71e4a05ec77681d91e4e) (ReplayFast.packedGroup 6 0x15d41b240a58c0e0c2414e86da80fb19fc24f853b0102004c03e824719ee0ac413a407d82a6066a02bc0531f85004e4548053064e004c03e879505f9004e02983270d061aa424f85f504a2172417080a50026015c26786cb1dc209949284057864e1a0c35485f504a2172417088a900a602041948321093e18ac261880303360f040a9848316d212f43ca82b48027014c1948013003208ac10e82690236015a052c053115201f6123856e80a70ca4052807d1152091c33f82eb064203741908329014a014c19388a9048e3a44040811f0a5a49ac0d886e90529047e040849f02a63f9206ed3310805029635480dd093e014c1938329023e0604271834f026622a4052867f0d1a06ac20183650156027c13386a3114e1d4c02d8f8307f63e3a0d5c0dd00a622a418383650805047e05283270652037408f8ccc814b0c9c30580a482670c9c17e860701ba0c2415c864304ce100a08fc49f0a72183471081aa81bb020426284c1033d014e040832700a6013c09a86cb033d020606e8ebd0101037604080dd009e04ca06ec081023e0374280868318a617d428187bb093e076c3659151026601241c78b6903ea06b407141db864e020409a8132823f020406e85030f761a0c099804f023e0e440d690e5248a357431b411f8f9e235c129811e835b006400983291a520c1416f821c816b05e40d685650f6a1edc3dc87c30f1a1df43778633264205e405a85db083641c432486451c2a1d2c13e41ad995632cc6218caf047e3282099c081093e14ec6bc40dd893e14ec0994081810213fc73a81650805020606e88a91aba082406e81ad0c0e020445492450c160c840ed92430c6e07a43a985f51eda3e6c7cc86d11ab507a6194811f121d076e0d6860b15ae037404088a9248a06f468b8e01056a454c104860720da1a0c354871b0dd906b633f8cf681bb19fc67b830501020c9c36588a903d2181c33f81dd01ba425c19481810d061aa424f868d075a326c1a5838d0466030495d84e306062cac26281db033a17d415940dd8d06182c04083290cfe0bac4b2408181020b740d68cd70cfe378c16e81ad212e009c190849f0ffa0fa426780ff01073bac041807d060a03742228211124e24a448d865f11190b76013867f1bc639d487785331aa2427a0a9c32902a6365c7f7429d848e0a741b2404395820dbc5c54009808611140048066859b133428f873508390a666958d2d0d9906560ca83b283930f340e4429787be1984207429581920a0e1b780ae842f0af414c82b483f32dcc14141f5a3b60ad20f7c4a110fa203429441df8ba229aa0edc0b30dc20c620bfc373034505660c181171c3d04ae60c8afc815f021c350812b136605fc4d481df015e26dc30289bb0d32076c12281590a7a07bc4d685410da620240fa89b1052e26d20fac9b3015e26dc6a6808683df05fc4d489b3015e26dc3029001010d077e04389b3015e26dc308817f13521814887417f936626ec0bf8621136905fe0ed82450916076c12289bb13661a640ef84e902fe14fc369896122b505fe043843f136602bc4db817f084221bc4d885ed07a105fe0ef80870a0226ac0ed8245137648dc93b89ac815f077c27481db048a26ec0ac861b092205fc4d480af244e072c1d08379075e269a0bfc1db048a26ec0bf84910a8226b4253853f0c3605642978523136a108416e417f9376076c1228699092205fa0efc0870f421a8404341db9f9a021a0acc0870d4205648e489b082b304ac2e889b28257204c043c9b9022e04ac4d489bb02b21fe43778087136e24244da4087810e001c4d8415993761e8c4dc412b936a021c4d889b9137600dc12281d9136e045c09589ab0c12208c41084f120d204b48c68c9924261fcc24a8489036a0b143358547018e0f241f99003048e1c3c192412b810e26c44dc89bb052a091401b89b4810f006c4dc85dd137603243d187f30f861fc4349812b135204c44d5853b136a07e4043832f048a13fc24d412b937217744dd80c906ee25d43d187f30fa21f0c34984b31369035603686ae810f00dc4dc80c9010e26dc8da91790fc226b43e1812b13c226c42bd858f02620f248ca89aa810f00dc4dc80c9010e26c40ed8603117a26ac91b90011359021e01b89b906ee25d43039001135a150421186b7222e26ac2f389b2806f00dc0ef87c3022e021c05887a31c3e1fe410880d50c0e05641868ce9106603241eb862103dd05660ef87d1010e1f0c349811701aa12cc70f82110af6163c1e487711452056448389ab06da26fa0acc9a906da26f206ac1df0f86045c0438e1f042202c40fa897506de33a40644087806e07d408b808712fe1a2c30186bf059a0352043c08702b2006c064836f1361021e00d80c906de00b44d84037822e0b9c00d80c90f461fe43f886ef1fd20bbc20091b522f60ba41b7853f025600dc10b89d4806f0b9c177801b022e1e8c3fc86ef0fe23fa420086930c2a1b541cf917b0c8a156c01b80c906de156409580b10c8e183404342ef80360bbc0644037822e2714413803685cf006c06482e705df0dbc4db42e78192045c3d187f90dde46d41b7812b005a26a20efc693022e3b2206ac9751032206c2ac80d505ce25e206ac6930c6245140ef90250c52189c06a837d070a1e0439c908085cf13a41b78d1f01910b362a0897b06e226b2165c0410191)) (q (ReplayFast.packedGroup 6 0x196009849f0d1a1a94740832b25ea082c10e4053807a009424f81f3023a0434009806500fe0c14029407f91b61b82032c01311b600f41f6853b098a009481a849f03e6011c104805680a7004c24f868d0d4a238c19582012261013e262853b206a009424f81f3008e0824009801116e61f92023c16506ca03640cd403da06a004c24f803d09fe13143608673086a01c432688fc807b19cc99740258412011c08e8013004a0c140088212804b004c0238189004a0ecc0088393007a2dcc6ed403d80fe011c08d810d0dc21a9408e818d0026127c34688e30656080466c4025804a011c0c4818d023640d400992a100fe0a4c229804f00a6020c66780650ea63e6c7688e9f1ebe3be47bc84471f1e01740d282c70079020e03f8025009e015e20880538b0617d2027c025008e046c81a84c5009e014c2fa8ccf098d014e0278047098a00940c4810d023640d400992a100fe182c95e83db046e0a742d3809b1c8211a44ff8a0113b20c144ce820e809f011c26280250312063481a8013254201fc027883f258a08941a1404f88a64a842fa8753019e013c1d58011126d013e1bc821704220ecc00887c0804b0c24023810d004a181c0c68013057236f467b82bf00e1011e023804f0056014c012d267061a0092029c49f24ca013c1ed88a5003200ac0238041206a004c950868d00a6015c73a804f114a14ec81a849f241e499400c808107b6011c8fa8013254217d43a9808303160c1415a872921c1020e079839d029e036c4608f191cfa3b6c01f842481031cbc1b280d9033d015e24f9265009e0f6c45280190056011c020853b23ea40d4009805712de2cfc9708e7a80af40d4950868d00a71a9481b81c320be422a027c047093e499429d91f51cea40d40098053060a013c1f48007045a182c02092a1258a026c14e818b02f2015c037c0c906de021a02bc1190289013e009804700a60c14020839d093e49941e4920f09d214ec8fa8e75002e024c8a883e3009204e40cf82fd056a144c0e58291017e07d48be85cb0bea148c2d4853f016a02c435987fb0f5e013c49585611e09014e0238305093e437404b860d00fe004c80980271a3606040c28de3219601c2027cc4d18d2328a023d03500264a840238013002214ec8fa90351cea0e4c5b98ddb10ee013c30680971b5e0abc6ae89432025013e0098393093e499414983e90156012474980e91561011e29d91f5002240d473a849f241e4a8400c8047033e35740db9009073207e2023c18b048e1ba43834039879e0ea2013d0f70579009695d90a480470e4c01c40139152013c029909700261aa424f868d00460094013823107da17d4216402792a64b845a24025804622a4027805300261aa424f868d004e08c4932804702520092023c68d093e1aa40098053009e008c454802704621e52012d011009e014c24f853b22a21a3435480131152009c80b802304621f6488280250df6474484b80470b8e01b423485d10255011e123923304b2066c1ac81b1253d009e0238b448047013c11580271bc6127c009868d004e3714354804f1152014c84b8ff907d214ec26780ff02ee0bc445180830045009e02788a9093e1b148a88057004e00ac5a2826704b23faa02bc67b0d5202045b5806f00ae4bf2040c0ad00fb2cfc5a2406f8d8219ec3548b6b0f6640dc02bc351168a099c2e2404fa06a127c02b807d009e01bc26786cb04a21342037c08100fa094482d404f810201f4029801300ae39d424f868d013a1b0c365860d1b8a133c1f4804f04a20abc037409d8a7602045c1868d013a091c213409d810201f415d82d5024d020603e805700a6127c04086c30d8a133c053808f101a01c497f809d25e2056a047c6c3060a0af41238b44810301f402b805300261aa424f868d1b8a0204365860d099e0fa4027808f060a34a41c6809e811f015c24f84cf002601f43468dc500a60fa40278e750d52067c0ce8d5d036e038c04f408180fa004c24f868d1b8a015c029823501020aec04780aba2464992047c0130fb216ec354849f0d1a37340d980f50de9020603e80130fb216ec24f868d05ea004c354821880fb004c02b8053212e01f42fa860706120adc15e8247168a1aa424f868d0fb2082c2c588bb24c901f60408de300ae127c04081b300a6425c03e808e8103015c24f92650102181c02b8053212e004c64980a5011e04d403e40a58d521a3405c87d88103015c029909700261aa424f868d0ea60204047c49f0d861b1423584cf00920a72040c7d90172499202bc053212e004c354849f0d1a015c36186070fb20204103808f0bea1d4c2c588bb06b9023e128808180ae181c00986c30102023c2e181870fb61f6413782f90c6e02cc3bd408f8102014c02b860d093e004c361868d1b8a427c44b856f008a4c0c0bb890e8103014c02b90970c0e046c83b407d814a1d4a02bc11b053a2d1467b40538a76041c6a840138d06014c6b89097206a015c009808106520c9c19088030a76046c0c0807d01ba023c055824d06ca09ca047c0810a76015c08d832706520c84401818100fa0374029801315ae03e404782b90c0e02dc21640f980ae046c02980130221037612b82ad05f20c1c0cd823301f206fc1ab407d80ae046c193832906420204401818100261aa424f868d01ba0be4183823300f9037633f8275048e) (ReplayFast.packedGroup 6 0x1e6403b807b1172146435f889480a723bc47c860303b2091428c86bf11b1007e01980530fe6009c048876b003e23244af88e100ee01e41b5401f804e024402b82930fe601cc40a876b003e006c03b807910fe22e41b58880803f1fcc3c6836f003e0192039c7d100f601e42fe801b11720dbc47c405780ae006c423836f109d015e1bb801b102d014e013803300a6015c033c1f10029015e02980570fe61f0c0298067009f1f44690804e80cf007c013806d00e601dc03d8075261233a482582230422259c2c8844b0aee019c772818d1d31019e353868f01e207ec0c040578b1a01dc03a8079109e0dbc423930919d2412c19d8e89031a3b7a029c01b0fe6014c02b804e80cb1a2c016922b11a2351412240578fa2009c03c81031ada178c2254053803600e2026ce1f1b4e3482013c02700990146080808c809f018c475404d80362154442803d86da220201cc8e106de2282019c8cb06de006c442401f80f601d403c86c1003e00cc686803d1a3100ce00f908f0d82025c01991c3052201c405f84388067007c375807b00f234fc6dd910b1b3a3702013c02700663504287850b008207b429b816900f601e401c86c1003e438c388803da1960afa01cc78b248d009e013803d009a23cc013803d009a0dbc01c404d8036385c026804f00a235041b7850111a901466a085011121013e3c58d4109d201dc03d80791a3a1e5c3d383c90f5a013c0c18d21117222843008e7f0895013e03d80771a3a1e943cd88d306de208a026c89506de236201ec027129a24e46a084e90082140470b824b011a20c40808d88804f009c019c01b006622ca01cc01b116500ce1b788f2804f1a2400d878b0d7d006600d8abe802f006c6af4015803600541bb83711551005600b801501220a4c80882d700320a9c3fd87af0ff21dfc3f9878d0f860ddc036829302d60b9200cc01501220a9c3f88fe906ee005c149901105ae00641b88a9b19f2060c8fc8621154a0d142d14019802a02441bb801720221d2400091f90305005e00d8017052601b416b84b709da0aa200bc6ab01220a4c1ba8bf7003644d488a86930bba372c356401580362462004c313073a18f40a08fe3004e17bc2f480091b02005c00a833f243244bc00c81730a22051c7ae8e5f069a0d441aa800304d61f547a281ff043500668978b45062614ec1f68aa31b7e10bc69e80a4802b05047f180270012360400b8b450bd217bc1899219002a051c28883c315460fb4649842f0e31005689785e90bde0c4c00a86070212134428d92910ca1005e00b921903260064014c68d0a2227946f440198bde44bc0dd8b4506261b343028607003209ac171839a803310bc2b740178032005c89740198d1a48640b98e06802f2d142f7801703261b3430380510052080c10087d91ba1005e0c88193062609ac1a58353168a17a42f7839d2066005c90c81730a223a747888f5d0e963e5a00bc249168a005c24f868702ba132200bc4c50add00560e2813f005200541b48486801336040a0824701be0aac004853d2401002601382670282091c3fb80df06ca005c1478019055600cc7f18261086e059412387f726060c4c1ce921907860b34004403382823f8c0138267048e1fdc981826106260e7405f80ad051a0aac3ed921907860b344f28066804f05040138033062600e423183d68073009c1898141235e159a019c027062609cc473824f0acd009e1898657004e07f40a0831304e644bc1a883531fc64c7481b84df24321442013d30d004e3f8c189839d0282091c01c87830282091c98680271fc60c4c1ce8d4b0066045c0ef88630ba20132019cf5f1d3e3d1c53d87590c4600ca01cc469022e3d7c74f8f4710ce0b0453d8a3114da1d6c3ac827f1a92188c121800304b200ce1408f12804f0814136402584ee068a011c013093e14ec81a8025004639d401386a50066413c92084e68067004c0b680250a76008c0cc81dd0082009c352819d012e40d424f81f324ca462473a80130d1a46b440681ef027e40dc17b890f060a12b48454027804e004c0b6853b0046127c0129035241e07cc932808104122d141f6896e804f008c012853b206a39d410480130022413c9208b2b0672084a011c039006614ec81a8025093e07cc02382090026009c008839316e639547b5802313fa27fc50089a308321054382402387262dcc7b58e55029a05541b08022804f00e424f80330a3e14ec81a802503e6011c01e811d0412004c3468027230a0f6c35285f5098d009e24f802503e60434009803311b6060428f802706c2013a013c49f004a07cc08680130066236c0c0851f004e0774027d0db02da324a013c49f004a07cc08680130066236c0c0851f009e0f1c84e8239012e0bec013404f8066137c24f802503e60434009803311b6060428f803d202a496443b8c92807300f41f64033898a13fc274853b206a009424f81f3008e00f408e810d0412004c149868d009e0de41c9839d07da014c306860b060a236c02b86a500ca3a045d4832b25ea081c1e3826f0b9600e404886b30ff21fc43778fe900fe0dbc0198bc5179205c45c7407f913e0a8c57f403982f208bc990803906de2a440c18705162500e65cb8bd500722ec202bc5f50821013e262853b206a009424f81f3008e00f408e810d0412004c02783ed060a0ec40c888db00ae))) (q (q (ReplayFast.packedGroup 6 0x1fc47f48097008200cc88990430ff61ebc89385650042072c01180b4809300e401f8091073a01245b28ca312ba313434b84f70d621fcc335804d0282483466185df0115013662689f70392008c6394049801600e401f80910d260124303920d0d7e437c01086b10fe23fa401989e911d2008c04640498d260c1401f80910d5601242ef8c9f189213dc2459027224e14fc010802325b22392024c03f0122012464f8c490916008c1f281371ee9012601c803f0f460c140488293073a052402690df009e014c61e891705260122029c7a30ff61ebc3fc86ef0d260a4c80687410c3a187c13b800f06de237a007c8591226003c0d4807a809f20d44ea808b13d101361ce814103ca0eac77a8f5b06f2034c49583950352187c0ea873f05d900fe08b803f0a6e07b418290d706f23cdc495403f807200f6048917280730244020839d113e2a2457f869700722bec2ef803d1db21fe43f886ef1fd202e414980ab030500f627e84f709e203240d1850d15a500e6020809122ba01040488313151200e40118227158900e6005860706264b6435f80c9004213f47f387f30cd6008c8db8ad28067002c1868607047a1afc01040298c460382010c021006600f2010c021087e00a46a08501007e122c01c858d079e116a01cc0291a821404350802100720f348e48c60807300e40148d410a021a84010843f009900fe01f8041004901368e483e5007e00847ba848b091a322201fcfcd0051008601f80290a7a00840e78eb6804301040104043892619cc8e4403f8082010a01ccfe3005100ce1b98052805300cc014801b215a2aba019d07f0053006c01f804d009e00cc04880291b260de4713813a8053013c01f801b014a00e401440a5809e024404187fb0f5e1fe43bf87f30f1a1f0c036801b00660c1405281a301ae084441780d481af006c027809101061fcc3e1815881ab05ac56040a5809e024404187f30f8601b4052821106de387c5d640a5860a013c04880830ff61ebc3fc877f0fe61e343e1806d006620bc1b7824502d62e2a03fc7a30fe23fa43fc86ef0d2621b420091b3238a0e241c3809e80931a4c3d187f11fd244b43fd87af09ee12448b586f30e82159430f854501a601ea01fc04f0536006c0104029941a0054570401f80362bfa007c0d703a21592005cde501c6003c06d80d50d8e002c00f865304ce37a40b182611be6000c01485b11bbd007e00580db0d161a2400f85f504c2099c2d4802902c637a200fc00f0d161a2489980dc801737a400f800f22660354363865301b61b2434586890d1a1a3c3a98e291aaa374c70e8e0d058e11cc1f98e050c7e1cbc22c8d8703c6050c005401f801e03543638655001e007a014c0db01aa091c6c68dc700060854688401f81b619a43448261003d003e03f80a51bde377c6f286890052050406d806107f637a40b18d43001e0fcc6ee400f81b61b24345868d0d8e01241f283eb076a0ef423280d9132a099c130872f053236340018d7b007e07dc073800e814b377c1fe8de480ff379403f83fd1bbd01fe06a8dc71bca035c05280db0d161a246f785f504c2099c2d480031b1a377c161821503ee11bc1fd83f31a2201fc6f48ddd048e1cbc0b18d7b034a350a052cddf01aa036c0748dc71bca035c31e85590d921a2c34686c700c211bc1f98ddd07ca1cbc02483eb087e15c46bd83bd093211943c982cf014a3762074cde51bd2038e1fd8dde81ab036c06a866d0cd2097413485c481c310fc39340dd8ea637ba06ac0dd01aa1a246f78ddf000616bc08b846881bb09a406dd2d519d9035612e825f19da37bc20b8de480f301dc1b78078801f069400740a381ae028a03bc0770345033e00d91e28167006c05940ad89e202b2065c02523c601b46af8907016702cc1b98b748017039c00540bf963e2a7c5d58b9d13621a5c47440b9812202de00d8a6e816b14c495c40878c3617342bc833f0106032c405828721660a243fc83830f561bbc6a485b522da11bc06b8086816709ec54b4083810601b43d1801b0026353a056c4f70119020e05680d50d2a01b43d1808318420dcc059408380da1acc3d18083021640ba059c06d0036468a056c08300da1acc2748316810701b435987a3235101660418058803f19b434592de801f007c00740ab803e11c2053c01f03cd029600f81a6813f007c67e400b803e002a04ec01f0249021e00f88688107007c36f4081803e1e0203fc01f0fcd01ee00f907280f31c5c1224077892248ba03ac247061a43a40ca8b4519e24bb401440739c2e0b2a032cc1b0bae2fe202bc3cf0399014e00d90ac809f2ec400d8ab6804300e4010404d95c20dbc5d5403d8036278a01cc377062900ce00d8bb2804f0384043401f804e006c01e801e804f0dcc00fc027003e014c08b8033009e3f544644033804e045c01c801f0066024402682a712d900e60298027006600e404888c90d2e007c19b40398072013e013801f054e014c4af4039842200cc013801f009e0f5c01c404f809e009c00f803300a6255c04882a712e1014e00d804f00a622bc013815f1055014e3b48032809f009c00f804f0bbe1aba027c0270d26013c00d88b8809f0dbc013869311f100e687f844a803f007c02987f30036013c01c40538d161fcc3cc807700f6014c00d836f0d16009c355810f03b21fcc1b781a3089a) (ReplayFast.packedGroup 6 0x27dc4f4803713e1003e006801f005e29041ce8019004a01b4041800f009e27ca007c025005e006401e800d003e290400a829301061fec3d787f90dde01b40068245171e237c0078bc4804b00bc00c800d003e290401c803d0ff61ebc00d86ab004a00cc5c78bc502ea216201ec36f000100ce00f8001003600341b780be8033007c00d8009003100be9188014803f00540af800106e60dbc0068b7d00020dbc00a800d060a48340f283ab06f200cc04187f117922f145e18fe911d9005600a86ab005e0d9c00f402f86ee000200fc01f067e000418e869700360ddc1b783730d621fc43b2805f022e353c017807f007a373a00fc01b003e01b4501401f810a020c000836f002a006c017837306ee015c16887f11fd21fe4377801f004a213448584ed0156373a00ac0570d26007c0ec80010036045c3d187f90fe21bbc7f4837706e6016c3df911110a6005202dc36f06ee045c0ec8a35220e28ca02bc01b1a9d007e000800d145d000600d8001003e057c6a74001803e057c00d84b700b6007c02b801b0002060c27890430fe23fa4349815f0036100443682e906f2435c51e405b8036015c00081a309da045c0c184910259007e00d8057000200340b3801f113e016c0d184ed00ca0e7454f90430fe23fa43fc86ef0036045c0c183710155019600680ce80b7015c006801f0036000400681830c2a100420982e906f2435c1cf8ab280af015c906801b0012032202bc01b001a015c4858a9e80af006c006836d1566057c1b88a06805f060c1bb8a3280331aac037400f891e35f40074015a2f621b4200808d2365003600680230029003605880670b1a01b402b8019001a00bc0328e8f00b602ba032c02f00ce02ca017c01901061fcc33587c300da00bc14b83d507be03ec07f865b0662412c0bd402f801a015c0338015073a020c3f88fe90ff21bbc036829324622c245c98b95119e02ac5cc400d8032015c04187f11fd21fcc3e88067001a00bc349806500ea0db45f4886d06c647c203ac36d17cd019604187f300da0f54098801b02f500be006802f06da3092017c00d00ce01b404187f30f861634838836d00c900360338019001a020c3f987c300da00bc70f92e3042233a41b78ace805f020c3f987c300da024462d821101f5003603380570032020c3f987c300da01d4048821106de056407d904b01fe00541119309064201b404187f30f8608442c885770cd6315c4908087189e1a9c017802119aa0034620409199d2018a03ac0191592020a00cc07500ce2e241b78018811b0b140da809e80eb006c02b80830ff21bbc03680151abe4404918808d00ea2b748da818280eb020c3fc86ef00da015c00d9101002a357c918808d06de2e9c8da8ba080af015c04187f30cd601d40108433002d01d6053801480af005404187f300da019c00d807504224b7402b836f147501d61868607057a4834918807480cf024405880830fe601b400a806706de008c0518ba107a64b72033c0b101061fcc3e8857b002a01b43e18e1f0422019a051c211105e0c146b74091803602c404187f30f86056410887d1030600542bd806d00cf38248384015802a019c00d830b030500561bd809101061fcc3e1806d1c3e084467480a301ae00540658a1a81470dec048806d01061fcc3e18e1f042233a4051800901ae0054906803712f9035e051921906f5028e03380a30036481a051c0670146036c51940a386f6019c048806d01061fe437780d70c8a028c30a80ca81af028c1b780d681b70dbc05140d98a46008206bc37b0122019c04187f30fa21f0c036839d147228cc70f91f1050a1002065c36f1471028e1bd80910036019c50d8087142609440018a050306024404187f90dde1fcc3e8806d067e0e748d991f101461002033c37b00ce024202dc05b003640d4065405b80da1aac45485070216016c2fa83e50549023e18292d9011e1b0c5a2826304b204f41d983ad259a0d24133838b1c050356302805281a72f1c1b780d2814f181c05340d380362bf2068c0a7004102e62ed817c801f21649878cdd08fe0b1c00740b589de040416d400b801640c2056c00b0451029e00586be814b002c8e8402f801600ba04dc00b1935022e005887a80fb002c678407b801603c2038c00b040d014e00586cc8093002c915401d8202058419940118066057c81a801d0036045c008804900a6060c06484fd1a9e1acc3fc86ef007a006c90991b319320ba442e807680a7012400d8117003a021434b836f0d5e0ddc3fc86ef1a9e289c4848a32809300f419a401d801600cc1ee8609003a084401e801b0092044c915905300f901261ee802d0b3e353c50182d71b9e1e8c27b831b09221fcc010812d0ec221f40c180ff20c50076019809b003a09e419180fd03c10076019809b005a045c01e801b003a02b435987f90dde01241e48619009b353c16b8dcf2356168a024c0ad0d661fcc25b87fb0f5e1fe4377877f0cd612d432e8d4f05ae373c24886f3022a1914324841b2382151430f80d3014d007600580110136182408b922b03da14ac33e86730cf619fc01084670792007402489a50fae01c40e38731219e0a7c25685c8809313c43788270807f14bc010403d80661da4008403380220104048803314dd00e68218ff6806700e401f8091060a0124068882f21be00f41b782452086)) (q (ReplayFast.packedGroup 6 0x854161803b076e0fbc04e80588047000400f801b000a3bd40a080131d6a009435085050032091c0e98e9b0d7209841338269006e000a00fc01b000a3bd40a08f8b029605447668eb5002703b40129156800b00047e68141048e050406f800500620d92002c00b1d3622ac766805d0282454c0dd8f69037a3e3492280df1aba15a477381a1003e000c130825904ba3e3c7878f5b09a601941408013058a00143c886ff1f223d0c31e8081101e1cda00fc00b11563b340a0915303763da492280df1aba15a477380eb0342007c59f8f0e803f0d041af8240802f006c0058c108023002c00b400d87a60eea005c001001600bc441400b8016079400682830046007c01985cb004a002c0f6802f001a006c1b781eb048a00445d34023803e009400581ed005e003400d836f1a9e2e9c5e4802d011e3544080807903263ad200fc0010066002c0f6802f001a00f4409801f06de09145e08bc50c3612447c8401f8002204c0198039001a172c1bb802f003e0dbc000800d1a8213a40128bcd174628d42bc81011b8600ac5ca401f8b96009400581ed0046091424880111f22186c00f403d8be2000201cc00b03ca008c0574033a1920002011c36f0019002e00083b3001609a4864400b8002002c01290c90be21d8a005c53d0036009401c8169168a000402192cd102600e4012806d0d42006c29e8ed3075e0ecc16c800b038200f4011804f0065002e29e801b004a0664005804a80470ebc1d982d90382030401e804f0046013406c403d875e070405289148073385c000402fa41a00040128d4100da158a015c08f0115004600084911a8213a41e9883b0f6a087a006c0010036350428281a3001a1244008802b0c0a18346e7402b8002006c6a08505001a1a8482280768023000400d8d410a0a068c0068491004a1a848e486b9208a204c57d85cb15b22c0c1e985791f8200046a084e9018e0342006c0010d4247246f38039001a000464589011ac10036000802f007a0ebc0e28379001a0c4417f830505d2204c3509045239200246a084d909aa006c28281a3004a13a400886490fc21f7c3e18fe900562bdc82c8ad48057006c0128c3b15ba00ac57f401180021b2c6a084e9003622c45818b1101821a64403801101b100f6000800d05d2204c3509045239200246a0801b0a0a068c01284e9039615943da87b90f861bbc3248b0315f62b64015c3d321d5003600080391a82141400d86a1208a379c40991c9001200bc26a81a309d20ecc1d681cb06f215943da87c3001a026c1a8857704d608442c88afb15ee489c57f400d80020ecc0dc88130d4247246a084d51c2e003409f802b01ee02b201cc0010d421ae40178123003601cc6a08505034613a403482690766072c396402f80021a8435c8e17073a00bc123826704c209a40018e9b006f3c3c3ff8f5a805f000435091c9003601cc70b8d411c5e4cc46b040278a82008a010c49104b5007600086a10a7e139a00cc05103450056409800080230134307400f80ae0412006c0710e31002684d8001804a006c01b8001001d001e01f802080030024020808324620dbc1228011003a0054000802d068e233400c807f007a024c275803904b600bc011853f01b2001c024400181060104182800125b2009a000c00101060dbc00a800d00320f540048041246201fc00e8245016a13bc7e9802f0f3a19ac3c787b508922164210853f00dd0036000808306de007400480b90019020e196803680ff0914247801880bf017c19e83ff1f023b8c28a8f7a80af015c20283fd1cb9015e02b8e62801f006c007402580360824012407180e209aa01cc541079a4762010c023004200ce0198039035d017e02f8f8680db006c7e6806c80eb48d41f0406f80460362036d231006d019e480819e80cb3a6c7ad82a11e1d018e76681431de9017e7c685151dcd016e00d891e8013006c004405787fe3e3a027c5131fdd00862928020809b10c401040398aa60082019c555004100be29880208047129c010401f973e0052009c03b05150026004804c801f003c004810e801f003c00f8021007248c40d180130019007e00f802f0d8214bc3068052803f007c0278000803f015c017800f003e002401c810f24620d1c01e802313da48c40d1848f004600cc12d853f24ee118446680930093360c4e4401f8042182c007801f034600e4047804880af04bc00781a3003e08840104025804600da00fc02d005e48dc011801e802745e4017802d0026007c2a087430001004e8bc802f0a82124400980250d3611b490585cb23320b4c000404f8bb6123400783cf1ca20032004c0090071010600d8038801301049068009004d000600080d2809b0004990403d800211a201cc001042500de000818e8067000445a402f80022b32012c0011521007e0008ada803b00045ee401980022e5a00ac0011749004600088f4801f0004589400d80022f5400d8062800f11840104001800e057c000837a800f0194000c00d0002003c05b40018022000404187f90dde003c3558007063e006c026400181320002008c0110001003e00080110026000600a815f00ca007c00a82930002006c006839d060a00bc520808f001e183429e8097105e035499e82110396045c35987f30ff21fc43fd86ef1fd21cac00c801d02ae31cc63780ab18d9006600f802f001a) (q (ReplayFast.packedGroup 5 0x13c02b819680130024005c03d006500260298051004a0044004804d00ba005c00a8029001600c401f804300821244007400b80360834004c029003600240bf800b0012005c026805d004a005402984e90036074c00e85610f6a19ac00c802116922d7c0068a8a8033014c274801b169a2a3c5b1800d87a63f4a005c009002e014c274869b06fe002c0e9801d12c5002e004801b005205fa004c04d00ba00a4012801500a613a400d80110012012c0228019001a00aa004c0250022005c026805d002a014c274801f020200740118009005e011c1bb8579005a370c00580488047014c274801b0042018200fc01b007600dc01c83d302de12443f1400b804a005401480530036183429e80a1012e002c6b9884b0d7618fc998872f192e0954031826a802f007c1b98023003e00a4029801b15fe005c02880c8802f17442bc801700a613a400d8141004a158c56e8b1107a612442c787b11af9008e00f801500b5007e00a8029009a017400f80650009007e012801100a60144274801b004e00d400f802302020032013c03f00821244002401d804e0072032c02f0922012a02cc01b00b1002e0058d5c80c7002c157406180160252000d0c300010176822800080b3002c51e4057801622aa029cd41000101462848000809f1414000404d8d420002025c00b181101260058be8808f002c60b40458016301a021c00b1389010600589ca807f002c4e1403b80162ad201cc00b157100de0058ab2806b002c55e40318016271a017c00b183d00b60058a468057002c60640238016309a00fc00b1835003e1e99334800b000470b80011a82003c019856f04ce3c3c002803300360324123826104d23a6c0018f5b06e61ffa007c023004a007c75a872f1cba00d4000872f1cba379c002800f0be20f9421f802b018a3a6a015c45d00f9003e397800f1cb900a67e680008047000400f80230052091c86485f100cd00a600080231dea009400f8eb5000a39740158e9b2192000406680350be201ac1f280290df100ae72e8023001e00042f880251bce0f94480845d00a5008e012801f1eea35840008005048e075c86485f100e9007e00d8de71efa0184011801f0ade091c0b2801304ce09a474d82611dea3b347878f5b00060694161821507de0e943f5401f88ae007c998402380363e3c02b83f7008a3dd422b812101de14f4023401f80021ad42cb807a800b002c00d8025000a379c6b0801f07ca022c51e401f8002001472e85f1001d001600090c90002006c0a080050046018c75a8045003e333c7ad82471d361f6c061802522ae03942828ecd00ba0984133808900063c3c7ba8f7d03ee) (ReplayFast.packedGroup 3 0x1c000800b000200942b786ed0006167431f4003803615bc376845f0b3a015435d84bb04750006003800100062d14012803d0ec6022c02c4003800e00040298051004a006c003800901ea455c123803d00061cbc0eb83e4800700240018269001a3d640028f56801b003478680051e150036161805300a2091c003833f1bee1d1c31182811d2e3a54002c3f30009002e13380008013001c1308000800f014c005800900a200940068007027e18fc2b7400780a6002c0048051254213640278025001a02ec05480bd0ade0f9400382c900bd0036004805302c64a8400d8013048e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30992 : (runProg 6 (evenMask 217) (s30992,get4 s30992 0) p30992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h92 h93 h99 h100 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s30992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4903 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1826 36),(R Z5628 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2745 u61 61),Z6596,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4259 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5314,Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z5785 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6879,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,Z4432,Z456,Z456⟩,⟨(R u84 Z1215 84),(R Z5408 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2271 107),Z6028,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3373,(R (R Z7491 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z626 78),Z4782,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1566,(R (R Z5517 u93 93) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z6328,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3993 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5218 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R Z5646 u127 127),Z1871,Z1871⟩,⟨Z2836,(R Z6688 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),Z4291,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5335 u93 93),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5841,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7004 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z490,(R Z4540 u117 117),Z490,Z490⟩,⟨(R u121 Z1265 121),(R Z5426 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z6100,Z2336,Z2336⟩,⟨Z3422,(R (R Z7588 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z705,Z4803,Z705,Z705⟩,⟨(R u30 Z1609 30),(R (R Z5547 u93 93) u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2608,(R (R Z6412 u28 28) u92 92),Z2608,Z2608⟩,⟨Z3733,(R Z7771 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z5241,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,(R Z5734 u117 117),Z1925,Z1925⟩,⟨Z2885,(R (R Z6783 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z333 71),Z4319,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),Z5365,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,Z5860,Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7200,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4644,Z546,Z546⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2404,Z6192,Z2404,Z2404⟩,⟨Z3489,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4830,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5572 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,Z6484,Z2661,Z2661⟩,⟨Z3775,(R Z7799 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4223,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),Z5296,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1972 u104 104),Z5762,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2945 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4399 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5391,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z5968,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3320,(R (R Z7353 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4695 u117 117),Z579,Z579⟩,⟨Z1393,(R Z5495 u117 117),Z1393,Z1393⟩,⟨(R (R Z2477 u46 46) u64 64),Z6252,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,Z7697,Z3564,Z3564⟩⟩,⟨⟨Z790,(R Z4864 u117 117),Z790,Z790⟩,⟨Z1757,Z5600,Z1757,Z1757⟩,⟨Z2693,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2693,Z2693⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z5197,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1830 36),Z5633,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2815 126),(R (R Z6636 u99 99) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4269,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1070 u93 93),Z5321,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u36 Z2036 36),Z5820,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6972 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z469,Z4447,Z469,Z469⟩,⟨(R u84 Z1221 84),(R Z5412 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2278 107),Z6048,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3380,(R (R Z7522 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z679 78),Z4786,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1572,(R Z5532 u93 93),Z1572,Z1572⟩,⟨(R u121 Z2548 121),Z6356,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R (R Z7755 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z5225 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z5652 u127 127),Z1893,Z1893⟩,⟨Z2840,Z6710,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z320 71),(R Z4298 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z5339 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5847 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7072 u28 28) u92 92),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,Z4548,Z514,Z514⟩,⟨(R u121 Z1277 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2346,Z6128,Z2346,Z2346⟩,⟨Z3428,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4815 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5559 u93 93),Z1640,Z1640⟩,⟨Z2613,(R Z6432 u104 104),Z2613,Z2613⟩,⟨Z3739,(R Z7778 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4192,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z5245,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5740,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6796 u28 28) u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4347,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5369 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5864 u117 117),Z2183,Z2183⟩,⟨(R u126 Z3205 126),(R (R Z7249 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,Z4662,Z551,Z551⟩,⟨Z1367,Z5468,Z1367,Z1367⟩,⟨(R u107 Z2428 107),Z6204,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,Z7652,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z4834 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R Z5576 u93 93) u127 127),Z1712,Z1712⟩,⟨(R Z2665 u99 99),(R (R Z6496 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3782,(R Z7810 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨(R u84 Z1015 84),Z5300,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1976 u104 104),Z5772,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6851 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4406 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5396 u127 127),Z1182,Z1182⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3325,(R (R Z7358 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z587,(R Z4711 u117 117),Z587,Z587⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨Z2487,Z6272,Z2487,Z2487⟩,⟨Z3579,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z798 78),Z4883,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1761 u100 100),Z5605,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u84 Z2699 84),(R (R Z6554 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z5202,Z864,Z864⟩,⟨(R u36 Z1834 36),(R Z5637 u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2825,(R Z6652 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z288 78),Z4275,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5325,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2047 36),(R Z5828 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z478 78),(R Z4456 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1225 84),(R Z5416 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2294 u100 100),(R (R Z6062 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3386,(R (R Z7527 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z689 78),Z4793,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1600 u93 93),(R Z5537 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6368,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3677,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z4023,Z35,Z35⟩,⟨(R u84 Z905 84),(R Z5230 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,Z5714,Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6743 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4304,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,Z5345,Z1118,Z1118⟩,⟨Z2136,(R Z5851 u127 127),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7128 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4584,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u30 Z1305 30),Z5437,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6160,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3445,(R (R Z7596 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4820 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5564 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2632,Z6452,Z2632,Z2632⟩,⟨Z3757,Z7785,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4200 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z5270,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5744,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R Z6819 u28 28) u92 92),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4379 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z5868 u127 127),Z2188,Z2188⟩,⟨Z3231,(R (R Z7255 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨Z559,(R Z4670 u127 127),Z559,Z559⟩,⟨Z1384,Z5483,Z1384,Z1384⟩,⟨(R u107 Z2434 107),Z6220,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,(R Z7669 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z776,Z4849,Z776,Z776⟩,⟨(R u36 Z1725 36),(R (R Z5580 u93 93) u127 127),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u36 Z2669 36),Z6524,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3803,(R (R Z7825 u99 99) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4239 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5305,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1986 7),Z5777,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6859,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4412 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5400,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2256 36),Z5996,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3337,(R (R Z7445 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z595 u92 92),(R Z4727 u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5505 u117 117) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6292,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3616,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3616,Z3616⟩⟩,⟨⟨Z804,(R Z4890 u117 117),Z804,Z804⟩,⟨(R Z1791 u43 43),Z5612,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2707 84),(R (R Z6564 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z888 u20 20),Z5206,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1838 36),Z5641,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2829,(R Z6674 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z296,Z4285,Z296,Z296⟩,⟨Z1079,(R Z5330 u93 93),Z1079,Z1079⟩,⟨Z2054,(R (R Z5834 u117 117) u127 127),Z2054,Z2054⟩,⟨(R u57 Z3029 57),(R (R Z6995 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4531,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1232,(R Z5421 u93 93),Z1232,Z1232⟩,⟨(R (R Z2319 u46 46) u61 61),Z6080,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,(R Z7559 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4797,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1604 u127 127),(R (R Z5541 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,Z6400,Z2596,Z2596⟩,⟨Z3708,(R (R Z7766 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R (R Z5234 u93 93) u127 127),Z910,Z910⟩,⟨(R Z1921 u117 117),(R Z5728 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u127 127),(R Z6757 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4311 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),Z5349,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5856 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7156 u99 99),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z529 107),Z4623,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5441,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z6176,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7625 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),(R Z4824 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z6468 u99 99),Z2640,Z2640⟩,⟨Z3761,(R Z7790 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨(R u84 Z999 84),Z5287,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,(R Z5748 u117 117),Z1960,Z1960⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R (R Z6841 u28 28) u92 92) u99 99),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4391 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5379,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2222 107),(R Z5872 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7274 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4684,Z573,Z573⟩,⟨(R Z1389 u92 92),(R Z5490 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨Z3546,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3546,Z3546⟩⟩,⟨⟨Z783,Z4857,Z783,Z783⟩,⟨Z1744,(R Z5584 u93 93),Z1744,Z1744⟩,⟨Z2677,(R (R Z6534 u28 28) u92 92),Z2677,Z2677⟩,⟨Z3818,(R Z7834 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,Z5310,Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6867 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4419 u93 93) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5404 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2260 36),(R Z6012 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3352,(R (R Z7451 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4774,Z615,Z615⟩,⟨Z1553,(R Z5513 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6308,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R (R Z7746 u28 28) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),Z4896,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),(R Z5616 u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6580,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5193,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),Z5629,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2809 126),Z6600,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5316,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z5787 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6883,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4442,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1217,Z5409,Z1217,Z1217⟩,⟨(R u107 Z2272 107),Z6036,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,(R (R Z7502 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z629 78),(R Z4783 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1568,(R Z5518 u93 93),Z1568,Z1568⟩,⟨(R u121 Z2541 121),(R Z6332 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3995 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R Z5221 u127 127),Z895,Z895⟩,⟨Z1879,(R Z5647 u117 117),Z1879,Z1879⟩,⟨Z2837,Z6694,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),Z4292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1090 30),(R (R Z5336 u93 93) u117 117),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2117 121),(R Z5842 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z7043 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4542,Z493,Z493⟩,⟨(R u121 Z1270 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨Z3424,(R (R Z7589 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5548 u93 93),Z1614,Z1614⟩,⟨Z2610,Z6416,Z2610,Z2610⟩,⟨Z3735,Z7774,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4045 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5242,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨Z2888,(R Z6786 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z334,Z4332,Z334,Z334⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5861 u127 127),Z2175,Z2175⟩,⟨(R u126 Z3197 126),(R (R Z7205 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z547,Z4650,Z547,Z547⟩,⟨(R Z1363 u28 28),(R Z5460 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R (R Z6194 u28 28) u92 92),Z2409,Z2409⟩,⟨Z3495,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z746 71),Z4831,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u99 99),Z6488,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3776,(R Z7801 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4224,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5297 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u104 104),Z5768,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2946 57),(R (R Z6846 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4400 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5393 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z5972,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3321,(R (R (R Z7355 u28 28) u92 92) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z581,Z4699,Z581,Z581⟩,⟨(R u30 Z1449 30),Z5496,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R Z2479 u64 64),(R (R Z6256 u28 28) u92 92),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3568,(R Z7700 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z795 78),Z4865,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1758,Z5602,Z1758,Z1758⟩,⟨Z2694,(R (R Z6548 u28 28) u92 92),Z2694,Z2694⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5198,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1831 36),(R Z5634 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2816 126),(R Z6644 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z270,Z4271,Z270,Z270⟩,⟨(R Z1072 u117 117),Z5322,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2041 36),(R Z5822 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6975 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4448,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1222,(R Z5413 u117 117),Z1222,Z1222⟩,⟨Z2280,Z6052,Z2280,Z2280⟩,⟨Z3382,(R (R Z7523 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z680 78),Z4788,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1574,(R Z5534 u93 93),Z1574,Z1574⟩,⟨(R Z2556 u117 117),Z6360,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3671,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z5227 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,Z5710,Z1894,Z1894⟩,⟨Z2848,Z6712,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),(R Z4299 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5341,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5848 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3071,(R Z7077 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u43 43),Z4562,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1282 u93 93),Z5432,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2377 126),(R (R Z6130 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R (R Z7593 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R Z4816 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5560 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2619,Z6440,Z2619,Z2619⟩,⟨Z3752,(R Z7779 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R Z5246 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1946 u46 46),Z5741,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2905,(R (R Z6808 u28 28) u92 92),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z338 7),(R Z4371 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5370,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R (R Z5865 u117 117) u127 127),Z2185,Z2185⟩,⟨(R u126 Z3207 126),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z553,Z4666,Z553,Z553⟩,⟨Z1378,(R Z5469 u117 117),Z1378,Z1378⟩,⟨Z2429,(R Z6208 u99 99),Z2429,Z2429⟩,⟨Z3503,(R Z7655 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z758,Z4835,Z758,Z758⟩,⟨(R u36 Z1715 36),(R (R Z5577 u93 93) u117 117),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2666,Z6500,Z2666,Z2666⟩,⟨Z3784,(R (R Z7818 u99 99) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4232,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5301,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,(R Z5773 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6852,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4407 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,Z5397,Z1197,Z1197⟩,⟨(R u36 Z2253 36),Z5988,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3326,Z7384,Z3326,Z3326⟩⟩,⟨⟨Z590,(R Z4716 u117 117),Z590,Z590⟩,⟨(R Z1473 u61 61),Z5501,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2493,(R Z6276 u104 104),Z2493,Z2493⟩,⟨Z3591,(R (R Z7737 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z799 78),Z4886,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1762 u100 100),(R Z5607 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2701 84),(R (R Z6556 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z5203,Z873,Z873⟩,⟨(R u36 Z1835 36),Z5638,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2826,(R Z6656 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u78 Z290 78),Z4276,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1076,(R Z5326 u127 127),Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z5829,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3019 57),(R (R Z6992 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4464,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1226 84),(R Z5417 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2295,(R (R Z6064 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3388,(R (R Z7529 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z691 78),Z4794,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5538 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6376 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3689,(R (R Z7763 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R (R Z5231 u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),Z6746,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4307,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,Z5346,Z1121,Z1121⟩,⟨Z2138,(R Z5852 u127 127),Z2138,Z2138⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7130 u28 28) u92 92) u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4585 u127 127),Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),Z5438,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z6162,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7597,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4821 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5565 u93 93) u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2633,(R (R Z6456 u28 28) u92 92),Z2633,Z2633⟩,⟨Z3758,(R Z7787 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5274,Z961,Z961⟩,⟨Z1955,Z5745,Z1955,Z1955⟩,⟨(R Z2926 u128 128),(R (R Z6829 u28 28) u92 92),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4380 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5376,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),(R Z5869 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7265 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4675,Z561,Z561⟩,⟨Z1385,(R Z5487 u127 127),Z1385,Z1385⟩,⟨(R u107 Z2438 107),Z6224,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3519,Z7674,Z3519,Z3519⟩⟩,⟨⟨Z777,Z4852,Z777,Z777⟩,⟨(R u36 Z1726 36),(R (R Z5581 u93 93) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2671,Z6526,Z2671,Z2671⟩,⟨Z3805,(R Z7827 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z194,Z194⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5306 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1987 7),(R Z5778 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6861,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4415 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨(R u36 Z2257 36),Z6000,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3339,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z597 u92 92),Z4768,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5508 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6296,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3620,(R (R Z7742 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z809,Z4891,Z809,Z809⟩,⟨(R u36 Z1819 36),(R Z5613 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u84 Z2710 84),(R (R Z6566 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z889,(R Z5207 u127 127),Z889,Z889⟩,⟨(R u36 Z1839 36),(R Z5642 u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2830,(R Z6680 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z302 7),Z4287,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1081 30),(R Z5332 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,(R Z5836 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4532,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1235,(R Z5423 u93 93),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6084 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,Z7562,Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4798 u127 127),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5544 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2598,Z6404,Z2598,Z2598⟩,⟨Z3710,(R (R Z7768 u28 28) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4031,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z5236,Z915,Z915⟩,⟨(R Z1922 u117 117),(R Z5731 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6759 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4313 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),Z5350,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5857 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7165 u104 104),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),Z4624,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1339 u94 94),(R Z5442 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6180,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3470,(R (R Z7633 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4825 u93 93) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R Z5569 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,Z6472,Z2643,Z2643⟩,⟨Z3762,Z7793,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),Z5292,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1968,(R (R Z5749 u117 117) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4392 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5380,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),Z5956,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,(R Z7285 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z574,Z4688,Z574,Z574⟩,⟨(R Z1390 u92 92),Z5492,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2459,Z6240,Z2459,Z2459⟩,⟨Z3547,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z785 78),(R Z4858 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1746,(R (R Z5585 u93 93) u127 127),Z1746,Z1746⟩,⟨(R u36 Z2678 36),(R (R Z6536 u28 28) u92 92),(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3823,(R Z7843 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5311 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5782 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z6874 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4420 u93 93) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z5405,Z1210,Z1210⟩,⟨Z2261,Z6016,Z2261,Z2261⟩,⟨Z3353,(R (R Z7469 u99 99) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z620 u14 14),Z4776,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,(R Z5514 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R (R Z6310 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z823 1),(R Z4897 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),Z5625,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6584 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5194 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1828 36),(R Z5631 u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2812 126),Z6622,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨Z1049,Z5319,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5788 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4444,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1219 84),Z5410,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2274 107),Z6040,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3376,Z7508,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z632 78),Z4784,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1569,(R Z5519 u93 93),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6340,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3996 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5222 u93 93),Z897,Z897⟩,⟨Z1885,(R (R Z5649 u117 117) u127 127),Z1885,Z1885⟩,⟨Z2838,Z6696,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),Z4295,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1093 30),(R Z5337 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7048 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z496,Z4543,Z496,Z496⟩,⟨(R u121 Z1271 121),(R Z5428 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2344,Z6116,Z2344,Z2344⟩,⟨Z3425,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1620 30),(R Z5549 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2611,(R Z6424 u99 99),Z2611,Z2611⟩,⟨Z3737,Z7775,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4046 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z5243 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6788 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R Z5862 u127 127),Z2177,Z2177⟩,⟨(R u126 Z3198 126),(R (R Z7217 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,Z4654,Z548,Z548⟩,⟨(R Z1364 u28 28),(R Z5463 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,(R (R Z6196 u28 28) u92 92),Z2411,Z2411⟩,⟨Z3498,(R (R Z7648 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),Z4832,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5574 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u99 99),Z6492,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3778,(R Z7803 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4227,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),Z5298,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1974 u104 104),(R Z5770 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4403 u93 93),Z387,Z387⟩,⟨(R u71 Z1174 71),Z5394,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5976,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3322,(R (R Z7356 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z583,Z4703,Z583,Z583⟩,⟨(R u30 Z1450 30),(R Z5498 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6260,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3572,(R (R Z7733 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z796 78),Z4866,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1759 u100 100),Z5603,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u84 Z2696 84),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5200,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1832 36),Z5635,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2818 126),(R Z6646 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z272 u14 14),Z4272,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5323 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2042 36),Z5826,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6978,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4453 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1223,(R (R Z5414 u117 117) u127 127),Z1223,Z1223⟩,⟨Z2281,Z6056,Z2281,Z2281⟩,⟨Z3384,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),Z4789,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,(R Z5535 u93 93),Z1584,Z1584⟩,⟨Z2560,(R (R Z6362 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3672,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z5228 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z5712,Z1897,Z1897⟩,⟨Z2857,(R (R Z6721 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),(R Z4300 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z5342,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7080,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4571,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1288,Z5433,Z1288,Z1288⟩,⟨(R u126 Z2380 126),(R (R Z6132 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R (R Z7594 u28 28) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z719 7),(R Z4818 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5562 u93 93) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2620,Z6444,Z2620,Z2620⟩,⟨Z3754,(R Z7780 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4197 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),Z5261,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5742 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2911,Z6814,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z339 7),(R Z4372 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5371,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z5866,Z2186,Z2186⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z7252 u28 28) u92 92) u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z555,Z4667,Z555,Z555⟩,⟨Z1379,Z5470,Z1379,Z1379⟩,⟨Z2431,Z6212,Z2431,Z2431⟩,⟨Z3505,Z7658,Z3505,Z3505⟩⟩,⟨⟨Z765,Z4836,Z765,Z765⟩,⟨(R u36 Z1723 36),(R Z5578 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2667,Z6512,Z2667,Z2667⟩,⟨Z3789,(R Z7820 u99 99),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4235,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5303 u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1981 7),(R Z5775 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4408 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z5398,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2254,(R (R Z5990 u28 28) u92 92),Z2254,Z2254⟩,⟨Z3328,(R (R Z7413 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4719 u117 117) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5502 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6284,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3610,(R (R Z7739 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z800 78),Z4887,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1764 u100 100),Z5610,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2703,(R (R Z6560 u28 28) u92 92),Z2703,Z2703⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z5204 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1836 36),(R Z5639 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2827,Z6664,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z291 78),Z4283,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1077,(R Z5327 u93 93),Z1077,Z1077⟩,⟨(R u36 Z2049 36),(R Z5831 u127 127),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3020 57),(R (R Z6993 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,Z4524,Z480,Z480⟩,⟨(R u84 Z1227 84),(R Z5418 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z693 78),(R Z4795 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6384 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,(R (R Z7764 u28 28) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z5232 u93 93),Z908,Z908⟩,⟨Z1908,(R Z5716 u127 127),Z1908,Z1908⟩,⟨(R Z2874 u117 117),(R (R Z6754 u28 28) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4308,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5347,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5854,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3105,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z523 107),(R Z4587 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1322,(R Z5439 u117 117),Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z6164,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R Z7614 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4822 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5566 u93 93),Z1659,Z1659⟩,⟨Z2634,Z6460,Z2634,Z2634⟩,⟨Z3759,(R Z7788 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z5275,Z969,Z969⟩,⟨Z1956,(R Z5746 u127 127),Z1956,Z1956⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z6839 u28 28) u92 92),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4383 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5377,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2219 107),(R (R Z5870 u117 117) u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7267 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z564,(R Z4679 u117 117),Z564,Z564⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨(R u107 Z2440 107),Z6226,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,Z7683,Z3524,Z3524⟩⟩,⟨⟨(R Z779 u14 14),Z4853,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1729,(R (R Z5582 u93 93) u117 117),Z1729,Z1729⟩,⟨(R u36 Z2672 36),Z6528,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3806,(R Z7828 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5307 u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R (R Z6864 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),(R Z5402 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2258,(R Z6004 u99 99),Z2258,Z2258⟩,⟨Z3341,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z598 u92 92),(R Z4770 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5510 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6300,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3644,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z811,Z4892,Z811,Z811⟩,⟨(R u36 Z1820 36),Z5614,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2713 u100 100),(R (R Z6568 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z5208 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1843 36),(R Z5643 u117 117),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2833,(R Z6682 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z304 7),Z4288,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5333 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R (R Z6997 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4533,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1239 57),(R Z5424 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6088,Z2332,Z2332⟩,⟨Z3417,(R (R Z7568 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4799 u93 93),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1606,(R Z5545 u93 93),Z1606,Z1606⟩,⟨Z2602,Z6408,Z2602,Z2602⟩,⟨Z3712,(R Z7769 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5237,Z917,Z917⟩,⟨(R Z1923 u117 117),Z5732,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z6762,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R Z5351 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,(R Z5858 u117 117),Z2164,Z2164⟩,⟨(R Z3121 u92 92),(R (R Z7192 u28 28) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u107 Z538 107),Z4631,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5454,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6184,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3471,Z7639,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),Z4827,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),(R Z5570 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z6476 u104 104),Z2644,Z2644⟩,⟨Z3763,Z7796,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4215,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5294 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z5750,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4396 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5381 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5960,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3318,(R (R Z7322 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z576,(R Z4689 u127 127),Z576,Z576⟩,⟨(R Z1391 u92 92),(R Z5493 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z6244,Z2463,Z2463⟩,⟨Z3548,(R (R Z7693 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z787 78),Z4861,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1755,(R (R Z5586 u93 93) u127 127),Z1755,Z1755⟩,⟨(R u36 Z2680 36),(R (R Z6538 u28 28) u92 92),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3824,(R Z7844 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4252 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z5312 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5783 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z6876 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,Z4429,Z436,Z436⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨(R u36 Z2262 36),Z6020,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3355,(R Z7472 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z621 u14 14),Z4777,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1557,(R Z5515 u93 93),Z1557,Z1557⟩,⟨(R u57 Z2515 57),(R (R Z6312 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3654,(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1824 36),Z5626,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6588,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5195,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),Z5632,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2813 126),(R Z6632 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4264,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1050,Z5320,Z1050,Z1050⟩,⟨(R u36 Z2035 36),Z5818,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2964 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4445,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1220 84),(R Z5411 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2275 107),Z6044,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u93 93),(R Z4785 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1571,(R (R Z5520 u93 93) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6342,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3668,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3997,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R Z5224 u93 93),Z899,Z899⟩,⟨Z1888,(R Z5651 u127 127),Z1888,Z1888⟩,⟨Z2839,Z6708,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4297 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5338 u93 93),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5846 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3059 121),Z7051,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,Z4544,Z499,Z499⟩,⟨(R u121 Z1276 121),(R Z5429 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2345,Z6124,Z2345,Z2345⟩,⟨Z3427,(R (R Z7591 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R Z4813 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5550 u93 93) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2612,Z6428,Z2612,Z2612⟩,⟨Z3738,(R (R Z7777 u99 99) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z943,Z5244,Z943,Z943⟩,⟨Z1937,(R Z5739 u117 117),Z1937,Z1937⟩,⟨(R (R Z2900 u54 54) u64 64),Z6791,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z5863 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3204 126),(R (R Z7248 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z550,Z4655,Z550,Z550⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2423 u43 43),Z6200,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R (R Z7650 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z4833,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),(R Z5575 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2664 u99 99),(R (R Z6494 u28 28) u92 92),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3780,(R Z7808 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4228,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5299 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1975,Z5771,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6849 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4404 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5395,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5980,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3323,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z585,(R Z4707 u127 127),Z585,Z585⟩,⟨(R u30 Z1455 30),(R Z5499 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2481,(R Z6268 u99 99),Z2481,Z2481⟩,⟨Z3574,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z797 78),(R Z4867 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1760 u100 100),(R Z5604 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2697,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2697,Z2697⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5201,Z859,Z859⟩,⟨(R u36 Z1833 36),Z5636,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2821 u117 117),(R Z6648 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u78 Z287 78),Z4273,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5324,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,(R Z5827 u127 127),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6982 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R Z4455 u117 117),Z476,Z476⟩,⟨Z1224,Z5415,Z1224,Z1224⟩,⟨Z2287,Z6060,Z2287,Z2287⟩,⟨Z3385,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z687 78),Z4792,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1585,(R Z5536 u93 93),Z1585,Z1585⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6364 u28 28) u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3675,(R (R (R Z7761 u28 28) u92 92) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R Z5229 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R Z5713 u117 117),Z1898,Z1898⟩,⟨Z2858,(R (R Z6738 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),Z4303,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,Z5344,Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7097 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4578,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u30 Z1293 30),Z5435,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2382 126),(R Z6152 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R (R Z7595 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4819 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5563 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2623,Z6448,Z2623,Z2623⟩,⟨Z3756,(R Z7781 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z5267 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5743 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2917,Z6818,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z340 7),(R Z4377 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5372 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5867 u127 127),Z2187,Z2187⟩,⟨Z3228,(R (R Z7253 u28 28) u92 92),Z3228,Z3228⟩⟩,⟨⟨Z557,Z4668,Z557,Z557⟩,⟨Z1381,(R Z5472 u127 127),Z1381,Z1381⟩,⟨(R u107 Z2432 107),(R Z6216 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3506,Z7659,Z3506,Z3506⟩⟩,⟨⟨Z768,(R Z4837 u127 127),Z768,Z768⟩,⟨(R u36 Z1724 36),(R Z5579 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2668,(R Z6516 u104 104),Z2668,Z2668⟩,⟨Z3801,(R (R Z7823 u99 99) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4236,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),Z5304,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1984 7),Z5776,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6855,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4411 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u20 20),(R Z5399 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2255,(R (R Z5992 u28 28) u92 92),Z2255,Z2255⟩,⟨Z3335,(R (R Z7444 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z594,Z4722,Z594,Z594⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5503 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2503 u128 128),Z6288,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3613,(R (R Z7740 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z803,(R Z4888 u127 127),Z803,Z803⟩,⟨(R u36 Z1771 36),Z5611,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2705 84),(R (R Z6562 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z5205,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1837 36),Z5640,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2828,Z6672,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z293 78),Z4284,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u30 Z1078 30),(R Z5329 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2050,(R Z5832 u117 117),Z2050,Z2050⟩,⟨(R u57 Z3022 57),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z482,Z4529,Z482,Z482⟩,⟨Z1228,(R Z5420 u93 93),Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6076 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7548 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4796,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5540 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2589,Z6392,Z2589,Z2589⟩,⟨Z3707,(R (R Z7765 u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5233 u93 93),Z909,Z909⟩,⟨(R Z1920 u117 117),Z5725,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6756,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4309 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),(R Z5348 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5855,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),(R (R Z7133 u28 28) u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4588 u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5440,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6172,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3449,(R Z7623 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R Z4823 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5567 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6464,Z2635,Z2635⟩,⟨Z3760,(R Z7789 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z87,Z4204,Z87,Z87⟩,⟨(R u84 Z997 84),(R Z5276 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1957,(R Z5747 u117 117),Z1957,Z1957⟩,⟨(R (R Z2929 u104 104) u128 128),(R (R Z6840 u28 28) u92 92),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4384 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5378 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2221 107),(R (R Z5871 u117 117) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7273 u99 99) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4683,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1388 u92 92),Z5489,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2451 u127 127),Z6232,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,(R (R Z7689 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z780 u14 14),Z4856,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1743,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1743,Z1743⟩,⟨(R u36 Z2674 36),Z6532,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3808,(R Z7832 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4244,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5309 u117 117) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z6865 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4417 u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),Z5403,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u36 Z2259 36),Z6008,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3351,(R (R Z7449 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4771,Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,Z6304,Z2507,Z2507⟩,⟨Z3647,(R (R Z7744 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R Z4893 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1821 36),Z5615,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2735,(R Z6576 u99 99),Z2735,Z2735⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),Z5209,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1844 36),Z5644,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2834,(R Z6684 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z306 7),Z4289,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1087 30),(R Z5334 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5840,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3046 121),(R (R Z6999 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z486,Z4535,Z486,Z486⟩,⟨(R u57 Z1248 57),(R Z5425 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨Z3418,(R (R Z7578 u28 28) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4800,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u30 Z1608 30),(R Z5546 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2607,(R (R Z6410 u28 28) u92 92),Z2607,Z2607⟩,⟨Z3713,Z7770,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z5240,Z935,Z935⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2884,(R (R Z6769 u28 28) u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z332 71),Z4317,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨Z2166,(R (R Z5859 u117 117) u127 127),Z2166,Z2166⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7197 u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z540,Z4640,Z540,Z540⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,⟨Z3472,(R (R Z7643 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),Z4828,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u99 99),Z6480,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3764,(R (R Z7798 u99 99) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4216,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),Z5295,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1971 u104 104),(R Z5752 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2941 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4397 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5390,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5964,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3319,(R (R Z7333 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z577,(R Z4691 u127 127),Z577,Z577⟩,⟨(R Z1392 u92 92),Z5494,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6248,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,(R (R Z7695 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z788 78),Z4862,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨(R u36 Z2683 36),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3826,(R Z7848 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4255,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,(R Z5313 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1997 7),(R Z5784 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6878,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z440,Z4431,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5407 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2269 107),Z6024,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3372,(R Z7481 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z623 u14 14),Z4778,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1560,(R Z5516 u93 93),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6316,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R (R (R Z7750 u28 28) u92 92) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),Z4901,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),Z5627,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6592,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30992 ok30992)
