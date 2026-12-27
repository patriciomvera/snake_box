import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s41998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 7969849215037097885734) (lf 57349)) (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 1116992771199893558) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407411962059) (lf 1130512368188047382) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 819207) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8855274919476792344620) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 8265096213702441074752) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 1130522265537675312) (lf 2040053) (lf 2040053))) (node (node (lf 10256777031044682629126) (lf 102265050841116) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434197) (lf 8486322028001467220020) (lf 434197) (lf 434197)) (node (lf 136904298930391) (lf 15435874404) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162383) (lf 6125057697579801018376) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 8264916056523206393896) (lf 4228112407) (lf 4228112407)) (node (lf 532525) (lf 1116991671688183860) (lf 532525) (lf 532525)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 7231862344203410636812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8560262124484747264048) (lf 1335443)) (node (lf 3288670217) (lf 8634085125178692206632) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385855918090) (lf 8855301948771138011194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211047) (lf 1130517866014703642) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593097067841011718) (lf 7527028272577902870556) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1564839) (lf 11543461932) (lf 1564839) (lf 1564839)) (node (lf 14430150867) (lf 1053947873035239488) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 1130534361507938372) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942549) (lf 8265006121918684200988) (lf 14563942549) (lf 14563942549)) (node (lf 34638307680295) (lf 7527136372163099492404) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 8634112166567665778764) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 6494019600652427411464) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 8486313014205142695976) (lf 1335331) (lf 1335331)) (node (lf 12953575607) (lf 102266795671606) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777123) (lf 1130493675550572552) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 7969876226739257507860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 864783491727163403) (lf 8781695121958818873412) (lf 11074084997)) (node (lf 1044928033423917192) (lf 7822230229749414133804) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1495239061920055308) (lf 954865382295502906) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792662138960) (lf 1130496975964553252) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3422773267) (lf 774704904525938716) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161333661712) (lf 8265105209906579554348) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9002984002601856041108) (lf 123158993305676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 1130531064717836382) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897477251082) (lf 918820092602056732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362526761) (lf 126455917625396) (lf 4362526761) (lf 4362526761)) (node (lf 15034212566) (lf 8634112170965712289876) (lf 15034212566) (lf 15034212566)) (node (lf 3162411) (lf 8781532959386884407304) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624206496) (lf 8486367065097252634678) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266164902) (lf 1130488178260787212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 8191102050933888303130) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740061023700435124228) (lf 864791188308672523) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550758563) (lf 8264961094718503436332) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 9150639005135377612858) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 1130534359494672422) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645553156100) (lf 8633886960198017777692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3959857203) (lf 1116987273641754668) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 14362116182) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 8634085118581622439964) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341787) (lf 8486457135990288580660) (lf 4228341787) (lf 4228341787)) (node (lf 123709890896033) (lf 123152013983834) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326265) (lf 6493920523659648335884) (lf 3326265) (lf 3326265))) (node (node (lf 1368103) (lf 8486367057400671240232) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 954863183272247350) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803303) (lf 1130491477332590612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359083) (lf 8560036937906308562980) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286727) (lf 3506547) (lf 8191327237512327004198) (lf 286727)) (node (lf 57727112241189) (lf 963862685274521640) (lf 57727112241189) (lf 57727112241189)) (node (lf 14362927298) (lf 8855491097756464660534) (lf 14362927298) (lf 14362927298)) (node (lf 9224444022773874507946) (lf 1130525562327777302) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 112160656171140) (lf 112156897542155) (lf 112160656171140) (lf 112160656171140)) (node (lf 792728653582860428) (lf 7822284272944942678060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 8855392024062220468288) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 991351) (lf 1130511271360757822) (lf 991351) (lf 991351))) (node (node (lf 12282159251) (lf 837755298638151708) (lf 12282159251) (lf 12282159251)) (node (lf 134152566751396) (lf 7084387492795500675124) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885013) (lf 128658296356966) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 8560027915313891016712) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 368669) (lf 9150593965840568942644) (lf 368669) (lf 368669)) (node (lf 1603338648727339044) (lf 1080992560946430052) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 7969759128750899150860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 3506559) (lf 7969876249829001691198) (lf 1089541)) (node (lf 97318121824421) (lf 1080956277062664232) (lf 97318121824421) (lf 97318121824421)) (node (lf 13691871426) (lf 117660227125306) (lf 13691871426) (lf 13691871426)) (node (lf 7449960527) (lf 1130534358689366042) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 8855193845887406506012) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 128654404042796) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 1130531063107223622) (lf 2039929) (lf 2039929))) (node (node (lf 972865490509791368) (lf 8855301932278463594524) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 9150666036628746534988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 7231916385199915925512) (lf 3244321) (lf 3244321))) (node (node (lf 3422904355) (lf 6863008542915004121128) (lf 3422904355) (lf 3422904355)) (node (lf 532543) (lf 837769592960401462) (lf 532543) (lf 532543)) (node (lf 131407277777095) (lf 1130507969201946632) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 8781695095570539806740) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 94564040146951) (lf 8560289158177139441734) (lf 13221601413)) (node (lf 58827831877675) (lf 810742497637990444) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 963872581550260282) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074417) (lf 1130514568150859812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1008900880974168108) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721043) (lf 131955086458956) (lf 52232775721043) (lf 52232775721043)) (node (lf 210014640652382) (lf 5534653800828964536328) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 102265051635858) (lf 8265096193911231774748) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120705077) (lf 7822338320538517733428) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 1035945568885227606) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8781587002582412951560) (lf 3309867) (lf 3309867))) (node (node (lf 99517145063587) (lf 8264979106917989695528) (lf 99517145063587) (lf 99517145063587)) (node (lf 5033730115) (lf 112162400469046) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 1130496974353940492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 7969849208440028119066) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11275411588) (lf 918836583665713159) (lf 11275411588) (lf 11275411588)) (node (lf 26941055131685) (lf 8855256905078282829868) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 12885639232) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1130512369530224682) (lf 2007219) (lf 2007219))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 10537312389) (lf 10537312389)) (node (lf 12148170915) (lf 8855491092258906521644) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 136353804124246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 8781325793804024987656) (lf 3514795) (lf 3514795))) (node (node (lf 121506572181645) (lf 1116978477548732444) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 963869282344288308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976446263456) (lf 126450683117658) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 7453151215494289850380) (lf 3277119) (lf 3277119))) (node (node (lf 10847144904496058220550) (lf 112161460944936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11953868503918561476612) (lf 963870381855916086) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 136355549880550) (lf 1130507970007253012) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506539) (lf 8560081973902582349860) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3424633) (lf 7969786166841337839658) (lf 548875)) (node (lf 2751782921) (lf 9150548923247225389096) (lf 2751782921) (lf 2751782921)) (node (lf 126458200121538) (lf 7527136375461634375738) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175177933) (lf 1130493676758532122) (lf 16175177933) (lf 16175177933))) (node (node (lf 139275) (lf 1053968763756265479) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 864785693166534700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16107839692) (lf 963875880085143616) (lf 16107839692) (lf 16107839692)) (node (lf 974951) (lf 1130522266477199422) (lf 974951) (lf 974951))) (node (node (lf 117659959222418) (lf 8633913981795782049820) (lf 117659959222418) (lf 117659959222418)) (node (lf 1499191) (lf 7896044232040197341236) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 136355146301546) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7231871349203642138632) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884652048) (lf 7084360464600666636328) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592315) (lf 1116991671688265780) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 9150639029324633423974) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375437) (lf 8560172032700990390284) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 837755296490422279) (lf 8191291221909447508030) (lf 4630585349)) (node (lf 128104984289447) (lf 8855491090059883266088) (lf 128104984289447) (lf 128104984289447)) (node (lf 15705137346) (lf 126456320278586) (lf 15705137346) (lf 15705137346)) (node (lf 16175194343) (lf 1130500274231050272) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 6862963500321660567580) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 9150503889449974857772) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522515988) (lf 1116998268758032448) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775456473) (lf 1130531063375659082) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118757994430600) (lf 117658213859356) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107989974220161190) (lf 8855301945472603127860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338127) (lf 8855401042256591503444) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 7969786148149640167432) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 7896026211044618059816) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 9150422830154240180278) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 1103500665089097736) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7453277321781414592534) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 12080021515) (lf 8191327260602071187536) (lf 7231862348606289805445)) (node (lf 10994736881380184383498) (lf 9150395803058917769260) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912724033677) (lf 1053944574500356154) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919587504) (lf 1130500274633703462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 1080958476085837868) (lf 16174817457) (lf 16174817457)) (node (lf 52232641372183) (lf 123159530176596) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 8190984947447971807240) (lf 3162371) (lf 3162371))) (node (node (lf 12483518610) (lf 8855392004271011168284) (lf 12483518610) (lf 12483518610)) (node (lf 11511308769138041061416) (lf 918833286741590068) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 53332287299617) (lf 8634085150467459645526) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 8781650052977196253192) (lf 3244337) (lf 3244337))) (node (node (lf 99517145063557) (lf 8855274917277769089064) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 1130514566540247052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359079) (lf 7969786161343779700768) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 12885426187) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 7527109346167288709164) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 128655746220096) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1130525563669954602) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 7896026204447548293148) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 7084369478396991160372) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 15704342618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 6272586614173472079880) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 9150666010240467468316) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998013082) (lf 8634040095779488186420) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778806339) (lf 1080992560946430042) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 8559955859918876213260) (lf 3178821) (lf 3178821))) (node (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561924366530) (lf 100062269751350) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880488) (lf 1130534358286712852) (lf 136355549880488) (lf 136355549880488)) (node (lf 3309935) (lf 6494019617145101828134) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7969849220534656024624) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1080956277062582312) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979639883) (lf 8265006138411358617658) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1130507970409906202) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 6715371533333206204444) (lf 253963) (lf 253963)) (node (lf 1958065) (lf 9150449846254446313516) (lf 1958065) (lf 1958065)) (node (lf 6107603027) (lf 9150548936441364922432) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 1130512371275055172) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764233) (lf 7527136358968959959068) (lf 10805764233) (lf 10805764233)) (node (lf 4228309031) (lf 8633913994989921583156) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 1117004865827717196) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 7969741112153366380552) (lf 3293463) (lf 3293463))) (node (node (lf 15100813469) (lf 7896017203845363302440) (lf 15100813469) (lf 15100813469)) (node (lf 4228341791) (lf 8855491096656953032756) (lf 4228341791) (lf 4228341791)) (node (lf 61029808136231) (lf 1130484879457419272) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 8191102047635353419796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 954848888546885643) (lf 7969930296323065118788) (lf 2483200005)) (node (lf 128104447385737) (lf 6862999537914772619308) (lf 128104447385737) (lf 128104447385737)) (node (lf 42336231399437) (lf 918836584605384762) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 1130517866417356832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 954857685714108460) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530389) (lf 9150639008433912496192) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905574121688) (lf 1103503968992739416) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087583) (lf 8634085149367948017748) (lf 6376087583) (lf 6376087583)) (node (lf 3227943) (lf 7969849198544423469064) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275619) (lf 8486322021404397453352) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 7896071254737473241142) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 1130534357481406472) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490139) (lf 8560262110191096102934) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 1053941275965161483) (lf 8781695128555888640080) (lf 581639)) (node (lf 15772000427) (lf 7527091331768779194412) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132676) (lf 1116994970223149114) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 810733700873879580) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607913) (lf 8634085127377715462188) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881943) (lf 131955623329876) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 7674512142180183867400) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 8634040082585348653084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405189058732654632) (lf 7896161325630509187124) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025212113) (lf 1080981565830103126) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178809) (lf 5903624713299868942348) (lf 3178809) (lf 3178809))) (node (node (lf 774711505958748292) (lf 7896071247040891846696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 131953610063926) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960349040680) (lf 1130525561656688652) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178857) (lf 8781695102167609573408) (lf 3178857) (lf 3178857)))) (node (node (node (lf 80999653353768227677749252) (lf 1080969471201902599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8264979109117012951084) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8265060184905422045248) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1130511270421233712) (lf 1859795) (lf 1859795))) (node (node (lf 117110136348821) (lf 8633895967397272535068) (lf 117110136348821) (lf 117110136348821)) (node (lf 434227) (lf 7896026217641687826484) (lf 434227) (lf 434227)) (node (lf 66526963769431) (lf 126458870415456) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8191047997842755108872) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 7084324435803647606824) (lf 6375612447) (lf 6375612447)) (node (lf 483381) (lf 98962758123572) (lf 483381) (lf 483381)) (node (lf 6913024035) (lf 1117015860944076896) (lf 6913024035) (lf 6913024035)) (node (lf 3162439) (lf 6125012663782550487052) (lf 3162439) (lf 3162439))) (node (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 1116992771199811638) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 1130494776001740822) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441009) (lf 7969786164642314584102) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 8560145025396877279270) (lf 155653)) (node (lf 26940786663461) (lf 954855486690852904) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736550504854511622) (lf 8634112154473037873206) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9224444023324234498250) (lf 1130514567211335702) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552835717) (lf 819211) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 9150422824656682041388) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 954868680830386240) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 1130525564072607792) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044238822162438) (lf 7527109337371195686940) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557072917) (lf 8633895980591412068404) (lf 3557072917) (lf 3557072917)) (node (lf 15101272279) (lf 15704342628) (lf 15101272279) (lf 15101272279)) (node (lf 3211535) (lf 7231862342004387381256) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 774711501595705384) (lf 6375596055) (lf 6375596055)) (node (lf 532509) (lf 1008905279289163828) (lf 532509) (lf 532509)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 7674584201973245181964) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3408255) (lf 8781623053369664536624) (lf 1597587)) (node (lf 7046832169) (lf 8855446054063609479208) (lf 7046832169) (lf 7046832169)) (node (lf 99740291233317385788735498) (lf 9150449853951027707962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1130522264061280282) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957193) (lf 8264898035527627112476) (lf 1140957193) (lf 1140957193)) (node (lf 1958055) (lf 123156845821996) (lf 1958055) (lf 1958055)) (node (lf 14295916739) (lf 1080969471202115648) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 1130514570432561222) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563844233) (lf 864776897073512476) (lf 14563844233) (lf 14563844233)) (node (lf 34638307581975) (lf 7822284277342989189172) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 8855473095452583051340) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 7674611221371986198536) (lf 3522847) (lf 3522847))) (node (node (lf 2617548835) (lf 8633886966795087544360) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 7527109351664846848054) (lf 12819325111) (lf 12819325111)) (node (lf 128108608643271) (lf 1130494775062216712) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424597) (lf 7674755343157132083220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1080956277062172683) (lf 8781560015069509140550) (lf 13221568645)) (node (lf 1044931881915957384) (lf 7896017206044386557996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082885) (lf 8855392020763685584954) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657386792662138928) (lf 1130500274499485732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5570256915) (lf 8486276978811053899804) (lf 5570256915) (lf 5570256915)) (node (lf 11216124835161333628944) (lf 963864884968865836) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002017000365523092) (lf 13691027532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 1130534363252768862) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957988797898440714) (lf 8633995046589074866204) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705079) (lf 128654940913716) (lf 8120705079) (lf 8120705079)) (node (lf 1835231) (lf 9150639019429028773972) (lf 1835231) (lf 1835231)) (node (lf 3195179) (lf 8781541966586139164680) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275589) (lf 7822257249148155150376) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953452704) (lf 8633941017687197483062) (lf 12953452704) (lf 12953452704)) (node (lf 9076870067985174806694) (lf 1130491476795719692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 8560036932408750424090) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1188972292462395396) (lf 12214255623) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129205167022243) (lf 819749696892747820) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 112163071557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 1130500274902138922) (lf 2056437) (lf 2056437))) (node (node (lf 10537312403) (lf 8855247889082935050268) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 8634112148975479734316) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 126458199326806) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 6272568599774962565128) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397517) (lf 1035913683048103964) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959840795) (lf 8634031088580233429044) (lf 3959840795) (lf 3959840795)) (node (lf 123709622460577) (lf 1035951066443415642) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162431) (lf 7010429357724455305228) (lf 3162431) (lf 3162431))) (node (node (lf 56627600613411) (lf 8633941009990616088616) (lf 56627600613411) (lf 56627600613411)) (node (lf 1613893) (lf 8634031089679745056822) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1130494775867523092) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391851) (lf 7969759141945038684196) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548871) (lf 3252619) (lf 8560262118987189125158) (lf 548871)) (node (lf 3288670247) (lf 8265105207707556298792) (lf 3288670247) (lf 3288670247)) (node (lf 15436669122) (lf 9150639002936354357302) (lf 15436669122) (lf 15436669122)) (node (lf 16175177963) (lf 1130531059885998102) (lf 16175177963) (lf 16175177963))) (node (node (lf 112161729912964) (lf 1035945568885194763) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062946280693907620) (lf 7896071249239915102252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 9150539929242110165056) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 1130512370872401982) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 8264979100320919928860) (lf 14429642899) (lf 14429642899)) (node (lf 134152566751380) (lf 102266661453876) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711950553) (lf 131956831289446) (lf 16711950553) (lf 16711950553)) (node (lf 3326223) (lf 6272640657369000624136) (lf 3326223) (lf 3326223))) (node (node (lf 53328528793629) (lf 9150359772062875484200) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1035926877187637300) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1117021358502264932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260747) (lf 7674638245168773726220) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 3539327) (lf 8560172060188781084734) (lf 872488965)) (node (lf 92919941079177) (lf 1116985074618499112) (lf 92919941079177) (lf 92919941079177)) (node (lf 128656552321218) (lf 12482986042) (lf 128656552321218) (lf 128656552321218)) (node (lf 13503521126143666995278) (lf 1130493677161185312) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2214731785) (lf 9150341751067296202780) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 131952938975276) (lf 35737416605737) (lf 35737416605737)) (node (lf 963886882651390098) (lf 9150593972437638709312) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147497) (lf 1130534361642156102) (lf 8121147497) (lf 8121147497))) (node (node (lf 118757994446996) (lf 9150449837458353291292) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642742935) (lf 864790091213045812) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 963886874530332756) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 7305703361494888349704) (lf 3277089) (lf 3277089))) (node (node (lf 11208532131) (lf 7084369471799921393704) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 8486340043499488362550) (lf 4362592305) (lf 4362592305)) (node (lf 135805324288199) (lf 1130512367248523272) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 6493947550754970746902) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 864790088797028359) (lf 8781650087062056714310) (lf 11074183301)) (node (lf 58827831861283) (lf 8486313016404165951532) (lf 58827831861283) (lf 58827831861283)) (node (lf 112713566560397) (lf 8855401027962940342330) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 1130525563267301412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 6715425576528734748700) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 94564711612460) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 136353133035596) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652350) (lf 5682227753418909384712) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10470252690) (lf 954848889621086236) (lf 10470252690) (lf 10470252690)) (node (lf 8120606761) (lf 7896125296833490157620) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018385) (lf 1117010363385856086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 8560262102494514708488) (lf 3326251) (lf 3326251))) (node (node (lf 99517413499043) (lf 837761896379007016) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 116560447045686) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 1130500272888872972) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 8560172040397571784730) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 102260621656071) (lf 106507) (lf 106507)) (node (lf 3288703019) (lf 9150404810258172526636) (lf 3288703019) (lf 3288703019)) (node (lf 7449747535) (lf 123158187999296) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1130514568553513002) (lf 2056439) (lf 2056439))) (node (node (lf 12147990677) (lf 100066027552796) (lf 12147990677) (lf 12147990677)) (node (lf 12148170899) (lf 9150638997438796218412) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 15033172058) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 5903651732698609958920) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489084564) (lf 8634112140179386712092) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105015911276699) (lf 8265105214304626065460) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013430876934635680) (lf 128649974808666) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309887) (lf 7674512144379207122956) (lf 3309887) (lf 3309887))) (node (node (lf 88859811120682653817520134) (lf 116559507521576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512599404548) (lf 8265105215404137693238) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582760) (lf 1130514567077117972) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162479) (lf 7969849213937586257956) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 7969849217236121141290) (lf 286739)) (node (lf 7046766631) (lf 92365688356904) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 7822284280641524072506) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1130494776270176282) (lf 16175177901) (lf 16175177901))) (node (node (lf 139271) (lf 1080992560946429959) (lf 139271) (lf 139271)) (node (lf 1450155) (lf 8486367059599694495788) (lf 1450155) (lf 1450155)) (node (lf 16107962577) (lf 8486466149786613104704) (lf 16107962577) (lf 16107962577)) (node (lf 974935) (lf 1130525565012131902) (lf 974935) (lf 974935))) (node (node (lf 10805764245) (lf 8855274910680699322396) (lf 10805764245) (lf 10805764245)) (node (lf 4228309043) (lf 837768492777685044) (lf 4228309043) (lf 4228309043)) (node (lf 1558297154224275530) (lf 136355548954736) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 7305658325498614562824) (lf 3211543) (lf 3211543))) (node (node (lf 87046201075363972919820304) (lf 98967321215016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592311) (lf 8634112153373526245428) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616103) (lf 9150666050922397696102) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391821) (lf 7969903243938975268876) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 918820090991050759) (lf 8560226103384309628990) (lf 1409392645)) (node (lf 128104447402121) (lf 9150638995239772962856) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 128655343566906) (lf 1679437) (lf 1679437)) (node (lf 16040943847) (lf 1130507970812559392) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436088337) (lf 7084324429206577840156) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 7896161321232462676012) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544182333624451366932) (lf 8634112159970596012096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905708437736) (lf 1130534361910591562) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269787) (lf 10469720092) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 9150449850652492824628) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338079) (lf 9150548947436481200212) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 8191147077034557440008) (lf 3309861) (lf 3309861))) (node (node (lf 15235080355) (lf 819747497198403624) (lf 15235080355) (lf 15235080355)) (node (lf 532529) (lf 105565330604086) (lf 532529) (lf 532529)) (node (lf 135805726941383) (lf 1130522262853320712) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 7969786155846221561878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 918833285130780679) (lf 8560262142076933308496) (lf 73735)) (node (lf 10994736881380117200906) (lf 6863008545114027376684) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301325) (lf 1080966172667232314) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367919390896) (lf 1130507971215212582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 7527082315773431414812) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766697) (lf 1116987273641672748) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151174) (lf 14227898452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 8781280757807751200776) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 963856088204754972) (lf 1286173) (lf 1286173)) (node (lf 1405189058732671028) (lf 8486421107193269551156) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1585320401457315920) (lf 8855446079352376918102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260721) (lf 8781695088973470040072) (lf 3260721) (lf 3260721))) (node (node (lf 99517413499013) (lf 105564391079976) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 12214632502) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1130517865075179532) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408231) (lf 7969849211738563002400) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155085) (lf 1008911876090232839) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 7822257251347178405932) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 131954281152576) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 1130531061228175402) (lf 2056419) (lf 2056419))) (node (node (lf 14295670933) (lf 8264961085922410414108) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 100067638165556) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 16107044954) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 6493947543058389352456) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 6641602578033813061672) (lf 2214846491) (lf 2214846491)) (node (lf 1126002723126591642) (lf 8855401024664405458996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778806307) (lf 1117021358502264922) (lf 6778806307) (lf 6778806307)) (node (lf 3195205) (lf 8781316788803793485836) (lf 3195205) (lf 3195205))) (node (node (lf 127004935774371) (lf 11275108392) (lf 127004935774371) (lf 127004935774371)) (node (lf 112163408068740) (lf 1035927976699183158) (lf 112163408068740) (lf 112163408068740)) (node (lf 1925227) (lf 1130488178931875862) (lf 1925227) (lf 1925227)) (node (lf 3342703) (lf 8191120071929467584550) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8191264192615101841456) (lf 1204357)) (node (lf 57727649128485) (lf 1116985074618417192) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979607107) (lf 864793389747929146) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 1130511268944838682) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 6862945485923151052828) (lf 647179) (lf 647179)) (node (lf 1400999) (lf 112161729380396) (lf 1400999) (lf 1400999)) (node (lf 5704933395) (lf 1008911876090445888) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 1130514570298343492) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942551) (lf 7822284264148849655836) (lf 14563942551) (lf 14563942551)) (node (lf 4228309015) (lf 8855274923874838855732) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 1035940071327170636) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 810740297943646248) (lf 123708011454621) (lf 123708011454621)) (node (lf 11732417495893935570974) (lf 9150639001836842729524) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 108203214782563847118798918) (lf 1130485978969063432) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 6494019607249497178132) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 1053928081825431559) (lf 8560226106682844512324) (lf 4630814725)) (node (lf 128104984289417) (lf 7084360466799689891884) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 8633995063081749282874) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 1130525562998865952) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 7895981168451274506268) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132547092496) (lf 8634031084182186917932) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307415701) (lf 9150666030031676768320) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 1103509466550960216) (lf 2056427) (lf 2056427))) (node (node (lf 50031738740763) (lf 128653330300956) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362526773) (lf 12080332852) (lf 4362526773) (lf 4362526773)) (node (lf 6376054815) (lf 8855446078252865290324) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 8560145008904202862600) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 8855256902879259574312) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624206496) (lf 864791190053584950) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870068535266394278) (lf 1103463281961631756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293535) (lf 8781695096670051434518) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1122313) (lf 1080962874132037639) (lf 8560289168072744091736) (lf 1122313)) (node (lf 102815948431523) (lf 7822239236948668891180) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 8634112156672061128762) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 1130517866820010022) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564863656) (lf 9150593961442522431532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 119311441649815) (lf 136353669906516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 5682272789415183171592) (lf 3260675) (lf 3260675))) (node (node (lf 1946378261) (lf 1053928081825939484) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 954862083089530932) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 8634112172065223917654) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211577) (lf 6051198665889813790732) (lf 3211577) (lf 3211577))) (node (node (lf 810740302977712260) (lf 864783493472190504) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 13282196222757368004648) (lf 1130534357749841932) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3228009) (lf 7231871364596804927524) (lf 3228009) (lf 3228009)))) (node (node (node (lf 81000833945388945089052676) (lf 13690830855) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 837764095402262572) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150503900445091135552) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 1130512369932877872) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 8855256896282189807644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 819754094268170292) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 128657893703776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 8559982879317617229832) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 94569274638376) (lf 2080595991) (lf 2080595991)) (node (lf 483373) (lf 1035926877187555380) (lf 483373) (lf 483373)) (node (lf 15772475619) (lf 8855473106447699329120) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 6051252709085342334988) (lf 3211591) (lf 3211591))) (node (node (lf 127005875298467) (lf 136350717116456) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 1008906378800791606) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098538) (lf 1130496975025029142) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457393) (lf 8191147093527231856678) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 8191291208715307974694) (lf 286725)) (node (lf 2751782949) (lf 8634031081983163662376) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 8855473083357955145782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234498218) (lf 1130517865746268182) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 112711552966797) (lf 15435874315) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540220432) (lf 8486457142587358347328) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007221) (lf 1130531061630828592) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044239291965446) (lf 7822257242551085383708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557072917) (lf 8855256909476329340980) (lf 3557072917) (lf 3557072917)) (node (lf 16711885015) (lf 16107044964) (lf 16711885015) (lf 16711885015)) (node (lf 3244303) (lf 7969732104954111623176) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 8486276985408123666472) (lf 6375858207) (lf 6375858207)) (node (lf 434221) (lf 8634085131775761973300) (lf 434221) (lf 434221)) (node (lf 57731139018789) (lf 1080990361923141732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 7969732107153134878732) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 3441023) (lf 8560289146082511536176) (lf 1597603)) (node (lf 57727649128457) (lf 9150593959243499175976) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206375243971) (lf 112162668904506) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 1130525562596212762) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 756690506016423964) (lf 2214731789) (lf 2214731789)) (node (lf 1958079) (lf 11543543852) (lf 1958079) (lf 1958079)) (node (lf 14295916691) (lf 1116998268757950528) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130517868967493702) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942537) (lf 8486367050803601473564) (lf 14563942537) (lf 14563942537)) (node (lf 65425170161703) (lf 7896071253637961613364) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008927826794610844) (lf 9150621000632472748108) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3178785) (lf 8191120055436793167880) (lf 3178785) (lf 3178785))) (node (node (lf 2885984291) (lf 8855247895680004816936) (lf 2885984291) (lf 2885984291)) (node (lf 105565935583414) (lf 837769592289312822) (lf 105565935583414) (lf 105565935583414)) (node (lf 128108608643239) (lf 1130496974085505032) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473749) (lf 8560262109091584475156) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000375941) (lf 837764092583575559) (lf 8191327255104513048646) (lf 10000375941)) (node (lf 1044931881915941000) (lf 810742496966901804) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 121510062301387) (lf 963872580879171642) (lf 121510062301387) (lf 121510062301387)) (node (lf 1657386792259289136) (lf 1130507971080994852) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10134659219) (lf 8633850931400998748188) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645356941328) (lf 8634040091381441675308) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9003002018649834291348) (lf 126457528238156) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 1130534363923857512) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 85232590957989897410068490) (lf 8855355975473992138780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 131953475846196) (lf 8120623145) (lf 8120623145)) (node (lf 15034212566) (lf 9150666041026793046100) (lf 15034212566) (lf 15034212566)) (node (lf 3244331) (lf 7674755336560062316552) (lf 3244331) (lf 3244331))) (node (node (lf 88253503491431971867082756) (lf 7896044225443127574568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1130493675819008012) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 7305703371390492999706) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188972292932182022) (lf 12214255627) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1053944578930204834) (lf 8486322023603420708908) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465227) (lf 116561118134336) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130507971483648042) (lf 2007267) (lf 2007267))) (node (node (lf 12147925139) (lf 9150395794262824747036) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 8855473077860397006892) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 128657222615126) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 6493929528659879837704) (lf 3449251) (lf 3449251))) (node (node (lf 86322065875085) (lf 1053928081826021404) (lf 86322065875085) (lf 86322065875085)) (node (lf 3959775259) (lf 8855392017465150701620) (lf 3959775259) (lf 3959775259)) (node (lf 1013431976714764448) (lf 1053965465221333082) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211583) (lf 7231790286609372577804) (lf 3211583) (lf 3211583))) (node (node (lf 56628540153895) (lf 8855301938875533361192) (lf 56628540153895) (lf 56628540153895)) (node (lf 55531042086981) (lf 8855392018564662329398) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915945) (lf 1130496974890811412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3441003) (lf 7969786163542802956324) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 8560289140584953397286) (lf 155659)) (node (lf 26940786663433) (lf 963862685945610280) (lf 26940786663433) (lf 26940786663433)) (node (lf 126458200121538) (lf 9150666024534118629430) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726093) (lf 1130534358420930582) (lf 15906726093) (lf 15906726093))) (node (node (lf 112161730035853) (lf 128649974726663) (lf 112161730035853) (lf 112161730035853)) (node (lf 1062946280693907596) (lf 864785692495446060) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131956429430988) (lf 963875879414054976) (lf 131956429430988) (lf 131956429430988)) (node (lf 8121147479) (lf 1130514569895690302) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 837755299309240348) (lf 14429905047) (lf 14429905047)) (node (lf 1098977826827436180) (lf 7527109350565335220276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454570708) (lf 136354877866086) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 6494001586253917896712) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 6715425583125804515368) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244535) (lf 1053941275965554740) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 1117024657037197412) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293515) (lf 7969786150348663422988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 774704900767711239) (lf 7969885257028256448574) (lf 1409359877)) (node (lf 128104447402149) (lf 8634112146776456478760) (lf 128104447402149) (lf 128104447402149)) (node (lf 15705145547) (lf 123157785346106) (lf 15705145547) (lf 15705145547)) (node (lf 132507192090855) (lf 1130494776672829472) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 6641602571436743295004) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 136350985551916) (lf 26941055115281) (lf 26941055115281)) (node (lf 1744981) (lf 1053947873035321408) (lf 1744981) (lf 1744981)) (node (lf 8121032793) (lf 1130517869235929162) (lf 8121032793) (lf 8121032793))) (node (node (lf 118757323341960) (lf 112160655638556) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505322647) (lf 8486367063997741006900) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338135) (lf 8265105231896812109908) (lf 6510338135) (lf 6510338135)) (node (lf 3293473) (lf 7453277314084833198088) (lf 3293473) (lf 3293473))) (node (node (lf 11476967587) (lf 100066832859176) (lf 11476967587) (lf 11476967587)) (node (lf 4362592305) (lf 8633913996089433210934) (lf 4362592305) (lf 4362592305)) (node (lf 128108608413863) (lf 1130514566271811592) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 7969741119849947774998) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 864790088797028363) (lf 8781695123058330501190) (lf 13221666949)) (node (lf 10994520700901422022666) (lf 8633886968994110799916) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121509793849485) (lf 1008908577555562554) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 1130534359360454692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013723795) (lf 6862999529118679597084) (lf 12013723795) (lf 12013723795)) (node (lf 12953460905) (lf 1035922479141044268) (lf 12953460905) (lf 12953460905)) (node (lf 52232775720983) (lf 117661971955796) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640521278) (lf 6124949611188743929864) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12483526811) (lf 8486457122796149047324) (lf 12483526811) (lf 12483526811)) (node (lf 8120705065) (lf 918833286070501428) (lf 8120705065) (lf 8120705065)) (node (lf 53332690018337) (lf 1008923970986836054) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 8781623031379431981064) (lf 3178801) (lf 3178801))) (node (node (lf 99517413531813) (lf 8486340035802906968104) (lf 99517413531813) (lf 99517413531813)) (node (lf 6644359235) (lf 117659958689846) (lf 6644359235) (lf 6644359235)) (node (lf 66528037642343) (lf 1130507969470382092) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457381) (lf 8560262112390119358490) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 1053944574500093959) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 12885721152) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1130517867088445482) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 9150666019036560490540) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 819290) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 6051225685288554807304) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084556) (lf 8855473069064303984668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078634) (lf 963869283015376948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913040483) (lf 1053968763756265562) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 10847144912192706764806) (lf 117659019165736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747289283) (lf 8634040096878999814198) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355080093864) (lf 1130517865612050452) (lf 136355080093864) (lf 136355080093864)) (node (lf 3244399) (lf 8560262117887677497380) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 8191291210914331230250) (lf 548883)) (node (lf 57727112241161) (lf 1035920280117788712) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081294923) (lf 7896071256936496496698) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 1130496975293464602) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 6346436651858344083484) (lf 253969) (lf 253969)) (node (lf 1450151) (lf 8633941012189639344172) (lf 1450151) (lf 1450151)) (node (lf 1728595) (lf 8634040102376557953088) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 1130531062570352702) (lf 974903) (lf 974903))) (node (node (lf 10134659209) (lf 9150422815860589019164) (lf 10134659209) (lf 10134659209)) (node (lf 3691405351) (lf 8264979113515059462196) (lf 3691405351) (lf 3691405351)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7453232278088559411208) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 7527082322370501181480) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592287) (lf 8855473082258443518004) (lf 4362592287) (lf 4362592287)) (node (lf 57731273252903) (lf 9150666053121420951658) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8560262104693537964044) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 8560262132181328658494) (lf 2483134469)) (node (lf 97318121808009) (lf 9150666016837537234984) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921925) (lf 131953878499386) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436268774) (lf 1130512368859136032) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 954857685043019820) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 9150620994035402981440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437720) (lf 1130525566220091472) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 32437673631771) (lf 123155772080156) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107986125593821334) (lf 112162266251316) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087639) (lf 1008922871206723668) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 8560081958509419560968) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 8264961092519480180776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 532513) (lf 7527136373262611120182) (lf 532513) (lf 532513)) (node (lf 131407143297191) (lf 1130525561388253192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 8781442895090918227990) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 918833285130780683) (lf 8781623070961850581072) (lf 188423)) (node (lf 11611234467) (lf 7084369473998944649260) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 1008908577824047162) (lf 130306155323533) (lf 130306155323533)) (node (lf 1085498367650955440) (lf 1130511269750145062) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 7822230220953321111580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 1008900881242652716) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 126458065109076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 6272559592575707807752) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 963856088875843612) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058061565992) (lf 8855355988668131672116) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1585320401457315872) (lf 9150593984532266614870) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309873) (lf 5534689831825006821388) (lf 3309873) (lf 3309873))) (node (node (lf 6641602578041397330052) (lf 7527136365566029725736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 1103500665357533196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424615) (lf 8560172043696106668064) (lf 3424615) (lf 3424615)))) (node (node (node (lf 24740152582149) (lf 1008911876090232843) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 1130534359763107882) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626117) (lf 819740900799725596) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 7527091336166825705524) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 16643981402) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 7305604282303086018568) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 6715389554328785485864) (lf 2214846487) (lf 2214846487)) (node (lf 9224227823600260169882) (lf 9150548929844295155764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 1117024657037197402) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 5903633720499123699724) (lf 3227973) (lf 3227973))) (node (node (lf 12282306727) (lf 126455112319016) (lf 12282306727) (lf 12282306727)) (node (lf 116561454579844) (lf 1053942375477100598) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 1130491477466808342) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 8560054953404329705510) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 7969930285327948841008) (lf 1335429)) (node (lf 2751766537) (lf 1008898682219397160) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 8486367067296275890234) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 1130512368456482842) (lf 7584211051) (lf 7584211051))) (node (node (lf 253959) (lf 7084306414808068325404) (lf 253959) (lf 253959)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 6107619411) (lf 105559827890240) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1130517868833275972) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 7896071240443822080028) (lf 14563860617) (lf 14563860617)) (node (lf 3691307031) (lf 9150422829054728552500) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 1080976068271964236) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 8560036922513145774088) (lf 3244315) (lf 3244315))) (node (node (lf 15101075617) (lf 8264952085320225423400) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 9150666023434607001652) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214782563847118798886) (lf 1130488177992351752) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7453277320681902964756) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 774711497837576199) (lf 8191327254005001420868) (lf 9463472261)) (node (lf 792726454291169416) (lf 98967589650476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495239061920104460) (lf 7896161328929044070458) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856716849) (lf 1130534359092019232) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 774704903854850076) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661736) (lf 9150539918246993887276) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002018649834406084) (lf 117661435084876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056379) (lf 1130531064315183192) (lf 2056379) (lf 2056379))) (node (node (lf 85231410240267290920763402) (lf 131951865233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421737) (lf 123157382692916) (lf 3691421737) (lf 3691421737)) (node (lf 105784551419033653416149022) (lf 1053958868151599188) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 7305793433487435923464) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 9150404808059149271080) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953567408) (lf 8265006136212335362102) (lf 12953567408) (lf 12953567408)) (node (lf 8781695141208057757862) (lf 1130484879725854732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3318163) (lf 6125057707475405668378) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 1080962874132037643) (lf 8781695132953935151192) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 7896026213243641315372) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 8855473085556978401338) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 1130525563401519142) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 810733701544968220) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 1035922479141126188) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 14362034262) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 5903633718300100444168) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 1008892085149630492) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341811) (lf 8265096207105371308084) (lf 4228341811) (lf 4228341811)) (node (lf 123710025179297) (lf 9150639020528540401750) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227961) (lf 6124985642184786214924) (lf 3227961) (lf 3227961))) (node (node (lf 810742502000967812) (lf 8265006128515753967656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161633475) (lf 918834385582129206) (lf 14161633475) (lf 14161633475)) (node (lf 13282196226605860044840) (lf 1130485979774369812) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309929) (lf 7674593222366639472676) (lf 3309929) (lf 3309929)))) (node (node (node (lf 81000834017446539126980612) (lf 15033171975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 8486340038001930223660) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 7896161332227578953792) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 1130514568956166192) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 9150404801462079504412) (lf 1237015) (lf 1237015)) (node (lf 3557187605) (lf 8264961099116549947444) (lf 3557187605) (lf 3557187605)) (node (lf 123709622509781) (lf 131956428636256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 8781343808202534502408) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 7822194198753371848744) (lf 4228112411) (lf 4228112411)) (node (lf 483357) (lf 1053941275965472820) (lf 483357) (lf 483357)) (node (lf 15504007363) (lf 9150621011627589025888) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 6125039685380314759180) (lf 3227975) (lf 3227975))) (node (node (lf 15503646887) (lf 8265060171711282511912) (lf 15503646887) (lf 15503646887)) (node (lf 12027664488512300269574) (lf 8634085132875273601078) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630363545428901930) (lf 1130500273559961622) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 8560226090190170095654) (lf 548869)) (node (lf 22542605918217) (lf 9150539916047970631720) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023044291) (lf 9150620988537844842550) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224435015574619766954) (lf 1130522263792844822) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 94568470126724) (lf 112156897542151) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 8634031095177303195712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 7896044218846057807900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 9150404814656219037748) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 16643981412) (lf 15101272277) (lf 15101272277)) (node (lf 3260687) (lf 8191093033839028895752) (lf 3260687) (lf 3260687))) (node (node (lf 86441664369572614550798358) (lf 8633850937998068514856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 434205) (lf 8855446060660679245876) (lf 434205) (lf 434205)) (node (lf 1603338648727339076) (lf 1117019159478976612) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 8191102043237306908684) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106663500726404) (lf 3473791) (lf 8781695110963702595632) (lf 106663500726404)) (node (lf 7046766601) (lf 1035920280117870632) (lf 7046766601) (lf 7046766601)) (node (lf 128656552321218) (lf 116560715481146) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076833871) (lf 1130531060154433562) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 8633832917002489233436) (lf 3288473613) (lf 3288473613)) (node (lf 1071961176731369638) (lf 126455380754476) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14430134467) (lf 8634085138372831739968) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 1130525565549002822) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970997764232) (lf 8633941003393546321948) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 864790090541957172) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 9150639015030982262860) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8560054936911655288840) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 9150395800859894513704) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 8264979114614571089974) (lf 1581121) (lf 1581121)) (node (lf 135805726957799) (lf 1130500272620437512) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 8560289130689348747284) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074117765) (lf 864785690750451719) (lf 8560262136579375169606) (lf 11074117765)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 8265105217603160948794) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192074449) (lf 1130512369127571492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403094675) (lf 8855211860285916020764) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 9150548925446248644652) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 128656551526476) (lf 1761367) (lf 1761367)) (node (lf 7449862207) (lf 5460866824533992112136) (lf 7449862207) (lf 7449862207))) (node (node (lf 102814874558611) (lf 7896161312436369653788) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362510377) (lf 136351522422836) (lf 4362510377) (lf 4362510377)) (node (lf 1827030) (lf 117654455795798) (lf 1827030) (lf 1827030)) (node (lf 3260715) (lf 7969930263337716285448) (lf 3260715) (lf 3260715))) (node (node (lf 95119098552483) (lf 837761895707918376) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 1130494775330652172) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 8191147086930162090010) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11342520453) (lf 864793387331960839) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 117660629778496) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1130511270018580522) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 6863008536317934354460) (lf 14295408787) (lf 14295408787)) (node (lf 12550840499) (lf 9150620983040286703660) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 131955757547606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 8191029983444245594120) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 1080949679992897564) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 9150539922645040398388) (lf 34638576115755) (lf 34638576115755)) (node (lf 1013431976714698912) (lf 1117015860944044122) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 7305577262904345001996) (lf 3244351) (lf 3244351))) (node (node (lf 10846928731713944436742) (lf 9150449844055423057960) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 55531042021381) (lf 9150539923744552026166) (lf 55531042021381) (lf 55531042021381)) (node (lf 136905372803241) (lf 1130500273425743892) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457387) (lf 8191147092427720228900) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 8781695105466144456742) (lf 286731)) (node (lf 57727649128487) (lf 8634040089182418419752) (lf 57727649128487) (lf 57727649128487)) (node (lf 15436792007) (lf 105565599039546) (lf 15436792007) (lf 15436792007)) (node (lf 15906726061) (lf 1130491477735243802) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828892453707908) (lf 131948912345099) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034097868) (lf 8265105220901695832128) (lf 15034097868) (lf 15034097868)) (node (lf 8121147447) (lf 1130517868430622782) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 8486340029205837201436) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566636692) (lf 7822257255745224917044) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909905995) (lf 131957099724906) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 7010510420318724866056) (lf 3227925) (lf 3227925))) (node (node (lf 10625612834976808796176) (lf 6862999535715749363752) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356244511) (lf 1080962874132430900) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 8855491124144743727206) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969849200743446724620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 774704900767711243) (lf 7969903271426765963326) (lf 2483101701)) (node (lf 97318121824393) (lf 8855473075661373751336) (lf 97318121824393) (lf 97318121824393)) (node (lf 128656552321218) (lf 12483067962) (lf 128656552321218) (lf 128656552321218)) (node (lf 16175194347) (lf 1130496975696117792) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957257) (lf 6715389547731715719196) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 8633995055385167888428) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522516036) (lf 1080969471202197568) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264484952) (lf 1130525565817438282) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118757994446984) (lf 116558702215196) (lf 118757994446984) (lf 118757994446984)) (node (lf 855784546461073558) (lf 8633941016587685855284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001951) (lf 8634040113371674230868) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178789) (lf 7674638242969750470664) (lf 3178789) (lf 3178789))) (node (node (lf 15235063971) (lf 7822239234749645635624) (lf 15235063971) (lf 15235063971)) (node (lf 4362592289) (lf 8855274924974350483510) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526599) (lf 1130517864806744072) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490135) (lf 6494019608349008805910) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 12080021511) (lf 8560262138778398425162) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 8855247897879028072492) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323589) (lf 1035930175722438714) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919587536) (lf 1130496976098770982) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 7084360458003596869660) (lf 14161207443) (lf 14161207443)) (node (lf 16174686377) (lf 1053936877918961708) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 14227816532) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014103650366) (lf 6493884492663606050824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 102265051635858) (lf 8634031075386093895708) (lf 102265051635858) (lf 102265051635858)) (node (lf 1405158271735988264) (lf 8265060178308352278580) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332689952801) (lf 8486511197877514797142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8560289124092278980616) (lf 3211569) (lf 3211569))) (node (node (lf 95119098552453) (lf 8633913988392851816488) (lf 95119098552453) (lf 95119098552453)) (node (lf 13356277955) (lf 12214550582) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 1130512367516958732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 6125057710773940551712) (lf 3506533) (lf 3506533)))) (node (node (node (lf 352267) (lf 12885426183) (lf 352267) (lf 352267)) (node (lf 3020251173) (lf 102266124582956) (lf 3020251173) (lf 3020251173)) (node (lf 6375989323) (lf 126456722931776) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1130522265135022122) (lf 2023635) (lf 2023635))) (node (node (lf 12147925125) (lf 7822239228152575868956) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 6863008549512073887796) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 15435874394) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 6125012661583527231496) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 9150638988642703196188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998078618) (lf 8486466143189543338036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181475939) (lf 1080990361923141722) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192639614982) (lf 11275026472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 9150548930943806783542) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117024664621465768) (lf 1130525562193559572) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3285391) (lf 8560289139485441769508) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 8560262121186212380714) (lf 548899)) (node (lf 3288670245) (lf 1053934678895706152) (lf 3288670245) (lf 3288670245)) (node (lf 58829979623499) (lf 864793389076840506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080994218401956012) (lf 1130500273828397082) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 647185) (lf 6641584557038233780252) (lf 647185) (lf 647185)) (node (lf 1564849) (lf 8855301941074556616748) (lf 1564849) (lf 1564849)) (node (lf 5839167571) (lf 8855401031261475225664) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 1130534361105285182) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563860629) (lf 105563585773596) (lf 14563860629) (lf 14563860629)) (node (lf 3691405335) (lf 837768493448773684) (lf 3691405335) (lf 3691405335)) (node (lf 1558295504352788506) (lf 9150548943038434689100) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 7674593206973476683784) (lf 3277079) (lf 3277079))) (node (node (lf 12953329821) (lf 7822230227550390878248) (lf 12953329821) (lf 12953329821)) (node (lf 4228341815) (lf 9150620987438333214772) (lf 4228341815) (lf 4228341815)) (node (lf 61029808365639) (lf 1130480481410842632) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 8560289126291302236172) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 954848888546885639) (lf 8781623061066245931070) (lf 4630618117)) (node (lf 128104984289445) (lf 6715425585324827770924) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388921869) (lf 136351925076026) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 1130514567882424352) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 8265096202707324796972) (lf 62125695639569) (lf 62125695639569)) (node (lf 1531272257522401300) (lf 8855491103254022799424) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521933528) (lf 1130534362313244752) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50029725442067) (lf 10469802012) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107989974220062870) (lf 116560312827956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6376087631) (lf 1117009263874228308) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 8781442887394336833544) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 819747497869492264) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 7822284278442500816950) (lf 4362477601) (lf 4362477601)) (node (lf 135805189808295) (lf 1130531058946473992) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 7969849206241004863510) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 1053941275965161479) (lf 8560289163674697580624) (lf 319495)) (node (lf 12550774955) (lf 100067101294636) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 8634085135074296856634) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085497268139327664) (lf 1130512369261789222) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 7896017197248293535772) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 8486511174787770613804) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 128657088397396) (lf 122610110881991) (lf 122610110881991)) (node (lf 3219847) (lf 6493920521460625080328) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 8486466129995403804700) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058732671016) (lf 9150503893848021368884) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1585320401054597152) (lf 1035945568885309526) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326257) (lf 5682263784414951669772) (lf 3326257) (lf 3326257))) (node (node (lf 810742502202319010) (lf 7822284270745919422504) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13624729795) (lf 128655075131446) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 1130522263121756172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457383) (lf 8560262115688654241824) (lf 3457383) (lf 3457383)))) (node (node (node (lf 42334217805837) (lf 1053947873035026439) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702989) (lf 837764094731173932) (lf 3288702989) (lf 3288702989)) (node (lf 7449862223) (lf 7896125303430559924288) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 15033204832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 7674539163777948139528) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 6862963506918730334248) (lf 4228128799) (lf 4228128799)) (node (lf 532539) (lf 1008905279020679220) (lf 532539) (lf 532539)) (node (lf 6913024067) (lf 1080987063388242016) (lf 6913024067) (lf 6913024067)) (node (lf 3293509) (lf 8191029985643268849676) (lf 3293509) (lf 3293509))) (node (node (lf 15503532199) (lf 128654135607336) (lf 15503532199) (lf 15503532199)) (node (lf 116561924366468) (lf 1080963973643976758) (lf 116561924366468) (lf 116561924366468)) (node (lf 58830516477995) (lf 1130493676490096662) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 7453277330577507614758) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8191327243009885143088) (lf 1597573)) (node (lf 7046766629) (lf 8486511172588747358248) (lf 7046766629) (lf 7046766629)) (node (lf 99740291179273090748661770) (lf 8633941019886220738618) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1130514567479771162) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 92369446043676) (lf 647199) (lf 647199)) (node (lf 1958059) (lf 117659287601196) (lf 1958059) (lf 1958059)) (node (lf 5839151123) (lf 1035933474257322048) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 1130525565414785092) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805747849) (lf 864776896402423836) (lf 10805747849) (lf 10805747849)) (node (lf 7986405415) (lf 105565196386356) (lf 7986405415) (lf 7986405415)) (node (lf 14832804045) (lf 1117004865827799116) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 123158188531868) (lf 810740298614734888) (lf 123158188531868) (lf 123158188531868)) (node (lf 12953575611) (lf 7084387493895012302902) (lf 12953575611) (lf 12953575611)) (node (lf 108203214755541699262988326) (lf 1130491476527284232) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 8781442893991406600212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 774711497837576203) (lf 8560262135479863541828) (lf 10000343173)) (node (lf 1044931881915957412) (lf 7527082324569524437036) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1495237412451287052) (lf 8265096210403906191418) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129454063665) (lf 1130494776941264932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570224147) (lf 8264916049926136627228) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914660876304) (lf 963864884297777196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406036) (lf 13690945612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 1130534362850115672) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 12080414772) (lf 8120623157) (lf 8120623157)) (node (lf 15034212566) (lf 1080980466318475348) (lf 15034212566) (lf 15034212566)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247))) (node (node (lf 55528894308389) (lf 7084387486198430908456) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953567392) (lf 864791190724673590) (lf 12953567392) (lf 12953567392)) (node (lf 9076843046387410583718) (lf 1130485979237498892) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 6272640667264605274138) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188959098322862084) (lf 837769590141796359) (lf 8781695136252470034526) (lf 1188959098322862084)) (node (lf 129205167038635) (lf 819749696221659180) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 8855491099955487916090) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1666396739890462770) (lf 1130531060959739942) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182836931262867980292) (lf 8486313007608072929308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 1053936877919043628) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 123159664394326) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 6051207670890045292552) (lf 3293443) (lf 3293443))) (node (node (lf 2214830101) (lf 8486511165991677591580) (lf 2214830101) (lf 2214830101)) (node (lf 4228341803) (lf 954862083760619572) (lf 4228341803) (lf 4228341803)) (node (lf 123710025113761) (lf 9150666042126304673878) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277113) (lf 6272559594774731063308) (lf 3277113) (lf 3277113))) (node (node (lf 810742502202318980) (lf 864783494143279144) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860028456) (lf 1130488178797658132) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342697) (lf 8191102056431446442020) (lf 3342697) (lf 3342697)))) (node (node (node (lf 95118293049477) (lf 15033171979) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 8633913990591875072044) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 954868680159297600) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056518695862450) (lf 1130517867491098672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856606773254) (lf 7084387479601361141788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434213) (lf 819754094939258932) (lf 434213) (lf 434213)) (node (lf 14564384981) (lf 136354475212896) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 6125039683181291503624) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 774711500924616744) (lf 6375596059) (lf 6375596059)) (node (lf 532533) (lf 1080962874132348980) (lf 532533) (lf 532533)) (node (lf 15504007331) (lf 8855491120846208843872) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 6125057699778824273932) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981128999074) (lf 7896161319033439420456) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12027736546106338197510) (lf 9150593966940080570422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630361895557480490) (lf 1130507970141470742) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506545) (lf 8781442903887011250214) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p41998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c36b871b027a04fc12485111d66348c75584f109a225640cc852b1aa144f618e82a11cc144ce1e4813f083a1c7c3f7878aa25f02c489b50e79c7a439c14e8e75225244bc1958e61034e0c4471e90f5226644e489dc2971d0d44e602b820b076e079c0c7873510321c9289bc18f226b02848768724a26744bc71e86c1014a02ac6ed8db9007a43fc0439131822a05aa897d1290cee19ac884512d807a01a2873c1532256439c714512b8d7a0532894c6bd22060e92893c6d30dda0172892c0ff2247079c890c7170fde1cea883c0ff00ba1c44874c8190dd91c9e0c780df0e4e212640d870c813b027415082971cc2082c743409d813a0a7473a806f0d7a1aec8838849159e29dc12590e9074a2a3418882a1052e398474381e70e721b643829121076e38f4891810d157d448e42484c70a8e3b0c871911f0141448687486bd224143a61d3829d1cea441c424809d00de448c14b8e8721d643a475b8e3d20fe3b0c871911f21e1448e706910705420e84730831d14bd441e14e91071ce9448615090d90749446e4108800a21f02c48785107a20e0e9c04e806f221e3b0c15082971cc23a1c02b911aa22702cc75b510f80de441c1d3910f013a444a88fc0ad023236e2889d0e30d760a8414b90ff1cc23a1c714805721e2144487580a722263aca88ec4490859441e887809d154a1af435d838b074a0c441958297053a398487f8e871cea015c0d381e71c5201bc39a87370e721b4c36b86d90e9a1d0c382824f0ade441c76190e30a22028475980b5014e444e2168eb70892376a883ce6100ae19cc33585270a8e138475585c322260edc8838e3d014241fc05a8eb6a227015c54990eb057a1a442ca90b0a21f0274706910f1d86447414e85471cea131c88986eb816e02f4375511da21e3b0c7068055013a0e9c14b829d1d0e39d4037911ba1d243ac71e9119a0fe3ada88ac05501fd443e7068055013a1af48718535221e01c42888e2902a20a7405b8e7522260e9c88a5117860600e40e251158d7a053404e82971d0e43a48788e3d014e058c6ed511380aa1af41d283110542041c7308719034e079c888c6e10e79443e29a85270d7a1aec33a866b1d66348c14e84f11cea29d41b28e29221b0544885c023086144261508334a20f438c20c86cf0bf2441641187e3903a1f8a881c2970785440639e80a10dc21c2287fc6bd21e543f60cc854283bf41fc761409d813a43d471e90fd1c5205ec7068aa50226080433b866321fe0c2c0ebc1d7003a077a87fc6bd0cee198c726830d037e291409d8a38a1fb43d471e8099012a2a9435e814d02a205840a981630036008405b8df11bb600cc03c86fd0db21c3c04e820103b239340df80dea1eb1af40b9817521e943ee0d381e6a1f343dc2a18ec2813b027435e82a1052e0a7487b8e611d0e39d476181a70a8e150c26390f9074a0c440f3873b0dba1c5c87d8e2902a202dc06581031c1943ee0bd810d1c1943e604c8095074e43e415d8e290e9a05cc3698e3d0e82066c126813b026a22f287cc6bd029a05440cd80cb1c7a05d470650f78d7a060c0bf90f59c1a38a4879c0cb02a143c615d90ef81421d34876c8190e0143ae35d80b505761d3436987010142119423387faa1d31af405882bb0e9a1d4c36986dd0e021cac05090e31d86150c2a4819302a6439c0a68e28a1cf054c0aa81571be2376c872c045010d438e35d847308de1fee7558d231d651b9e37387faa1c31a24365906fa0de1aba86fc6730cd607e42dd50dd808601a2375d0db1c511b9640f88250dd61b943fa87d50c86082c2ce50db8d7a054286cc6770cd60cd20d9c19d078506c60d881b30cfd435e28490ba8dd31ba440b50cf85b2433a86ac10d0669434e34486cca1a303ac866c6852199433e0c483c2a19b0b9418550cb8d4242ea861d0c30aa9432634a86cca18f03ac862c68105ce0c2a861c7a1103a1efa860c683094213fc29080ed097d42fe34182e701e60c2a85ec69f0a0a42ee34086b4900b201432f47a390261e8a85cc6810bc21a7435950b78f3e1ec641087b0a16b1ec4410880c8f5320843d450b38ce6199483d50b18d921904857c81f10421fd2856c5531023204440987c09a530dbc14e837289bb138426e80d49a4b0f5c2144d2387ae10c268fc6850611346e68d8d1f0b8e17446924d1f9a5217246914d1b9a3e34742e68d1aa1570afc854c735214f20643a643738d7a0dca852c4e10a7d1d8e40c8762a1471fbc38b45ab8b4616ac33f50a185ce0c2284fc64f0532195a84ec66d0cf213aa84dc69d0d6d42662328486a12f41fc84150958a36118a849c6150d891ae634086b8a123157c249508f8be217ac34e86b4a11b08d4034508b847201a2844c3fd0906421e3bc908590321e52277c0e50396009a274c4ef0cde13a22b0c5610d8915662ac86c4a10736b42888db4a0fb0f4483e5081879e102a83fc55f0a8541f622184288ccf185433a866720f7148c3625079901e1f2640e87c8a0ef19d4333861520eb146c3625073882e145a838c0c901a605aa837c80d1aa7208440f4d3b81a6052a698cd311a7613dc6a94d3189f213ec698492992520ddc1c18912925324a41be8c20a0db0e0c1c48a96a0d724a41c088c6a0d3128c2528026a0cf14a424e8512a0cb319c27c8c6aa0c72f34830c4f917a126ee1a1834d1375) (ReplayFast.packedGroup 6 0x1e1c8bc8e830a22108c1e2840aa2eb43fc70b917f00ae1ce439e86d90dc21c143c080a1230205fc7188e8320fe45d473f518b8b320ffa8c4c06f22ed461e6fe917f00ae080405087050db21ce418e918580ae43ec8bbc29d1cc543668c0913d155f45147184a65812645fc1508e5100ae080435e8dcb053a01ac73190d9074a299455780a1230238c48bb8dfd227a060c8958e832307066c2a15177834e015c87f917b1c2e39ec0bf85991d0607a483f91771cfd46060b981751c2e43fc6fe517ba1fe385c0bf8e8322f313842a34aaf834e01ac02b82010d761c0438187050da61b5c36c86ed0e861ce40f485930b323a1473d8d231cfa17d412782711c8608e46d3802b00b9299686c86bd074a050c14e8e631b960a8472880930d7e1aec3358663014a02a40518e311cfe369c8bc8a6504721acc3288e85024a164c74086ad1b2218746c94a659b96390c1388aaf1cf61664532831d1cf304646fe4aaf9b961b0435f86bb1a46420473e8e7908c217d421c8aaea2f319cc33585bb0bc6067424950d98542024c8bc8e7f1ca20a7473181a70402015c18881e70e721b643828dcb00d645fc33b866b21b202840528e3122f60cd28bfc6bb08e211d48bece7d1a4639ea8bdcdcb00d641fc74184770142028c08c8da6a1b3436487f8e1702fe05cc741907f1c6145e6728829d1cc6069c10080570622079c39c86d90e0a372c03580a908d6028486c90ff1c2e05fc74191778e7a1b843c0917588d6015c2a384c709c239ec2cc840295cb1aec572862515d145ce02a802b014643b2004c06f04da029c00451719a463a9a8a8c05522a145be05b80bd21b638528b6ce1d1a46387a8b5c055015a088405087010e0a1b4c36c86ed0e2a45a602e800301fd422e020908a85830b040505167808201a28b2c0790576458e37d916190361d3a8afc197225545768aa80a0a2a34544050515b90161c528acc0b1076e43c28abc3b71c69455638a915390161c128a8c707229f428c07f42c18e120b043aac6e10ea945361108d9ca297452c71281831be5452e0bd817f1c11451e00383fe80131aec15d90f10e9a002402a80590da637ec70087411a46093c2fa8e02a28701b40378e14a27f02d40568daea27b385c0bd8dfca27738540bd8dfaa24b059c87250f980aa0c0c1a780ff21ea1d6287bc787083d43d640c8710a1db0174875c0a121d343b4376471f8fde1c7a854c197010d42260cb83c2930b1aec4c3862513091bae85482ba812744ec37580930d7e0aa414e828a9d7f015c35e80a121e21c141d386d9074a1ce418881e68dd70a843758db91cc23afc71e90f722513afe844809305023a1c3758db9015a09fc73a8e61034e015c87a806f04ce1af475f83a5074e067487c81de9d7f398402b86770cd60c4419a81e7227e43a439a41dfa1d643c475b90e303bd1bae844809304fe39d473081a721ea3afc0a9912b1c5244f402b81191c1a1bac18e817b224944f675f8153225638a433b866b1c7a44a40aa8335022a37c287ad08901260a0474390f50416398287ad08901260a047438221227a36e275fd08901260a047438ebf1b72088484490f51c7a4514714914306223afc6dc8053012609fc73a91470da61c4439a90fb1cc20cac70686eb229305ec07f5147a286422404982811d0e3afc6dc80ad21ea38f433b866b0dda44fc884514582c644aa8a1d08901260a047438ebf1b7202b402990f51c7a09fc73a82670d7a0e941d382a11cc208840d382bb0e9a1d4436986d90e6a1bc40f3831d227e38328a0c02d00b944fe029811300ba00b46f84ebfa1ea38f435e86750cd644f4730913f074a04640cb8125033a383475f8543063a3b0c27584cd11e144fe87a8e3d227a19dc3358119066944f68449133808e447e1158068a1eb422404982811d0e09fc73a90f501620a8473081a7223e0c4489c511f831244a287bd08901260a04743820d04fe39d40d380570162099c87b5119876e0aea87bc3b706220aec85481e6a1cf206439a508981261c4e14b81438d7e027614e828c81270a7473a90e7052e3a1c04e826d1bb609a47268047010e058c7148153013a0a7473a90e7052e3a1c1368ddb04d23934023808702ce37c4045806f0176024c0a18e0d00aa05ec89e80ff0e261c5436b86d90e361c1409f80a10896438c7598ec308ca44620a1c093013a0a7473a90e7052e3a1c1368ddb04d239340238087011610cc037814308963acc2888ec320fe3adc2a384c721121384755508988ca0f2c02c83fd0ef21b4c3768795090a0abc31f80651d8a422c6dc444b88661aec691844b08923aac7508eb700b2119c1e38d511d86150c2a38549098e4222852c8190ef13546233805902fe028438087050da61b643ca877d090614a41fe41439d0e09b46ed81671be202ec03786bb02863acc69184491d563adc02c846721fa3b0c0bf813f0f17028438d86dd90361c0a0a1ce8704da376c0b38df1017610cc03786bf0d76354475b865308ca447c87b8ec3214a1e2c36e871f028609246b8819705623282852c06f083a0f2c75581992149447e09f871b0e3e1b5c36e87030f160284005841c9aa310cc83f84511d863a84871817f2265024e87382971d0e02d475b907f1d86024c706911f1d0d024e29380950126439c04e829d1cea01bc35d86750cd603f4375913d01fe)) (q (ReplayFast.packedGroup 6 0x2df453e834921e129f635d82b919420cfc1d08bf4912301bc8bc86bb1a4643fc70f8e591d5e05fc0d384771d7e02c40568e37023236b20c5c06f22f21aec69190ff0402099c134826d031618dc31e82b10566224470f8e591d5e05fc02b8a6508ee44024b6d1530e71224610086bb08e217d44488a7d00ae25b44464a7d840211c42fa889100de1aec8ce8a7d0db21ce45328e5b1c2638fc2888047092632840438ae583360f0a53ec6bb0e0a02840bf853302f214e47088d651c1e3284023819b010d22460378dd91c96397475a804700ae022c532843308a21cdc74f86d7079243da0c5d17921fe08040c584710bea18ac3f686d90e72224472e889380ae2992448c2010d7e1aec44986510bc6224453e8d6c91271aec4498d7114fb29944b6c5111c25062e136826904ce01bc8bc86bb1a46374472c8e491d5e015c532804708ee1cdc39c86d70db21c6c38287ed0c56092435d8d2321fe387c043917902a63abc23b817f014204f405880bb1c6e44946f5413585421af4339866b0b8604d40c5896d049230c24b6c6bb1a11092e134826700de461410086bb0c7a46c415882b3049232cc6b6824b0c4644744b680a1027614e4712907f078525b603791850e061c1436b86d90f0e1ce45328e571cb238fc1e5841f008e4602125c06f230a396c7528e2114ca11d48d487388317062c09a806f0542461433586730b8643fc049809104021afc1258e13034e299439a87370da61b5c3a68743049e17d470f911d0ca6388405a863d2329092e35f81350496062c03782a1230a19ac33985c3012602441008a7d0ca62b948bd896d0c7a396c0d38a650e6e1b5c3a1861d049d25b635d896d010a10b28bdc06f0d7a3ab48d58e59016a18f40d38ebf1ade04ec62e4a7d826a092c0c5806f0542461433586730b8643fc0498091040244748d58a7d15ca39640d38a650e6e1b5c3a1824f0c3a25b489888c295cb1aec2fa8d0894fb1afc123828b04021af435d86370ca208e446185f518b618ac3f586d30e9a0ddc15e48c39cb236b453280ad2155092e0c5813500de0a8433586730b8643fc048820101261afc35e86bb159a29f45718ae5049617d43148653223a396470f813b02723afc46180b1015a44c484b8e36831704d403782a1230a19ac33985c321fe024c04882010d821afc35e86bb028645ec0b691a3237209b40538acd14fa2b8c57288c30496194c09c91ad1c26383c56b818b1d7d46e60378dc71b82370c53280b102e644028d6c6bd0d762b3453e8ae315ca230c2fa848b027210b470f51a38d7611ac23b84752356373c7528ea7085a09b42a1848b15c945ee0488093234645ec235847708ea3a9483f8ea6a34702b405381191b2d45ee0a18135054219ac33985c321fe02441008093234645ea572c6bb15c6187457251a3a30a43fc83f919d04da2a9a8cec06f1b8e37046ec91a314c904d61509185012602441008135053a393c7348da508ea02b48ce91ad1b9146de050807b236b1c0440c86f8a33b467409ac29d0542461433586730b8643fc049809104021afc8a18e4f1c2a39a423a9131026a25b43288239051639040d181e90e6a1b4c3a691b31b92029c13a82bea36700f4043413584021afc35d863b1ce608e41458e41034607a439c86d90e0a46c409a861d12d504d609a813901420acc56651b18d7a1aec30e8c5a92db1af46b78c5d027225b2898c6c1023244c28d7c6c1007a00fc0b751ad8056451c03081e90dda005c369877907fd46ae23884751d4546a636c813b233d469e3c180a10dc61c2a8a3c7350e7a1b4c37086ed0f02451a8cec2a1053a461433586730b8643fc04980910402393c7348da508ea02b48ce911d1cd60f2c1ff87790f021b4c37086ed0e7a4696030800503d1468e39c817f23431b648cfc7050141467635f8653227e1af48a18e151cd239b46d284750c7a35bc62e813b2337028438087050da61b64376877d228f451c0305199878e02841ff8705232f202c3be4e6f9ce61ab4737518d8e7a1ef43c0517b80de461433586730b861afc329917b231a299439a87390da61b643a68705232a18f47528e211d6a11d40bf80a0a32b1af435d8d8f18ba092415f518d80de1af435d8e5b1c263974235863d02fe363c62e80a104921c243aa82bea30b015c02c8e56a2f701bc35e86bb22f611ac31e8d8f1ade317412482bf0e9a1b4c38087350142299409d8e12a2f7396c7528a6508ea1cf4370878108064366263854694cb069c0f4409184020a840498e5114ca4364048917b053a398c8c691851cfe02cc08c8e30a30f0f2c1ff5185807a069c87f8e17230a1cdc39e86d70dc2461c3c08e83232745fc02b911d1cfa151c8bc84c7232339ec2cc918f879610128c2d18506220464894518d9ca20a7473181a721fe385c048805704021aec6d380ab015e38c473f907f047a3a0c02391870dae1cdc0f485991cf6348c73e85f5231314446785187a2fe1d0c3c3911d1cfa17d4288824f0842099c8c0c4330115447635d911ca29f453c39d517b85423944532829d1cc6069c6fe90d9012a015c1009175063a45140f38e170e7602f48a751758d7a19dc335833507860e9286cca65054239440499189053a398c8ba90d9230d45d60d3917f00ae080435d90ff1c2e45d40f4858f0b3239ec691917b1cfa02842fa87030dae) (q (ReplayFast.packedGroup 6 0x92c19a83a4912316646c7424b826a092c448829d1bf522461258d89026a0a8404986bb0ce619ac36b8d230b86224414e8e4e91231aec69186770cd60cd414e91c31cd11b5e14e8e6a8497362409a809104020a8403791750496380c72c8055034e0c7487d87370dae1d0c127826704d209b472490a91ba1092e150813522ea19ac123806f074e3624049809104021aec3398d230862170c01190db1c16092c6fc88911cae454c11c847522e6368a125c66b0ce61aec69185c30cee0cd412382010d7e092c3298479223a41fc8a5919d238a46fc75384770011471635d91c38b32300e18e8c02a33b091c7008dbf08ea0022125c2010d76467470085991b1e3594125826d1b7d46763358677066a0c748c14e0b8cd619dc19a86bf0ca2460c8ce831d1c1546fe35d8d23085a373c2248ea4a33b1aec72c8e5f1a4618ec72b85911b1d462605880ad1b3d45be3a1913fa2c20afa705c6bf0d7619cc33586510b76382c31d85931b1d36266c4809308e204d4048820105421af433b866b066a45d41d283a7053a44fc6fd916f001236fc8c4826704d237dc854c047215146262fa8071040246746b2516f812604d41509175053a44fc6fd85f50d7a19ac33b8335074a024435d916f225645140cd81431b7e150c1368e090a722b3a8b7c095012604d41509175053a44fc6fd85f51b1211c4038809104021afc6f9914b20fe194c8b78e04a27f0a8409a9175053a1af43358677066a0e946c4809101261afc35d913f02f60c748af913b229617d483f86531c4218f4604516f8c7a462289fc2a1026a45d414e86bd0cd619dc19a83a5074e06246c48057012611c420980710122080435d831d22d646fc8b78da50bea002487d8bf51b2e1ce48a286d91b3a1c1484b913f014145be8ba829d0d7a19ac33b8335074a0e9c23882010d7e1aec11c828b2382047c8b785f50012299c6e2c2691b8945be8b78e4121f237928e0c197236546fe35f86730cd619442dd91830bea39cc8cac63b0b2630128c1c6bb181218846014d89812611c403881350122080415086bf0d7a1aec33b86730cd6198c6fc829d1c9e17d419a9175074a0e9c448915322e6368c11c86510b76397c359863b1b1e36542e48d88a2e7015405680a121e245cc38082671b8e1b4c89286ed2282378a8a9c17b0306384c72e91832255224672786bf0d7619dc331828b1c7e08f41848269149a0c0c08f8de2826b0a7409a46e39cb216647514135826a43fc04982a12286454c371878f112239643129194a2c7458c03e51bd90361bea8ddd0ef057d465615080912372024c35d8d231cae164472f8621232946e605a80a71cb644746e3519581260a8435d8d231cae11d48c2809104021afc8ca82bf0e9a1b4c8df8acf1ae2050c88e8652a32b1aec35f826d1b8e44743298d0e9123024c15090ff026a1b8c3c791532286024410086bd0d76015c2c991951a4645e44488eb11d5e099c134826d08ee05fc7248dd10472011c6d680ad01421c1436c873921f60c441d290a9225146560498599034e015c04882010d7a3a8c8ca91b9049e1d043a186d30dae1d3439b90fb06220e941d382bd057618f40538ea5223a373a8dcc6250125465604985990b263aa404882010d7e09a41368e471b9e08e488e86531d4a44fc235863d0c4a46260d380570d7a1aec6b88c5f237604ec36980a10e9a1c1416186d9074e1ce41d2831121f51e3e35d8e131c3e16646918e1c8dc7454c87f9143026a163c04882010542024c23885f52312384c02b85930b32389c70e919504ce09a41368e111b8208e40238d9d015a4204205808b1c360f142198031083e1e3c03086e30ded46560d38057232946260499153026a0244150838b237a43fc8a185f5231239748bc8e570b2e16448c28e5f0bea11c410086bf0d7a1aec8dc826b06ca46fc53f86d305160734310874d16320dfc15e51b98d7e1aec8dc81b704d20a2c56751898d7646228dfc7010e82093c12881a5027638fc0508239015a368a8dec09322a643fc8a18135012209ac8ce51bb8e021d04050813b04a546e635f86bb0c4235c432885e71ae635ac2c490d3235b354c3e351a99d4a45e475a51a39b9e45e46ec5097a12e367a8cec1a700ae17d48cac2010d7a093c3a087430da61b5c3a6873721f60c441d283a70c420af288dc5890cbe446c3e3517b86ca31428a9d0ff228604d4049809104020a8435e86bb1c9e385402b85991cd2348c8bc91531cd639c4238817f0a22028438087030e0a1b4c36b86d90e9a1e1c39c917b03ce460618883a5074e1884161517b8d7616647348d231cd611c400b86250845062e0238086826b43fc049809104020a8435d81351a4645e40c5829d1c9e39c470a8e6b08ee43de038915300ae45e473886bd02fe43dc05090f10e0a0e9c36c83a50e720c440f65153816202b471781191b4943de8bc8e710a2205fc038805721fe099c44680a1015a029c6d28dc91d7f44c48d9488d84ce01c402b87030e0a1b5c36c871b0f0e1ce40f48013002e04fc20e8153086601dc0468dc8831704d48bc90ff0126024410082a1031622442fa8d651c26223472e4d6580de015c0d38a65049e1cdc53ec81b0e85223604982a10402024409a818b112217d4238824700de1afc35d86730cd605fc288888d1ada2b3c2dd85e50bc60a2c0e68d731ae2) (ReplayFast.packedGroup 6 0x2c62901c6bb0d7a2eb419e913ea4031aec35e8bad06362fb2374c6e90f4d2fb635d86bd17da48045d64bed97da1aec900913f0cc619dc1bc8b030616471c15091d123ab0a5c70b4bed8d7648045f68bc30d7a475470c5201a40644fc33186770d7a481470c91dd240148161009129052e0a8490291d11c2d481614b86630cee471c86d91450616008400d814303a9480e33186770612480689f86630cd61aec1a2833d16fa2e6c35a85050a162dc45c2849d0a6a47b48ffc51523fb208c3d9c81d0f652fb65f6913e9817456c3a24bed8d7a0e9c1d286630cd61aec1a6834118162fd435a85050a162fb42a085351d2547ee38480a0a3cb386487f8dfe8f5f1ebc3e288288f4320743d0513f8d761af457189cf0cc619dc1be8379114e268c075830a95c74794571897f23f643fc8fe8dff23fe38cc0ba80551cee1b0435e8151029a008c0638171240639dc732806f01621aec2188e8d24020a8c7298d65034e163c12786350e8618dc89f52019cee399403792011d2d480e87f8dff02ea015435d91e3010a0a7c2168e971d1a01c4900c47122b147fe8fe91ff21fe37fc02a8e770d761af40a8814d228a008c06381531b9a37a403580a7006601e437d881b0e061d3c900829f08620afc74b8e8d0c7a11c474780a120fe060c74952018cc619dc33586bf0d760a3454a83330616299c19d8a4ca3ff39dc35e83a7078205440a69145018e054c6e68de900d6029c0199164a3fb43fc8ff91fd0cee19ac19951ff8cee19ac19991f9874e1aec35e91f8a3f725fc35d86bd1c3247ec8ff83a723f332dc8fc51ff92fe38648fd8ae323fb0ef48f450a78e82429c15d51e98d761af48f451fb92fe19dc33581f5066147de31e8c5ea3eb1aec35e8a7f07222a528f4ccb7183d2b8e8f2897f058e2b8a656c1f906612b8e6568e1923ea19dc33586bb07220e5c54a8a6705b22ba4198823103f2389c57185c715bd32de1cb86bb07222f0a656d0ff0d7a475433b866b066647d435d8cad05aa299c54a839123d237fa656c6770cd60ccc8fa86630d7647dc5e18cb7072e37fc18e8e5304621acc74a8cb90ba232b28fbc37723e947a633186770cd61aec18e833b0686394c1148231061247a28fac6bb0d7a0b1c53f51e592fe47941bd91f523ed47e61c98baca3ef386435d86bd23ee0b3460f51f78cc619dc33586bb0d7a0e4c5d68331045208c418486b316320d2463051f58cc619dc33586bb0d7a43fc1998bad23ea307c1c98dff06760d0c18e8b1918c2394c184822d0d6547d635e91d4a3cb0dec4bf91f504ce478c87f86770cd61aec35e83bd0666307c5d683931cee39941db826d23ca38ca8fac37b12fe1aec35e8e191c2e0ef41d68c1ea3e71afc2458652a3e3094c3a287431016206c39c874f21f629941c9858f23df0b0c31b8634a3db1a4c29686cca3d73a342388e96a3c71aec35e91e2a3d31acc5cd51e7859a0ef28f2d1451b99478e13291e18042436a8efc1a104c9477618591db818e05428ebc03100c147561df81970299472e87f8332a29709c41368e45046a39da4c4c6bd1311425e35e802b005a37346f48989818e05940a74985832e05c24bfc2a5052e002241fc4510115207e410881f21a51c36386881b0ddd20f614e82a90cc619dc339866b0d7e1aec35e91cb054a024c15091d512ee25fc4c3883f107a26148a5861d0c5216ec2e1898b1312348c32991d7212e47648e390ff066a25d419f830b12e5425e09d91bb015a02c484b51d99c2a17d470f51d78d7a25dc331867721160c241bc8972a3ab0a848e5820b042e088471f91671b45474e1058e58a3a3082c7095083a10636728e7c20b1cb914e609d85391c4947365698535158d472e15482a5001104d6239846f0269472610c8e3ea38f031c86d415da38e05746de81551b8105760ae81571bbd471e6f08e0f02b2370a8e2ce3702ea380a8e1ce2f02e605d470a90ff1bf51b7605086dd0e85450640c87409b8b45046e28dc8a38317c42dd518188ea11c423591bf225a374236cc6bb1cd6348c73446d380ae028438286d90e721c04369874d0d7a29948c090faa3731aec21691bf086600ac03d519d834e16640f7519580ae43ec0f685991cd145ce4058738a2a702b40538d96a2971aec339866b130a261c2dd85e10c3a26228a0c27504da3902854c7290de3202c3784d8980ae08348a046e18bea3962125c6bb08e211d409ace591a46395a048c0550142455408340098542024c1008091026a362412580091cb11b5e26384d10a8e3972004c6bb1a46395c23a8df900aa46e435e86770cd60cd48ba83a5074e0a748a98e4f001201bc6e380a1223a1c0472d86d30c7a0af63a682c28497092c09a80930122080415086bd0d7619dc339866b00ae0cd48ba83a5053a1b5c69184310b86008c1e290db057a38046fd84750b32299439e86e10f020ffa5f9c0b501410af635d8d23074e080435e831d057a39a470a859917e62eac09c819711ed0af602b86bd21f61cd4369874d1d5202d405391bf0b322eac30e824905791b5e150813522ea0a7435e866b0cee0cd41d283a700ae092c6c480930122080435f8e030dae0c740d381e70e6a1b4c3a68e0b1d5202b40538dad1ba208e414591c09d5318741614e0b8d7e19cc33586510b7646547584d8f8b261664754424b826a0a8435e86770cd6)))) (q (q (ReplayFast.packedGroup 6 0x485602986bb0c6a163c8d08e571cf6083496751a180a611cc8d09214a5a702b40518dcaa42b014c90a52778a2205fc0368053256a398c36c8e4f014600ac239820d21d93a6e14f82a30532014c7358e7d1cb202b40d3820d259e18c43238eb124ee3a8c8408e9b00621d0603086ed10321d04135824ca4ef02b4239859524ed4b3e0d386bb0c6a163c29b9100a5870a8c14c851102fe01b402986bb25864b3c691842d086210cc1e283d125a6163c31a863725ae396c73f8ea51d3a0834056847325b300c487652d782fe01b402980af08d24b56050870110321e5424252d382fe01b49698e5b1cfe3a9410680ad08e6466a969c17f00da014c05784691aa2395c73d81a725a3083488052cf80a61aec7568e7d1cb202bc23481a7041a4b3605091010e02163c40c86350e9a18dc13582bea5971af42958c2ca5930a5c73e52c79ba20a34962c26d24d94b0e288829f25861b628dbd1b7258a0a9474952c586d20a7c73851b7a58a46dc1529298a36f4b142888139027601b402986bb08e64b1c23c82a524e246dc74652c78a224b1436086bf0d764b1c216843108660f141e8846300e60a946a89270a58f0a9474652c586d24b1414f9296a58b0da42888139027601b402986bb08e64b0c23c829f1cd64ad48dbc42d014600ac21991b6a587144435d92c1085a10c421983c51aa20a7c7364d5180da02bc6a852c1853e39aa95fc4c702014af635d8cf0a5773b0c2688e0ca573376488e8eb4a56f376c88e8eb6a54f4a9c75952719d263a3c6e6851124e14ad67388dc91cda144488e8e6aa5673aac71a91ab08d6055c8df52b1800e017a957cdff1c064ab693d9288a49b1b1c92652aba5223992954c70b01414a9e3638eaea54b0da42fa838904a14a8e70485111c054a8676185110ff54a7e75586c71d4d4a7670684711c054a6e36c84711ce91fee35d87faa5331aec7458e931a46144474652978db2144473852958006017a949c4d1020148068a19293028a02f49005293a4560da49425291a50a39d2947c43308594a360298100a5171c4c8ecd1d91c514a262fa8422a50f1b1c75952858d8e39c2923d2471c354a0e2639281817a040293fc54f244d49f60ab8900a4f70da400a8017028a106c12952798d8e3a0a93bc2252337014c8cd52759a463aba8d5d1ab1d5611b475952738e020282938d11d1d1949be0298064a4db0ec41b48a6ca4d7055c13688b4a4d302848dd870110321d349228e6504d23912933d1431c2a069c880516d8d7611bc239916c9d0b3a142d48e7aa4cb1aec23784731d1a348c7455171a2e23aba8bdc5f522f5498e2fa8c50a20344040f4523b8d7611c423a923aa4c32074401c8030cbd497e05691068dff01e437f873ca4bb0e444d4523d872648f292dc6bd17760e5c60b525980a6081c017805ca4af0da41cd52558de21d42875d0eb00c9494e055820d220d494673a82791c99493e029805ea49b17d4757524b805600b46e389891bc5492602992478062017a09ac6bb026949161d882c2a4870c6c74652418636399291fc54f0911441e02991690f7a1cf40f38013000a441a8b4c0530dea1c648b4514fa29e43ea871c47721c525b64b681eca47b1af41c88ba4a47738dc6918e34a4731b1c73a52378fde1da291ac46f014148ce73b83231bf948c68fc8c1ea45f1c2412687498f7a1d22915d22b1c5109e60d68278a45b1df41fe522b86d239d23bac80b0ee91e0e3b68782a36b46d405052298e060282913c0a109124214380470d8e1a037a912c0bb0172384c87f8df8a447398c1b48e7684f31aec35e827904c94886854818ea43f014c051807900be487637886fca43702f407f51e186d209328a6c49d0a52145289fc06f04991c4e5f68961227e453487f86770cd645143898332a3bb436c0638170a27f477490d896121fe2fb489f86770cd60ccc14b82211c8547764b0913f0402198c33b86bd243a47848ee81d4a43b1af400d8150a437087489f52198d7e0a44149828ea4230de41bf8c1ea29b258402d90ff238e049a711c053015605d40c780ff22b61ca24b0d2111c2e25846ef913f1c46047c8a64e23a422385c4b08ddf17da44fc35d8e0f2432486c6ce8123022a47441e18df304460edc7138e231929486e89f92110442385a90cc10d1c2e19dc33591d105420cca90bc03f00d148563be83fea42719dc3358330a4230a5c5f686770cd60a5419846ff8f7a1bfa711ce23098e133c70e920b8b5a103a4b0c0d717da44fc36086bb24160d1c1a59211242605ac4b083c31972249c28480db190d258636080d7227e2fb4905834706964844909816b0606384435d92150a0a142c2a08e25031605744ad852b12c14856360816b0d7625bc0ae818b8502062a909c6770cd6049408d8d9d066608848ea521181ae1b04331866b0d7619d425f86b51a8632e406d896f241f065c0b5520b81ae19dc331830b241548360ce856aa4171aec5a152098cc619dc185520383120efa36fc7bd0dbd480670486c71c192fb69019201072e2fb2903c4f10236139a901cbed23f247a435d86bd17ea480c0cb819d029a2ff429585431c4943a605090e900bd480e9018beca40b006c01e8171029d44d689a8192a40747e48f4838b077d48065f691f923d20e2c90092051be6480c08983bea40b471c901c6bd0d76198c33b92030616) (q (ReplayFast.packedGroup 6 0x37ea1d5ce23085e4b3c14991a5085e05f4036805301421c14405871507564b7e0298e5722f237e4941d2830a8d0eae02980a10e0a202c38a870110321d341c586bb0d7a151c26392d722f24b6c10692df04ca099c1d582baa5bf1c14405873900a600940d081e925bb163c20552db80a648cc0828dfca5af1c0440c874d0dda1aec35e8e7b041a4ae41338265035a496472352b985760afc1d8863d1c6a41fc75251a580da05f402980a10e0a202c39c870110321bb41fc92b91cb21b8c73e820d23494ae6036805301421c14405877d07964ae2967c06d02fa014c050870510161df47358e4f25ae39a48bc92cf1bf54b5e02983cb0b32436686c84049c4710bc4e7838b0cee19ac35d86bd1cea3acc14d8e6125ae46ac232841922f23adc19c8e0d20fe47e405e83231c7a2eb409c8e22a5af39d414d8e6102fa01b402980a10e0a202c3be92cb1d5645e470692cf8a8e02f419184c701214b2e1e592c180a64ae686c83fca4a31c0440c86ed1cea0a6c730925924a1273e151817d0532273c74d9179053e393c7318dfb25630834952c323220d3a6e74d929788da4b024e7c17d00da014c050870510161df44e78e9b239f151c263817d00da45e414f8e4f0a7237ea74dc29f1cd1273e2a384c700a64b041e583fc8a7302f41918090885f19cc33586bb0d7a3a6c2178ec30a72348c75392a52562392c74989cf02760a5c74182a10012473c72e85c30b3227324e7cec3139e11d40368053034e0a5c2cc92972201392e958806d02fa0da472552b1814602bc95c4e4b9d861aec6918ea708ea014c05087010e0a206440586f90dda1df495892cb1d06392c8cd8eb5223a399c6ec519b8d7e1aec35e84790c7a194c74fc62518bd392e02980a10e0a202c3be870310361d0c8cd83ff0402086400b83c71c96093474f81ab009e099c0ec52cb8d76348c7618ea708ea014c050870110321bb4382880b0efa0a54958cec31d4e11d40298e5d0b324ac41ff52a59d3610bc76186bb0a72348c753847500da39c414d8e5d0b324b2c14e8e9302fa4a92965c42f1ce202b41498e82a54b0a6c72e86bb1a463a9c149919b252f083474145399d3610bc7618eaf0a7202b474182971d260a4c73885f506d21aec35e8c32a4e3397476186730cd61aec35e8ea7236f170c8d0c59918b514e674d842f1d863abc23891a11d260a7473885f50a72273e1508e5c8a733a6c2178ec3053a39c403681330d761af414b8e83001208343698539139d468674d842f1d8611c4036805302fa0284381881b0e361d0c8d0829b1ce217d41b492a504a6004c09e51a19d3610bc761847100da05f402980a10e06206c3a18e5d234239c42fa8369034e094a8d0c42f1cba3a6c761847100da05f402982931d06083472a86370c7a3ad4248843308e20284381881b0f0e1874310841f002e44028c5c3970c4207b272ac0a10e0220643a68d5187560b0a217ce9b236e354472a918b085e028c05782a124e110be6a88e9b236e39548c590e302fe01b402986bb01421c04382881910161be43ca877d23420a8473b9299085e399c93851a1852a39528c5c17f00da0a5496d82950d8e438c02980a10e0a202c3be870110321e5437c86bb1a463aac743842f0d764adc733c26d251e4b0a72ad1b71d364a5c72a80ad014602bc938829725ad395674d91b71aa24a5c74b86bb08620f441e28d2321c605fc036805301421c04382881910161bb43be918b052e399c8d085991ca23954018822100c1462e74d8e9700a64a648c58e52a52f1aec21883c51a46438c0bf806d00a64a5c05080a3015e1b1c95b52978d8e1c14405877d21c6014c755853507f9399e74b8e8b1cae47c473d442f80a61aec29a852b07fa120c1e28433085d35467338d5105360a847324d519d36399c74b90e302fe01b46a8829d05264a647298e770b3202b4106919aa4ef1aec30e8621236204e44b54e9781263a5a6a8ce671cca4a5c8db86bb052e10b42188433078a354493b4e67a36e3a6c871817f00da014c35f86bb085a10c42198025003e0f141e892cb05360a5494b8e671cc6354401880ad256a02840398701051a206437c86ed00fa01846e2820103b14b2e8db92cb05264b3c96dc0ad015e4b5e969911d1cfd4b3e74d86bb236e10c41e890e302fe01b402980a10e02206437686c7259b014c7308e871d4208348eb52cb9d3648e2961c02b00f946de2888e9b21c605fc0368eb3236e39ac9658e8d05420a5c96492c2a597144474d9286a36f3a6c28891b6a59302b496452c39cb239f48f8c20d0da546de759829d0d8e3a32760c3191cb13a6e03680530d7646dc74d8ec11a460a7c2188ea71ce20f4474f803123e23ad488e8dd901460a641518e831cba09b40d3820d049a01843788744a3e301b402980af08ce0a6415182a51d063974749820d02fa43b2760ce9b236e01b402986bb1d5e4b0c14c82a3054a0a7c7418e5d1d2639c405681a7041a05f47608ea7259610648f852cb80a6028488087010b1e206484086ed23ae3a7a760c6bb08da44042c785950c6a191c76052c39d363abc03680530d763ad4057846505320a8c152829f1d0639747498e71041a069c0be92cca30f11940299186a42b014c1ff4e9ba58611e414f82a3053214440bf91b700da1aec74d8d23085a447421883c524ee4b4c90a848b2595) (ReplayFast.packedGroup 6 0x1c1440c880b0dda1df41fe83c5000e0f2c8db80611cfa083472c4c5d826e10bc0b982a50e173a3c83f8e32884f3a8421785430a92151c263813700da014c233842705463a5c1508e770c7a12243cc879d10161db43be870b0806028409d919a884f119c750842f0a8615242a384c7026e01b402992771d2e317409d80a11c46109a62ec66b07f219cc2e18c5d22c549de2338053054a0a7c7328e531cee069c106927707fa0f141e591b71d1949de35d87790f0220643de87950e7a12240f486370b1e18d2750c2951d4146e6281856aa10f163c8434ea1826e10bc036805305323a5c23a8ea121321df44058705014205cc8dc82971c6546e683f82971d1d426623a83f90a8e131c0299099078a0f2c8db86e3080546de35d8430a13311d49604ea1826e0a6474b8ea10b320a5c7294ea180a610bc2a384c70a86152409b83f905323a5c84c842708ea19ac33985c300da3a848b151a58526393a8b1c4752362421e20190870911109e23a83f90d761c04382881910161e543be848307fa100c21983c5084e1b8a84cc13707f20a6474b84750cd619cc2e1842f0a8615242a384c700da014c1e583fd0ef21df440c880b0f2a1c142448e9d1d4304ec0504e9d8c6e18841284a31945e18945184e238e0a202c3be870110321e5402983cb230e0ff42cc84c71ca2150431e8e2298bb16648cd8e5084a31af48d88c5c826f10bc33b866b0d761af41c58137015602b405180af1d32317c1b48251052a46fc74e907f1c6e38d4716917905320ce46fa8e3d064617d45d64e9d8716149c33b866b0d761af475691a925c2396c19c832305322eb42fa8eb684a310bc09b80ab014602bc74e80ad1d32317c1b486730cd61af41fc82950532094495b85c3223a396c2cc8c309d3b374c83f8dc284a30fe4339866b0d761af414c85c304a241fc71b8e3d1c5a17d48d042519d5a3adc2fa82509d3338c483f8e7e98bf1d0483f82931c5d1d061498e6c882b0a4c73a43ab8e361d0c8b1425187f219cc33586bb0d7a46dc72d4137885e1aec1d5836904a2104c6918137082a1d0414a8c3b05464a0c31487fa987711ac15187fa8e831aec217843107a2348c74c854300da395c61d82991cf608340d3803100a61d0261dc6bb085a348c20981330d8219cc33586bd0ff6170c23591bf1d4a01cc83f848b256605b493b8912882b04dc217825107560da423a8467082a0a8c225c6bb08620f442a1842d06d2091c1c586bf0d7a0a64225911d20fe122c14683c1187630d453782b1181d30ee360813302da1af46e5927d1c61112e0298e5b1cfe3a74106803100c21bb440c87351d41105635d842f085a01b409986c10d7a112c95b8eb720fe38f40b6927c826f10bc12885430a92151c26386bb08620f441e2842d0866348c1d5817d00da014c05087010e0a206440586f90f2a1df438a91a51d3200c409b92df052a39ec24191bf04da01f209bc2510d7610bc21883d11a46150c2168433078a151c26383ab00da05f402980a10e0220643ca870510161df48d28e9900621c0c40d86d50df215240d38019026e120c8dc425187560da40be842f00da014c84c85470a86131c2a490a904a23a8c8bc8e03017a0404388871710321fbc3928747082a0a8c759846b1d5a41fc71b819507620a5473e44159c0639640d3832304a6441c314820d1d660a6473e4251885e0eac84c90a90a8615241b4817d00da1aec35e847108ca105420c8c3b25ca0a8c9718eb70e221c5c83f848b10321fbc71e8c5f0e4a1d1c14a819504a20ac474352e58d761af42a1838b0cee19ac972829923564b2c730917906460ce45d652e5871619dc33586bb0d7a4a0c8bc833923f2307c95cc19d07814a0e1c586bb0d7a3a9473d907f1c6a0f041d88c1ea153150c2a4817d00a60fe4236846723563ab483f8e3705320a8c73e8e59041a0ec403290a9032942661d5817d085e01b402980a10e061c1440d880b0e361d0c38a92b92132458c75191792506380a84cd2b900da05f402980a10e0a202c38a842f0a8e131c97182a325be426429c8ea322f2380a971c547098e014c94092caa13310bc2a185490a8e131c1d5806d02fa014c050870510161c54381881b0e861c0440c879506d2149c35d86bd25be069c12984170a724b2c14c92d70c6a18dc84c92e109163092970d1a91c094b5e029858f2202083410a8e84a5973aac8bc8e0c8a7305f40368538a5730eac036817d00a60284382880b0efa1c0c40d8369085e151c26383fd0e861c6c0368015002e04f41c4824ca2c70da40be806d0bea094c1288013071204f2750c31921f5388e2a48488875705f4217806d0d761af41d584131a4610b42188433004a0f4471191a705360a7c132829304ce3a843fd8e571cf63a64235820d006246fc8b192b89d4311d42338ea1256e4b34018921d00f9469e209838b02661b0436c847508ce39d4736911d20fe37240b682991c5e0f040ab8e630762245a711c547098e1aec21883d1078a348c0298e2305360a7c14980a10e021c1440c880b0dda1df496691a525ae395a8d2c05307f9388e35d8431078a104c02986d9234e4b021d5c17d085e273c71183ab08ea46ac2358471253645e4756829b253a41fc12583231c6e494c1498e7c875705f4217806d00a60284382880b0efa1c541d5829b1cd64b2c73491792506))) (q (ReplayFast.packedGroup 6 0x17c03680530ce619ac2e18065014205f474b929f1ced01961fc866b0ce6170c23c86bf0ca61c04382881910161bb43be919b098e151c94e8065253f18f4931406580a60194730529d9cee49e47435277854a04dc151928102fa31742a38543098e152493b528180da014c94080a10e0220643769175252a0da47298065841a019294ac05f0d7a30aa8bac06d00a604dc050870310361c6c38088190dda091c02f922322e94a069409283853e01b402980a10e0a202c39c870310361c6c38088190e9a1bb402f86bb1c9e399410691a500c2163c00180050c6a05140f38637071a0b0a940c137053e398a6b8ce8d0bea35c293ec05f00da014c35e814518a6000c0098061055e093293dc6bb0d7a488c7438c510c3a314a93ace8309a237f2931c6bb1ae218946b74a198c7a088450c4137852a04da928c6c7227945ee26380531cd213849408dfaa27b1aec35e8ea71ce23b0c691836924c63aba725c05f00da3b0c7388e4b1d5e44a61e592889c8f1af4626852d188931760be817f1d2525b640c86ed00c904de14b81368da725b40504137826e017c35d86bd05323a5c2178e8b1a463a34149917b1cc910be74b8e530ce619ac35d86bd07f216642e18d6d189e18741498d6f1cca0b2c1248acc826f04dc02f86770cd61aec0be842f0da6150c14c854918ba373c691917906724a7491e8e4704960c8c3148bf49c8f3adc971907f0e2238f440c92269b9f017c09986c123563a9488e907f02da4acc4994c5d80be04cc35e8475052648ac61546d38d760a648718ec308ea11c493a929e885f05f4036805322520a64050870510161df438a842f21324b7c894813702fa01b4029805f05320284382880b0efa1c5421790990e02206439286ed0a8615242a384c70a4e19dc335853925c241fc3699179067237d491e81948da738d40c8925902a6055c723818b1b9d10be2a384c700a610bc9714137a4a21b4c729813700be01b402985470a860a6426385491d2e3174339866b0d760fe48cd85990b861de46b688190c3a44f2935c81b0f0d1b4e369925188ce11ac23282990ff51b4e0be813700be01b402986bb0a8e131c14c80a10e061c1440d880b0e361d0c3c3877d0e2a466c36992e325be348c8bc8539255e0a4c96746d38a8e131c14c806d02fa014c050870510161df48cd870310361e1c3a1871b0e0220643ca86ed0a86152435d8e571d56120c21986d3085a3a8a369c05f00da1b4c94482931cd1466e029842ea2eb4a540a2413788f2017c03680530d7604dc8aa91291d26394c745817f1a463a3414c8e9701421c04381881910361bb438d878722ea466a8aac6bb08d211948b8512985324554036817d00a644a40505201863207ba894c70310361c6c38088190dda05f402f806d00a648041b48145000644a2900d16324a1469602980a10e0220643768061000a44028cdd289084d45d635d8d231d1a017c03680530d821afc1e28007002a0f24030813f1d12081c0a98e45009e062c22f83f2a2c71b1c1498e70a2ab39743638e60a253084403046d382fa01b4029800724f60184734820704f2391a09bc05f00da014c339866b0d760fe423382990b8604dc7498e531d2e05fc2cc80a11ada1c04382861d1032202c3ca877d091214b421741378532119c02f806d0266014c33b866b0d7605f405087030e0a206c405871b0efa10bc26386d30862008c149813724011b4e382880b0efa1c0c40d878707f2119c02f806d0da6485489486e30b324a248d2512980be1af49288e2386d230aa369c3cb254d10be1fc83fd08060f141e591b70dc63aca213c2931cc904de198811080bf10bc09b805f015602b4057870b052e3a6202fc4270542109c02f81370d763a2c69182a323d6388a213c42700be10bc2a185470a4e45548b1919b0da641fc2ad912922f245d2913c725032944a6335867509da043489446d380da1aec72d8e7f1d4a4b841068d2302f63ab423886d3053a39b28cdc29722c7455430c805f026e1aec7458e231a4647aa8aac1371d2e0a9421781370a8e150c213805f0a92131c03686bb1ca63a2c3858d2322f20a7c0b98e8d1bfe39947118419017a069c94687110e2e20643f787250e8e064409c8252884f04dc21382a31d2e11ac1508e22a1d7140c276442788f2017c21785430a92151c26381370d7e1af42138e9708d6388c14b865300123a848bc90eb0c7a45540bd813b1bf208344e851558c7a11ac0368053244d44f63ca8488a1d701b40998e51227a37f405e831d01213a8623c86bf0ca619cc33586bb1cae39ec2e1820d0c7a28c2711c05f085e151c263813700da014c62ece8b22f237fc05e817b139b02848aa8100884f04dc14c805f0d760a9474584271a461194746442780be10bc09b806d00a6394c7458e77041a45e46ff817b21d5017e2178547098e04dc0368053084e27341518e97054211d4385817301421c04382881910161bb43be805f000e0ff24e6c4271d420fe409b842f00da014c339866b0d7a317474b85c308ea42643be880b0e0a02840b9813b1d321c2c0048e2320fe38b42cc820d1399388e33583f90ce6170c35f8e5b0ca616641284c5d9d42109c62e846d085e04dc09986c10d7e0a9414f8e8f1cee3a34732911d20fe3734146816d24d638ca62ec4271d4210bc2a384c700da014c62e80a10e02) (q (ReplayFast.packedGroup 6 0x35c66f88ddb1c9a012c04347fb883a0194711806d00a6286409b808f0536028438088190e9a017c73a8e650d760ef41d682211d52328220ec2a3011f01947118a1900be01b402986bb22ee028438087030e0a206440d880b0dda1c6c3a187870e7235c4047841d1d16394c74b8d23041a3a3453292890b1e0f24370d0811d11107602f80651c4601b435d86bd06d231440a28013049a09b48df841d0dc2398220ec0651c4601b402f8369028a000c029820d00b9023e6b880651c4601b402980a10e0220643768a1900be1aec0478e8f1d16394c7328d23041a3a348ba80a10e06206c3c386bb0d7a163c88081a1002e099420e8267086646ec31b8490811f35c40328e2300da014c8bb80a10e0a202c38a808f1cc24b7c941408f9ae20194711806d00a645dc050870110321d3450c805f041a45f48bd808f0d761af4312862118a20e44161408f94320834036805301421c0440c86ed011e1fea8becd7122ee017c73a86d908264b3c928517b81421c0440c874d0d761af436991010622068491e826504ce0aea6b8c0651c4601b4029917701421c1440587390e06206c3a1871b0e0220643768a1907f235c48bd83691ca63a5c106859914c945ee33586730b8604dc02f806d0d761af462881450282313c00980bb02a618941268df1259a099c136804d2133021c6ed4d718cd645dc33983f90b8601947118a1900be01b402986bb0d7a35c47298e651d2e08342cc8d6d2202068430e908784ca099c8dd4d7180ca45dc711806d00a60284382880b0efa35c47309099250535c602f806522ee19ac33983f90b86388c036805301421c1440587390e0220643a68a190d761af4106917d1ae218dc8dd82c304ce48f413283110342079a6b8c66b0ce60fe42e1805f0d7635c42cc908724c535c602f813700ca45ec036805301421c0c40d87870e02206437692cd20fa3acc1e58d70a2fb0fe435e8e75232a16641cb8c4ea2f719ac33983f90b861afc35d8e5b0ca63adc2cc90871add45de0328e23250145d684091d71d11455602980a10e0a202c39c870110321d3435d820d21f64b5c1c991ee9d430a7c7324e2382fa05cc3858c5c9ae3107421984909433019409b805f0d7639fc50c8d711d0e0a840048e511c46030414e8e630bea084450b4e238542394474386730cd61afc35d86bd07f216642e18d6d189e45dc12385f5049239f4566911d051935c61528a19826e017c03680531cee05f46b88e8701421c0c382881b10161c6c3a187870e2a286473d80c11c460a6c9568e629c4739dc743817d2336394250cc1371cee05f403680531ae20284382880b0efa286474390992539286614d8a189ae304dc73b817d053e28668ba8e6280cb017c33b866b0d761af4032846708d611948aa87fb18760a946b88d2322f23a3472c8a19139d35c6235846708ca1fec8aa805f0d7a3a2c751829f1c46469a50cc3391c0617de1b483231749030635d917c80cb11e409b805f0d7e030432985f70126002450c8065026e03042fb82a10126002475091770d76348c73e805f18a717d467845f788f204dc35f80c10ca6019402f806d00a61af493b85f7053635c40be80a10e0a202c38a92790c7a1b1c629913d06d245ec2a35279818217dc14d806d00a6017c0328479026e1afc32992771ae205f4050870310361d0c38d870110321bb4099927c8bef49dc23c81370d7e0304329806500be49e493d817d02f617dc62e527b818249dc23c81370d7e194c032805f00da014c35d86bd24f63a5c7298d710c7a4a7c106858f237644048efc26723bd49ee060806d00a60284382880b0e2a1c0440c874d24ee11e409b86bf0ca6019402f86bd24f618f43638c5307220b0c10692df1cb949ee060806d00a6028438088190dda019493b87fb1cc20834047c06100da014c050870310361e1c38d805f0052001c00180050056107409f927b1bb610cc0a98267011d35c635d8e971d16399431e8d231ae149f673a922b24f94a0e3638e5ca4f701b402980a10e0a202c39c805f041a43c40f38311247949e6339866b1d56170c94f527788f204dc35f80c10ca6019402f806d00a639dc73d8e8724f605f414d80a11ca21c144058715233749e42a384e1098e4b6a060c2a505460194060817d02f6317474585f7a2f237fa060c06508f2030409b805f00da014c35d85f71d16394c691829f041a3a3473280a1034e1c0c96b881b0c6a1c6c3c386372376099c13682691b9a3914023808b010e10cc0a98421049205022fbc5f710070da494a45f788f2019494180c18c3204dc02f806d00a61afc35d86bd1cee39ec0be8d23053e39f41518e63244639440d38c5125ae02842fb8635189e1c0c32b8691103617142cd871b0fa6051440e80c30182200a032c479026e017c339866b0d7e1aec1fc92770ca6019415080930b864a7c9318e510b32421e30e8d6c80cb11e409b86bf24ee194c02f805300ca0a6c93d919b02fa317474b85470a8618f494f84c70a92421a8cdd27700ca0a6c02f813708f21afc329927b00da014c35d80a10e021c0c40c881b0f2a1e1c8cd8e971cca18f48948485251e3a328cdd27700ca0a6c036805301421c0c40d87430e361c0440c87950dda017c09b84790d7e194c93d919b06d249f28cdce750c7a122436385490a8639c2032c479026e1afc93b865307f2) (ReplayFast.packedGroup 6 0x151c2708df303024a92752c05f053e38540d380711c2e02b40328e2522da455236cc2a307f21b6487f8e8904f22abc14f8e671cfa3a6672c92b11c053a2602f866b0cea06040bb80651bea151c2a1855d09d92abe05580ad155e4b4a733c3cb08da01c435e8151016e43fc02980a10e021c0c38288191036202c37686d50e2a1ce47258e670daf37e436b81009ccf1af40a880c7016e43fc02981a7003200b46f38ddd041a0c8c87d4e4b8d7a05440638e631bca3624727496d8a8e43ac2a146d980be387c15183cb08da09e402f8e17015a384c10686d90a8e131c02983fd12da1de236cc05f1c26083414f8e15034e11b403880ad00a61aec03280a122021c04382858f1032202c31a874d0e7218dc161839303cd105620b89ee8643105472d8ded1b1239fa13cc05f0e261aec35e829904f2386474b815100460c842fa842788623a32190c42704f30a5402f86bb0d7a09e41908d23093710c470e802302a10c8613c829900be1c4c02986bd064243fc0a88023016e0a4c24d8547098e1d0472585f51cb23a8c70181a706461b640814e4ba1fe39ac6fd818108391d060298e0d1cea398475581810646069c62f86d98e2e1fbc39d92dd03dd126e149805f00ca0c943fd841d8d7a054405b90ff00be1c4c029807108e217d47278dfb064603fc38b87ef0e0e028405580a31c5e45146e4432580be019435e8151016e43fc0298e751d86317c03790e30e2e1fbc383874101410c861498dce84f30a6402f80530d7610742a384c704f2104c21684310866008c1e283d121b6386c7148e130f1e00c423a84050ef21dec3c0881910361ef43b886d50e7a0fac1f4829300be1c4c2b78053228638540d38a65233a006410a8207064a0c8424d911a84f310742a384c70a860fe414c866b0cea09e487f90ea84f30fe48d5805f00a638a47098e1f1b9e16641e58279080a38443c081a3040e1ef439e81e8883b0a6402f86bb0db210c401190db08391b6614c83f900be1c4c8d586d905264a44037924d1c471af40a880b721fe017c0328e0d2576398419180910e8302ac05187409b9f017c9454d7180de02423fdc6c70ff5317e0298e0d10063982629cdeb00de00b487449cf8302383470188c38bea37ea401c32301fd1d0671e91451bb51b8673a85991c9d1b6602f841d9c521b1c712441580be02ac05180af1c72374c8a28e20826f0ff4046d0a50dd901960c081851c1243fc712405f8d76017c03280ad015e023409b92d31cfe447496482a501260a746298e62826f0a5c046c41d082a023474b805f00ca02b405180af026e373488e8e8d0bea4af2225ce531d2e19cc33586bb0b863a2c2cc8d6c883b200c20ac065015a02bc04680ab082a3a6494e4415884e019405580af18be02348b18414826f19cc33586bb0d7a39fc7478eb70e820da462885f50c4a3ab46278d23052a170a046c29900ca02b402f8e77139e0a8c909406580be04dc04680650896024c1508009027e11d4125829d2536083420e444b854a0192047ce7d08de3a0a032c08d026e017c35d86bd011e112c871813f0db201941b48c510c523b0c83f83c11c7a0ec460b4065811a112c87180650d7647ac74b8e931a4611d46e7444b8546230c047808d013e014c2258d7124ca394c7498e8b041a151c27084c71bfe02f494687110e2e20643f786ed0e76017453280310b1e1b826b8c05f026e286690989cf877a271a225c9cf1186023c046806500be04cc360846d08e6112c7498e8d0e1641fc88e816d1b9a055c499444b811a11cc2368065026e017c1b48a19089642a250cc2470d7e1af4757911d051a37641368a76939f023c046806500be19dc33586bb0d7a3a3c15183691cb6273c7528d231d5a11bc97091a906460ce45d249cf811a0a8c032846d08e63ab42258eb491870a8c09b8e7700ca39fc047808d00be19dc33588c31cf603042378e8320fe45e41e08339138f48f492d48c3811a019409b846d08e639f42258e82811f0234032813700be19dc33586bb011e438c09f86d90f0e11d4238929b05361fec83f8dcf078248ec691917906723a34446c3b124b51fee35d91708f0f19dc3358e971cea3b0c14d907f078238f41d8833124b51b6604690e300ca1aec75b8eb508ea11c46e78d231d5904fe8bf8e86811f023414f8e65011e1b64209846f139e39c2047c473252e469c738408d826e017c50c808d011e024c1508009027e088420ec05300b619cc33586bb0d7a271c50b8625049217d430e8a151186348c2e1413f826e023404782a10012024c50c805f00da04cc02986730cd61aec14e8e4f041a285c312861d142a170c1fc86d921ee44ec050888d2375023e152808d9432019402f806d00a61aec711808f05360284381881b0e361d0c3c3841d0ff6392c6b88e971d16348c74685f52512108400a8017086604fc127815304ce09b40468dcc9ae3388c03686bb0d7a0da462881450282004c05d80bd02a60934133826d04d246fc6b892af0d8e17d489e91791d45392e3fd841d00ca388c036805314320284381881b0f0e1c0440c86f900be1aec7258e8f1d2e44a4746911d1cce3732725c7fb083a0194711806d00a62864047829b01421c14405877d0e06206c3c387430e36017c35d86bd06d231440a28141002a004c05d8153049a099c13682691ae21b1c31290d91c95))))) (q (q (q (ReplayFast.packedGroup 6 0x26404984750b320a74933441d80c20a84030841d0937126c14b8aae893702b4030805f23a9107620e806100be1c4c21386290125109e1528060883b018414e841d00de01c4735441d80be1c4c047806104f20a7415281350126014c050870110321bb472585f523e2396213cc061053a0a946e7408f852e018602f86bb0d7a018470c81510046109c02f80610e26023c09bce5301830a6c73285f505463a5a047c07100be01848f28e190d7a05440638de92256054c13c8aaf212e39dc6c486ef10361bec047818302ea3a4c719870b228a373421b807a811f09e40308e7700be479470c86bd02a2031c6f48aaf1b121bb440c87110e0201c405b80530142040423784c70a8e3a4a030c27900be014c35d808f1a46018414d82a30182025404f817700ca151c2a191b7085a3a2426383c5086643fc70b8e1d1c52383c2af83fd1c421de4842832081831aec691805f0d7a126c35d86bd0182443409b43218c7a121209bc05f00a6385c6f991431c5202b423a80a10e0a202c3be91b7078a0ff426384d10a8e3892060c05f00a643fc70b91431c5202b423a80a10e02206437691b707a2491a030c6bb011e348c13c805f00a6030404a809f00ca151c8db8e89098e0f141e890ff1c36385c70e8e130062083409b8060818309e435d808f1a46104c02f83210182387472b80ad21fe4362190c279011e1aec35e910d0132104c02f80531c52385c709878f08ea02b410691a5228e003c0f440998d76348c02f8053053e46dc01183d121b6386c70b8e1d1c26450c70a8031015a083403086ed10321c0439a80a114ca119c2c785951c4218d43238e26811f017c389808f06420a6c6e790ff139e023c190829b1b9e1af40a880c7016e008c13c8aaf21fe0264029805b083a3a8c7018e6b00de1b5c0508c3b21c63ab436c8eae8daf014c382880b0e2a1b5a20ec08f06420a6c6e786bd02a2031c05b802304f22abc87f805f0e2604d404c805300b601c420e80a1235611bc23884651d863adc36cc54720fe135c094441d80be1c4c14d832500a61c144058715083a17d473486d78202131c204441d8e0a202c38a870110321bb40298df11d5600b402e8101044a131c76285ad08190c8604c808f04f2017c19090ff225610740c0817700ca43f46fa441d84f2023c04c8321155e43fc20e8e9901811076047827901320c8487f86770cd60ce402f8713083a091c36b813f08de11c420c84650f0e3ada36bd1e304ce01c435e8151016e44ac0a98aaf21fe014c05087010e0a206440586f90dda1c5462f86d70db2492c03c8dc700ba09fc8e446d980e2014c050870510161ce438088190e9a1be4133805f0e26083415f90f10c3648f488081ed082e00140d1832300fa37dc13f8dbe8daf014c6fe88031ca1107635e8151016e008c87f841d0e810c8602f8e291b9e385c70f8e1d1c2601c42388321030201948bc8df286430834056805f0e26014c35d86bd01421c04382881910161bb439c83211be60c8c36981e70c3606848434321841a02b402f8321018a36246ef432180be014c92c805d1c2200a401881ad004e0f3c70d4099811e09e402f871301320a6c6e790ff155e273c6e786bd02a2031c1fc91ab00a60c8436b8c531cd51b5e35e8151016e43fc02f871300a601c419280a10e0a202c38a92bf0a8d0c866e786bd02a202dc87f83f92356017c3898053064201c4050870510161c5419286d70bea4aec08046d780a64a4c738432591863832190c0531cd6380c757806f09a2273209ace7d1cc617d4743409987f2023c13c809921fe3a2413c808f013219ac87f83f90cea25b40478279013243fc55786bd02a202dc1fc91ab00a61b64050870510161c5436b808f04f2026487f86d90d7a054405b8aaf07f246ac09a832123c6099c19246d98cea19ac1fc84f10ce6170c0388eb31c063abc37184d111150c9610683f90cd619cc2e180531c4643c48dd859923620e3436943219cfa48cc6fe927500e2024209ac099155e0fe48d580531cce4a441928e7d00de069c37192d081330fe433586730b8646ac02f86bf1c52387c7098599013205dc0328e0f20fe194c1cc825081331664038805f1c2e0834056805306321b4a047c2a30db209e435e8ea521fe44ac0a88153018e0a7c0478099030205dc6fe8ddd1bf637d401691451b7e09b490f408f84f21b6475290ff155e1af40a880c7053e02dc029808f0a8e131c09a8e4f1bf2396403781010e221c5c40c87ef0dda1c1c19080a0826b09e436c8ea521fe2abc35e8151004604d4754820d08163802754c40b1cf504d60478547098e09e436c8ea521fe2abc35e8151018e0a7c05b80530b1e04d410690a914ca01bc0d3873d25ae1ef437a87190642380c742c323020d0c8633b866b067209e402f871308ca106419089c720fe0f0209ac279246637f47428215220d023e13c86d91d4a2abc35e8151053e008c029808f1ca2393c72b924b1cba01bc20581350b52028472f8701044a449a047c2790db23a9487f8aaf0d7a054414f80b70046023c10690a91c02102c75492a51c0538069528e009d53069c03780530b1e4b5c532846f0e7a38243de832322d1023e13c8e7d1cf648cc6fe808f00e2024475484c7082143669588e00a1534a946fd4ea99cc6023c0d392d69d4b017c70b8e1f1c3a384c056820d1d4a) (q (ReplayFast.packedGroup 6 0x200c73f8dd304da29fc53b841714e1200e02b817d00da11944618dcb016a028429c87051b7e202c40191a2918711941b486bd015210dc29c8a7104da39e2445c547098e05f40368e631b9239b4053885f88ca02848e787051cd2202c401c3cb2459136602b817d09b21d041b481a70ef23ad4232806d1d0602d4050870310361c6c3a1824d0ff7099c8d9912502a637bc3c7c0bb02791d063bc8e7089b31b0435f86bd051a117c26c83690f0e1d0473f8eb504da144453b47879bb21de62888a188e831af421b8a71187209b42888e8289b319dc33586bd1b9239c47368511086e30e41cb833117b9050603085f70d820f0426c81410dc7150c8dc85468283015c0be806d0dc20da40d386e30e06206c38d8743049a099c8d98ebf02a6050409e80bd25451b8e3718e7f1c723ad405892348dc7119405080b5016638c2370c6c10ace398c7178e711cda0ec4288854f1935136603083c10d8219dc33586bf08be05b437185430a8e15ac26c83390dc11b8e35f828d0d821af42b3874106d21b8c28889091872313460b8a7700ee06346e147418d82159c7318dc91c5e39c473684370762153c63c45f782fa01b40048da31b5e36946d38057016a11941b481a701421c0c383881b0fde1c6c3a18769049a099c13682691b2e368402385f7224a366404380bb02a604f22fbc36902fa00243608d9f0bee0ec42a1854724ae15ac19184d91b351cd635f864f1d6e376c76284371a351c4e2fa9230884f144436384268e1b15ac2a046e18d821afc35e845f02da1c341b4849b0e260c8c72d8e2d0dc2371a389c6bd1bea38143708dbe8e1b39b47178e4f1b9237ec21b8157064623b2371c6bd1bb238ec75a86e182ae10dc48145f78d82159c00486bd210636d46d78d9f0a9e313224dc6bb0d7a2eb45d28417174501861498060889718948c14099801236e4047c6c71b6901d68da807c80c319cc33586bb0d7a018414c86d902fa05ec62e8e8d1ca6399474b8dff22f217d42e18e8b0896166409d8c5a80c3450c33b866b00c20ce414c86d90132023c03a8e8d1ca63a5c6ff85f5063a02f402b80091b520fe435d86bd175a2fd409c929911f2151c8d784c7020e1c5c3f7873b21f61076100806880eb19dc33583390d761af41b480751cb2380c7598057034e02f41918bad0d8e189475781ef0a8e1cf426387bd0e32041a03ac6770cd60ce403a8279863209e21d5c51125460c8c72e407586d21aec35e885f174a2eb420c8511064a17d420d80bd1cc23b0c0d38547098e14e408387170e2a1fbc40586db0e8e1c7400c824d027a00a403a826702a64262047c099053219dc3358061067219cc35d85c3011e3a347298e8b1d2e37fc2cc85f51805023e33582990ce6170c04c86d90cee018419c86bd06d2023c72c8e031d661b8c1918baa811f026414c86d900c2023c335867512d909e618d8df8812708ec034408f86d219dc33583390cea13c404782790126144420e8ec281330a6436c86770cd6018419c80091b4a39947358e4f1bf639d402b80bd064611c404c92850a8e131c29c81070e2e1fbc39d83ab20fe38bc0528dc9007a01a48468201085f39040d181e68757151c26b85430012369436086730cd61afc736856b0152372401e83ab08b24204034823b0b750eae01e819901110266339866b0d7a39a42e186e106c22eaa049c9c7033a1af45d28e471cba0c8c704408f8cee19ac19c80090d7a368c6cd8da9210617da030c06105321b64049811900c20a6436c809922f20fe404986bb07563a3471992991d2e17d4898808f12b6055c6e643aba2f20fe436c9143085e1fec1b491790d761af423885f510da314428883ab1c76206c38180a1014a023c6ec442f86d245e41fc86bd1c7a4a84898808f1212055c6ed44279d861b0421340998126046433586730b86024c35d86bd01323a347298e8b1d2e10bc2cc85f50935026633586730b861af41b480991cb23a8c75985990d8e094475782d10a8e30741c9810d175502661b4866b0ce6170c36086bb0d7a09e42a1854709b215ac04c870d0bea316c6c78e570b22397a386c66b0ce6170c35e8e611d563b142ca8c3084f30da413c85f50d8e49c213cc66b0ce6170c3608eab1d86144413c8099084f159c2138eb68db347644b046d78632398224dcc5b027244c44b544278d7a0da43638c4d0a9e38f220ec5f524e109e635e83690d8e313c73085951d89026611d864d0bd5024e00486730cd61aec35e8da31b5236b46dc83690bea314484191790b8646846d540618012369408c8e6b053239d42388e4f00ae00246d291431c5e018405080a51b92023e01e913100d20b1c8d940619cea11c472780570e0a202c3be92ab22f2151c73484c707961b84202405f849a004c0d381451cb2144472e400980c20a8435d86bd00124434030805f011e0a7470a408f811e017c70b8e13041a1aec0048d231c3a104c04c809f012a0184029842701261e3c8a38a648013018414e86bd04f2054400d802121fe023c030805f0e26109c0498009026a10748a28143107a37140ea82f7093617d41368dd089371af40a880b72256054c8e3808f013202546f28e4b005a1c3220ec09900be1c4c8e185f523890266030841d0542026220ec49b00c1026620e86bb0d7a443420e808f0d76348c030805f00a6384c70e8e17041a) (ReplayFast.packedGroup 6 0x328c1a18d74908b394c1058057001236a435d86370c6a163c88082b917761fee18e878f823237fa389ce9318ba00246d4805700da3a3c1d587118e0a202c38a81191bfe02f418e80fe8133017c72980611cee015c746806d1c6605cc05880991d2e47ac050870110321c943a683b704160b0c31b863d1d1e1b8c24941919d2e39dc339866b0d7e19442dd8e950c76498a04cce771c6602c40b983c11ca6015c03683b704161c447498099014211b47458191034e3a820c8c0570e2618dc0c8409981621c0440c874d05860264750471180da1aec35e846f0a2243c460b8ca104923a820c8c0b102e600246d485430a8e45e42a484c71bfe02f4080871110321c943a68191057e054c0ab82670ef346cc6e6471382e6015c35d86350b1e151c8bc81e9098e37fc39e80bd0f7a1c6408040998e0a202c39c870110321c940588173013223e20efc4650d7618dc31f86351d2a163c2d485471d16131c8c7409980ae1aec31b82b50c6a163c532405f80da0184004817d00be02643bc907f03be36b472c8e7d1d663ab402b846b016a0284382880b0e2a04647018ec12435077e02f80610d7e02643bc907f0ca619dc33583bd03be1c4c198871b875a1c6c35e8c21072e2f1238dc61d23d11c4e1de86bf20fe194c33b866b0d7a394419883190ff647e41c8884489370e4424d46d78d761af41b48712849b1af47368dd306d209b41d68a6c83bf05f403686bb0d7a3a1c7308eb700ae119405a80a10e061c1440d880b0e361d0c39c824d0dae0eb410581df23be079a126c0091b7205f40368e752456069c126826704da376c8d9912502a61e3c6f848c38d761af422583971d3e0942225c44b1809200e00486bb0d7a36946d783690bea47da3bcc05f254e230c03086770cd6200c3bc8e5d06620eb418c87fa811f002404748c380c20ef2422c61d175d1fee35e88c284971aec35e8135244648c209fc6bb0d7a305c60f85110bea3b0a04cc0610782017c0be806d001202646d68e591cfa3acc71b8057076202c49438eaf027e01cc2a186e30e561fbc3838753014246043118201248904fe73e8e37016201b436086bb1ba205b40ab89270a8618a42a49134813301841e0805f0ff604fc04c824b075a38b433b866b0d7a21148bc83391bea0c8c461c361173d211671e8e2d0ce619ac35e85c31c6a16641b08c1c849705f403683b101622114730824b0a861b8c39587ef0e0e028402a918522f237e2422c0b1076205f40368057108a11c446180a091f31b8c2a1484580ae02c41d8817d00da150c2a384c70dc61ca4395880b0fde1c5438380a108da4b2c05e8e848dc715240ca409980c2017c422809911f21b8c01e895b02fa01b4058805708e2028438088190e9a1c943bc83b112da01a41008195248a29c62a489cf8c6e124a4b6c47100ae05f40368eb50c7a107472a495b8ef23b0a422c3c10d8205b442288f98ef238ea422c6bd07621de46ec853982ae0d8447f413f82fa00243608da71ca238c409f8e8700ae1de47418539007a150c2a384c70a0615ac47c884522f237f49198069017a08048918106908b19ac33a8e7b09da16648c9918d108923e635d86bd0342068c132827f1c85211602b92008a73015c0be806d1b960294050870510161df42a384c70a7237f48bc91908ff7018402f82a68f0f18fc762405f853e017a3b2c03d0e83178c034405f80c219dc33586bd00be39f4735836906620ef476084d9875a2e7a1d5c0b508d202820a0ce6b1cfa1afc35e92c680bf01840a084d920fe1d0447c8787108a286447c836920fe05f4288805f10361d941d6907f02fa495c08c83aa80bf01b438d87430ff6017a422d07f00c200248418a188f0f0da4030817d00da1afc35d86bd051a1e1c13680a714ee211453f85110832397405081a7245d23e683f88028e8341fc3a044d980c205f403686bb0d7a0f0426c8e4f1ca238b41b483b10162219c60f8c17083214440508e5d11871c042a188190a92489a26cc0610782050402b84d911860da44ad83ad11f125ae1d88c0e92b701840a0805709b20f0446183691c620ebc47cc6bd181d230e2a1854907821af47318e2f076202c450c8c0f02fa01b433b866b0272064c39587ef0e0e028420c8e9b196e222e8bc83388bef1c1c05044d980ae01841e0817d00da1aec35e84d90bee0da44018a190a2238ec1d880b1183e106405087070fde1da447c48038ef23a0a2fbc07308f24ad450c44d98d821afc35e828d02da13641b485f71006144471d92c51bb1200e35e8c1714ee0ec41368dc28bef1af47188dcb1d06055c288890889b3398c6e48e2f1ce2055c1d88511123d0506030817d00da198c33b866b0d7a17dc0a08e5b1c9e394423280b506d2136437185430aba200c461826706620ef435a83ad10ce43c45cf885f868a308a401ce511c9e396c36086bf0d7a0a3422f8dc7086e09b453846e38ef2397226cc1411c9e0da40308e510d821af41e08e2d0762305c28886e31cb9050603085f700ae050426c85430aba200c42f888b118523e618c925691db11945f948c3833246ca445c1a706d2015c0be806d0cc619dc33586bd04ce09343a2874306621ad4405881b06321ce43b2925721f60d345d8485f8a8e131c0be806d1cc639b405a885e9007151c263852700ae1b0435f86bb0d7a0a3422f888b06d2))) (q (ReplayFast.packedGroup 6 0x117c4c486d721f61cf43de84d88daf0c6c0c08e2d1bc638fc9128539875e43e226cc7090e32028407f80b91bc202cc6f6449b8d7a37e46fa83af0632121e5cf824914a90eae331866b0d6602647278e2f238637ec7368e411ce60c8c05983af034644045e385c9177d04fe20b813f06360932128c417049b126c5da424b8082423209fcdf91bea0ebc18c8bb48133015402b8df8811f04cc5f680091b5a0a646dc85f50526369202fc05f0536023c15186d8811f017c14d808f1d1a399414a809905463a5c2fa813e83bf2914569815d86922a3204cc08f00be0a5473b829b1cca3a3435f86bb05463a5c2fa80991c8a0a2c1348217130d026600491671b51023e0ae836903be026402f829b0cee19ac35e808f049a046419982a304960eac36b82511c050eae35e8e0d075a0c6c5cf4251a4861362126c1df0779023e0ef809900be0a6c15180091b4e36b435f8db9011e41fc329880282bb017c14d81df02fa02648a180090cc619dc33586bf1b4a398c735815d040208cc11586b3077a0a2c7208309075a09348928de506062ccc0928e6e849b37246e280a723ea2a34423841921e1057604c800900be0a6c6d281df1cc6198c33b866b077a0eb408c8dfb0666049408f92410d6a0c2c5e389ab06962bc20a0c0eb2411026602f829b00121afc35d81df013236a47468e771cca0a8c74b85f5027e01a401f8041007a46bc1458dc502ba231209fce970536399473b80091b521afc35d82330456194474a8e45051618ec1348ae88133077c1e0805f0536002435f86bb0d7a02646d68e7d1c6e39ac0a083b106d200f460f82a31d6618743128c21183a1d04328409983be0f0402f829b0cee19ac35f86bd04a21b7409f824d06d20eac04c8069046608ac328828b0922121c8d991310666092c36b8e3d0df23932243c29b0d821afc24384610dae07e484040998d82017c0ef829b0782094436e824d06d20eac8d585390d7e1b84115828b236605ac04c866b0cea44c409184ed0a8d1be6134926c8dc31b8412845638212035229cc36902fa0a6c8a186730cd601a41008233045616e42b18701090f1afc14686bd1d0e38f46e2926c884f06ac0ec424d82fa0f0414d91430d7e398c73a8e2f08e202c41d8824d007a01a4100823304561944739863b10f249a2126ce2f0d821af40b685391b9104fe36e805f03be0f04128817d05361afc09f842706d20eac37c823304560a2c386870b090e0932385c46508e23ada243c6c10d7e022c8d9845902d60f3c07683f4849b017c14d81df07821b7421383690d821afc35d86bd08be0934435886d082e21a2126c6bf00be0a6c0ef83c104a21be4115828b0cc619ac11986b304021b74213836902fa450c385848703f2092c36b878704991c3633186bf051619ac3598201228619cc8d585b90ac61c2c8d986c102d619ac33a9131024613b4386470b8d7e1b0422f87350e033a7424346f980be077c1e0825105361b7421386e186d20eac03444278d7e194c35e8e631cea38bc73683b10c7a0d84610413f8dc2109c1b48e831c760ec409f46dd8546017a243c4870dba38c40538dc28dbb02c40528dca8ac71af402c886722ae39ea243c0a10e02206437c84871c62390c6e58157006a09c403c44879b8a46ea1d5c6c10d7e1aec35e803f007a46bc021815d08c2242448884171205094614d80090d7a36946d38d9f06d225aa0efc29500bd06468898e3c8133026471d8e7106d20ebc09f4099a4720da4363813f075e38f2030c6dd04a5017e33b866b0d7e018402f8e191c3e385c04c81df20fe0644714865306620ef438d41919c2e41fc71080091b3a384c02b80711c3206444768181023237ca0efc09900be387c03880611c3238940ef86c71c51077e71280091b3a385c7098e190cee19ac33a81df077a0cc450c83ad063214d42958bb9177a158c08c84ea83bf389470c80651c26015c70b8e2107560646382880b0e72384c02b8e1923a20c6487d84868133017c70980571c3e01c40308e191c2e258435d86bd0782383c0bb83b10162077c0c886d91c5211c4050870110321d3404c90f1248a099c30d8265034244020c8ce191c26258433b866b032211b420c8e1d111622320c8c0b102ee01c4128863701320642128c0b102ee015c05087070fde1da438088190e9a0ec492282c104a2121e14f8e1484a3083c71380091b3a258435e824904da0e6c6108dc103ca1d9460e41df80c2017c70b8e0f016238641d881770782384c02b8e1f00e219dc33586bb0d7a38948b680a10e021c1440c880b0e9a1ce419891d1063249145cf86d30c6e462c2c786351c51064602b86bb0c6a0a7c2c79266813300246ce8203041e38448458e2680bf018400486bf00da017c6d48e8d1ca639dc02b80990312077c0c8907f0e16194c128871111d9094674b8e530ce619ac0bd8dff22f2170c745929f0b3204ec128419183be00246d48e530cc619dc3358e930a220644198908b023e39141848de906061fec57d41df9ca639dc02b80091b5201b4389820b03be05ec3c741df8a8615240c4870b016a11940048da911da1c04382881910161e543be81df2376121c0cc8267086e1de2389ce771ca6317474983bd0e263a8433b866b066214442378e53001236a40368663034e21140928e910d6a23e43238e950d5a1fec5fc48f997ee) (q (ReplayFast.packedGroup 6 0x126e0048da8890f00246db4455a14e093a228d22100b9055603680bb02aa04f2225c581004d10be22a85608837185414543ab81620ec415d43998632026219cd1610e850c9605e817b00ae0c74105914e861305f402b8323243509e6011840a84a314d429b8090826f083492f41358f7a1daa04cc05702fa495c04c90fa811f082c04740ff82f6030618e910681331ce44058766811f08447964075852e017a032c52d157d017e00486770cd61afc35e805f026643fc04783bd06662fb40328dad1d1a39f47019243075a2e7c03a829b1cd60924128828d22660a2a03ac6770cd6017c87f8333011e0ef435e80651c06490c73e8e8d075a2e7c0c08055001236b40998bed1cb2474c22880991c6e451489581511ba2058405b80a71bd601d487c8e6b1c9208e414f8e0b1d650266032808f1cfa474c72c83bd0cee19ac02f90ff0666380c9218e8d075a1af45cf8861030201540998bed016201d473591e304ce4564314829f1d6501d687d82490dd5019602f81330cee19ac87f833317da0194060805f026e45140328dcd225605846f480330266479402a808f1cee00246d4815300e219dc33590ff066619cc35f8e53063a082c03a80991cca478c90c829f04723a5c32885bb1d2a18ec2254099814e43ec13686fe80eb019402f800901fe36a2032c13700be44ac0b09145026619dc33590ff06662fb404783bd0d7e0eac4e38419082e019414d828d00ea026409a822b1b8a0c6c128c6bd14aa04fe1c88a52826b017c0478137075603fe35e81510143006c034409980be43fc04781330cee19ac1998bed00ca0a6c151813480eb1afc14d828d00e21af46fe8ddd1b7e37ec1d68033014e09b41928a6d073201d2032c05f026619dc33590ff06662fb404783bd138e106409b83ab0d7a054405b912b228a01c436086630d7e19d404c827904a2117c83f812500ca1ad42758199061203fc38b87ef0e0e028419c80a7027e375a19cce831d0213348318bee861319ac33186b51bfa381c09fc3ad20c631d209bc05f026619dc33590ff06662fb404783bd0836080409f8e331cee04dc1db813323ca05d402a807117da1af418e8bbb173e10648ac82670492478c732413f8836080402f808f061201c409986770cd643fc1998bed077a271c20c813f053608ac19c90db030204cc33b866b21fe0ccc5f683bd016e031c21784871c5637841d6831b21f1121e0c080550636121a217c1811c62390c6f3831b0a710ce603890ff1bea37f421783b1064904fe02f86770cd643fc199808f077a106c184813f0671121e35e80b1076243c40508b9f0e0a09244058de50e2a093209fd0ff02662fb409f849b0d82198c33b86bd2256054401080c702e20c2c04281dc88a30c7410589aa8837017c047830909b2017a184c009061236a219cc3c121fe19dc335833900e208040998ae3138e106420d90ff013210bc35e8151016e031c2288e2d1c56378419181a30072079c00c86df0e79114635e8151018e44ac0a9818121fe026422880b1076244da228c0991ca2379c72192330346448c126442fa1fe37d46fe8df702ee02c41d890f104ce09a48f18dfa875701c4895816102a6451487f80091b4e366c8a98d971b3201540c08033075601e437d881b0e0623b40508daf08de41fc6da43ab8012099c13691e31b490c9614d86bb10ee0a8c1924309a1fe00246d391891b36367c0c083b1238e366405c800921fe366c02a80712256054c0c787290e56202c3f787150e0e040405084c708de151c6da424d817203fa0c8c01d00d1023e14a805f21fe04cc00486630cee19ac19c808f228a44ac0b08293075606448f28da91ca637346f48e65046a452c1858e4524320c7421741918d7a054414980b7225605848a2813317da43fc36086630d7e19d40c8915f05320c2483f8125097e1144230824d254d1146011801b07e90c2613c8308885f0c0c51b43ab80be43fc33b866b06721af40a8801b02662fb403481908613026436086bf08be09347358eb31c063ab46e8806f030203fc23580a922b9094612889c6832300246d68da50bea0a646dc408f80be023c7468293026643fc33b866b06722fb473285f505323a5a047c293011d04fe09f89c6811f198c02f90ff0cee19ac19c808f0db208ec3598673053216ec11a8309077e08040c883ab238e04ac2178e591c6e3acc7248deb1d620ebc1818593165910be87f809902662fb436086630cea0c94126818106361b5c245912b02e21144261850d098e041438b87ef0e7643ec21743ab8ce619ac047823b0b7608d4100813317da43fc8e3812b0756121c75943aba38e43fc04c813317da1af4192818106361b5c0a88493016e156c07f87170fde4a4439d90fa8323017c09990ff0cee19ac19c8bed0d7e0eac14789890322471471b8e491c063b046f583af017243e236cc05f21fe19dc3358339011e1366034849b807e1b0435e9204890f1874461424d938e0c9420b84870499064604c8071064a1c2c0c084d90bea37c40c880b9093513660c08e4f1c5e39d47368e411ce60c8c059859304121b4a24dc09900e20c9438580a10e0a202c38a80ff090f0c8c72785f51cc10eae1df805f026643fc33b866b06722fb435e83ab1c6e39ac76083af090d0eae4e390ff013204cc5f686c10d7e01c420c84170756126c0c0831b049a) (ReplayFast.packedGroup 6 0x167438687c691eb125c6f7435d81e619c46f3894d01ae1a7c0c4819d02421ae42e2835d120e241448588f3892e13d429690c309610d763388d1f036e03cc6f386a10d3e0d744a388ef12920e5c8f6894b104615b43e4858886bb19c468f81b71bce1a8434f868706ba23c4171895512ae12644a9435d892e06dc6f588f31bee23d41ae89569bd7125c0db839705c637dc4ae89578ada446a4a6c6a10d3e1a743388deb06ee0df46f88de701e623dc4928957129a0e5c6e78189033a257c6fbc4f50a5a47b46fac5551be71cac4144df186f20df41bb8b2d1bd2237a6f7c4f523da12c43d188249bdb142c28e85649bd71a746184de9832e373a6f3c0eb061537962908d1a9bc719c46ef4de18baa1aba6efc0f306153776338830a9bb7146425e4dd9818e05226ebc61d0d95374e30586c49ba30f5c2054dcf87860a5c1df4dcd8b0e372e3a187e487ef06dc68f43f187e2007c1fb4dc98d3e42ea6e3c52b0aa937163d087c90b0e19742574dc3892e1e842574dc18d761b126dfc2e7061936260428d889b730b9c1854db78c321b22278c10d0d4e13c26dac6a7066536ce16c86509b5f12842604dad8e2e17fa6d5c4a1097d36a6172830c9b4f0e746d2c6a7021a0cca6d1c6850d89368612f83728bfb18742fe4d9f83360efa6cec6a7021a13fc2754d9b8f6a1e8c2584bf98d0a2fe26ccc2d90785365e0e6886c81ef03dc2614d8f89f612c425780d707c636260b88463031211e42ab4d758cc21b12694c0f90619346e07684be996f0b5c1e14c7984be181262fc25f06d9317612f8c5b85ce0db2629c2d70ca501ae038806b0879313e038806f1809313607c830e98770b4c1de443d88fa10f261cc18907813076294914d0f66302e3df92030aa930162b785fe980703e425f4bf98c1e1b125fbc4990a2d2fd602b8781232e44448cf8bf3801e07a25f6c07108e21cd25eec59d0e2a1b825d6c04901112eae216843107a242525d2c0af014602b47c5408d87fe023402e4ba387620e6a571c031015a089402e4abf8af6180a557c51d02e129de01883ff011a493a532c03d01112866065814888c3185423049c78c7216443154989863644524b6c0d105ce05224b5c0430125258606381610291256e0eb81d905d20c2a47cc0a9006e10ec03e47d784d206943eb47b98dda01722d9c1a706d20c8c3dc444b8b06112a2d7c5af0b6619fa476c5210d89230e1ed83d90cfd0186037836900c10c2619183092242079a446c2110db9222e376806290f3128425e48779816094a3dcc7b904a521b61728d1e90d708449374869a1ce2112433c02b0876493c90e807a90c31834303484586321b72410c0a30056493a40ec3c707f9206e0628110903300b402e403980720c0c06f481387a60fd2228c02b02ae1142405c1e9002e0ffa37ec3cf081101e603c80df0e1e1bf2404d12103d9201e3058606900b138420747db8fb61b72401c6ff0e75200618e86d88ffb18dc2f547fb89c210223f9c64b0d8905a60b4845301111fc601283f28fdf1a0436247eb8b2618ec85581e88fcf134408347e1879e10423efc4c70b1e10423dcc7b90e891f761e383fe8fb71cec37f834e8faf45bc12747d58042033418581dc8fa30c7436e91210db11f3687a86d88f970f3c1fa47c58c1e0a3222ac06f04d2069422a442f811210bc0cf43d387aa0f4c33f4287850e1b123e1c6f100b91ef639585528f7345cc36e4337a2221bd4937432f865e19c419b47ada31a0ffa3d3c6ad06ad1d1e3a39237073509460c282508f3b02c489c479380d645923c7c05722011b4e02b86d28f0f01648a344ef81de13ba3c2c06f23c11df6234923e8ef301648ce47738d7a34a2126c17504991dbe0ba92528edb119c90a476b80d64b0a02ec05300b9018e0298062827b01b409e41e780ae079a03ec06b00f9093e037824e828b01b40a2440180b210021ffc05907fd01e60358078883f01c420f43fd80b20ff2202c0590809100e02c840283d7015c0f541ef80ae07ba0f4c05703d107b602b81ec820f0154083410180aa0402081c0550205041602a8104884301c4210407b80d601ea129c06f04a5108e03884228ed341b48354765902620123afc8130fa91d7640987ac8e87204c3e54741903a1e4a39ec80b0fb51ce6405875c8e1f202c3874735903249ca368c8190da11cce40c87ea8e6320643c241878ede061a395c7c50f851c8e3e287b88e371f143d347178ffa1f9a38ac7fd0fad1c4e3fe87cc8db7208436d471190421f82386c8210fa11c2e3b687f28e131db43ef47078eda1e72382c7bd0fe11c0e3de87dc8e031ef439946ff8fde1d7a37dc7ef0e551b5640d86d48df3206c3b946eb90361cc232fc8090cbd1b86403865e8db7200432f41878e46061a00cc6db00311b5636a80188da31b4400c44518156014c22846df86d205f41cd46dd80ae43ea36cc0bd00aa45220aac17302a91b5e340909a861b1a1418646058d7618121b7c6bd06dd12fe34184be8c0f1aec30344c58d061312260c683098112f634184bc89871a0c26146098d761822301c6bb0c050c2e342830a861f1a1418746b38d021aca35bc6810d6d0dd635e837486e31af41b8436d8d7a0db203ac41300e91b0634290a08d7f0f5c2044009801236d235ac0091b6519d60048dac8cc700246d345398012369226cc0091b2d)))) (q (q (ReplayFast.packedGroup 6 0xb640d94e4b833a0efa724cd530d95391e06b84b49c8b0f942c34e4387ca390632f8e3f8e3612ba71ec4b10e36197a71dc52308bd38e61f984c29c6f146427e8daa9c6b1c148fd4e338ade1622718c499096138be015805c8b43168433f4e2d84960f0a715c52b0a2938a67e48fd302ae3e3a713c02b249e48743b54e25832e0efa711c6e9096138863b288249c3f08a42134e1d8092022a70dc10d094212f484084ec9c3301bc8fd455d8aba151270bc471079616642024e158b32100a709c0bd13993846038846f0e69081e10381a30389383e077830e9c1b09ec0454e0b8d221b2a704c64d0921381e7038f3504223ff2703c2230416088478e4e058ba2342a701c5cd0b92341240fc81f1019300e28e84fd0942300a700c56f0b1510de21b84351ec937fe3218dfd8dce20526fdcf9d1f3e17d47cd4df98c1218342144df19a4634946f7c60d0c09273602a89cc9bd7013c0134c4b8afa1a9433f433985760ce489f4c49834a09a41274c4788ea16441ff4c3f8c7a0b0a61ec0cb022130c626b840e962305d48ae8104939717ec4e2c38b048e0db24abc72310521edc38b861d0bf21964364494d873a0bb41b645378a6e18a4364459f8a4602140b845978b2e167c4d385d31721167e2eb85d1133d165e5ce89a50baa2e3a189c67106260c2c2cb837d06f2167c4a689491bd2236a4a6c37b06f20df41bb867106161a8434f869d0d0e1984335866f165a2c944678af114762ca428e839705c6142c0cc8565097e1b142938b230c1e432424b8b2f104615d4930459f8d420c4c338830b0b2e0ddc1be837906f61a7c34e86870cc219ac2cf8b2d164a233c5788a3b0a5a0e5c8f6882310521e843d9872b129a1b14309861516622c844e58b2a929b14842918b2316422534593459f86fa0de46f488d08b2f167c1c385971bd224022cfc3130ce20c2c58545978d3a0c4c618867106161a8434f86870cc219ac2cb838107060dfc51c88cd16222bbc1c9859f162a14b48f6882310521e843d9872b12ae27143624a75876a37da4e2c5210a462c3c586894d1625255e309861516362c344e58b168b3f19c4189830b0b2e0dfc1c188cd070228e434e8c310d0e1984335850b0a3a06646f686c50ad6149c30984791636255c58b45978ce20c4c1858b090b2e167c60c4597870a29b41c388ff0d422e7c16f869f182a1a7461886870cc219ac29685970d92208c41487a10f661cac4e286c50c2618546108c111836272e2e389ca8b2f1a7c60a852d0d0e19b4330866b0c3218843128c21183e184c30186c5082614846098c17092e13d483387b50eba165c3b249c58a42148c6098c11182e253624b84f5095e419c21a85528b3f19c4189830b16120e14536838711fe1a7461886610cd6147436286130b3d0c4e34f868701ae25344e28c3d062629d41c3837f11fe305461080ed0c42304c6228c3f183131164a9852d0f3e354c3644c3f929a271461e831314ea0dfc2cfcc210c420e1c47f86870a1614740cc8ded0ad6149c23c859f18350c4e18989c5187a035c350869f0cc219ac61f8b1115de2c241c98381070628e4466861301da1b14587851d11ea2c5261fc9c5187a253406b86a10d3e1a1c330866b070e0e141bf88ff14da2e7c60a80ed0c260b7c60986c5092e147460b8c190a52254c27a879f1aa61ea436d86c90b2f165c2694c3d9bd2271453a8c0b870e24025d4c50b0d7129d618989c51615272e3108a74938b0c4c4a686a10d3e1a1c1be8379138a272c07688d711960e5c171894911b647b441188d9093a49842b688dc94eb11f485849cb929a0c4c4e2837906fa035c350869f1396235c46588d5072e23d44a488da939725341898de9138b0dec1bc837d06ee035c350869f0d0e19843358a3b15e2233c592839701da2c8c47a8b290a1614740cc86c50aca15ac309852708f22cc459589578c42167e2e390b086272534350869f0d0e19c46f380f31a3e06dc189859f06ee0df41bd891b11d2247445982e3092e073444e89230b96255a2cfc59f11fe239c1c088b1039a0d0444d459f8706303a1aec9050706304a189c6711a3e03cc4a680d70d3e1a1c1ae838906fa0c4c2cf89c514ea272647a84f50a5a254c1c587a118152716343869f129a03cc3388d1f06ba0e241be83130b3e06dc06b86a10d3a07340e581ff138a0f0c1de812107161ae42e288f50d3e1a1c6248ba70f8e354c366852b1889271606b82a905ae272c47a89c51892172c4e48ba69397035c1c583bf0226048435c85c513922e9c5d48c4909ea2ebc0f289ca975f0c6c7d64ba78ada16224e4c7cf0f921c6c3fb89531896270e310864292a7125c27a84b08b3f06dc61e8a73039a14b44e18c410b9615b42c487c71aa647b4364838b0c420ef416b8c4286270d741be83890ce2347c0db80f3129a1a1c4a981cd0626270c6208c3f0b9615b40ce8589077e0f0c3e3838b05ae354c2cf8c4286271a1c350894d0ce2347c0db835d06fa0e244a981cd13921a7c1898949188d27265d389a9175206742e5856d077e0f0c2c4838b05ae1f1c5d78d530b3f18843654313892e07340db80d70b3e373c0ce89c918aa172c189895692a729e44a4c19d1b9d167e24b81b7039a373c0ce89c918aa07942e5856d0b121f1c3e78d530e1a1c6c366859f099612c21aec35d1b9d251e2b686210b12) (q (ReplayFast.packedGroup 6 0x4522273c5010d3e139a91dc2050b3948e614f82930ca148d625a92338e361f3a8b1c34919420b5c8b151f196b647c45b15231893213ec8f192050f6948be46f8383165948b61a48ca0a45713ec67d52298b9a39fa913c6210b9a4382912c3332447032c0a55221a0ce42dc4a9521f86862bf290dc343160948561c3837f1255484e2e88642a41323941c18b32a40b1e8c901c3010961366e8f1849909f6366a900ce77170136b66d691e2a3f30e2c099836e9d073a0c8f151f78fee19028fac6910c421b228f8cb651cee2d728f7d13d0c86080c2ce4d0b8c3a18946854d7b8c3a18946bd51eb8a5614b46954b958c3a18945ca51e989f233328f2c72323c7126473750b5893239bc27d90b51ce54786254867ea3b312648ec8bf6a3bf0d1457e51db96fa2e145cd849909f639bc8ecd0b7095d475e19581269a9f14d46a751d58c4a41ba8e9c04f07e947461a48d06a39f0d1c1a48a32a39310c4011814aa38f0d344ce51c589162eaa6d6c56f1b5a1eda8e1c4fb096d3ac6758812ea37f124c23151b7a36e46e61bc837f182546de5878377164546d630e85d120dd46c638d88171ce546be8758d0ea35710242e151a989e642ea8d3c61d21c12f0e1a48bc2a3470d2464a51a18e2e209c365519d86862bfa8cdc6211c15465614983bca32736041a48ca697f70cfc5fd51919b020cfc5fe4b1180aa2c428acc4f922b1463e1bc838712212c6e471837d1635372e6e58588a317174449e518989f624fa8c2c4fb1a0d278e1a589e2924f0e1c1bf8926a307203c3575157a29e455a8c0c37d119d45fe8bf838706fe246a8bfc8d507062c8a8bec38311a145ee4708383165d45e619f8bbea2ef13d4633517585ae0ef28b8c71b12a52f8e19f8be2a2df13ec27a8ce8a2db2cc45828343173945968b0890b870e0de44855163853a0ef28b0cb1506fa236a482c379070e24128afc8d506fa2c3a8aec379070e0dfc47f4bc3867e2f0a8acc6210a5a41ba8abc8cf06fa2c228aacb1706fa23728a9c4fb09ea2dd28a7c38306ee23328a5c4fb168d452658c837d11c1451e472837d163945165798343168d3a1628e8e849acb1af46b2406182fa018207fc21101fd1f5606287d48f27029c3c949478b8e251a7fec6911ff9030610880c0987f02d461f4c458d26311270dc4ff1c3544660589118938f11d44e347eb841e1faa842c60f210939de30e8e768a2305fc2884ded833237b2103c02f040d385623a8e149c0b1724702498983022622433c0a910cd1df6059877ca28702c492244638a46118a89ec5c7174d093602a824c8ed7028c3b54169808a05a289dc04f07e544e602381dca26f16643c3513588fa154a899c2a9078144c61768330a2570aa41e151298cde1ada893c5e51ca9448e0d581fea23b0c74880511b8cf616fa6fccdf90c09444e33e8334a21b0b9c1b74eb1903604c23c3ceb10f0d44060d1820503cd43fe0d381eea1fb012c07d435d86ba0ddc1be891a923b0ddc1be891ca1f70f9470050f9870e0e2452850f78a3212fa875c6210c3a342206dcb3f19a6036c49b50e98d4e138419a50e39a0e175c4f950db87ca27a286cc5c70ba23432701cd071c063402861c0d302a142ae04f81e722420412854c59503d61cec39f90a30f06041404f8402a14f06b40ec50a18afe009a837c68920de1b2284dc5a90815426618c86d2a12f02ac02e5095807616141f550938c1a16042128602a11b423484988ad037e2302849c1bb037a2372846c895114a070444b4f2d8a3a3cb2016c02d210f02b402e508584be0a2a841c59903d141b62918170a0d7058c044504b893212ba33ac1a30ce9156e2ad853ea09344fc3a48e188e1f1c3c38e476f86461dba7ffc1a303cd3ff6310859a9f3f18841c98e0a8dd31ba43574f9d8b323a427cdcf9502ae3f327c5c1a70f1d386e3538e1a9eef1bac3a74f35802a1012796c6130d8919d6101878e80eb01d433a4ec58db62032760c77f232e428c8cf800d02013afe26385448b831a1483d45bd8b8219b42de4eb79eb205d47aa4eb58d121b22231c615010a118a709c17b1c253ace308860b08553ac600b800501193abe1c588f49d5b15b42c34eab8d3e1aca754c497095d29de1e38a769d4b07bc89081069d473a8c824859320953a8e2ca859920bd3a8636687bd8f7a20a274fc6a10d653a6e0db8ba6974705dc5d147878f0e07a274cc6790cfa06d2748c1a303d13a3e3e187989d1b007c012906909813a2e1e884289d1305dc1d791369c6b0eb411182c29acb021c83d808a8a2314440a240bd82f602f4083474b82c6021a1efc4a7056f0f7c33f42b38302041a156c0710bea069c156878f03d2359439f82b30e1618aa156c2ad049e1d2c53e870b24520adc31542ad855e0ab471a862a9d0f1a148494e8582da476c5574e838e2e1eda740c6bd0d8939fe34586ae9cfb128c1f94e7b8ade161a73cc51d0acd39de29589570cba196c2fc91050d91255e29589571cdd39d62c4865d096139ce34486ae9ce31a9c2734dcd8c3a15bc6e685f89cdf14ac2894e6d8c3615d42fc4e6b8c2a02141464e69877a0aa43214e678c4a1672732c7430ff1398e1f184c09cc30c3c08f83c29cbf17d47ff4e5b8f52135272cc1bd0b19395e06b84b088a305cc2284e558d3a1aca729cf77063a3e1a728c50b2175393e2808dc89c9b) (ReplayFast.packedGroup 6 0x49f61c28a98a4eb48c4426c385151d212e1bf8385151914de93c9275166621344258b290d12478c29584fb0e461ecc41487bf0a6e434c2aa855301663a2293ad27524f70e045285275a4ea0e045235279964e0e045225275a3c614ac391882924e92c6658c82d7085a3a4e5bd81391cd52c6658c842d1d2649de1bf8c74943732941a38a1a9d273a4c5bd81391cd60b541a48ea6a38f0b741b64e9388262dec09c80851cd61b8416a8e92a2c30d246354b19882610b45bd8b1917022e2424c91e30a561ed43d987a30f7e452c8b04b1988262dec09c80851cd60b5493b86e1238e2c6293bcb27069a266a93ac3a921a549ce3d891e2a4e3122c216518fa31e10b21b8c13306e149b619f8a56a4d32b4c8f18adaa45b0e1c0a9842d16f648b2933c34924bd49961238c048e071c0c3c052638a5a1b2292fc33f14a9496e1ce925985b20ef292bc2ed24a71a9419a52518636135235bc69f0d6d493e8a785f911be18642f0864e92bf15bc2e285e10b12257c3e38711229d49364a6839d2409492e168923ea48f1a9c08684eaa48b0b643295243870e48b2920c2d9247f0e7c1de523d8916159a91cc2d10785458e3509162a45b0e2451e521987160db2908c48b0c9d481614d9130a40318945a051f188f2186432751e586862caa8e7ca37068628ea8e4c33f14b547161a48922a37319c4359517b867e299a15bc3dd056d458e2f386b2a29f15d431285f89d870e0c76148b9870a22e28a4c37f228f0e1454448e191c20e14462510b870a230285bc29f0b7942ce176839d06dd41de35291309d870e2451d4bf79b362d9c5fb8c8a9b3748146cd4bff86762ffa73fc5c91cfd3a9e1a589dc972b0d245ca4e9d85163a5e1468e85808e022272ec349168536b60e780889b0f41e47394d7f868a26426a3cb2106862bd24f1c34913c5326e16a865698c313dc6724c5787ca3aa2628c6bd05da312a610cb8d0baa268a5fbc33b17cd2e561a38a249727269c1a08b0696f704e45bd844d05960a325bdc13923920dcc3348e80962f1a243488d8692af1af43628669073e0db2493c69d0b85224632982d50bd920461be88d08fd317445a24667a39e32e22fec55510221aba280c92722f50d8e2968d4686c31744688425584aa2c2c1bb8b1e81ef147c1f780f684ab0dfc1bc8c0e827304e4291808504ae0954885815102da065c0cc83612372104c8f84361810a148c885815102da06640cb836106c6104c90084990a02255c5c9450186fe0de46104363810a17f428083630826199c9164501810a1fa42098501216e0de462b45fda42202142fe87e983363a122fec29f0536348c29185010bfa0de462b8c610a561fbc3f48e9d1d851fa634e90b30b8517f62918d951afe1fbc29590b30cd63a9c72e8ec30b862242280c37918a1139e1bf8b1686c30d84042836383323a121b0c3610d5202141238413168617f483b87e3229e1fdc73b914717050d8614f829b1a46091c2098b43229217f43f487e30e461fdc29187ef216619ac2e18b951d2e0d8c5fb91e306c22c521b1cb7f16f62de42e38dac84ab095c09c923d236e04e412b84e7247a348c1b1850119360952749c3490696276a64dc0850826326c3708b9386fe0de460c42558a020dfc91e8255162f0de46114255810a148c12a4501810a139c1b1923d048e104c58b850116321b845c98b8296331b845944b1789ce0d8c91e82470826140458c8b17172730141bb87e923ca2c5258bc4e70a462c5c5c88b8307221fbc295829d1d252c661238b2923c61edc5958a178e2e3012280cb1306ee2c9a273c5230a010d8e1b1923d010a104c27391630ccf0d243708ca689cf48f429184e706fe199a12ac7ef2472179c12a84312432007c0ed4667853e0a6c6918cb9194e1fbc29592391d8648fc2f08cb289cf35cc65092390bce0d1c50b4363a47a02142098b19165e0e4427391c506c5139e5be829f0536148c69187ef0cce48e474b85e1172648fc29a852b16e2139c5c2523f9d4e166472e523d85ae0a7490fc197078148161a4833f176d45e61a4917897770cfc5dd50b789f6065c85b520186fe31a285bc499010a148c2cf816d01ae04cc25890b717ed476e1698290a33b129c0134c9b848e104c1bf8c9b193a13ec2b785ff0fca481424a8497067e32342788bbaa2c31554258818901ae167a8a7c6e1170d45265ce920117112cb61a18b2ca28f17446d645fd8bfe15bc2fe8b8ea0ef2de45c08b7f0ba217f46d68e718e221fd26d6c61d1b9a19041f1847908c5366e591834315ed363e8ce8b2a9b13487c594490b86862bea484cb911b5a2e221b1cb7d06c62d8a482c523101e205c3d0872b1b1d1b8624c852323c61ed43d987a30f7e363a280c48b0332159a1b1cb9b0a462e148ed84fb23c6366c1f187b301ae1efc6c441399a46091c20982570a0204e4482838706f224241b1856f12190d8e24c8379070e17fc3f287e90e46144c8f185351216241c83b84e7122a1a243b2920505be13cc73888e6827304e458d91490a020a7c123841322be455424c856f0bfe1fa438b872317ee453c466836106c61b8430e8e770d123a5c8b09147231f146c3f7514f86fa2c2a09cd149229e140414f82470826457c8aa856f0bfe1fa43918bf7247a04e48c788cea47b2c248c7d1e318a6122c8b0514996260df446c4501a31e))) (q (ReplayFast.packedGroup 6 0x322e55e838119152ffe5ff8b88a643499c8e7531f8ba209ba485cbbb0692242a5ddcbbb164d296e6db880e84e7296c19f8a4084df09cc3fb87c90fc638cc13792e8a63b29041a48a88a637175498a5319a63215bc5bd5319870a4a9c53593030f693b1676286aea62f0d2452053158d5e41e471952f38f921e8471992f309614c4e20b895ea62318446b2530f87ca3322986c49d25154c2e1f28cc0a5174a2c28a53099c7e43ea724ce490fe94c1e5bb83851591493e349849d0a6a47fc366484d909a493a982c08120d94c0e16f869b0ec94c06099816aa5ff2db45c6914d20ce04cc20b8b510a4605ac06b80ed12a62d7a6facdf50d9949966f49264a5fb18742e986c925f746b47194b4d96d22d6c5a692f989ea315a944c52325114bde0328385255d4bd61c28a84a5e7035c978c1b706194bbe32d8514a4cb431c93292ee86e314ac2b7861d0d9e0dc436452ef950a431c6e5c385163d09ce2b7864304d609cc6e592e8a5cf0f8c2c54a97952e2cc2939d2e724e54bb630e92e880cb14ac03252eb81da142425f4a97870a2a5a8d0d1a125d315bc2fd52e786fe0e14548500783ca401a945d28b09a94b7e25a92331cf549961bf92dea3b3105c1f2904b23b21e94099871724ca0dca8a3d14716454b961f2904b24661632275c54309d51ffe3ff8552a5c70b9c6f352e1855e190a886c4a70cfd1e8e295849905ce13ec3d187b5104a38ac8698133071644323d1c7a325c111661f18458a5c312c406b830aa5bf0e0451e52db8a5a47d23ffc72b0ffd4b5e3488ce28cc31c8c33052d38562190a599c38116654b461c58e24a59f187434a86c8a59b035c0b5521b902a1c542ce4771a4362cc21f5c6d10ee20faa4d9c1971b3104f66cc89b2803304f438f8018a597022c0b74e2b893238aa93dd27d24f62cca6bfd2cb068635fa965c98d069a2bc2964c2f306d926d619f89b4a2972cf48a58b36937b26f419d833d13cd4b161a4834b067e26aa8f4d1ed21922fba8b7d2c522de47a466d52c785ea0db2130c26103694b166688cff09ee337a946c52101da142494684bea58714ac5be52c1968e4afe27c8b38a57b2e0427c8b68a577290c1c08b2495f31a3c3468af8a56f28f41c08b1ea56b2df42948b70a5670b9c958c0f906154abe296852b16d12e4e5c98b32a55b29341c08b2ea5570bd41b752a795a6453456342f585e60bd401349bd937a0d1c5e3484d86fe2132951c61d1d6939de20b8e76a543142435c4cf388fa33ca4e5c5750c4a272c70543718cb60e2c2fd8515048e0dc23dec52d09f21ef475a529f81da2612656c6a5195944c61ce9130a53b0e74712529b8c4217343204bbd97fe0cfc1a48bbca53310242df52978a5a13e483745178266145a940c2ed250148161ce894d0d4e481294ac5e50dad4a4e352924ca45315b489e87c70e26354c386881523ea3ff42659228a5230e741df528f82420efa946c66f21ad4a2e3ae87b49a1f343c2e88d02952b0dfc1c28a94a51318443f752878c263a02942c3d108554a0e27c8ce4827304e48e9842c86c714ac1b14981838206fc4c05281a40a0db293ec37f24f949d6352857f0cfd2ffe5ff8caa9aab14d42958d54a4e729241c08b2aa49f291c1c08b28a4630d0c579510b870e442a916c33f069626da8fcc52101da130a8f8d0790d5d474e34186110a3e3a026a6c5351a99471e87c88e496330e1446448cf9632233a8c7d1f921a542d6312914f220a382a856c6810d7a0bb4350867e8273492c09c4ec385a20ef2629c61318a504e609c8c6506fe3b0a846d0ad1ce541de16a829092bf13e44af4ec382722cda749ce7b1c7f38fc3e74e79838206fc4bc48cf9d8622b41c088ce96330dfc1c383851165257e29490670f6a1d743b288e1862e135209cc1390c2210b209cc13912be1a049168b1911c235942164b199632257a565c3e5198d257e916813912be49c4565893a92bf04e44af84131d062d0c7498e791b013a4e67d868923c614ac27d90b50e461ecc2e288290f7e1b248f885529d072b3c1c28b7c9cf348c45bdc38515d5257e21682cb1d2504e609c922d0d7a2dec8c786810d7a10b46b2895f088a1fba4afc4131cf215bc741909f0ade17142f3908d12be16243e3927308913a0e46d88d91d06493a73cd10b11b9359635e907a96f704e458cc6811d0210b42918b7a917b0f9459a4449870a22f209cc139089210b428d848b0ace10c45d5801f1aca1d2c33487729597066473c48bf87a2474a09cc449085a122c09c8b7b08c602141e891d3051d198641485378c4a1a443644449a45a104c58c85370892198445f8acb093241dc1c29268a0ef15bc3db87230e2e30141c28247129a29ac16f86950cbd2b2e1c28ad2917f0e14570466188262b2c83b864f085a0e1445f85231d0219849268a61867e298283bc42d070a22f42918e810cc2493452fc33f14bd36de1f28dc495972b2c918838515a92b2e1c28aca92130e74370c1f920ed1126209844917222e045c489090ade12648f1852b048e1ed4391894d10522c1c86486950716471c3b24449882610b42248b3b167a193e24c856f0d12478c29587b50f6e1c8c3b2871710520b7460289c521a51126344841311ba2de45c191e30a5642d437087230b8a11244148db70c9d212e4cf834515fd14de58c922d082614dc425837f24ea) (q (ReplayFast.packedGroup 6 0x197c988871b1699285692890c88fcb1f9417c80df05da0e1493347e585f2037c17682e714290be61b890c106e214842b780df05da0b7493282f9142e29ac5638ad30d3612743b287b50fca4a9a50bd26501be0b7417382ed0ade0dc417c83850a422c1c5ba869b170212743b287b5229a1f9609980ed241d0be6932927d01be0b9c99540df9722037c17c838515b10be617c90c1142e15bc06f8c21172235bc4a68247053644c434386a50fca2b045648ad70a6a189488286c88fcb0be42908c21142e2e4406f8d6f129a0a6c89886a50cde091c1ce87e501da065c26181710776012470647e5838215bc8e98d7b0bf61f943a18e051c6535be1c28a609a570e1456d4c219842285a5fec6a30cfe2ade2be90a0942f499406f8cfe85f32e4406f837105f234ac19f929d17f90be617c8d2b06e22e4406f8a17070a35ba50bc34b142e065c6cc8d31156e13dc42d8ac0956f17442b78ab71a5a34d40e085350b1246b495142f986e22e4406f82f89adf481453042f98d1215bc66882f705f20c0498384991c7915fe2bf81f30b7d34ae1b88c219722037c8b04a17940213dc5054513a1821a2483c899d16ee2dac2a0849d0a6a46d45c391d305b204e45a784170a26406c3db826b142d2e466f380df16792ba629a870e958b0fb42614abb804a0762330c7af09a90576958837081bf19840ae84fb01be0e144c38abb218248148e44abba18245224c3c4f9153d057606f815d0cc22e442958ac5152a0e1434490c1032e2aec24c870f1ce637842e889871b322ba2562c52b0d122a541c28ac5093a1c3c7398de10ba2261c4d98ae89723037c0ae8661069614ac8da8b91032e0e1419f9291173329a46cc897497230d2497a4a8b86922a2a06fc6611bce037c27c84fb17222dc48608b62972319846f380df09f213ec6958b9124ca4b040cb90c110b62d946cc8997068a369c57b485b8c3a4c7a06fcb9102ba19846f3885b01be14ac0cb90c102aa2d8c7398b0589321c3e407880d0f66354c8c7851481bf054c1ad8b71256a065c0aa8e7301be203c5b187b30a4203b4980914c82ab17446108d991731037e24e8e73101e205c3d087b31b8a1cac258914d07ce155405d80df0e1e055242dcde710b628f2567ca4f262228fa42dc56f172205743308de710b6148407690c1032e05ac09986890a5646d483c929112bf1a244af88e18a561a245828b73093a238456791ec9333127407e928a92bf474c6cc89951332105c24e895f131935b612387e325d1216e5c8815d0cc2379c344852b236a35b483c920510b6065c6b75079837a4c6a42dc19710b60d1442ecd991325216e29591b516ca217442d864f23b2106475c880f102e1ecc3958e2b0aaa154c0b980b325a93ae63f48e729adb2e4494e866102ba14ac8da8b911bce065c75c8d6d1adf2c146cc898c9adb379c330815d1d722e440cb852b236a1a242b78d6d1ade39fc6cc91d913293ae62ea92689cff2d645a4849d262535be5b291d916a935b65c8815d0a8214ac3308de724ca35b4988850d1d7135b629591b50d1215bc5b28b73093223848f6838b06de04cc60e4d2b948643045204b919722379c9328d2b21824b02695cb911bce49948a54b919a5605743308de70a562c7c1c091cf0d4e2e4486988290e560ed61da85549a5705743308de71a564abc34492bb093a35b41c5836d06de0a6c099928b01fa0cba6b6d329249d34ae3308de7142b28548e74acf86364a2a50aca1506862c7a50ac38115e105760ae8a15240a19846f38acf16752fa605a90f0959f0cfc5e74acd933626cc5bf4a1582ba19846f38d2b0a422cec50a84f309f203b419f84bf17d219bc9264a15a6320e744a6829b22621a9450a8acf1ada07042b685c91cfe41e42c44a158d120d2c50a9315038201948ea8acc942b17242e88a1524b235ba741cd9916fd34ae0ae86611bce2cec98c894d053644c43528e831a560e14032927915994c661c28a5ea4f318942e4906e91c3208c41292610eba23828f4c4f922a62d620aec6611bce49e41c2815c9a5713e427d8d2a9cb713e427d8ab28e47396c406466186e2430499292651bce4cb48f4894d21660a6c09991310d4a14ac33093190e460e14953531990520e14575853715cd19862958b9b16ea2e5c330914ca3d34c941b892651bce47a4099932326320e1456353238a562dd4927914d07161edc1b68717048e4c8a8f4c52b06de0dcc1c5824723d2208c41287e326460e145758a6b158e15bc24e9330a6472e6c583856f0bfe4c8c20b932f17394c6624e9318a65f474c5ab532da4ca379c93d5325a4ca379c569838517014a4e64c8381158d3296652838115a54a060e481d1004d49a61c281bd15f24c525c8c38b25010dc6932837115c22e441738b32972349941b88ae11bce2cce1c28b9086e3499467f92e324ca4c94599932d14a22bac2b792930cd20bb45358ad309324cc43da87e5104a49a41b8841715da4c445585293a4ca2bac56984990a564cbc0998e2b0f6a1edc39187171052272c5739331252629aa998c2df0d2a1d92997d0b306de29ac1c582df0d2a3884864532da5c60e14995d265168d2cce9719265166649f4528532982661dca599d26525c62cca993c6a721a92cce93e8b32a3fb14ac71591fd21914c969328abd25c60e145b353238c3a4b3c882d1050bf5) (ReplayFast.packedGroup 6 0x36644d749878c6e066c19f8a1490b3077c6f38155253a216442ed26d1479216694e885910b62f6242cc33f0f6b216c5a2477184e61ed45f2877115ed1ed619f885b16c91dc60e085d10d124c5222ccad10ba2469c38d838b2265077e0aa81df05ce0bb453084590ade077c17682e70cd20b740aa877126221ed41a4856f0f6a351c1f28381148a28dc24c868f1c811ed63da838524bd1ed65938af1164212643478e428ee3077c17682e702aa1ed41a48771130e293a3b8c34910b61dc23dac45903be0bb417382dd02aa29345dd8499070a15bc5988af10ba21a3c762445982aa077c17382ed1b35077e0aa81df08b2217442c445998e211641a190d114cd11661c08c7083bf1ed40aa8a971bce2ac456081df23b211641a48a3e88b300646f381df0a3a18442458a6b0273184424c880f0e1e1e84293904b027211620efc6a903bd2b061c08ab1950a379c6e54a9782aa379c6328381262d29ae7398a698b8a427a530ca6106860d245814a6197862cba52fc34314b70d245794a5994be2912526d25f1475285e1a48b5a8f6b05546f387b5152e0e0447047b582aa379c3da898710bb0e0442e49c5938a4ba24c3c5d1234e0eb438d47b58f6a451c24c88590ba2216c51d86891ce64c541828e2291c30d24527485d8692293242cca95165d1f961a48b648f6f4a0468f47b59942328c30e85d121c239cc1c5880f1ada0db23d5c499092e323238dc61d1bfe39ca32fc3e519950f060cd923882ab05541e082e70acd0f0600c86711ca10576168839f078105560aa815d25c6159e5568385168d144e3e491f6895f02ac2368a7682bb393c00c41558a2615cc0ae871b02aa35746938d73092e0f9429a84af0f3e1ec4994851482ab00640cd851d0ade379c0aa91d907ca2b4c6a585671701055668c8d1716ae055429a86930cbe4a445ef471b8a2615cc0ae8d331a8634542b78773026634dc0aa841720e61ed43db8717180a091c4a68be72606379c5b3415d9916329438d91d902b91c6e558838118f5159e24b81c12611144e00c851d0ae61eac0cd85130916159a289c51315d60e143f2451399ea144c674465fa6060b7c3da865f0a2a1c6c09992cd0961144e3498de70a26187457683851739215e34986610d9121363d08e568f571eac0aec15d15d51f966f38b9a8f571eac35e86110b8249ea2b3c5470acd1eae65287ab19760e0457647ab8c3a4a4c34985128f4744ac3214573803215c62a38dec8a2714d428986c90266208c6b683728a271a4c29a849d23fe1b22137c3e5197d05761c08cb882ab126424e8d3281bf171c30d826e8033006406f92651af2055417382ed17f62e0a0aac01901be2b541c28de71705037e00c80df15be055495992650032037c6c58d3d15be35ac3d18155870a2e3206fc15505da0b9c06f80190a2505560aa815d240a037c00c8de70a270dc4531838515fd0dc619f8b3e85f30a6c62d415d82aa4a7400c80df1bce0d8c0aa82f902ba065c57f8345133e36645c792cf10461e843d992fe85f32fc419f8b7882bb0cfc1c28a6282ab037c00c815d02aa0064868927282ab037c00c81552562006406f81550032037c17c834317c21e8c5f842f999061e8c64e415d85da0b9c0aad1791b1d037e00c926515c22ccc173815c8033499406f82e705da00640aa91911709055606f867d02aa148417c851306e2006406f82ed1add144e1b881550032037c17682e7148e144c6c44371a4ca006406f82e71a562e220aac155070a037c0aa837100320bb4530415586e2006406f82ed05ce291c57e8345133a216c5c389b31099006606f867d003214840aa82f989e6346a0aac0df05f215c40aa857105f249945bd457180320be406f82e7149a0e0459790c105ce2df42908b7101da065c0b5813306d6307200cc2f901be0bb41738371003213ec5f18b628033037c17c837100320556176838522f5006606f82ed06e20be434482e705ba054c1ad8b0310b2215c5b18343165e2df49618499032e0554739880f101a1e843d992611b8a354c2588e2b0ae215cc1f390d3017605f400c464f94b639ca17cc7ab2182193c3f282f901be0bb442e84fb23920d2c19f89af10b6065c6cc8be490bb193c3f282f901be0bb41c288e08c9f1eac86087e505f2037c17682e70c9e13ec5208af710b60d140cb8a148c9f1f9417c80df05ce19a416e885d148a2904295864f236a105c567485d832e15bc344885b20f2261c50a849924c2203c42e4a15932e36645b2485d8d1241e40cb885d1d71261e741899a92bf0d2c5cc47ab85f2037c17682dd0f56257c1c29319130e15bc344852b236a0cfc5348a5d23a6127452c8765082e1ed4833495f8f56037c3f282f905da0e1472d88e194be14ac8da834b032e0cfc5cc47ab81be1f9417c856f05da0b9c93287ab255e23845228a37258246d41a2895e91c3037c17387e5255e1eac17682f915f215bc93288e1258241e48da895f8a4203b40cb816b0266257a470d2af15f24af483c91b515991eae06f87e505f20bb4173866905ba49948f492af11c229148da87ab2622293a470d2af15f215bc50b885b0f56148c98888e08f572be43d58af715ea105c32747ab8ade39fc24c864f24c2105c3d58823142a2d2a470caf911c22d945b981330932065c0b5865f01ae45c250bc56f16b62da442d849716fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200e3108ba703c61f241c587f71cd10d4618c8cab10060d426bfc0f3061d0d9e1b38dd69a3710d43204be987420ef23e9c621227a399490947bb8af616ea3a3c5cd24511b961978119077514f6234818517d1143e1c581e10661132638a882686cf0e2c68d424985a642120f1d19b235a44f20d4c5750c3a1a241a2834d0dca35fc6eb92a3030a06a432187f70ff21f8c3af8e6d0bf6166c2ce84cb03c60d9c124839b0ece465c6b54367830a0d7c3a341a98d1218742ba86e51bae4a8c0c28d7f069a0d14157820b0b3a1f4c3af87e30ff239b42fd929b08de152c0d48bdd0992143c29e87bb026a0d7c1cd41a986ce06a43a3c747227d35fe2ba861d0d121c6c357820b243534b605a846921e11c5e2b787130e2e34b42c447a38c3a1a241df838b1bae209c37387a29af7013c5bf4cb58f7e208c2a986390d9112d695580cb004d0c163e487a10b1a0c1425a4c07980e32d419d8b96864302d41904d7980a643b26b9cbcb179e2f349108bd0836306c40ff4d6f8b5a4202446c31d111935b61eb8d231be215ec2084d6b88da0f2c1fe47e783061f9a6b3cfc51f5613447e34d5d8af631e26aac0b9093e13526a5c47503461eb26a3c4130c0502fe05f80b90961350e24b84d29a7b0ee412146db8a562c12170c2e10db534de16e86da9a6b388c3574d338f921f8c5d38d2da5d206dc123828a9a57184c16b86509a4f02241484d1b85520ef268cc56d1046209441387c90ebe1b9c8f74c798c1e31e268bd0cd03b5345690a9208928f1a444a34137863a04da5c9c60b172526f604289bc99e714849754cbf8d42394265cc4cf2151117602a8ec088b71174361845a99570c647ff4ca5a3f61d5471a47ad8b321eb48414ca3839a347a650c11105d60c2a645c1b70b1931ee28390f698c307343604c21859a0eea0c6c18d0aa930769158cd6903f207c7394c178a564322602c10f081613b25fdc10906692fc635281f9253129ae5359019076e3f4a5decbbd1b11297e52f8be7963e0cfc5d941b583e206d25f2c19b155d2f8e35285be97c312940a84bdf85e20542534cd5514d2359a5e1c027028e4aaa5ddc2ed264d2ec6353910c975705843b94b2797560d345934bab963e0d2c4e94b9b85ca312a5ccc62f0c09198e1bb8a388a73319427b8c6689b3198c29c84d8972b1af442c4b938c5a18125c8c6a323c12e3614d8b8c84eb09d48088f8d04e23f9213acb9104d209d47c44b919f0a09b47f1413f872604fa5c6c5bd142a1afa5c2c6c523ba05b241ec2930532181229cc29d107a09b429c41ad835a09925bfc3d1004d2df661684fb184d29e61c2837914f10406080800d0e692dee16b829096f317d41274b7187ba10a25b4c67d06152d8e1348a8496b7043499382a11b692d5e2688e12969b27ac47a89f096672f2c5e884fb17b52b5e3528ae10cfd299e5338ad696530e445d04b278692264a583c3cf15e12c0e56f925d13552bfe508834719312bf61a589d895f340647f5826920252bc617482eb004d2b861778ae0907f012441f4aeb821204a2570c2f1004d2b7e1c98397137d2b6642c865100bf0a9402f4165a02e40d41b48fcc82c7058c0b2813095af308c1cb8bc694d314b46a548e1a3d629a23dac8e10f692b468a5834915292b3e0a8816e959b043492384e9094e102a564c0851c752b06086832e956303ac1874a9786920cec5ed4a9598ea2a2e63284fb18d529ae1d683af1fa129a669685351a69299e1c983911761298660b85351829296670382270446084c7864a178a3a1fba4dec52308c123865ca8ea719551ed65c4899d069a2ca222fc45908bd1e7e6798cbe8ae7183c6e0445f937a2e4a22cd2c51afd04f609e801903360e7c1df413d827213cc00c851d027a122c22c413d88be15cc09e82ed25621ed22b9c45f027a15cc470879f150a0d2451e479f85da1e7c42d89c586922d123cfc79f0d122c7c0e08e330f8e354c3888c730c3a27146eb48e185da4ac23f2ce5d18e104f622f813d21a21ed209ec45f0fca04f48688a8511c22a1430e868907660ea490990af1bad04f6868813c8fcb04e422f90d10fca1a9c8d4927a8fcb117c86887b50272117c86885730fca4c7427b8a8b14851f963f284f7070a216c5b947e5942e296442d87e494b315bc5918c8918fa070434485d10c3a14d42c491ad0d91285e50b8c7e8ae7117c2b990d124f515ce09c84f32196117e09c84f3003214742b9861109164c442b586690ee6058c5d5845e8ae715cc971932125c615cc09e8a60949b318466b4573a5c649ec00c8e4f0ae5285635185ba930f0d243cf495f83e23a623cfc5d118e5077e123879e827304e4860801903be066400c851d0acb151c2b248598a3a1b123daca9525591e7e20985fe8ccf199c5cd4771838206fc4c54459833215aa1e0c6712175077e00c8507027105562ea85d113f104e60ef929d02720554971827397ae0cfc5a141398032077c1e0801903be04e417682e705ba15bc0cd81550ee204f422c868909321b6c51e879f240504f61c287b4827300640ef819b02aa379c42c8637253a04f41398a590272257c51b4139867e0d1409c413d8032261c09e868920f20e1409cd1d90032066c09c8d99132904e634480190a3a1844245813914d21aba09ec19b0d1241e409e868920f20cfc4d9899a930f066c3449079130e) (ReplayFast.packedGroup 6 0x3e2e84884cf0a5d3a2e057805c8bb317641ff4e2185463d726a8c2951eb9311e05a863f091114be0928f6c8807493492e8ec6879b08846a8401188ea1db48c3840300223da429783cd1edd1c0e2c891dd188e176638185d88fdb1afc7b3426b80de3e2a00bd08b1ee218ec934859908ea09ac0588f59024a3db435685dd0fb24294873801684d7422c7b8863b08ea1664934842d0fda18ac2f987510552388416183951ec63a2c3d683cb053a09ac7b45269841e080c1068f711eb6422c7634ebf841618f405a842d0ea249a461f442d8b3211d48cb9173002f0ffc00b908284d73d841358ec7015a3e22153c443250909ae7b08f5f034e16640f4873f0c3207848458f71054e1e0c2cc847504d63dbc2168f59024a3db42658402885b02c40bc904884d73afc1358f59087e10b2135c78304d53afe0d38595041e07a439f878300de271c23a8ebf1ed602c47ac826b8abe09aa89dc4431ec9424608c8f54a0db0254745863b0b26083c3f581e922e61d441c082c2a093164c1078ebf1c6b01bc71a4ebf8f1e3a2e0d38e35853a3d7a3c8c1371ea91cce2d48f710b6a3d74107858f054a0a7c3188f631ebe224c8b9875121223dac31f8e348bff4a947aa443f831205d40b98f551eae41b491143cd88ce0f343f68733232e1e541ff8321078e10cc7458f64879b18f405a84670c5617cc1e683ff232e1e6424485490a850f361e2843084d73afc70a4011878e3d9400883c50c7a02d42338059255247ec96a870b0e9210cc135862b0b323d7489d8f5b18924942160c2a11ec509ae1e583c7079a005c00880b508ce016421f87910e2217fc13582c106ee41224e3c9c724da088c61f526d8446271c31e80b524d30e0415f49c788ce1d443a68757232e1ccc3838c47138e0c841e283cb0be610cc2158f68a4cb3d8431e8201016a49747b892670eaa38d49328f62a4cf1e0437a8c47000e0172932cf8924bf0a847ae525d816a08047c48f5d0c7a08b47ad802f00ba1bd43aa82bf04d2494614d8f5ea49b080411982391eba352c7ad524785860edc7ac522b849648a61028f5a849f069c1278f670416420a127c1a721163d6c101826903d2163c6e88f690bea093c53e874f023244647ac52218812487627086c71edd48563638f628b4f16641e38475080916862d385a0a353184c16a91a89f473a3c1bd8381161131066418391188104fe09f8a55072e29b2272c4e50cfd3a3e1bf838506f229b221cce8f1f4610e47b54e8f887610d47b44de1815e3a3c6f047238e4639ca907c21f13e54826233855109113f86086850c9c4f028c7134f1d808a03ea3cbc4351bc217d43cb926b083d378621a8de08613068c18447bb8c5a1eea00ac9cd08ba00541fe4f019e3a3f841138f009e3b087410f8f1ca40706dc8424e7981a20522594c393165126464c88e7913bd47fe1c18377120147de34992d6a3e30e041c188b4a3df142c2828540a3d711f42ab51e9892e13dc25851e1816a0ce283dc61520f5477e338867b0b71446e338911a9bbb1ae40918ddd0d6547767ad85851ec94766091830a9e173c2c2fa8f1ea3ab1e248cb83fea39f07e42df867b0661472624a865d25ce3f8a8dcc1cd15611fbe30987eea36b47c473d51b1832e03b42cf51ad84be022414751a9839a0a2a8cac6c11b72012c73651918b861afc301518f87ca39ea13dc27b2365461690e876aa2f7170c2f45179833a14328b8c34513252bfe08d833295fb2bfc1a48afca2c32bdc1a28996a2930d2c8ef40b98172040a56ac6810d0a117a4c0c99d170606f452341bb93022b540dd8a1c935f0d2c4d7514784be253289bd04b026144ce67b918519a544c61c28aaca2570e1455242cf859e07d4121510da25a04c2732c0b51cc9441697d8dd6a1ef183c2bd86049cdb097c13181d89a37186c68d8e6c8e2f0aa438b49278d7e249a476c68311d943be15085c2a1db0b7468f50d39b8a460a3f8c01d0fe143261748d1ea16305ec0b98edc9eef02b40d2802f04d2086415d8f77038942be25090a98d4e043427650a18a563ad2330c6930cc21b3283cc4970d2647b429684f50cc141ce28e814aa0cf1b0c146504b807a022a80dc047011536762508d9ca02338dc28c84fd009a12f25c9c57b17253f8e29084c29f8f171c310869121612afe3168abe9f8b0c640f64fab8b2a38827c4c475226d3e162958d530f624bbc3644f0d8bce1ae2762c5950b323ea2610c409003e01a41d08c209b0b3d947ae8f6708ea068c1e387ac945f0b340344a279b0a28bc51485cd144d28be2e485d1145d36162e785d50bae3612760c22524dd1d4e37d87529d731d5415d4ea784da0aea741c3d507e539fe37d819498730e2c61c4e69867a295a72dc01b1cb539968778c3e8673069413483389cbb3d847ad84551ebd396e01183f28b673d8c7aa8f571eba16cc7af4e57859a0f0a721c60f142d390649a852b126538f61eb84109c77075c2138e2385ca012c1854e2197ea0ffc709c011002e1e3a706c47708d6154a703c613051537fe31185310d9137b61cf919518b52bd66f68bb506922bd26f6c343067e2c8236ac10d025d127e24f86d49bc311942424dcba372347a6e0caf1004e03941854db58afa101c2df4da7892e13dc8d884b09b370b945ad4d8f9c421b325cdc6851735362635d860d0fdd144e30e85131c65)) (q (ReplayFast.packedGroup 6 0x1fb60608f5902ea016488a800d0bed063e0608f59016605d437d86ff031e0e1c1a745858636068c10281e70e7645cc851919f0a5f003488a43ab863603047ac817507563d740d1820503ce1cec8518105098e13443f643ab81823d641c5852f1eca4374100822f1ec20eec2c2831b075e099c1d587510e720bfc1a74585875e2d8c928452f863603047ac83af071606dc2978da90b0a08cc14a83bb1ec2085c0db899113070a6c144458581823d641d7838b1ee2087c2c289f318da1f6611783ba8a5f030414a83bb17650d7e18d8f5485830a547b040c1858208040608f71043e459c7ad42c182320d7c1508f6301823dc47aa852f1ede04947b682951ec21f6418d82c08fb30d7c1518f73052a3d841508f630e721d443ac90f503020c6c1d68c3f020a3dac26387a78abe1512297c35f05423d8c29786c71ee517768ee89828a5f0a8c1afc52f1eba177414f8f5f06be13322eec0c11ee23cd40928f6d0d5a3d7408c8f55063a1e9c0218f730b2608043ec8f5b03463a4439f8709197217747b386370c720f3c7b583f5081238dc24947d9824a3db40608f711eba3dcc2c987a7040208d47b0863b0fb13cd60608f711eba3dcc2c987a704023e2c79a47d98d5a17743ec90e725cd3e2e0608f711eba164c3d382010c763d8411a8f5b23ba3a4439f87090a5e1ab42ed47a79eba1e9c7b98f8b1ec203047b88593024a04647b68f5504261ab418e81ed0e7e1c2486e85930bb6092c8ee4f8b81823dc42c9820f0c763cd60928f6d02323d54356831d03da1cfc38485dc8f4f3d7414c8f61024a3db414f8f5f06bf069c0608f71041e04647aa831d03ce1cec15286ff1ec60b061d687a6818303047b382c1249a3dcc7b1835f099b0a647b040c181823d7411992ab003e01a2060d08b1eb607849758f631e6a080411d8f61063232ac1d6873b22e6428c37f875101823dcc14f909b1ebe0f5c1348125057604647b692bb099a3d52060d08b1eb63cd410092eb1ec632ac8b987510e761bfc851823b1ec20eb418c81e1187e3dac08c8f5501823db4266cf6301fa06041978357020a1334830855f1edd3cd69758f6303c201a408c92b11eaa0cbc19189ac86bf3cd47ae835f1f1642ac84851699eb647749074809901204123bfcdd11ed1188e20583cf1ec903060c083ad024a3b1c05680c104423d748b4875505860a6c7af806f22d6188c3bf435fa1163d6c1008cab0e6e29f411d8f6103460b047b9835f25f70a7c7af435fa1163d6c134835f227d4bae9758f67249b0b0492652eb853a3d7c8458f5b25f608ec7b081a30402078497581e70e6e29f462485f3054a3dcc2fa8d231ed14bee14e8f5f21163d6c14b82051ec20a24134897aa5df164c92652eb9eba0c7484852e7912607b47af9221863244ee14e8f629d4b44ec24841ef9ee618f423580b50b1e131c9108f5500aa06040098f5d053616c47af8e190e0a18ac2fa8df11ed1004e0c0805506463a948cf809122e6004c0f74ea5801a003c75252d785424b5675f8f5ca443101c91052cd80de069c33a878f1eb6080410691671d8d37e67b9847508e23d9c7b484071a4615ec6fc42ad88e20ab2962c28904d208644bd52c38c6e18f42498f6aa5833d541958f62a57b13847b7527f88d249fa95dcf691ed602d47b0896b0476116c21b89e8a56b131c95d92b50b263dc4845911d1eb54aee39d90a3063a041295ac31d03d948a6100916724514ac6020922882031e643ca915b02014ab6100908b00d23d6c00f92ab040a3d72955c5ad08154aa65579222a54f153c66f52a582ee1cd2744c3af02ee01bc2fb8e89246e054c36f839b1eae0d6c0a44e8d80de467a3cec311065a3b1c3ce8f6708ea3a34710ce211ee51e76086840f065a3b1c04b8311254a3dcc2388f690f3a07f47ae52a58b1e0a7c2da8f5f1eba43fc10883368fdb156c7b7432d823a0cb23cec10d0fda0c44746432d821a36f46dd81190f3a3d8c193832d25323d9c23a924ca533230c204479d8f3a04c2746c09708ea3dcc14f82991ebe3d840d3820d066e079a3cecf59021a0424188809f1eda0ebc6108f6708ea3dcc151829f05323d747af8f61034e082c04cc79d0132054c0a58f569843308420486fd081e007c74680690a724a5463a4deb87a637aa93cc175023a3d52201c0b300b2119403892791ec2100c3cc919f02ee05d47b18f552526482493952938c7a493293cc479082625ac22d84370476422c4f48f5b040a35426b5d2791edd100e23283cb232e0ffc6b584c7080605dc0ba81731ec63d547ab8c3d06563d742cc924d854a3dca201d24d00b201c423282a9079645cc0c48403076e085c73289d31ee60a941dd4403840208cc2018f5d1ee632ac945c2a51ec54a16392927d876e065293cc4d109963d54939c11d1ed90046008848893073d7c7ad8f61051209a410d8982a4db20747b28d6b24bb41f47b450ab9e6a3d7486e8f65041642ac926d08b1eb542ae18e81a3220242ac39f878310393cd6160877f85463dca160cf8b02323d549268f611e6a3d741198f8b02323d549268f611e6a3d7423a90dd1eca20743bf90a324ba0c6c160525d820a06041604f3588ea49a42cc831d03da1cec39f90a30f063cd4081524d9f1611d44b58f65103a1dfc3c090a322220a547ae8599063a07bc0098102a30f0a547ae922b1b09) (q (ReplayFast.packedGroup 6 0xa7c7af8845002e3dcc1518f5d00ae032c7ab82a51ec60a7c7af8369034e0a647b0906d02fa01b4011873722e629f48cf825308da17cc085410f802e3dcc1518f5d053e3d7c14c8f6120da0a947b180cb1eae033c0668dbd1b76163c2d785a11ece3dc41078600802f005c7b0829705260a547b18f5f1eba043c39b824f0b1e0c6487f424f821e1cdc00b8f61052a3d7414b8f6305263d7c13c8f6706321de2087c0cb1eae005c7b082971ec60a4c7af8369052a3d740d3802314fa094c2f985f5021710c47b44017819e033401180211b7a36ec00b8f5d02163d9c12785b70822043c0ff424f82163d9c00b8f5d004607dc205410b802e3d740858ec70442014c0658f5705423d8c14d8f5f06d241b40be806d08ea47ec3aa824f075a41b419c8e911009093e0658f57002e3d741508f6305363d7c1b4817d00da042c763805308ea0334110837505520eb473289bf0d8e3dac1dd817fa0fe3dba085c0cb1eae005c7ae82a11ec60a6c7af8369019a0dd400d841d1ec603047ac83b120da0aa419c8f5b04560eec4df40178036005c100820d1971005e836817d01963d5c036802302fe3dbc23b810b1d8e005c7b392dd20da09ac7af829d21323d8a00bd06d0b3219d47ad8ebf002e3daa085c17d00ae032c7ab806d23f644440858f670f72420a085c023021610220bfc02302fe11d43fd8f6682ff015c836817d01963d5c03680cf019a008c8fd911102fe3d8c0be80cb1eae01b401187fb1ece166484c417fa0da0a748248f5f1ee2069c12790831d8e16ac7b3417d81963d5c06780cd0046025404f817f02e605f47b78f591ec60a94060829705423dcc7638f611eba08342d58f891ecd16ae6de8dbb0f1e13847b885ab0821352e1088ec68c0305f401181a706d209ac449846d0e6e3da453e84310be6094a272c4110c021392660c4e1082116de2d885b70cfd20167b8822d1eb51806300843089bf00946de8dbb100a0bbc93a84df08112016010811109c220147b74ca585263d7a435d06110d530c67af8f630dda439c108884496c711d42cc83fe94e30834843479581823d647b6855108f20a647b0852702f215a423490610f2a37442c785b51eba21fc33a479588f23da43ca8f5d0b6a102c1e7845b086e33023cac07108d2418402b86751c22163c3ca840b079e10dc241452f9eba068c7b390830e7e1e0c70a8d6b1eba3d9c0d190830e76428c8b9847500ae03047ac82091ed641845388f6d023a49e47aa919f063a14ba538d0611eba3d9c0d190830e7e1c1c0608f591b0a482431e86391ec225ac7b8487b84123dbc14c8f73100b0a5c90a47758e7e439c3c186ed07fe001c0314703a0c20164060896b1eb23d940bc91988c8f0a647b945dd852a3d742adc2990b323dca10dd08b042e3d6a104c4d71ece03047ac855b1ee217747b080b104360a94151829f1ec63d747af8177076208242ca88930e7645cc37d8751032a29c4161421b9ec23dc47b38f730c76191c86e91671eb6086c38146479ee23d9c7b985911ec2191c14d822b03ee3d7c1448f5b04d22a9a323cf671ee63d847ae8017047d17767b88f6701823d6414a829705323d747b18ec50b7a08244fa82cd075e31ba2adc4d71ece422c7ad855b1ec225ac7b28295078e0a647ae8f732452352a2add08b1eb6135c7b380c11eb202c42ad90dd040208cc7ae83b70bba3dcc15286471ec6124c0bb8cab0a9239fc39d45dd81823d641db81a30162420c39d91730df61d447c582c31ebe4b0c14e85491ec605dc0ca455b8552422c7ad84d701823d641db82170ab63dcc6c2823305420eec4e9455b81823d641db82a91eb60a9414f83bb1ebe0a245b144d781823d642ee8023003e156c7b880931ec20af426b812b1eda0edc2708c2102210af600f80931ec203047ac80b107ae3da403883cf1eca0f640118dbb1ed6116c21c8465057a3db42a8848310f61e5439a817502e63d547ab880509c204446288150857b03047ac80b1186249e42d485ad1ee63d7431e80570e6a0edc10582bc8ab717741eb8f6900e20f3c7b283c5003e03047ac855b1ed6116c21c906108ca1dd461892790b1e329414a829300d23d747af820104d5329643d8f6b20c217147b0863f194a33247b182a50ca91dd67b590610b8a03047ac8f6d0aa2330424187990eea42547ad824b1ec218fc66490910ad5156e2ee83d9004603047ac8dbd1b76135c7b6855b1eaa201427081111842312c1d783271ec5156e88c84d789ae156a2eec40b256a3d742d681f71ee243748b3829b052a1772104c209041e3d6c1258f60a56b03047ac840909c23d540ba84c70816163c9288f73054a3d8c1918105053e1c647af925fa22243fa928c0c11eb23d540ba92292569493684d8f70a0c302bc0599060a41f08443c351dd84963d6a88cc0c101fa04aa855c2a9047d42463618656a0db02c405690619eb203047634f8b84d2446279ac31b1ec52c46588806f24a13a4631d82c29d1b062407e81269b531bf47b247b98e6a00143dc478f853a0a8414b8f5f1eba3d8403781a725de02b4836878e997301a476347039eca0f1c38147ed845e08cc7b089c71ee10eae1d58f63040a497a1d5c0c11eb205d402c83ab1ed6119c05985851eba063c10b82c0831f01640608f5902ea119c05985851eba0c6c1d7818f0fda456c4c8ce8d24a1) (ReplayFast.packedGroup 6 0x3d640bc81731ede3d5c954853e84f309447b3801702220cb408e8f6d01823d641048f6f02f2153426582791ec241b41db81950e52465c93642798b8a033c7b9908b1eb625ac8c34251802e044408e8f6d01823d6426b86bf1ede05e410a8f6b18420edc127c87b1ec108567b4847903ba3d8411d896b08b610dc95689e883bb083c060906108f207747b3811d09ae3dbc2b4846901823d641db81950e4a0aa410a873500ae21cc7ae821b85420eea10ac06f10ea3d7c14e83ba841f03047ac855124e5077608e80c11eb2119c02c90611eda15441db81dd032a3d743948725041610b439a80d181a23dca0eec0c11eb20edc154823304360f0c4e9418387f20a547b0821b028905f623387dc828b3d9c96a80c11eb218f4233805920c21fb40a28755023a3d540ba83b723f6210c91c8840828b03047ac83b7187d04d60c181852581043e160824705523d7c09a810f1ec504d60c4805b23ad043e7b08189062241b4029805b002e3a243ce812682173d94018820d252637843bf41079eaa06042ff40d3a4a23d72048c02f20da0174376914118923e240488f5e819f0a647b88f6120da0a9414f82a31ec63d7c7ae8319075a082c36e917321ce1d4437682bb04d23d6c845926f1d8d02863c88ec6812f124428d849280073b1c8368f61012e0a6414a82931ee63d747af8593042a224c00187751ecd000e763906d1ec20a547ae821505323dcc2c982931ebe224c87386ed0e7e1c2439d86ff052e3d8c0558f590006046c7b6831901421ab41aa85db00c60bdc0e1802900623d6c0ed80cf1ec9000e7aa906d1ec20a547ae821505323dcc2c982931ebe224c87386ed0e76428c14b8f631312000c03140a19d8e02ac7ac85c5014209047ae831920da3d8404b820105323dcc2c98fc50e76439c37f86ed058e046c7b686ad00c60d543ba802900620bdc7b38f6503ba033e26f9080817b0eb4748409582a23d5a048c29b1eb9018637a87550dda014c14a82a305423d847b98f6320da08945f683951d21005e00b8f5500c23d9c048847508e6119c7b98f6f1ed641fc7ac82a305320a947ae8f611ec608243b78ec68123024405e8f5d00c23d9c00b8f55012a033c7b9859900263d8c14b829d1ec23d7c93492d711263dac39f87831c2e169c7b4907d1ec9025604880bd1eba01847b380171eaa02dc04a906d1ec2034c14c8293020e3dcc7af87190b32497a067c091017a3d7400b8f55016e0a9414f8f631ebe06041918d708123131c04885471edd02f60488f6f05363d7c03782951ec241b400b8f5500aa0a847b181810e6a1c9405b80bd1eb20ec44e68181098e1b8c29f40bd802e3d540488f6f00c23d9c05e84c7099e15747b640bd852a3d8483680171eaa0a847b1818105363d7c03780ce812302447ae82a10179033e05b89cc817b02447ae80a11ec601847b380b7002e3d5405e87e722b602447ae818300aa2642048c0cf1ec201847b3810b1ee616640308f67002e3d5405b8293052e3d7c7b1832301221f9a085c4cd019f005c7aa818300c23d9c26880b720da033c7b989cd01a301bc97d40cfa0da005c7aa818300c23d9c268859924d22fd47098404819711cc5ab40a1a0da0b02030c0cb002e3d5406880a11d8e033c13c80cb002e3d5402a85b50b5a0a5414d8f731ee23d847af82a10c7641b41128f630302018470c838d02071d5416140a18196005c7aa8f35002e3d540608f5902ea033c13c80a10b1e0a5c0fb829d1ec23d747af906d2599033e06580171eaa3cd413c8023053a0a9406740d3802e3d5414b8f63052a0c8c7ae40d1863a3d72065c0171eaa008c00d84090816131c2c780cb1d8e03047ac806902ea08040fb88091eb9032e06880cb1ec10346011840901a21c6485191110de6040c0698f5c820741b49248ec11eca35bc7b840d3841a29c400281e681a3005c7aa80b7098e040a065c0171eaa02dc0118295052e0a4c7ae8f631ebe102420584c70b1e0acc048d12121fd01860308f610122354205ec01706bd024600b8f550646069c0308f61030201bc02a80b7004602443a2919f04a618a43234061802e3d540c0806f00aa02dc01180bd1ed201847ae832301221d9c8cf8ba308ca11bc7ac817f1ed501866dd8dbd00c23d5c06880d30b6e09e205ec0611eae034c06880231b7a36ec05e8f5d0b6e102a05ec0171eaa060405b8023034e0c8c048874504a617cc6914091a2b645cc08387df21fd018600b8f550716091c02a80230266043c7ae81a701223da469185f30b660184107924d0215024605b80171eaa0604065814500de043c7ae832304a23dbc0d38055004604d420884c7012202f420c8876826b163c15690ff1ee61cec399923717463d62087c06f002e3d540c08055048e04cc0878e190e0a0a8c7b981350b1e16c42d68df11ee23da431d85f50c5504d600b8f55030202dc0118411098e0c6c048410f8546042e7b9847708e23dbc7b48d6d1be219ec26e40cb802e3d540c0824700de0154011871f0bee032c7ae840b0546008c067cdf90811032e39081350e921c748b981a706461e140f382ab0dbd005e05b80231b7a36ec06580cd019e3d5c036817d002e3dcc14c82a5053e0a8c7b08f631ebe3d74836836900ae043c0858f6719823dbc2728f690a2211bc3c5410b802e3dcc14c8f6105463d7410582a51ec6)))) (q (q (ReplayFast.packedGroup 6 0xa4c7af80971c1210cc04c81a7052e026c7b18447089e3da47b284710bea0f2420f87890f1a45cc3a490ff072e094a069c09900063dc47b38101019e19347b980d3052a3d74248809709262f940a2843308ea0a4c7af809b088e3da42fa91d5083d026e1498f5f052e3d8c1d3800d1d8e005c6dd8e810292084404d414587960f1c7528f6881a735447b380031ee20404326817d1ed2060c7b283c7019e3dcc06981448307110c248417d9ece000c08080cf1ee611d47b8864d01320f2c1ff877b028a29f410082db0526099c7af81a716f1051623a87ad034e3292081c211112504067b582951eba3d9c04c8467001a3b1c830920e81a700346a54099852a3d7404c855b1ecd02660018f710b1e02647b5864d081e124c72785e881a311e421c8de107923a2c30d86ed0e62107a04cc00d1d8e000c7b88099046e3d6c0178201052a3d741498e8b052e30c204cc2951eba163c0018f7101320a647b985991ece37440688f6b0c9a382484082db012e1182068c29320c2000c7b882991ee60a547ae85991ece163c6e88f691ebe188c060c47107921ff43cb409985a2000c2c785eb1ee1024e38086f48007354400185930c8d000e0068ec7044e003476382951eba0a4c7af800300ab0cdc4494043a57a3d5200ac269057d003600a90dd001a3dc48b39168802b00547b0804320c221ec7b54043802a3d841178f5d040200347b880c11eb20a6414b82931ee63d8c7af859302ee09ac235847702fa3daa00ac201001a3dc40608f5920da00547b5804300aa3dcc049822b1eba015c2c983b703ba135c7488f6f0ea21d5423b917317e647ea049c00d1ee201547b9863b002a3dac83682a9040203047ac8f5b01263d7414d82a103ee0eec7af8289076e077403782690fae211c8dd86271525024e0068f710c7641b40608f590b26068c0f487eb22e609a43a88f5f228644ea02ac0c11eb20a947b1817707620a8c7ae829f1ebe069c100801706320262021d06d040203047ac80171ece015402180931ee60a8c14f82a51eba3d7c7b18893076205dc39d86fb0326054c0a5809b87323d5a049c043002a3dac100800d1ee203047ac863b04123dbc0bc80930ea60942021cf6700aa15240214055801a3dc42ca85911c41010e7b380151ed608040068055008601bc4428f5f053642da02ac47302f9010e0608f5900863d8c02c906d254a1d344e7809280870164836800d1ee203047ac8e35054a3dcc31d847501261d3439a81790a863dba00ac201001a3dc40608f59002a3d741158f5b076e01547aa817500863d9c4e3818f25163dca021c00d1ee218fc83680c11eb2010c0ca81030e59010e0608f590a9e010a02ac20f01823d6400a8f5d076e08ac7ad800d1ee218fc8368201023a3db435680551ece48243cc879b0e721cf43aa83590bbe0704162405588f203047ac84d71ede15a423481790f2a21fc43e8e651ee500560068f710c7e08040608f59002e00547aa820f00aa3d9c04987570e0e311c3be8f6f09c20cb40884093a0da0304923405588ce16546238799232e45cc4054015a0da08040068f7101823d640ba80151ece119c7d54015802a03047ac817500ae00347b8863f20da49fc021c4d71edd00560388f6900de3d7c04d906d0d7e3744263858f002644ea006c0c11eb2024c7aa805502ea010c7b59061002a080411d823304723d847ae8f5b076e0c74880873b22e6444485186fb0ea2445412882c3001a11ec8fd401580863dac83080c11eb2024c7aa817500aa08547b080d31ee600547b385a92136374415e8f691ede38442a79284802b03040498f55002e005426384d11ede03440368f5702962abc29f40d1842a3d840498f5500aa03047ac817500863dac83084670e6a1c9400a84d11ede131c93e85490a8900560608f5901263d540218f6b20c2119c0ba801501a2034e10a8f6100863dac83080c11eb2024c7aa817500aa11ac31e80d31ece05147b69209099e04020a2cf6700863dac0c18f5d24d2051210ac0c11eb2010c7b5906101263d540ba805505323dcc235824b00d23d6c00f812b042a3d9c9558278842b010c7b580931eaa0fe40c183ab0a5d010e12785c5019e3dcc0498f5501823d641048f6f08ee422c7ad817500aa41b40218215046609e67ae831d220216148b98f631c6a467a10ac5c5019e3dcc069c09300d2007c20492ab01a5010e83685c5019e3dcc0498f5501823d641048f6f08ee05d47b3821509a20074021845d1eca169c1e38f5d080a08cc2c78b11062207fa049d2730b8a024c7b580cf1ee608247b781dd21163d6c0608f590a9a21ec7b0821704a21cb43aa8f8b1ebe1b1c89d4251a0da49f210ac5c5019e3dcc8458f5b00d20804119852e83bb03047ac817902fb08247b7409382fa03047ac80171b7a36ec049817902ee05cc7b78f631eae13842718f6708063da421f842902a20dac1ef409382fa07747b0896b042a0a640498f731ede13848c391dc842b03047ac8f69080608547b340938a4e07747b080c10476083c23c817d05323dcc12884db01260f5c2b492ab13e24ac47ae425188d2149c0ee8f6112d63d94107906108f205f426380c11ece0f1c1fe91970f3212243108703023a15a443f417d802e044413c8f6b018209447b382ad03ba3d8414a8f5d12d63d94830832d0bba05f49158bf4855b) (q (ReplayFast.packedGroup 6 0x183c12f8606802b009c83483ed1fc5004e30a8ac8802319ec3368330801f348c22d400d9c06381486c8d12800f01245bf400589f213ec63e4003801a3b1c0088f5d001e000c7aa81811ec60a747af80530dda439c44640038086004c7b58015000e3d9c00180111eba0034763820d002e044418880530dda439c36e81e703da3d7c002858f1c7a1f847b48f65053e03447b940538086004c7b580071ece0034763800300223d7410680611b51010e0068ec7000600447ae820d20da010c7b1829d1ebe014c2c7805480a7010c7b180131ed6001c7b3800d1d8e000c0088f5d2102042a021c00f000e3d9c0c081850085003e0098f6b002a000c0088f5d001a3b1c106906d00a63d7c0378f65006201846bc86ed001e439c91081e680df001c7b383cf00a63d7c0098f6b000e3d9c001840b053a10247b1829f03dd014e0098f6b002a001c7b3800300223d740068ec7041a41b4029806f04d6467c2c786f10c4601860188e8a802700540038f67000600447ae800d1d8e083483680530026033c14f8f5f00de01848cf826b0de2163c571862280c3004c0038f67054a0182009c0071ece0034763800300223d74106906d0122163c8408f650062004c3e187888027001c7b380910b1e102c1e2840f00263da47b9807100c20a747af85f5011a3dc400a8dbd1b76107c2198491091e192c04a8f6f02f215847ac409589c2157c75b409180263da47b980071ece01c4030829d1ebe17d40088f5d034e0054001800d1d8e083400b88930e6e1cfc53e926b0e16094c315835b0c6e1244219842102760252038c0131ed201c4048800300223d7483680131ed201c40068ec700a600540038f67041a163c84092d91ec9024600a800300223d740068ec7041a41b48d2408d80263da40388f73000e3d9c00a800300223d740068ec7041a41b402985930f1e3d8c0308bed0da60e4c3a68e9080c33d8c0c0818502ee3d547b78f5909c21e9a009c0071ece37442c78f7300c23d8c0038f670d7e0054001906d00223d742638013243a3d52030c0071ece0034763800300223d74106829d1ebe37442c780d311263d9487380310dda29c200ac0071ece018400a8f7308e21dfa00ac0071ece01847b984711ed2000c0088f5d20da0034763820d002a041c7b1829d1bf21afa030c00300223d74836800d1d8e083400a8107251500560038f67001a3b1c00180111eba083483680170f3a04442708f6f08ee3dcc0678ec1054a0a7c3768f6310d23d7a003c01700c2027c00a8007098e1e74088406180223d740308003001a3b1c106906d0f0d01862cc8595019e3dca003c00300223d740068ec7041a41b47c48f73019e0a7c2ca8f5f11261cfc87387830dda10040038a70802b000c0088f5d001a0282008c003001a3b1c1518f73011a3dac0308f67002a163c1108010802b0034763800320da0a8c7b9829b1ebe0a847b1808d1ed601847b380151eb60aa493281031eca00c4110800d01223b1a030c08d1ed60a847b1829b1ebe0a8c7b9800320da003476380611ade16b47b28dd100623da408080c080c30a8c7b98003011a3dac31e82a11ec60a6c7af906d055200347638f710caa08944fc801503ee3d6c6e8806081233a2c37a83ad0eaa30fa008c2a9001a3b1c932863d0022025a00ac06f00a600bc10c8269034a017437686f522821d54624913f002a0aec1c7861f0e69023614d8f5f05463dcc001906d001a3b1c0468f71044a18ec0488f5b0fae00542f985f50ea23da437882a715c63d92048c00305463dcc0468f710c760034763822505423d8c14d8061013202444fc8b931ba227d42c88f6681330034763822505423d8c1518f7320da07dc6e88f67017a1d549334091801a3b1c83682a71eca2b8c37a8755079901860d58003001a3b1c112829b1ebe0a8c7b980171ed217d40308ae31eca013c01383cf07aa3d9c304859113ee07dc684408d85363d7c03782a11ec60a8c7b98003001a3b1c6de8dbb011a3d9c2d6920b081637441ed8f6908e217d4048822d22460c445d883291eaa06048b540919ebe41b40068ec71eb608641d68454811b026c92e82a11ec60a6c7af82a31ee6000c83682a90bea0234100822d075a3972046c29b1ebe0a8c7b985f501360234001800d1d8e026408180911eb5040e0d5804f1a2e448a04dc2a11ec60a6c7af8003001a3b1c7b2803101360406836800d1d8e0804116805d1eb61bd41d682691d71026e0068ec7011a0a6c7af80030552026c89192c51eb5026e0068ec71eca00c41518f7308ea0a6c7af806f0006043c7ac822120da00347638d79026a05fa046c2a31ee611d414d800320da0034763858f0b4a07dc04d8f6901a63d9401883c701320232069c18317260a9a04dcf731ebe104c2fa860913ee026600682211d8d025e836800d1d8e3a2c0148007005e1db47ad878103561d540ec8267057d004631e8467001a3b1c83686ed0dee4294383801080073d846a8800d1d8e084404b8f5f1ec2026444990e70dda000c7b5800d10d63b1a04bc2931ec1000e7b0809900063dc40068ec705263d7c14a8f5d034e025c100823703d23d6c873802f1115025e0018f7101a60a547ae809705263d7c0d3864d019e3dcc04c82db04ce026c39b8a7d16f23da46e890f71a45026e00681031d8d025e0018f710c9a124c5f280cf1ee6) (ReplayFast.packedGroup 6 0xdf41bd88c88e330df449f46f781e61c642d38ddf0cfa1bdc7f190bf12021c761c48a6e8e3342fc0798ddf0ce2435c8668701186d1c2e612847d18691bde85f8ddf0ce2435c37b8c368e13034c62987058c6217b237bd0bf01e6433437b87038b4e1c064e0834517411bde079830f009e377c17586e3004e42fc079830f1bbe19f4027847714de0af41c48900857b03cc866852121824b2c0cb8171187a0af2371c2e91bbd1b7e29084c48da715a432046cf93260d3458f41bb8376260231cc6390c7e408a366cb450d8f0cfc5ec4675867e2f4a1b0cd0f1b160d846ca4585a55e16145bb466f8d0645bc75d466794820de453941558cce05548718d048ccf344c87185d313f5192e020911e856b0d0c4ba42ab85560ad457640cba0d2130a036c06d0195191e323864b19320d144ec464b86860d04508464793622fbc1a68bb88c770b94199462b893a31fa313cfaf1f6a17d47d8462387ba0e3230fc38306fa2e7c42f89be8c37186c60089b7069a2efa30dc61b14560d04658461b868a0d0c4ef46018c02186c47483451255186e1a0834d11f9180644c88ab068622721eec3dd173517fe27b84fb14151196233846b08ca410a2fcc34517890ac651a898b0562279a2fbc21d212d177e35090d68bbb0aa490145db8bb60dfc1c389188bb72c841c188d28b6f0df41bc88e48b6731cc4e28d128b5f34c46c18d5f09ea35122d5cd770a5a35620bad0b11dd605d476d425d8c1e160c12e86048b53097c3e245a7839a0c3a2d0c29d0661164e84e8a1486d70dac73c4591854a0ef22c2c53516d515e62c08583099915a621a85f885eb0bd47e6432586f222c217acfb92042405c192900a8177415431d901c814f0e9417a877280f300cc053826d0176056403c45638cfa128c25292811a511586338867b0b7506d612e85830369157e17885628abb13cc095455b8d2214ac366455188fa1912048c6a7012115362ea8c6c8a8f34945b884ec812313b404882a1086d14fe02787ca8a5f071c0e780268a2b028c71745118942376a03ec0a500f913963f48b4689c7354c70544e196620cf44f244df9afa14dc6c044dd8916195a26dcc6d23a22cfa26cd18b12cd135e58d8379070e244a267c5d1185e0df449b40cd819a0442266c0e701e2009a1bac69106e90d7e2e3835e84a3179c12844b98d26498a25bc0a71d4d0c8623583208923119c40e40c18d460302244c2671f4511de28f8ac48287050c26c44758d76390a238c2d71c0d11be27f90ae88db1a8c6da4469840a32aa230c61316f5059e0b381dc88bb058406344558c162afa227c4a1202109861798260888f1a748d5444380361f521ecc3cf07b2130a21fccdd0a5a33aa21cc51b0ad510de3379112885b4bc42c6442187ca13ec869441f81e601c220ec4971209106615484790c8910462968ea0881714248948cf2881318546b243eb8ada15e41f54405872e489a201c197196d1006310832887ff440c6cf43df8a0e37921edc4991c62145406b930087ab185474043cd8d3a42ea1e5c51b24790f0635291ce87630a8414d836c8757199c4f189a3069a2cba1c8d16d07222f141a48c0c87230cec19f8cba871f0e3c6c986251b290e3e30e86211b210e360688dc086eb15d4733436982f205dc40f435f8ada47d42648ffc866f181c14f86028653392432043238a3e12f2162c2c5147a0c8c52b8329066d0ce60f090aa866f035c19d8a85217a4a8435c8a9f153a142c0908aa31d5e0efa194c32314ae0ca44bd85e5154e2a942f38aab0b8a0b1451e833b150a0bfc401432d8c42466c264859c86530b1451e8e6906470b141948323150a432c51e832d097242b41bc8a6e865b035c54e8cbf217a2a8c4e48a9e86471a8485d8cbf1546035c284850506462a7454f82ed11ea0e4453743298cf6432c191ccbf15461a8406b85090a0a045c54e8a9f1d5e0cca186c2a104790b163608a6f15620b061be88b4857f0f0468f42bda096049a159c60d1ac90ab61719260854f06dc5584279a19a21b4077842684e300442dd418f8896201a0bfc18f02fd09ae9878cd884d3190c3fa8d530d9d094e24b868d1a69094616a8650849f093c45983771161093e1c0837b11fd00de1c48383151d00d61c4837d150500ae0158035006e3c0a117cb3f166a0f9459b4225844a27ca115c04d1025089686d89ea8433179474f42158862116a107cf791f7e09c47de420987ca4b7a0f7cf9520a640fc4338f4a819303248ce41e98fb20cba0f3c1f507422b02063c0c7029507760228088834f1a8c0fc90d51582043433e86770cd219ec276840715ae0a5c03380bd047906962e185bf0c3217148374193977a2ffa0c7c2131e01060e63a8bdb06762d1a0bfcf0104220814784417d804a099414f9092828b114c3f9413b8042006c0ec413588fa1902087c61120e903d66dc90bb01ae13cc25b409981ea0262085c613039e41da083c4a109462fc2081c6bb1ba504063168d5c81a7184c16b865681a3388c43640cf85ca03bc18640c18afa101c2dc40bd8096010409640a185ca4c9a04fc6150521026e172886d219a0ef4198804b1c3d02660e98dbe812f35242968d62812b0bb45ef40918cde19f4199408d8c163a0c301407189fe36aa037c49d15d1018627b8c5680ab19c433780f91fc60c34029c3e31915010e1bd8b14802f))) (q (ReplayFast.packedGroup 6 0x309c4808c2b071238c453780d70e051e3e5d0837d11d509be385826f02aa1e5c3c883971012223466d8d1319ea12641bd8aad0f1e169c4268822911b0dec44685d123722aaa446d1b9154909be385880904de344c5ed8c3719ea0e5c1bd8aad0f1e23fc411480989e6065c0758ab11c5a04c22e0cb3307ff066c1ff426f911a1a3c1a286af101e20346a988090b820dec4b588fd04dd25ae4bd89eb1b6e065c075859f13d122365e98e73111a203a3c7c6951bae305c688878f19fd23fe66d84991a0e1e843d98dc51c620f8c32f80d70a2d23f644683970b831ecc3d08c27186a30ac6e28db7093238c41f18c2501ae148c28b8a6f10b630cc35d860d1b45145e291851684df0dec2e08ccf1542371416981cd013e09ba2e0c5c1153a305c1698ae519a117063d08db7093238c415680d70ade169c1858aa9153619dc30685c0911b1ecc3d08bcb17422f3c47e8dc506f61264718852307c6295c06b8516901334146178bd319da1a241cb837b182e375c5528cf71a061e3e307851d0d76368a385c7e711661c2c279875711ca2a54599834310111c2e45883a5116605542f8888d0d0a40d42818e950f0e21ac47f907b07e212343c7902b20660ddc385930a8f231e445e949058a3a06640b590f3025523fe613837718c923f65e58bd90c9e2f22446c8fd0be205543f388b1074a223481a916f01d62392446c0eb111923f645987e69017202c497451b8a363a1a458cb2911622eca472c51d03322abc0b5912d21e604a2446c50d0a3a0664557816b225a2232459d1b90f0d22c65948397181d21d602381da8f3721d43cd8b0a91570d1c59f489d867e2d02449c0ed032e05c40b5904b111b43cc093481190221dca445c5cf1a01221652d8bb285031f2471940df81e60a0406f487f987621f68b88af290f71f1c38892e890ef0d144f980f30501201e07990cc8fcf47fc3f38c0e8307201c0c144a58a4212fc2528ace908f148425f84c5094a128c423487586f20e1453744198832118a403c80717cd21ce19f8b1e81ef03dc00a486b985e0ddc636486987b2446a42fd2bf1679211e1f98049159d2116088812c8f0f1e1c607838114dd1e5e3cb8c36820f19e408348438a420f7c0768199218605aa40ec5d50b9227d2408c14b018e04ec6df480b927e13dc4984809868227ea403c349228920161bf917c90070dfc59e4415882a27da3fec44b18f10f568f8891707122a12159c3d5056604f23fdcc7506fe2d1a3f6c9c518e51fae1bf92f48fcf0ddc1be89168fbf1a14081464f8ba2193a3c7cc6318ea2a543c7865918d51e263c48c628fbb03ac2cf47d98cba39123ebc3b723d51f5634282e5253119661f284210cb2196c71f85868f8b36dc8c147c38d02043a3dccba713e91eb6279848b0a3648323d3c77b17411e7e20984548a2f02144de816f0826145a3c1c78318d91e762918d888f370dec1bc8a3c8f330de4408474785a61d1c2d34797985e174461a479586922cda147c615010a0a3a38bc6e70e2e190a3c8cbd90ba22f6a3c7cc730ba231d23c6c34916811e2e2e089168f130d2459a42a7854e38ca3c3c37b06ee2a123c2c6830205197e66d865f1a0d1e0e1a48b3e8f031344953477f9c8a48cc62b477d87ca31923bdc33f16151de627c85fc8eeb3c7401390690edf0fb4191476d8596027a3abc75718ea2ecc19f80eb163d1d5e3ab80eb22891d5e17b834903051d4e2e3880287d30f1c1f4474d8c1a1d2628d8da28e8f04841e1474581f234a433e84be8e7f08741088fde8e7b0814783473b8a560f6a399c69322091cc62e58eac813f021404f472581f22da47f14721879a17aa384c6131b4515de2b6921a87d715dc1f546f78ada171c2c346e391d60cfc46845b9a21629241c488dc86cb231c1c38a4e8503377c18782eb05024a0215ec4cf06fa1362140c30f03a2169c6ef867d08ee0af416086f681bf037c6ef867d01e60c3c1b2828109850d9606f80f31bbe1bdc33890d7219a14841b244ed93f634342e58d0686cb0dec1be88af11920d1444a4281809e256a0a7c52d0bf9037e6ef82eb0cfa1b8c079830f03a6009c23b80df07b214840a7830f052e3a1414e9066829f0b241de40df9bbe03cc175830f0b4e1bdc33890d70cf6433485f814f0982448c2768d2b02aa1c241498281049616e406f81490e420d9477d82111f851c867fa82111e4d16e607985211309037e079830f1bbe19f4338867b21ae037c2d3814f09da34ac17586e303a6009c23b87090496433426084ff18f606dc2dc8111024d16e60aa84f3031216e44fd47099bbe19c433d90d701e60c3c2d3814f219a130489186f70786065c8b38a590e4227ea2dcce730d12205c39585b91416288c50e8747143d16e62fe85570a561e7a276c2c90b21130633d86710b7e0a8c8ef414f8be217b48ba82a521dd04662f885be81bf03cc6ef867d098212fc28f90bf1bca0bac0a78c7b0dee19c486b86e30e32037c1be893481bf0c3c866867d0ce20bac361804f160e1c246bd867b0e42169c19b82650e4a479c06f822d22f5037e2dc800d05421cc412583c3023213b406f47319a7a04c217accc308fa3412160c37b0581037e17a84f925061cb454f8ce301be339a396c37b15491c9614c85908e430df444f834511d51c26027872103b2123c3844721a4b2123c15292448e3f) (q (ReplayFast.packedGroup 6 0x17343568cb50f6636948a68d5688871c0c3668443144e28a41a6870b195d110e38186cd0d521dd45c7844300191dd63548349195e0e74370800c8e071b342eb85cd0e0622944b186e108860e743abd1c511b91c0e38186cc8e171a94176870a8e930e0c1c38b2a8e07175c1768703144e1a941c189df0e170e7491290b28e071c0c6cb84430b9a0e2456e44438d8207446cb868505da1af42e286a503f20cd422187b7156e230c5f147038d52003448484da8d9b133c68245dd8d5200322e0cab712fe2f8c4618bf08ad306241c58df4819f0744067454b85ca4334239c4ef1a3d0b8e1718bb3068a274a171c343069a26b215ec805122e0e1c58f42738fd64ada009c48b013e004c45f846280b301643c882e300aa055438585d118c22aac9718389127903e66dc82e71a3e07240e886850d7a032606480e517f9016615e86cd057a016442e82e301f2216c139419b833a1e8a07cc2bd00b203e402a819b08e60ffc0cb80ed0a4243040b8816b187a09bc0a38127025600f482584f3002a207c17982632431066e15e8059033611ce92186e2885b452c19f8b3283370af402c885d05c61a2407c83ff032e11cc357880f0f421ecc1c2842d033511ce8a5833f0b8110b659b8b3d0a461cec59d42bd80aa37b407c4281894e2ff20cdc19b070a2cd43278b3683372a743278a9a830b24e41c48aa680b3015402c8bd9067e0d145a28c6113f10166171868900aa03e402c81850c2a0a0413982bd102a209c3578dd703360e2c371838710fd0a0630a86890d7a31843608db90e9206dc0798281057a4c54289882716664b3c1a2854b13e10a065eb834513ed061602c82e30d12015407c818504e6187414086af03361b8c1c38af3166a0d144c982d303662cf473b8b3a833713cc07c819b085a0cfc423914a885b1c0c2e042818ade203c40a87c90fc61b9c2c48e7b0c820bfc2b48b34830b1a2435e868505ce31843608db9036e074c0e580e501e6061414086af183a2ccc8b79105068a03245fe8319128e27d2140c80f050210b20c2cdb901ca1b0417386850d7a06cc141877320e61b1202cc2e30d12015407c805908e60614371838715e60d144c982d3210a16a40d981cf038e177435784f32296217c28f807101ce1dd22eec473030a17743ab887688e7097c3ab92e31cd60a3c43b82a9036e1f4a02cc059030a1b8c1c38af3068a264c16990851b5a16a20c2c2e71b7202d60638da080b3099c34483a70eae213497188770c4215b42ee86af10f21f1c3e48d530e1a1fdc8fa919b1ffa167494d9213030a01642398319041602d443290f090f313cc89e86f705fe0f8c117885f0a4221e243bc89d17a9213628e884c885b203c3d087c9198e335c5658e450cba10b2435c939070e2d022eec8150dce203c3e48621227a1774909484d8c1e097c4ab48478a4246c40cb80ed1bca05c436f84a300fe0fca3fec61d02691e7e1cf92c68eaf18cc6ae42e397a6015419f8345167e27cc1738ca31bce2a941c489368337066c3d140f9830603e417180550eae0d144e9878f98c20f523abc34305c51c666ae8c7081330b9c04c8718885b391c21647199b42051c3fe42e3976603e41c188ea81f301540c187571b7101563808c370e3201543bd870117b630dc3c78cff1a0e03e45a3833d136627ea07cccf50f3e336c29087df1a2215bc07c82e3072e1a5460b852b06f6208c6c78aad0f92184c47691c90cee06dc694479f85c60e5c67a8695182e14ac24c88231b1e1ecc2b6856f23c634343cf8d108f1f0ffc3bdc70118ea0ddc61b47018ac61e3c19f87010e3b1e6458547018f1e0d143bd856300aa1c041be871c8cab0b646d986550c22123a38ec89f24b20a748d482c08e0324043809259053a46a438e478f8ac61e3a404c62d1b651dee2b187e689bb184426e474589fa144221cc48b0871158e6f485628e07430483145638306158c1a183451166274a2b1cba106ee2eca21fc199155e3cb4087901a84df10fc295853519bd015602a8c3704de0ddc1bc8c7501be2d1a02ac0550ac61e646058b0a8ac701543f380df04dd0156381826f0a4201543cd856306f22cfc5a284e50e8a13cc07684a48e8b0e5c34191a70ae62d0a2b1c0550ef61c0a252c847010a1292202c52b2269015613785210e0603e4404884d06ee0dec02a84f30e8a1b7c42384bf094a013c2b1808512b5015602a80df18e501561cb80f90ba2101473990e1103e469c407880d0c321f246a9805510d62a84677887719e121ae07c8c170a6a21ac5518cf919f621de87b857b0b4e0a6c8e0486b8a42300c6728a9f0d762fe2426c26f0e061e5c43584f3109a30aa435c0f90a4212fc2b18700909b213406f88b0909b39cc4068d53103e305c29a8c2d180630a2404c87710d51c0e1378ba106ee0de45d980df15e509be13787030f4f30dc1bc8b468e2f0b4c0d9470b867e1392381c26f04aa1e6c381879906f22cdc59f8af309ca0e5c38b870b16751c5e1ff914a8e17126434487c5103e34d459a852b01ae02145f28b3c8e0709bc3d342bd8c3a1c5a137c26f057a146e38c8c36857b09bc28d82bd0f2d146e137870b0a361c0c1be892f2312252449a470392922df228dc26f0f1e1a3c381839705820df4870881f125e24f449b861d1c821f1449d892d0d76146a381c26f0f1e1a3c357880f0f42) (ReplayFast.packedGroup 6 0x2314421856301be1aa44a4916e9087210c462c0f90bb9210e2b180df0d52210c6f380eb032e252428680cd0255210e2b180df0bba04e463086c11b7223140db80d70d5e203c3d08843262a241c446c3891551210e446884323d20e2456148c58d1a1a3c52e838911e11dee3bd838906f624423bdca7f06fa23122b1c6a90ef6246406090d10ac524663bd82e71bce0f5225ec91d097a24623bdc6a91b2e31843bd4925924a2a241bd8c12924b0e041bb8a72924323a41c48a54806f00dc49048ff8ade23fa48fcb9f06fa23a248dc92106fa306248cc91d1829244e6538c8712a63252483c94f23d2256247fc4971a6e4bca47eca890712246a471c8e312320e2454348e387020e0c45b48df91be1f141ae48df91be30441be891891bf0e0c1bb8902919b04e44a187c5129d231e2d381cd05a6106c14d829d047a047c1dd41f783ee0b1c11e47258cee328a029c0530e49230e0db931480b31aa402c48c19a761dca45fc0f316d231ea45ad0170fb6402a1b3c61d0fee208c1b386428c5718ac63e47b795e21eda31ccb6506f2310a05dc6390175122600c848891672f041c188f6913b03b4290816a8f7b11f43de4895912a24341c48a7a912b0dec1be88c0911b2ae41c4894a90f321e44868383183516ce00c85b29117222c489837b118d222e1be8389150121fe630892890f30ddc1be892290ef0fe46a147b79b8200843db487581e638da42ec19d1d6117e64dd85f913c9216e0e88e0e83e707cc834470b8e1622b41bd88cc909b237c1c48a4a908f13ec27b8b6a9087252c8f489548f7b18743de44e5a45e0e1c1bf8924818b04c4062812e83e7096c0f9436386c61392085c07f021520fe8ae91568f1b184c74b84708edf074c0778dbe88e70b9c2398db88e031dbc4d445b38f1a16ca04bc0970a56353a024c0490e02248a40ec81d067e2cb240ecbc106922c02402c80510230e1c1c28894900b225c1c489728fd70b9c40847d385b21eee12187af85420ef23d1c36b0f2f376418547918f220dec1bc8a368f23294c1c28aee83e707cc74c46638cc60e041bb8a528cc72e7c1bd8a5489133a3c244866314751dbe1a28343137d1c2e1c4837d14710f662c883d88e0713fc250851f0ede1334038470187122a42356c33f1359199692188b5070a23421b2c3650cca0e24471437187120e14466413980221aa402c86ad02720dc4381870a86e3173409cc0110d5204e43808bd3154a0e2449b92e306e11e361bb838114f51dd63428de701d62ac433b843e8273175400886a90e0204e43ba924107a91dd64bd8389113d1c2e0088a5e8e07004435480590e02173463082e28d9f3cb44f78c1713e11b3619f91e48d871aa42e680588d570d2c59f45dd8d521c02254c4a90bb907a60f481268ccb0bdc1c283648bff0bb44e544438bfe110a330ca8d0712247a318c0e315d500160028c8f09ee32022eec6a71809175e0cf812a8b9b17142e0cd2b054a45d20c6c52d031916f616a8f2d0c261aec32b927115b115ae28c868301da066428388430dbe15ac943883f02e116ee3c68c6e80930e041c188c08023012400890d10b75004600880490b9916ee00887828b6b3a6406545b395220dec60d459385aa42122a6c4970a5a198447a8df501ae3a3226cc34916dd012626c80490b92004463783491682365c127d0d107a9030612780c106fa0e245364511804a007c0ec44f187424962008c3a1002113966a68d6089b30124269c81d111627ca138c19d04e112fe25f838506f225da024c04907420124008cec30021133e172886d1c760cc2262cb9305361eea25fc98f06f625ca25ec383120d129e6e18822888727fc27c8a0081ef238475a4049802218c402486a50b8a07f407b438d8a3e0e3425f84bd07da13321c6c51f094641a426683ef098903f61458875051903de2de85610b7619cc07b40c18706093a024c0fd0a86012406080a103f616d427884a7071903062e280c10092110c0fd838c88870284024c04908860d2436740fd802218c428180fc889f184490840fd8b8a03f40fe84ce834b113c0d244cf8b7a158487444438a9a274a07ec5c5021a07f42c940498022012407e43d98d8619420d2c3f30a2101260fc85c500924c9a07ec0110b8a18c40fc86a521be15842dd85bd01ef199494c40cf81da03da024c6310ac10046354800d0d52055402481e70021012635481550022110c2e881f90d5202842d940118d52003435481550022110c35481f90d4a0bc42e284e50d0a0b9406785c10661004602484cf002101264c384428023177422185d119fa1aa40aa81f919ce17140088cd900921364403838709c901262e28cfd19ce07e40088cd9020e1a9417884f90a5a1aa4868852101da47e42d9819702e2012455b8bf107b20692008c4970a5a13e435284d30cf6004419a838b01fa41e2269c6890d4a2f8c2dd83f90c32134c3d78eb4834f140c0d344439a0a110c2ee44cf87420b3495c44438d52110c0aa4271874207f413883ba8887175c4848443099d175e22185cd926e0e0c63642718d4a0a5c14c827085e30bc45fd44438b9a0ffc22145cda1a21e0a221ccf71a0a110c86885cd0d521e5c1bc8b3e8b9b175c1768783073a42cc09985cd144e284c35286ad0d560ccc07e810d0a564c3450645cda16604cc1ce82ed0b9a24246b4852b0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x158c265802b014a01f403d8157041e3bf477a8f9d1dd9158e7648ecd10023b2a2aecf491e8a17d479144f79e8e3cc461f8f4c89973b7477f88011dd5000e5d285151032000a194c61d065102ee05d905d204218f48294489836632fc28582bf04962172156c931125e0ab44e480d721890ab64758931125e240449b8695092e15bc1568366887f339c47a8cd8886b1ffc32243f789e6037c85e90bb21960afc338830b04122174182cce519ae13d467d42a799ca335c47a8cfa8413047c71641a98aea189429b84cb0b3501fe076807e8327312c55b8ad682f31a2c3468c92825310d421d8f92806f04a401b8bd6827b0eb4321412994be00dc2ae81790412297c34280370d5204a409e830506e610fc0c986bd18c20b9c3b78db908e60a9c4d580e5050206a4459412982f200dc30f81290609082652f86a90ac6082452f8647091205e401b8139027a0c142d9819317720fdc27b91828413297c01b82090abb2efc1c0819314c5082601b8a5f0912191c0bc81390aba0c141b985b3032636e45dc8bb501ae125c104455d833214740758ab102d606dc61e855d262904f63ee813d0cc5191e0bc88bf14bd05e601b817914be00dc30fcbb303271aa41c18377069a064c1b98c610c01064e07591b9032505e60bc83048b672edc1c188ee89131a34354864686e71d3448f43058cb224820c9cdb90e0105e600c8662806f0d0c01b8c70818f1f6418240c188fa04d48f591350c8a38340bc912e80a710746434037868600dc0c980c114be0b9c01b8db9018e1dca01bca5f00a603ac01b850325c6241201bca5f156206dc09c868f00a600dc1b981930d522a5498a85b2832704e452f8053006e12243548193087e01622d3c96d0f2d10fe30a8685091610fc087909f05961c148f944898272014c01b8a5f03260dcc347834502721aa443c8a8b0d5e1224407861b0f42169c06b8e311939122698a81b7083f1b042ee43738a3e107a0c9c6a90fba43048dc868f068a186c55889dd13ae06dc0c9432387c612220c9c4fb2629012627f84a1064500de1a1837300a600dc2ed8193025221d409c88e30cc2105c47e88e30ed201241f28dcc8253140c0cc851d01d62abc0b5904b025243cc80d8dbe86e70d0c01b80530bb621d40c987750272030447e88e30cc212641b980488bb70d0c43941938686064c02c42a790fe17e20c9ca5f054e064c01b81390d5210fc1a286010c3621e44ea89db0c3e12641b9cdb901ae0822153c053006e140c52f8725237204e4075868f0d520d142fc861b156236e456f81b72209064e01b80530e8a0f8c28c90c110ea1a0c09c85db06e61c6c19f8b09250e2cc46e68417121500de0c986cd054e0d0c06088cf006e13ec85f88fc8d9b0d0c153805321822a2a0c9ca5f03260a9c1a186cd068a21e427d891b18c2277243cc35d18c2275a366c6a901e6169c30090bf0c3d0dce1bc918083270d0c153819323720dcc27d834513b90dce8dc805321820d144eb419380a6430415386a9032613ec5fb42a786861b341b982a70b660122153c68f02720a9c47180c1006e4c5427681b711fa03cc6df42a78d1e0a9a1b9c8c300a61b3409c86a906e621e4630861a86e71a3c357880f262a06dc1b986c111bd0dce27f837291871b34075868f119a0a9e09c86af101e1f2415346cd8272230c36648c5a2fe1f142ed46cd8d1e1aa40c986cd17ee108457a48c380a6430415e40538686014a3eec1990fb91c96309868501d646e45ca88e486e703cc8768372887f1c9421f488b978623140134847967213dc59b480b8d52202a3d5c84716b213e45ae40538d5221cc02985638ac6186a21fc6850c26169c0e682d5021e03bc6934053887e21cc029868f02721aa463283f7101e1abc27b86478ac6191a1fbc7c907ee38cc24b81b70d8212f21fbc56f0f92498471982dd07ed18ae3d5862a887f21cc45f843e8e371d24491443f80a61a3c52f871b02720b8c1ea90650d5e203c63387a1087d1c6e52f906500a61a3c85f8139018203cc35485a71afe230c30d443f8b4e318406b91e906b90f7e0af91ea86e715bc3e492611cf612547314171818e0dca029c05310e61a14075830b156219dc21f805880ff066428e817100fe167c1ef85071cfa1b7a244c1b70831014e1a280530d52064c2b189dc80a71a3c029800502721abc40787e30f921c6c47388cd1c66222c0db8ab109111c6e3478053000a04e4357880f0e36060c648471b8d52014c1a288f10d1e001409c86af101e1e84406833f12a6035c46688ff0e3523c65fb89d701d636e42d3892491cf1e8406b80eb067e2c8c4a98b24830731dc6db8c7c80a7419434781390d5e203c3e480ed0d5223340298182919b1aa42d986cd0b4e186a029c053189923160a380a685f30a8417c471b964a2c840308b228833106404f453d8c3a1c6c8d392a30a7a190244ac8cd12c9222e98a856f236a06dc1f181de8e9b0e0c1bb88e68cb30e0c1c088ae8913122446744ed89f61962159c5230565134e26984ec86e30dec1b845f78d761d32193c02f0bed09463098250819b0c9c0664477894611da40ec5d31a31173e30791ac86a308141a8428f903a301a0d4c5cf0351077e14781df1379210e09c856310861a9417281f91b2e21b486690d112120cc419a81b702261dec44a838b1b32222c34491049087) (q (ReplayFast.packedGroup 6 0x12be31a83610be20c14138d1af20b908ae129845700660d842f880bb03963ac42c7825300660d842f880bb02620c1c24386850d4a188c3ea822b095e09c48b744af9e963f5c823904f095e40fa22bc7210d71094e12986c1006624ec1be8c3286132aec1fa425389e600cc18486a902721434725819d07a6035c672825319ad0c260198d11061200cc28583998d6619c418580d7072f4a3c1c582a6861312dc0198d111276339466b888d0a1633ec27985eb0612272461986930a9a035c1cb90cd17ad0cae86682e51c76045c19a43098d3a074c34286bd218a0b9c0728ab702cb230433f40bd852a1eba019c033017a059410d830f01de047c03482f907760a8411f42f984360c3c0778a2e843704e435483a705ee0104125864b036645bc286900b2042082c8b381cd04361edc01182f9077640d408f83191b7206b445a42f9a0160a7408888b5063a3ee210dc64b074e0bdc18890cd116a04540bdc29d065d02f601980bd10da016209bc3a7033a04844b0811322de3f347dc8f4b1fda05ec10e821b20423ddc09b90170536402a10dc3b9052a40d4184900a833706cc2234165896e00ca066c34f0fb61d6477187cd1de10316188829d0656402c10888b4817b00cc09c86a9074e0bdc25b80c5033a45bc28680bb040207440e6808708ca1bcc37f834f06221edc01181111f720c7418d900b054240d205dc19d0a1a45bc7a583a705ee066c8108221017604ec0b28111017a3ee421390a7019905961d382f70622034471d90a7116902ee81080ad044206741d382f704ce02ec80582bb0ea21bc439c8819069e3e9418e81131f7102ee150829b05f2169c1518165092602ec4e8419b833a14348b78f4b074e0ee41498c5b206a405c2d38fcd052a402c1088398818b00cc25b80c5059a086c12140c59292066c098804b018a04bc01984b702721aa41d382f722de3d2c22b90a7084e405c80582110fb60c44088445788ae0eec1d08eb088af099c0198139096e1aa48b78f4b03163e5422b83f10866389a22bd16f1f2a3d2c22b903f0dde46f447c876b20a610cc246419b80661aa428684f3027206dc344819b262a341225bc6a90bd2210c2f844859f720336805831d116900ce01980cc89071b0402a443f859a06ca0acc39f00a900ce0ac8033087d11967a585151f2905660ac803302aa120c8b3819d22de14347a5846502aa0ee41498c5b0b4e059461b4483806605544a483c3074e00cc0ac916722de14347a582f7052a111c805831104220a4c45a4465a04208844fd4457a2de14347ca88211e9505660ac80cd90da1b040198054814b449413a402f85a6216c0438231047617a410083a705ee0d6437f86f30e721ca44368d1f0cf619c436084470a92392c3d180cd054a02942e181750a2a1f2c01744478a1a3ac20acc03302b210fe0e682ad927e0e245564283a42e0c3a0acc5f1006700cc10781590d6619c468f830b01ae3a7c72a91230d721224947838b050618d4685817d1ea6084c78f42838716035c31a8d0b02fa089c108900e841f459c2ba4159806605642f54157843a08447e78f7f1fba3f6c7de815710cd00be017820e82b3056418782bf251e0a940ac830f057e00cc947829d0912347c338867b21de1afc150838b061e035c2a2817d04de1cfc39e807682b30ab434e90bb0d0a12240ac843f251e0c2c33b867b052a124c14c818b0d3a170c35f853f08b6149436282830c2d10fe14b815887a70c2c066812682b30ab434e90bb036e171401983c3077a04841c5830b219a19ec14e82a1054a43bc35f83d302b227e44f6873313e50f4e03b83d3135a27e44f9831f22090f4e105808f811e3cdc2fa8f2086430fc4743845720cd0b16150895b003e0a9422342ad806617aa036ced31dd23bf47a48f431ea202a403642659d9a3c5c054807a82fb2d344f641598442084403ecff11cbe3fda03dcee11dde3c4c0368f1a80ef3c2c78a403380661acc338830b0d72048472b40338b6600cc031c489092500ce019804d84020e9c17b885b06b21bfc379882100c649bc017804d0112231c043404d815e2e9411b8f82806700cc85d8ded062500ce02685c5224e18d410083a705ee216c3a38359010e1d6c3ac8739237a43d487387290066347c43686c1061e0ba413280d70242045c94782c507160a841b580a50ac6103c21f82ad00ee01f2019c7390ea21d6487a90a510b61d1c043912704020e9c17b8237045a0f0c1de812102360a74862830b0f460bac2b19281081e187c25b83c5006610ec79e8f4116c63c42019c03301521d84383875b237a01ec0ac8efd06423bca026c3a7009a0fd41e883f10b8a449c31a820105ee142c3a38359010e1d643b0873921ea1c1c394875107a6347c43686c1061e0c3473c854502fa035c0908117251e08c426585630aba02941c5843f055a153c0ab8ef887a701343a3808707ea0f441f88433224e1f8435885c504020e9c3428237045a0f0c1de81430242046c14e83d312da43342ae856308ca02a425b8485090643ac15681591df905d61ac87590dfe439c37990970a2a3dec7ba911d1ef902960ba83590eb243d42658563014a0652186c30d0779013e0a183bc8007000c37986ff06b10136026804f061d12de76a84b71dad187e7978ef71e4601e476c45b3847215d615f8123061d083e0188f8080fb) (ReplayFast.packedGroup 6 0xe9c03c80a901de01f443681451a3e1b046e5804d1d620f0c1df86710cf60ba43d1850d052a131419b8dc10bee021c0bf84d307a20894062407d80ba01e405480e501de000c30585c10c5e01f2044cf4f0422403203cc0030d0a017408180791a3e0c3c17582e901de3704044819d0c5e424c29240898c160f0c324829302d101e605d8685020602240ce917900ee012c07280d30bda182c316807908a9034e30582d70c9201f205dc60b0176347c18782bf0cf604841e186490526181205dc4890d0a040c305808901a6048485d866d017501e603c865281a71a14081860b061619ec05dc62f0c06181403c82930ca5022630583c3011e32dc324804b01ca01f6853816880bb01744368003074e0bdc18786c101de01f405d8155026e066c14a817f088e17dc72583f1011208943d180c4817717c403ec05d061e01f415f40938126081a02ec05d000646541cf8c5a80bb05f402e80d302aa02ea0bec3c302fa04bc50c805d01a6000c0c5813100960554164830903b2160c41e860d129212348b781ef1f363f5a0bec05d01a62524286416988961812069c6b90d6619c4185807d8242373a02ec5f10d0a423c6e7805d000617ac2bd83bd02420c2c162829d0c1e074c74e8607084a2bc202ec003052617c402e81210e41017618582950cf60a6430489270bd50136069846102d21c22001c003009a01f402e81578496459c0d983bd054a195203ec04d00fa21b468f86c10ce21acc02a41459a3e02a436086710d660bdc09b84d31d860a84066c2a50ac103167ea8fcb1f22114479f407d8006013405487d300f902a618586710d66023c0ce850d00ed023e1e983be80fb000c7618003009a01f409086b9033a044c02580d705ee170414e83b922de0e9c2138a59090a04e45128a071392284203ed239000501ee77f8f131dc23c5c3c08f1a80f31114247404d80060134845805d861e00fc08f8d9900d10136001804d1c9a0b642f3850d00ee0c3402681cd036e000c2f39259071639348b785e30b8a035c15682a70d124c5487086251a01013602680c50366143402e8077a19a14fa02ec04d018a06cc286916f077a0e2c06b82a102890136001868509121784026886d1a3e1b0418782bf0cfa19dc33882eb05d2035c0778121251e045c0d88027196e0f0c1c5829d06d619243268087054e103c1c580d702fa151402e83d104de1cfc03c807680bb017403cc211040a3b7c18e80a880bb055c132404d891201741fb807907860ef41c5804d00fa035c0258121084e03445028a0f11ea2882026c05d07ee000c2f0804d00f501e602e800305ae01e403ed0c50ef501e6244805d01ae33942658cd680bb000c2f084890d0a017427990bb017a19ac338830b01ae012c06683c3077a0e2c03c81d90612429c8928025081a05f415285e100fa023c0d686530c22082c1088f291e5e3cac79b8ecf08761664662408f84160844047407d80fa06b47598652835b06b43f9407d80ee088403e41ad888a10aa03cc3bd09e642ec335868500f1033627990cb1d620ee4761405d8006122402e90cb217602f4338830b01ae012c03d8eb1214e044c06683bd071605160be80d181a2082c1088f3081a33c641108ff8819b0ee462d80a9017302e418e83191f6d02e65d7900080f71ad4342917500f3184c16b829d054a0a3474e814518a5017600185e109121aa431b83a705ee013409d80bd00f643144ad81ad003e00a4023840d018a0f0c1de811b02920e2c2a28431054a09bc06680b9041601740be8f251da201e477c40cd9f323fec7e08f8700f23fca02ec0ad041a0b0c92a805c817337ec313831d06a61d6487a86d91ace02e2062c003052e3b0a054ca5706f62e8203dc0030d62178402681b70b8a035c0258121060e076418483c3004a06bc326818b0fd61a1410a842b00ea19fc24a807b184e0dec54e407b89621e943898e330e5a30ba026c00305ae32dc0e581d30c2645d40908dc1061619f433b867b053a1fbc3c68321051a1134019c40f07c1000e001802f0066013403d830f023e0f0c17c8d1080f700cc001802f009a086c688406da2ce0a0a026c003009a08e411d8e60809b000c1419167000500be10785b31bb9000e001843f0189000e00180c5005e0b34122402f80660c14017850d018a000c1b0804d00aa073442d8201074e0bdc17387731b723ac440d874b1f72119437986ff069e0c741d8900a809b073442d8201074e0bdc188834f0dfe1bcc0438464805f000c01983990d71000e0628003009a12240d9819d096e00ba026c00310da0c3c360804d057e0152026c0d700660e5a001c4b70066344400180c504020e9c17b8033096e0d6439c8751046e06cc1828063079a18d402684f68007031410083a705ee12dc1ac87390ea21d6487a82370366073411681d10a1a018c89383c3077a021c090811b053a431400187a30ac6187c05486350a8a103c03d806d019a30fc18e8ee4818b094c01982f708ae25241388253018a3ac42a7845700660d8405d40c58066115c12984af0066115c2a78253060a08ac35282e501a20e9c17b842706c2133c19a80c51e95153e22b85f08a7f328409644cb939233ea22bc25308ad08ae129803305ee115c115827190da0c3c360885d0be20d8409b8446845708ac129845700660d842f88271149a3442138c63504e1))) (q (ReplayFast.packedGroup 6 0xc1c33d814b1b410c1e2148016860b0e748ba40c78f92031a17cc38706f22432175cd2b0c5a2682162c7c9168639ec2b787e3058a2d12174d18f059a1ff45ae42cd970e13b45b242c58c3a1b4a160c95d12ce1ff44b242b5953e29bc0378aa0837710841f281bb0b19031e1f280c681ab0bb40a380e3021241c406a42b18c32351a14cc6af101e20343f18d5305310ab6832834910bd0aae28c8e1a854f468c5a1418d9a7206344a742998a0220fc2ff84e482f31a3434584d902f10a0e3548ad085030434281812c84ef00141a6844284e303b40cb913704df148494f42658a42224a098c1311fc2049a129c70b06e20e1c1924243894213fc353810d09d508c684090a884570e7413184b5065d08a64a690b30536488c197421b975a0a4210aca3f06f62c32021c043148d083e4d78af6841b205c395880f0f4213ec1ef91c2841329141c488d8840f0e1c1c288ae83df45244da899c83b321f41a586ac83a3072446d41cd839a0e1c45c41cd94820e2446a41b18362234a0e4c389070e291a0d8c389070e28fa0d7d1850a2906b629c8349108d05660ac82b0834b0cd408b90cc83371a34391417f89fe36ba0bec57b232105661558cbb055605620bac09b232905a643d8e3282b30abc54c41578c260b2c14e8e9d051a114c32941458c0a0a6c8c84143813607fc89190c882770ad44bc4137a0d231ea06fc0df12560df4611412992ca18744b34119822a0cba07cc6790b0238e2077c58b1c0215b46c840df87060ddc48a40d38d5e203c3e49315174e3422064c6af101e1e843e49315174e356c6908c571a8103160f1850f128d02f6354916e814315b42ce408f811e2a6404780a08177478432140a987ca48d4722409b81364b8c04d91b900061e1a050c3831191026e001878f00061f9a047c389070224aa03ed02f202617d481b407b806e299a03cc2d907b2040a03bc6910801013e2128860801f29a482f4003801e000c43682092199000e007804f22ce003c027800304723aac09b800f0412013e00190bd0905003e02790d1001d013e0078de700060b9c85e8054806b13f43a283cf0349003e00781b3006a0ee46e740359c96003e00190bd00f2003c001804f006a01d61d09174806b01ec33b8d1f0616012c01a404f801e01dc03c800f0cee0c2c68f804b1b2e021c02786730d7608a403a82371a46121c5f1800c80f719dc1858d1f0096073404382d90286496203cc003217a003c35e805480ef17c4047400f800642f404d800e806b109c050402f8e3e00d448a400f81520b44007802f018a055a017c137000601e40078077009600bc20384ef0be2109c0a240778006101c077402f8d0a00bc0258307039201ec2d185b1048500be12285ad0479003e09b807701be01e4249800f1ba200bc0c5804b0f96116a017c2cd005d003e03c80df00ee000c34286a3080e124c07c80ef0316012c18380bb039601f4409800e8177012c0c5849302760c2455b845b1a46183441e4079800601e409483c280f30b4405d80791a3e06dc02c8d131a1a1d4c68340bb80061a8c05d81190616347c02580bd019200840d780d30b7e19242c8411980061a8c08c81298a8604a208cc4c10cf60f0c1df864921dd02ee00186a301f2056405d830b009603240d781ab023102ee07c80ba81931a1418380c882b302ec68f407780ee026e6cd800280ef01dc85e800280f30b9c02a407782b201dc169809b00f103be68f80ef15e101de0ac817501360a5403b402f8bde05a401741758006056404d85f1052a11b402a847300f105a614a817e82b3026c0ac80c502b203e600180f900a9056604d85f1005e1ebc52c41578bde120c891814594b200ba062c5e90f7502ee2f884c08137000c85e800301760b6416b80c50d4e026c1dc86a710da0cac36a41379b720152094c129061619f433892068253044c09084e881a71a8c55b85c2818b056476140bb877a0e84054d23f00a9023e0aa848680fb1aec2bd807b97220a04013407789a617b42468059005e2f6c02690071a1900be02c89fa800701dc0178003061e092c844407781d6000a036c52d13e101366898ccb08fa33fa017c003032e03ac047402b8c5a11545c68b928007037c0158003005e21b42414003805601340e691b30472192c12580410402000c01781b302ae14348b7806d091a0fc403b86bf0f6e0f141378541203e414481e900920b6411431f859508ce09ac2ec4077836612340178077001a40847ca9053207e04a413b8a9a80db08e40ab824b03660104249807b08b60fd41de858100d901ee21287b680ef15ec1de806d853a0a9430440638c1e476a015c04d00da00ac16c830c80570134036830d00da21b4360802b1b960152015c06d0d8221b402a806d057e01b418781170242013411882d310b6021c68f829310da2bc433d820100060bdc031912709120efc20782a50d52035c1d390930c120fc420985451ae609bc729802b02ea01ec18e8ee680db0134001806d1c9a182c42d87b70c5e4914849848e80db013403687bb059a0132036c04d039a08b411b81b300da17a428683c300ee0c1c089925300f30164156406d809a08dc1de806d21760e7c189406d809a08dc1e19127036613cc09090c5009a0ef40e6838b031209bc8fb8df5058230b2026c06d009901765c985ec809b0174001860b0d76) (q (ReplayFast.packedGroup 6 0x176c442804f809e031c17585dc809f06240ad804f040d056e0c4804f000639cc40787b30f42083c0f78249068a0cfc44b815b133509263d987a104920d2c57d88cb02b738c40ad8e2a84930ec44c642078006083c27d81ee8313031c02c819d08720f2c2798527103e0e2c761404f8136013c12480c7009e1eb402c404f80b20c24027809b0d12062419f8b43262a06dc33282c10bb9062606386111ce6205c395809b040e45d465b838b0312438430c924508f2155c92591648613026c38b8664809f026c4a4804f04931aa4216404f92921774063860d013639cc407880d0f66354c02782090392073424c82490cf61b6a027c2d304be421402781cf0f3d0bae8e9805885b3082c4a3420f841e0cfc8b042078136081c4658389146d0b162458891089d098e13192c68583095c23842b1987217f2124d0a1056239ba104c209070e112410441d9873e317a063c0c703b2091604d82e283b3000c06341759b7205d4173817082032e9c27187c6818f040419f80c71791040659a80c7818e0d2491880c7818e1724080833f1766007c02c833f027217142e081d705822f52080cb1f018e17542e48139003e1aa408082e90fd104062e2859705d6075a063cbe70dc60e1c00f80c7168607640db8e330f8e354c386871102022d0433280590bc61702080c62506ea453c705841706322bea063c6e3070e1b8c4a482492486091406381010e3909164a482450493199400f81b7174e1f1c6a9805922ea0e2c59d855b167909165a082c100b108361068898845f14b4846420d91d223dc16088fa8203040402c41b19b4e280a031c1f1264d007e031886d003e0af201ac03508dd018e00f8063083e1162031c01f0136297a00fc36100c6007c106886d0b7201cc1b88075228e0e741768da503620d2c5a88b8f16861ef45b641b1933e0e1c452401f80c60d84106886d0022092400f822f048a0d2c0d888d316aa0df4586839d05da451c6d28b431696187494b4245932a0e1c450401f84920834008886d06c2007c1a5824505b20c244a69147048e2d0c1628b448613083400f886d06961c7216cc34b002221b48b28b87129a451c1238b4325da18743f181690fee085c90942458022094c1b281d1073a0bb423e8da5072e14b427c908c803f0924106801110da018c1b08245100a0b641c3830905fe22a400f847d0a26229a16cc86d100a091444b89a506fa263c4a6801f048e2d0c162d2ed1ce21ff2124c20d002221b4031836100ea094c1ce82ed252220140c4834b0d1236941cb81d10a5a1de2122c99d070e228a117cb4f069627f210dc56d0e861d7c91d8ba6841b018c20f81d8818f26841a28b008183182c14e8b9880c7018c1178079870e24da039c95d070e2e0a031c361061a01cc063807909f2018c02c82431979018e060807300f213e417c82d3061a031c1b0805903f208f4532824300c6339c66e8e77250501e603c8361070e24d2060c2f90d520c342f482d3048a08fc532898280f30c3403983610136217c0f3805880e7031c34180730b8a04e42e88079049101ce1008361074e39cc40a880d0dce354c0398379070e0e1449a820d0182086c4a288351066240c29e801f1285086e1d38387070a03041bc8201058a24f473988170e5620346a988150dce203c3a086890ffa01ac6ff91eb0aa220ec10d42c585a639cc40b872b101a354c40a86e7101e1d043448201074e0924842806b1bfe47ac2a8883104370da488740c19ce6205c39588150dce026c1b2882d105e030445b420d86c201cc1c389351ce6205c395820d126501ce739880d1aa62054373809b04020e9c10d80730362214c42a8b550626099c29e801f168501ce10d8e73102e1cac4068d53102a1b9c40787410d12026c1008361074e0be413382d3058a17cc124908500c6459403991eb226a154423e8dff087a1104058852b05760f24211926b0e9d086e16c80c701360d846cc92590716207c17c861308c2086c0b3817f0b090be604d86648583182c16042e98c162d04160c5e3101108368678dc6818f031c106822f002219d2117c09b167d083606383610d5244cc063830d01360d8410683870b720be44a082d3210a39cc6fe82c0841b031c186836101362e0c5c78b5111ba2d7c739822f0419031e18680c700220162063c2e9067e0d8406386a922de079c59940c785d20d84186809b04020e9c1b582d306f20e1c49a82670d1239cc40a880d0dce354c0638945120620d441990850a7a2252063c8170e562054373880f018e254441c883701810dae1c3838506ca073432788b685d30c3404d87e901360c34354836122961a2404d8361059a08041d38e73077a203c40a880d06d61f243f186e71aa6099c169908516860ba462788530a790c3604d82d90cca1184532830c8493026c1244361877206741b0929110da0f141a58308878b0674948871c877b1abc407915f1b6e0c4a1dcc3610e2e0674948886d04a50dae1b581cc84930d9412484d687630e1c19f8898873348b4425439794860e2446b437185f245521b5c64f03610d8602c82d10365010e53c8042866f008c254404f8b02013a19ac6930a990cae340866e864b1a4c20841c9839224d2190c4c300a216d2166c2cd16a90c4e469837d16190c261c3837911350c1e5238a3f09da29020a5c3e30195007e2e7801b003e) (ReplayFast.packedGroup 6 0x1b9c0308615010a091404b8dc507c6118c20c8479036e191489e85890766197405a9315196502d64de84250a5e038c28b8c9e812f2054373880f0f92031c1a4820e80c3060c0304067800e00140bc80110532001c354850d00220014739880d0026150482d826305da368405a92230bad001e0bc801100ce03b4290810305aa042c15686af101e1f2400387e505d239ec0f8814a800f019c08182d5000e023612c8e6a800f019c08180ed0a42042c07c8007038e04c406582ed1b42005c0a38d7a800f00440bc82ad0d5e20346a988150e2a0b543098013047e0a440f081f10196396c003808d0c32028404b86c88263042c29081c70196396c6bd8acf04fe063a081c5210d0605e400882ad0d5e203c40a87c90fc61b9c2b987e50ade38cc73d81b707c6077c2dd87ed1a361e22033c01104920832028c06700a103261648be88027004c6cd8130802704c400180c9020604c443681b7219a03cc06b90d1002600442a5818d034f069c0b1c689262a1ba40b141a78a720e0c405418d8d760f7422a416382c6321c1a68a0481ef1a2413b86af262a203c40688170f42354c395816301ee18648498913031a34ba0b1ce3123d228241a68c8c8263004c0648075164d040e35480130bd9032600986a90be101261ae8da70979004e009804901920b542f186130d52140c19b81310556040c00f828b053e0b12098c5030332058c36a8233264d040e309809b039e08b411c93270502058c07d40c98d5217a402481a70025012602481e70025012600980c902060b5402486a9046e08b409881af1cd508de30a828b03ef07d40d7c29d158104c6353809b045a08e417890fd033e04c2081c013021a026c06486a90bd207e492992570cee19a483d883e80930324009851f009211bc6ce8e1b07da0fbc2d68ae121d1032604d80c90026004408185e3035e1e24069c09b05061a243e280d305fe2cda069c09b04aa164c06941af813608b40bdcbbb04a9040e009810d0d5217a40fc92570611032606490c100250326009809b003e08b45dd883e80270b8435480c90a4602140bd801305a62b9490f8197236214341ce816d0c620542009c0c905c2026c3548103035a06bc0fb82d5002507de35480c905c2040c04d81ad02f600442f486a503f239cc40782c10f9207dc04d81b7046e38cc7358b4306920de412b8c1e835f040c0bd808508660804133850d0d6a41ec6ea81af1b6105ee11d8239013d040e30a85230d0603b423b810305aa1db4735822d0a5e04240bd41038bd20a3c36240c985c2056c170809b0022032435281f9020601fc0d68e73101e1f243d081930b1a161c73d865d05760baa186c7c90022026c0c9858d036e39ec1f881ad03f20c2492b823d210a047408a8b4306063e820c9c1ad0f1236dc0c9430981360952175cb4306920c0c2598c868207032408181f38022026c1568e73101a354c40782550f121b846db838b199a47b466841938f2a1df2081c0c901360ab40fc86a505c20044076852102060aec1478095047a39cc476880f04fa0a143e4832107c6163473d82ff168502560fc828f0d061a941788067012a0bb40f98192812b03b4252811d024a494c04a889c851f19dc4bf8cac820700440db81c7039e032c1f18d870b19032617086a90bd20bac06481f50183184c0b1851d01d2042c04d82d50022030408181b70b420a2a0b1c6770cd22162081c1ad02f2034a060c51d0c2603a41788103089619a406083308193026c175801102c606b40bc8789051e1f143be8cd701920bfc1d4920121c1058e35482eb0a1a026c0d685e902f200443c487c502c6164c8db416385d61aa42f482d5013605e4170801104720c2417685a902c63682184c1ad0f121f148db42eb85c21aa42f482d50ad614843c281f505d3026c15680ed02f200443f29315236a06dc1f1823d23f21b7c08e84368577183c15d42cd83f20b32170c08305a62fa2166c6a505750b0630a82bb8c6605f2147c6af236a203c5a182a70f420d247548c8684c705e42c28097069215b431582e114c1092630a851f0d063a0441f408381360af2028c08301e20fbc028403387da1094019420d855a007c0db81790d5e203c3e4820c848b09141a48b8716e610745b242459952322420e8c96818f2054373880f0f9232140638c88841f2d945b080c7974e0c8c756406182f2004400286af102e1cac4068d53102a1b9c40787a1059a018406387c516964b6c5a940c7859a2d2459187d7018d060e04d817900220014357880d1aa6203c3d083490306083c18091e8841f32146448c8125b607ba106cba709c9001600283490f55081e001815d82ba013c0cb8cb700b10576027819702b907be73988150dce1c5440787c90d1215b45d38ead2536489c310859d0b3611a48c6849082bb01646cc815d097e0d143c8418987d20aec3aa877682b70b4c84440e98cd635d2058c0e9260901ae221834b0f55002e58a8b0f0e762c4a000d13523d6154403587fd0a5614cc05882bb21e21d3c000800b24d61e4c211843c8273098c5e140c7859a15445a4406196d62d740308b4e809f031c12280c7009e04e42e485d10d520e441478b930bba097c46780c78006013c361804f0baa1724063833f00b204e41748992818f013c2e88139074e17242ea820d0712295a027c0c70136013c17140c7809e)))) (q (q (ReplayFast.packedGroup 6 0x7c004403981da1424679838d094a071c12d895e803f03b42908683010a05bc30a86c501d202344bf91ca8013005400481c7039e41a46f284f301da148467981b721821a0c002801f0072148406583e3000a1e1407787c70f9e354c3958a6909be0ed463a4039891a17a40068573071e18d4014c04d20b1007e0768521039e071c06583f320d2396c3418c51051e0a1c5674009a51a005486085210d0600142a08a690012007c30982d505161484341928701da129414d8048803f17a40068573071e18d482f4009a18229a42a080ed0a421a0c04d86a503f202541788009047a1b1413e8285159e05bc176836d02660e2c93b8b75249e2e0200ac09b008609bc0148015012244e200ac0ed005211dc021826f01022b84002820106220e9c1ab875b109226cc94690c102a615045348015016e042400f85e9001a3fbc01c8fa68053010c1378029008e020a014c0430a4203b40cb816b04de00141008311074e0d5c3ad884913664a348608153095a022c70e802923f22f842a08a69121217a40068fef1f4e0c0c070406b8a8229a42f48fef03822d1a024c23d053a04741974043813609ca01ac09b24f5007e0fc9252800b012400180048017079c01a40058092007c002800b033a4a441294035833a159200fc01f001600d4002804900de010c035406f801600140248043003e002c01a8005002201bc3448805039a0d2c52188ad148e369c0af814e80df007c005803500920e9c00280110d1239cc1c2880f101a20140e68389072e07443e487a91cb2369c296908d0bfa0f9c6aa80b306d21c9a01ac005006a002c00f806f012e217a037c005006a007c00580111ce6094c402820905da0d2c0378396812f0d2c40840658562207a00fc04900ca007c04b4065803e002c0248005002239cc12981cd03920824176920525ee2c12021d20504a5007e0058049008613cc04f839d2166488c032832f03e2192c1c6801e813f0014005825280cb488c097845d0259010e00280350016012400880430b0a094c837890924b60d94310884c80870044739880f0f66094c8598133070a0e1c0e48209229a22ea005c04907fe010c02480050d52002c279806500d648148a5834b097d01960cb80ed221a09ba005c0430092065c002801100ca39cc40787c90f421ecc04f800b148a290452383070a461cea005c011000a39cc40787c90f421a2404f87b3032e0dec948800b161e148c0dd8214813f0d2c1c2809f12f901960218049032e0014032929104c90196290819701da05ac13780b108ee44b409390f3073a04e400c404380920ffc021804900ca025e0f380bc80cb01240028065240a1e6a032c0111ce6203c3d987a10f9201240cb8043000a019404b809f0b0a0c1c522852307b5027e17f83011ce9025e55988e10cce2ad424e82ed0e1d019600883850b0a4b4440f4043800a01240cb89490022025c2798e730a4203b4860809f016a005408480d503d2010c1c58065103d02d6860826506b60bb415a409f800a01244a4809709e6004473988170e56430410083a706220e141bd834f0b0a1d6440f876307360da42aa8b3c812f09c41c6809180420052041c08b04dd00560768477032e02c4290816b002a07c40a8894d04560062033c09b04f1018e1778062806b00d4003870305de07ec9934035806a090a030c6331bdd0126002824f04e60016002800300220014866886d1b36434403081b701ae026c0d38011000a43346cd90d100c2035c0ba804880c3018445f800480c3001400180610c1e019a030c06100cf001404d90cd01e600444368d9b04ee06dc06b816280c3001486680e510da012c225854b05ca1a1435d8bb101e643440db80d7013600446d180f7000a433407990d10a49017e16481b2800b0324002405383e2071c11f40138cb63a4a002cb27000a07e40098053158203349934053800a1a940fc82f10026014c15e819900fe017c0588ab717c61afc3e589bc80bf001402982bd00fe06b40088e73058e0c344074053800a1a940fc82f1002600443548083055a014c02f850d06563af483d405f8d4a041c8fc80cf0dfa15fa029c083000a004c0f986a503f20bc408380ed0a4247e414787f100a6025412040538d0614bc4348dea800b2c9c00280530a060434353801300c2184c16a865109ba195c2a38acd00be0a942ac86691b4901860028053021a140c566852701220fe43f6835f0b75014e593800500a6184c009801105aa194430c80670ad606b406081e100c1019e002801300a60b5426e81790022019c0d688c480cf0014009805305aa137400f81cf038e184c32882a5059e07d408c813680a72c9c00282bd02f2004c008807f035a39cc40788150f921c543738053036e1fb42dd862101420ce490940538fda44f42dd4051839e0142002cb2700a6001403382d5012e07dc7354097800a014c860806700221a2414186af101e1f243c485bb1d36034a046c6770cd241ea033c00500a6430414184c700221fb40f785ba80a7014c59340618b761a242bb8e7280a7001441f81f51775001e28f8e1a800b2c9c0bc80110d52001c002806700c2184c16a8097010a027c0db808d1ce64c541538b430692014c8c9408d85aa023204bc007000a004c00886a91ce6203c28683f1032640fa030c067000e00140bc80110d5e203c40a87c90f66) (q (ReplayFast.packedGroup 6 0x4c002800913f5005600a8013000a0bfc1c3802912e225348a3824700fe25ba00ac013001200140eb80b100d62e744d38a51055e06f404a8013000a2e2400489a7011a2e5c352803305da4814859839d16ea00549578133066602f45c0406b8026001400481d70ee2025c0588013000a00cc1c2806b05da4814859839d15b62af43528ac702660ccc56991cd09ea02f63498998816743e458c409585b60252058c0050026002405889a714a206f45c481d7238e43045ba852d0be215147f740b18026001400481d70ee2024404bc2db02b202562f88fe8812302444a6839d012a0a4c90f4095873a08a2048c0050066004e65f8012802f1a8400b90ba80271a8400990ba80ff18740b44013802643343508017822e005a033c8f5075e23ca00bc2e5221218ea009c0670012004c00b809705ae422404a4017a17a019c00b807f0122031c058809f163d02c635086b30b8a42ec2798681037e0d1c12a86bd018a0af2048c07f002e177c05e407f802601d40334017802642f42ef80670012005c0598009132e0dfc4eb40178d4242ec27990bd001245d465b838b024a27ac19a89ec802742f42ef8067001201fc0098097016203040488017018f2ce41a38c66802f1a84340809f0d2614b458f81bf070e4bf448b8c710d7615ec12a82ed002e368485682b7028e12aa062d07b18c64b9463440c1816202f659b834718c902c600480b3016102de27a89ec816727b404f89d2816300244f540138bbe019c0098067012a0b248444013816202cc0098b45016a339a009d0cb09e63a7c2e286a1009a02dc59c8b0b13921e6406b81970026167c45e40b38d42432c02680b30c7102de05a838706f224c494e8c28816b0c044e440b3966e06fc66686930a5a4bf41bc8cd7228e309a058c00913d627b44e483011325027e1d48a74811b174c348862104361fe4321821705b1004e6e287bf011a2d0c0098366811b1e7459a84051675019e04686a121760b943508067034902360468272812f27c46358347167902465a2834718e5023604683a11c49023604692910121025649a8387167902460018252811b02341d08ec2811b002474f85eb0742432c08d81fd065d02067f382211e0d01fe74f80090bd501c62e38ba70c421f1c3e48d530fee47d432086430a6634b2035d0b3026600141c282ff15b62bb4573913d0c422b4c7c287c680c72e9c050830306a10126177806a8013026c0028009197e012438b819d252200ca024c0050136002465f87fa806b0e8c6d2400b9c924b4a004c009001600d486586a100920136176839d15fe4a42024c03522c6012404d804d1876056c1c584d70e3a0bfc1bc838703c6243a026c09b0f3500d60248005009a00d41829147240a17a40068635071e14348b7905c809b026c0028566809300144849127006b026c3d34033806629441bd8b1c80670e141bc8a82801f12341f8850d001d002e002809b0016458c3fd401f894e12e2005c01f07c6002c04d8273237e0af2017c52d06bd007e017801e8063171c67c402d8f8e1f246a987f70c4200b200fc00501361fea005c0090136007c350803104d60864005825505da00cc1f28c6306fe2cd2019cb3705fe0312018c01f005f026c10c802f217a00c42e386f70f8e1f246a987f70066200c635403393860ecc96d8c66806331bc1bf8b40805f026c639837f168900b609e919a803f123400483f10136001432f804d003e07e40bd850d22de40e200fc5e9001a40ea00acb8922a62d9a007c65f22de013481c400b998a0f9466a400980121464283800b000a00240078cbf013601fc68a400f800a002465f80348013018c278800f00c6177c002820106220e9c1ab86ff0de61d648738009002a0b4c00f802d000e18d41c7800d0bd2014c1c68123097604847a990411fb200c484b402d8bbe242404d80298b6e30da00fc5df005a00a42ef82010622163c0fc801f091a0134019402d8bbe090c534854101021234026800d0bd2415a00ac00905f1003e00280630012023402480630bbe00141008311074e0d5c37f86f30eb2439c87a875b0dd6003c169801508ee0144017800d0bd218d41c780531f52409c1c68027005a04247a98fbb024a09347ec402f8a3e01c4028847704ce0804188858f0d4a07e4178852f004e150453481a103d63e6488b8fde802b177c1008311091a0134014858f03f2079c019400f800a018c2ef80490012005428f8071005e00342f48635071e003a017c5df121200ba024c063000a0024024808da4b60232024c0630012005423b8049228e0144570806b004e41a4041c14d0abd012603185df000a005428f807108ee080418883a706ae1bfc379875921ce002404d8083001a17a4206854114d23e9c0248fef01223d3c11a864b0dca40341528ea303d902460168515204a062c7cb40838a3e01c430682cc802b018c2ef848d000a01340418015001a17a4534854120ad020e1008311074e0d5c3ac90e70b1e07e4121803394d215048028fc50dba40c414e9014800f001c2bc8083094600ca014c635091a00342f4838f005102362ef851a8107039c07884cd0a5e2b840da40818c1e0b32037c0051a29003e2a0800e80d7071c0da40638012026c00285df1a29012600681b7060601ac528401f80c611bc20384cc802b128427f823102fd002600a815b002a) (ReplayFast.packedGroup 6 0x26c171804913a631d4636808d0ba61a54637869d1ca231ac0378a85055e01ac30e8c710d7642ec2798505006a14b421a847d18c618341c4878a80df000404d82e318ea01244e98c6d011a31bc03781cb03a63704039857d0d3a1a1435e90c705ce0592039c09b13a600040468c6f00de06dc34a85d311624414638800101360b8c63a869d217a18cc026406f8d822ac43f3406b8136274c133800105c631d497087f51aa61b2c45890c707a90126000806b17b22d14024800318e501ae0358d1300021b1a035c07519fa01bc6828081127a42f401a91ed10461e840358cc925f201ca035c081127a3414340806b18e6000c5a282b306f230d203ac075127a02060358c7300060e1c5a2407f8d3a17aa03ac00117b20ffc0248c7280e74a3466c406f80022f641c98c7300062d140378385155501be0008bd9072631cc1c58c3b13f2000c19e8b4480d700045ec804980920cec5a240498136000c4fc8c7300020d045ec40398c4a040201ac039006a2ce201ccce10092338c0008039179a27b419f833b19d2319c02f8ce700cb0bfc3a9405f9e1a179c6cc81250fa5014e2f385c080a3182c12f82d701fa0bcc0ec404d8c1e43dc14d817c802315ec0084049806a2ce402489ed00022f3419f912719d1012601a8b390073000419e8bcc806b000404d89ed0006319c1a08bcc806700cc014c001005100ce1a580010d5900ae0008af280532f6c4fd833d168d009e000845e803f084c1138f0e802f02ac937401584063ffa008c5e10055003635e83a51162126a003c29718b500164f989f9135a274c4fa839303c500060028d9b0001001600090d10002026c0028007001a005486680d70022009c00f40119456004400b402780220d346488da71905007e4b483831961005e50681b1145500564038000801b000400b90cc800f000c000c0050002001c65f8014800f001c0008005217a0052003c001000a00cc0068007000201940028015000a1a0485c90cb09e638940cb838b003e33dc67082f50649007e30a80850a462e12006c001000a00cc003800100ca0014006801580de341a006ce9f080617aa003c001000a01bc02f8005000201340194001800e0014000916309b5001e03280750003005400380011c9e003200ac0010e2e0192000c015000a1e0c00a8005000e007c860802702a600441008065240a3414354913300022e0c1bc8c54800300e41d382671ce6423440b85310a661cac2ab8e73102a1b9c0008645110e22248874027802a0194002801f00921e0a00fc015000a00d400f400188fa1a24357908d101e205440b85310e821b9c3958000802b001468390bd000f0014003916309b6001c03a8064801f1a44196400d800a136a003c00700520192003c007000a0c440068015001e35dc6ac888f1a3a36342d78d3f00221a2435784970b564a5c407908d0bfa066c23587a108fe0da405f9150801f00540068007000a45bc007801119c233dc01c822e802b0014682800519c2001467b8065004e056c0068007002a179494a84f300a100562968005000e00e40068d0119a613d400a4027801a00d401340518d2600142968039064a154c1c587c10dc20f043ae8877188100e623e8cc2806b00140328c3b073a0dc2006c065001a177c002815b09b5003600285df09b60014682806505a6001c2ef8035000a003468083630c4247d441386e719ee04d46614029800a00a2003c00500ca001c014c717197e136a00fc7490ead001e0028d05000a01940038029003e136a014c523010a0b4c0cb921f0b3e05b41ce80e302a1007e0028ce1000a33dc0328007009200e410c8433000a1a4c6368b3f110622046808cd30c424b6c27a849700ce007c41180d901ba0bf40144049810a1854169809d243d001e002800709b6001c2ef8027800a33dc6708c6d19a6036c033400780ca0014169804d000e009c01a850d22de17a4006863520ba01cc1c7806b070e04a2013c005228e0dc2003c065009a0b4c0038027006b24240028049002233843448cf709f200d2024c96906fa3162013c00505a617a4029838d1a0a341c2798635001a17a458b86af101a354c680922707160eec207811b0c4247d48268fbb09a23382003d147000e1a940fc82c0800f01240289069000e11dc0418026809b001435090cb009a0dc2037c6ab13e501ae5c78b6d22b22e2a032c00522562cfa02fc0051a0d00d61b18064806727cc4558c6c80530fac93040158aa637cc8fa40138102087410b8f328013082c8124005801243440098009002a0b940028029219a037c12b81708053004c00a8005011d00560018009802600145a380290012017c0484009802600145a3800900260054002803313f500560028013002a00240aa85cd226100a60148033802600140374015800a004c5a38009002600543da806b075600cc176809500fe00d457e40958f8e0bfc719407f85da004c00480051aa61ec48f6838b06de04cc8a68a1a80d70054009800900d6001403f82ed1b42317c099838b1436493c5ad8afc80ff0054019c013006501be1a38c7480d70014009927b002b0054009800500d601d403791c680d70054035806f85a24222035c013000a03240594015800a00540098b46802b005400980050ff500ce00284e6802b00540cb929106f2004c0028c36802b004c00a806e8053))) (q (ReplayFast.packedGroup 6 0x379c6dc829d02e10076149800680373724034801b007e0444095401980320a7414b8069007a0104144827500c200741a38062803b28ec19e8a548033009c011829d052e034400e8039004a006400d8020803300e400e8297053a009c1d2801903b60a2420d90bb20d619c43b94019874a0a7414b802301a2007401c82a503aa018413a808701160664445909300310096012804503aa0294030404583b60a2420d81668073011c013402580960114144806e80433724422401d80420074011829701a2009c1d2838b15aa00e44d5804f1d62211401290bb033e03ec336869d0a3209844f081b703ae277c94381e309c1013e6e480268073009c027833b008e008400e8023052e03441528027074a0e2c56a8dc9108a009485d86b9033e03ec336869d0b8a146413089b9036e075c4db825d250e078c01c8c08809f008400e8023052e034401383a507162b540238dc9108a42ec336869d04c226840db8025033e03ec28c899f03ae078c94389a4804b009400e8161014d011e6e48eb080470a840118047057e011c0118295009e0a6c02e8af900c242ec34e82a303fe40dc12e80591c0e28c202ec04f160601ac02e406f84ea0182035c29b259101864b98975067625e202ec023079a07fa023c06b0047013c14d845f0542316c58180610356448c14a864b0546163c80c8f39206e02b402381d321ee370401b8a33004601f43148d7b07ae40a453b902c808f013c14d845f0542316c5818061052a4064809805d04da3e3c023842680c3117c558804f05360a8462d8b03052a2be402e828908360774187405d8276262a027c295053601bc22f82a118b60174891804f043a085c038405d853601bc22f82a118b6018403882170446013c32580731e723d2c02e807a809f117c027861a80e70a6c037845f0542316c32582a31e72299c01b85f921ee0abc09f404f95623fac0278a6680e30a6c22f82a118b63cc480c864b14ce2ac4027861a80c30a6c037845f0542316c110821d044e408480c8fe505461694533803700c2182487b8511085101be14a806f044208740358fe480df01bc1e6819103fd01be79882171e0a01ae1e6912280cb019459b406380020d0451b40598c421874516404d800205741cc403b84ae0a32018cdd7104e1b9c8d0910501760ca2017c00117b500b662f82a5013100561c989ac801f0004171400b87020e145d9800315e5001600080590016003c002800300660e1c1c2893f02b62ab2007c00b000a000c0008059168d002e00280030002012401885c500162bcc007869d079a13cc34a90bd21ae394401a8b37167a125c296802d002a1fe43fa875d1aa6135418d91ec805b000c0009127132642f401a869d1ca22cf42968af30d2a2cfc1548217055e4bf451e8b430b22013200ac5510c862cd430c861d168615ec3068144801f00140058031009217ac001800115e62d0434c85c50d520e9c1008b3f0c42003c3e387f50dee44f4321803b055242f48448359006a23443ad86f903662cf409a92db005e0fa441289c902be1d7c0318df68017002c85e8034801700140059127079a142c2848015016a019200ac00117a20cf44f8400b809201ac0028003002a002c66a928d10d5002e2a4800a802b00c40358549000a012400a85c5005a01bc0058cd280df4a3403c402d874e15b419e82df0a5a1884007802f005a3f1c3e387f5092e11f424086f7227a190c0e081c3031101ae02480050062005419e806b19f227d438b83ff030901ae0248031002a1a6c310800500621714024806f0d960e2c1c383bf033a01aa037c8270dce0e1c32182a903660f0c035c197126900562e2800110c621945ea806b002a2f4a035d1f50a6a2f3a00ac6210ada1a5c4118825104e1f243af86e7227a3ff42ce864305f606e40e183fb002a498424f873680630014359869f006a1a1c35c84f31caa000c000804925422ea40188af316822cdc59e8621092e14b496d885710460c5c930856d167d01960008bcb067a27aa018c00525423954024803119a6019466a403197521acc34f80351caa002e00580b519ed002e24b8001016a2f440188cf905be15b4016400580020124002800b00de01ac039887110de2ecc19e8ba918d631b47558035057a0954139838505fe0c04205807118ca31bc62286190c3a1c62039c37f001501be0008a9700022ecc19f8c7480d71714005800106fe2ecc19e89d30bca31b4637800f0f8e0bfc89e400f8c421a546a9870d001e466a016c6210d2a1d945ee88250632466a007c3190141002e0008b1f109e214457983410686264c5a383930d2a2cfc03585c50bca2d043108f9f0ada078c03b802d1d5a002c41288271056003c01d875f0dce0c5418e81a3038a3ff432187650e5e0f1c23383b70572429439a86d107fa14ec061818680d70004579834113260d0c5a3839317522cf403585090a0a01bc59b406b8dae1adc5a080350c4215b42e381e30a5a09a400781b706710016000800501360b8c5ed8bb3135a01ac5e8804917a6023403983cd17a901ce00085090a0a01bc5e5406b8002001404d82e300e62f6a002c00101360b8c035834113f600144f880738a16394403f86b8800b01ac1a0809b00e6000400281b70d820ddc4e0407381360004171806b068227ec34e90bb0136142428289eb00df027c01a406b8002) (q (ReplayFast.packedGroup 6 0x34004801100a630ec024838b005a171c00a4005800a001c41180210015001e3f1801f003a005c009802d0ada1f9c15e809b0022172c01186250bf634cc1238006804724ec1c18c708043000400f80170026003434082d50072094430c8e0b053e22c4012928708a63a7200fc017001a002400280110d020b542f3803904a216f414f8e6b091d0076002800b001a005c3178250802f002c00b83a70085005e004801d0022005c002401d84e62a140068389122e431c3c34013802600f40248613003209ca00dc00d007a42e40244019807a0124005801780be003200ac6910c3a006440e8e0a801f2d0c1c3893a801b00b40078005001a2d1c009c09b00150036000805517b60cec63a92410065002e0088009800a0024001800b068a0d0463a8009001a19c400986b923b242e40098009000200540a18a58802b00240008295002a00a4458801e802b00741d24013801a1ac400486710d3e0054005834104020004632801318d645dc00b4013802642e4005834118de15b4006869f006a002400a8c65092e1714338866b0616035c05487c318c5004e0188008801b002401890b900160d0463790bb0a0a00d40058009002a0d04632856d0016079485d84f30012394435985c506821dfc6358c630a5a00840208c71122e0e24542802706fa303a004c00b00260d040048b1e8017002c017834d00022ecc001801a8017000400d80151796002c002800317661a1485e8035001a043c5e8806706ee035c8628ba0801b000c000866b0cee00348ec90ba8017006c0008015000a000c5e4802d179642e45d983e5217a2f5439880350b9615b43e3877f013e002c1c18d530e1a008c5e88a5711d611d45eb40298526316a00dc0130055005e00b830a802b378c86b401385ee00241a38001067a2eca004c009002a004a004c01b000213cc00990bd0a1600245e8800500022bcc00090b9006a14a45ea8697070a295c65b856922e90026009850b0a12002485e85c509e6006c002803521720cf459e82010a5200b40328b410ada07943bf8021166a2d0c3ce88d10cca0df40288b0a80270804019820100022bcc1a280288013080401b80290036000485e850b1caa47bc01d8201000200241509123052a0eec09280128077161419e852b0a6a2faa004c03b042608140048fee8077403410f822704463f7c78d824b1ff5006e01d833d0036000c59d401b803600ee0008bce80370d046344009811240341258008801f0004103800f0002297a007c001040e026c00740158d72001400185e7217619ac00d866522ea00543f7401b9b92432c0cb801b1d6100e630985e7193500ce17b8032806f013459340238d2206a200ac2a502ad00460088993002a0de44e04015807600e40118571007600d400889930072008c34089f100da000400a91ed10521cac1bf838513a625ec9468197081232dc4f589e9009202dc89a401580720e2c00a8e2513a50046002800313a6004400080148023008c00881b7005a00e40228047256627ac112803f0d423a7c07a9233006d00fe023800313a6008c02589f7004e00fa025c9ad004600e402392b313d61af402289e9002206dc00189d3005a1a0487d83810f8e25ec6a986ce808f2704001837713a5011601180410071004601c8023007a0124008804182824a2201fc38112f500464f4801113ee008c01e80490006274c4368015082a42d485c89f48023008c01e8049007221b44d686950006274c00a802d0d76182c00887df142e27d429089f113de15b44f584990a5647f41bb83811b1e04cc4e0897b05ba368201ec637000900ee85e8022807300e44c98387113d00e6001889f0706274a01bc0230b8a17843dc40238046000c0198992803f007c79d8211200500b6018802d167d00c60008bd30136000c4f9834118d900b60008bd3000a0cec19f833d18da341c02f89f2804f0b9c35e87ef005a31743178156804b0b2c01d4023801e27ea010c53709920dd200cc61d0061005e0758019004600840138b032002005c79c811f022a00e405c8fb7113203940a48fc91c521f4413d9012802f00640118021004e2c0c8008057004a4064056803d14d63f4c4d5884101720c7c50c8fc902e6005c37686f30dea1cd437d8755032a0b0c298847b1d41009601080190046009408980b906e5009602d8019004600840138b0320020bdc7e9803f004a1aa4300812f143238a2012c02700422c0c00c82f7004640047e9803f1f1e145437986ff004a02e41aa4025943200dc012403f831643947f5826701260c9a01ec0ad022625847db80ff1f9100e600c8023023e045453580b91355009e01080190046485c458900104223ce2012c0190c02299c71440218032316c1498db90d82012c00c82e70d7a008c56a802520323fe418c8021135629ac1ca811f02262eac7988fb3220e02bc051901d085e3e32010c019004a40640118ff9063236e406b835b05ee0344010811f022a29ac7e88fb302ee0e6c3b390bf22b61ce45db81051b4e0d4a012c02704160ecc6dc86c10096006462d8023135602e440d80251b92279a013cdb90d82012c00c8c5b06b60bdc0119001075a00e4012802680731aa401b80190046400405c8fad03020e6c3b3873906a500de6e4881a804f279c5e380d1022a02e2012ce6d006d008611182131ff100661d2801905ce) (ReplayFast.packedGroup 1 0x400d800317aa0064637800300120cec008809b1681000e0028003003e007400780050006007c3cc83a7002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41998 : (runProg 6 (evenMask 217) (s41998,get4 s41998 0) p41998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h63 h64 h76 h87 h94 h100 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s41998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,Z7601,(R u1 Z3 1)⟩,⟨Z970,Z5150,Z970,Z970⟩,⟨(R Z1789 u36 36),(R Z5497 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2757,Z6208,Z2757,Z2757⟩⟩,⟨⟨Z291,(R (R (R Z4489 u36 36) u100 100) u114 114),Z291,Z291⟩,⟨Z1114,Z5232,Z1114,Z1114⟩,⟨Z2050,Z5610,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6520,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4967 u36 36) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5322,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2274,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2274,Z2274⟩,⟨Z3382,Z6793,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z5066,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5395 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,Z6951,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7728,(R u65 Z31 65)⟩,⟨(R u28 Z987 28),Z5174,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1895,Z5518,Z1895,Z1895⟩,⟨(R u63 Z2830 63),Z6276,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4910,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5250 u36 36) u100 100) u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u121 Z2112 121),(R Z5628 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z6628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4984,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1352,Z5341,Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z5743,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z6818,Z3447,Z3447⟩⟩,⟨⟨Z811,Z5083,Z811,Z811⟩,⟨(R u87 Z1584 87),(R (R Z5419 u36 36) u100 100),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2640,Z5976,Z2640,Z2640⟩,⟨Z3708,Z7148,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,Z7817,(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),Z5198,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5545 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6356,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4931 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1206 u23 23),Z5278,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2186,(R (R Z5656 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u126 Z3198 126),Z6704,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z623,(R Z5006 u114 114),Z623,Z623⟩,⟨(R u28 Z1399 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5779,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3517,Z6862,Z3517,Z3517⟩⟩,⟨⟨Z882,(R (R Z5103 u36 36) u100 100),Z882,Z882⟩,⟨(R (R Z1656 u94 94) u128 128),Z5438,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2664,Z6040,Z2664,Z2664⟩,⟨Z3760,Z7329,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4319,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 Z1060 87),Z5215,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1975,Z5582,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z6448,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4948,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5301 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2233,Z2233⟩,⟨Z3326,Z6751,Z3326,Z3326⟩⟩,⟨⟨Z679,Z5038,Z679,Z679⟩,⟨(R u30 Z1450 30),Z5377,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2495,(R (R Z5817 u109 109) u114 114),Z2495,Z2495⟩,⟨Z3587,Z6890,Z3587,Z3587⟩⟩,⟨⟨Z917,Z5122,Z917,Z917⟩,⟨Z1706,(R Z5467 u114 114),Z1706,Z1706⟩,⟨Z2697,Z6112,Z2697,Z2697⟩,⟨Z3801,Z7499,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,Z7627,(R u1 Z10 1)⟩,⟨Z974,(R Z5157 u109 109),Z974,Z974⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5503,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2771,Z6224,Z2771,Z2771⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4531 u114 114),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1123 u94 94),Z5237,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u36 36),Z5614,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6572,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4971 u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5327,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),(R (R Z5698 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,Z6804,Z3388,Z3388⟩⟩,⟨⟨Z758,Z5070,Z758,Z758⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5401,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5857 u114 114),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,Z6978,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z7772,Z35⟩,⟨Z997,(R Z5180 u114 114),Z997,Z997⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5523 u36 36) u100 100),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u63 Z2839 63),Z6292,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4918,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5254 u36 36) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z5635,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z6648,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z594 76),Z4988,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1381,Z5345,Z1381,Z1381⟩,⟨Z2402,Z5750,Z2402,Z2402⟩,⟨Z3471,Z6831,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z828 1),Z5088,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u30 (R u28 Z1607 28) 30),(R Z5425 u114 114),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2645,Z5996,Z2645,Z2645⟩,⟨Z3716,Z7172,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4221 u109 109),Z7830,(R u65 Z68 65)⟩,⟨Z1032,(R Z5202 u114 114),Z1032,Z1032⟩,⟨Z1954,(R Z5553 u114 114),Z1954,Z1954⟩,⟨Z2911,Z6380,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),Z4935,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1210 87),(R Z5285 u109 109),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2190,(R (R Z5660 u36 36) u100 100),Z2190,Z2190⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6714,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5014,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 Z1407 28),Z5363,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,(R Z5791 u109 109),Z2454,Z2454⟩,⟨Z3524,Z6877,Z3524,Z3524⟩⟩,⟨⟨Z892,Z5108,Z892,Z892⟩,⟨(R u1 Z1666 1),(R (R Z5443 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6056,Z2668,Z2668⟩,⟨Z3776,Z7366,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4377,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1077,Z5219,Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6468,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4953,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1270 121),Z5307,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,(R (R Z5678 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3337,Z6763,Z3337,Z3337⟩⟩,⟨⟨Z696,(R Z5045 u114 114),Z696,Z696⟩,⟨Z1461,(R Z5382 u109 109),Z1461,Z1461⟩,⟨(R Z2505 u128 128),(R (R Z5823 u109 109) u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3610,Z6895,Z3610,Z3610⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5127 u36 36) u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1734 u36 36),(R Z5473 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6136,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3808,Z7520,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3860,Z7639,(R u1 Z14 1)⟩,⟨(R u28 Z978 28),Z5163,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5510,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u126 Z2812 126),Z6240,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4693,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z5241 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5619 u114 114),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6588,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4975,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1341,Z5331,Z1341,Z1341⟩,⟨Z2310,(R (R Z5703 u36 36) u100 100),Z2310,Z2310⟩,⟨Z3422,Z6810,Z3422,Z3422⟩⟩,⟨⟨(R Z780 u12 12),Z5075,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u63 Z1557 63),(R Z5406 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2619,Z5864,Z2619,Z2619⟩,⟨Z3671,Z7014,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4065,Z7788,(R u1 Z39 1)⟩,⟨Z1003,Z5187,Z1003,Z1003⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R Z5527 u36 36) u100 100),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u87 Z2858 87),Z6308,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u7 Z342 7),Z4923,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z5266,Z1197,Z1197⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5641 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3105,Z6668,Z3105,Z3105⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4993 u36 36) u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5349,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2409 63),Z5758,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),Z5093,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z5429,Z1614,Z1614⟩,⟨Z2655,Z6014,Z2655,Z2655⟩,⟨Z3733,Z7242,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4267 u36 36) u100 100),Z7843,Z87⟩,⟨(R Z1047 u23 23),Z5206,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1963,(R Z5562 u109 109),Z1963,Z1963⟩,⟨(R Z2926 u128 128),Z6408,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4940 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1217 87),(R Z5289 u109 109),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2207,(R (R Z5665 u36 36) u100 100),Z2207,Z2207⟩,⟨Z3317,Z6728,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5018,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1416 28),(R Z5367 u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2472,Z5798,Z2472,Z2472⟩,⟨Z3547,Z6882,Z3547,Z3547⟩⟩,⟨⟨Z904,Z5112,Z904,Z904⟩,⟨(R u65 Z1692 65),(R (R Z5447 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,Z6080,Z2677,Z2677⟩,⟨Z3784,Z7440,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4423 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5224,Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R (R Z5594 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6484,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4957,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1277 121),Z5314,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,(R (R (R Z5683 u36 36) u100 100) u109 109),Z2241,Z2241⟩,⟨Z3353,Z6767,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u94 94),Z5054,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1497 u94 94),Z5386,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2515 57),(R Z5832 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,Z6899,Z3632,Z3632⟩⟩,⟨⟨Z945,(R (R Z5131 u36 36) u100 100),Z945,Z945⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5482 u109 109) u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6168,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3824,Z7567,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7701,(R u1 Z18 1)⟩,⟨Z982,(R Z5169 u109 109),Z982,Z982⟩,⟨Z1885,Z5514,Z1885,Z1885⟩,⟨Z2825,Z6260,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),Z4906,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5245,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u57 Z2089 57),Z5623,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6604,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4980,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1346 28),Z5336,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),(R Z5730 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,Z6814,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z797 76),Z5079,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u63 Z1569 63),Z5412,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2632,Z5960,Z2632,Z2632⟩,⟨Z3691,Z7104,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,Z7808,(R u1 Z43 1)⟩,⟨Z1012,Z5194,Z1012,Z1012⟩,⟨Z1931,(R Z5534 u109 109),Z1931,Z1931⟩,⟨Z2884,Z6332,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z389 1),Z4927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,(R Z5271 u114 114),Z1202,Z1202⟩,⟨Z2166,Z5648,Z2166,Z2166⟩,⟨(R (R Z3123 u92 92) u128 128),Z6690,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4997 u36 36) u100 100),Z609,Z609⟩,⟨Z1393,(R (R Z5354 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u63 Z2417 63),Z5770,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3501,Z6852,Z3501,Z3501⟩⟩,⟨⟨Z873,Z5097,Z873,Z873⟩,⟨Z1640,Z5434,Z1640,Z1640⟩,⟨Z2660,Z6028,Z2660,Z2660⟩,⟨Z3739,Z7288,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4299,Z7848,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1053 87),Z5211,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1971,(R Z5575 u114 114),Z1971,Z1971⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R Z4944 u109 109),Z450,Z450⟩,⟨Z1226,Z5294,Z1226,Z1226⟩,⟨Z2222,(R (R Z5669 u36 36) u100 100),Z2222,Z2222⟩,⟨Z3322,Z6743,Z3322,Z3322⟩⟩,⟨⟨Z657,Z5025,Z657,Z657⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5373,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2482,(R Z5804 u114 114),Z2482,Z2482⟩,⟨Z3581,Z6886,Z3581,Z3581⟩⟩,⟨⟨(R Z913 u114 114),Z5118,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5451 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2689 u36 36),Z6092,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3793,Z7488,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z268,Z4457,Z268,Z268⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z2030,Z5601,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6504,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z485,Z4962,Z485,Z485⟩,⟨(R u30 (R u28 Z1289 28) 30),Z5318,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,⟨Z2248,(R (R Z5688 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3372,Z6776,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z5060,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5391 u109 109) u114 114),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2522 57),(R Z5841 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩,⟨⟨Z952,(R (R Z5135 u36 36) u100 100),Z952,Z952⟩,⟨Z1765,(R Z5486 u109 109),Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),Z6184,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3828,Z7584,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,Z7603,(R u1 Z5 1)⟩,⟨Z971,(R Z5151 u114 114),Z971,Z971⟩,⟨(R Z1790 u36 36),Z5499,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2766,Z6212,Z2766,Z2766⟩⟩,⟨⟨Z292,(R (R (R Z4491 u36 36) u100 100) u114 114),Z292,Z292⟩,⟨Z1115,Z5233,Z1115,Z1115⟩,⟨(R Z2052 u36 36),(R Z5611 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6524,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4968,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1302 28),Z5323,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2275 76),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3384,Z6798,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R Z5067 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5397 u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z6954,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7729,(R u65 Z32 65)⟩,⟨(R u28 Z988 28),Z5175,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨(R u63 Z2833 63),Z6280,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4914,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5251 u36 36) u100 100),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u121 Z2117 121),(R Z5629 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6632,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4985 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1358,Z5342,Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z5744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3467,Z6824,Z3467,Z3467⟩⟩,⟨⟨(R u1 Z814 1),Z5084,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1590 87),Z5420,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2642,Z5980,Z2642,Z2642⟩,⟨Z3710,Z7158,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4179,Z7822,(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),Z5199,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1951,Z5548,Z1951,Z1951⟩,⟨(R (R Z2900 u54 54) u64 64),Z6360,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4932,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1207 u23 23),(R Z5279 u114 114),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2187,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6708,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z624,Z5008,Z624,Z624⟩,⟨(R u28 Z1401 28),(R (R Z5359 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5784,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3519,Z6868,Z3519,Z3519⟩⟩,⟨⟨Z884,Z5105,Z884,Z884⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5439,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2665,Z6044,Z2665,Z2665⟩,⟨Z3762,Z7330,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4321 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1067,(R Z5216 u114 114),Z1067,Z1067⟩,⟨Z1976,(R (R Z5587 u36 36) u100 100),Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z6452,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4949,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),Z5303,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R (R Z5675 u36 36) u100 100),Z2234,Z2234⟩,⟨Z3328,Z6752,Z3328,Z3328⟩⟩,⟨⟨Z680,(R Z5042 u114 114),Z680,Z680⟩,⟨(R u30 Z1453 30),Z5378,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2498,(R Z5818 u109 109),Z2498,Z2498⟩,⟨Z3606,Z6892,Z3606,Z3606⟩⟩,⟨⟨Z921,Z5123,Z921,Z921⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨Z2699,Z6120,Z2699,Z2699⟩,⟨Z3803,Z7508,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,Z7628,(R u1 Z11 1)⟩,⟨(R u28 Z975 28),Z5158,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5504,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2800 126),Z6228,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4603,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1124 u94 94),Z5238,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2070,Z5615,Z2070,Z2070⟩,⟨(R u57 Z3020 57),Z6576,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4972,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5328 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2287 76),(R (R Z5699 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3390,Z6806,Z3390,Z3390⟩⟩,⟨⟨Z762,Z5071,Z762,Z762⟩,⟨Z1553,(R Z5403 u114 114),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5858 u114 114),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3666,Z6987,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,Z7774,(R u1 Z36 1)⟩,⟨Z999,(R Z5181 u114 114),Z999,Z999⟩,⟨(R (R Z1920 u69 69) u103 103),(R (R (R Z5524 u36 36) u100 100) u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R Z2848 u23 23),Z6296,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z339 7),Z4919,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R (R Z5255 u36 36) u100 100),Z1193,Z1193⟩,⟨(R Z2131 u109 109),Z5636,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u28 Z3080 28),Z6652,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4989,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1384,(R Z5346 u114 114),Z1384,Z1384⟩,⟨(R u63 Z2404 63),(R Z5753 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,Z6832,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z840 65),Z5089,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u30 Z1608 30),Z5426,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2647,Z6004,Z2647,Z2647⟩,⟨Z3718,Z7177,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4261,Z7831,(R u65 Z69 65)⟩,⟨Z1041,Z5203,Z1041,Z1041⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,⟨Z2916,Z6392,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z424 65),Z4937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1212 87),(R (R Z5286 u109 109) u114 114),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2194,(R (R Z5661 u36 36) u100 100),Z2194,Z2194⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6715,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5015 u114 114),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1409 28),Z5364,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2459,(R Z5794 u109 109),Z2459,Z2459⟩,⟨Z3525,Z6879,Z3525,Z3525⟩⟩,⟨⟨Z895,(R Z5109 u114 114),Z895,Z895⟩,⟨(R u1 Z1672 1),(R (R Z5444 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,Z6060,Z2670,Z2670⟩,⟨Z3778,Z7375,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4389 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1078 30),Z5220,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1987 7),(R (R Z5591 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6472,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4954 u36 36) u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1271 121),Z5308,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2238,Z2238⟩,⟨Z3341,Z6764,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u94 94),Z5047,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1485,Z5383,Z1485,Z1485⟩,⟨(R Z2506 u128 128),(R (R Z5824 u109 109) u114 114),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3611,Z6896,Z3611,Z3611⟩⟩,⟨⟨Z941,(R (R Z5128 u36 36) u100 100),Z941,Z941⟩,⟨(R Z1735 u36 36),Z5474,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6148,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3818,Z7535,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,Z7656,(R u1 Z15 1)⟩,⟨(R u28 Z979 28),(R (R Z5166 u109 109) u114 114),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,Z5511,Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z6244,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4709,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5242,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5620,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6592,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z573 76),Z4976,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1342 28),(R Z5332 u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5705 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z6811,Z3424,Z3424⟩⟩,⟨⟨Z782,(R (R Z5076 u36 36) u100 100),Z782,Z782⟩,⟨(R u63 Z1560 63),Z5408,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2620,Z5866,Z2620,Z2620⟩,⟨Z3672,Z7023,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4077,Z7789,(R u1 Z40 1)⟩,⟨Z1006,Z5188,Z1006,Z1006⟩,⟨Z1924,(R (R Z5528 u36 36) u100 100),Z1924,Z1924⟩,⟨(R u87 Z2864 87),Z6316,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u7 Z343 7),Z4924,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1198,Z5268,Z1198,Z1198⟩,⟨(R Z2160 u58 58),Z5643,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6672,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4994 u36 36) u100 100) u109 109),Z599,Z599⟩,⟨(R Z1390 u92 92),Z5350,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2411 63),Z5759,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3495,Z6836,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z853 65),(R Z5094 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R Z5431 u36 36) u100 100),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2656,Z6016,Z2656,Z2656⟩,⟨Z3735,Z7244,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4269,Z7844,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u23 23),Z5208,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1965,(R Z5563 u109 109),Z1965,Z1965⟩,⟨(R Z2928 u128 128),Z6416,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4941,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1219,(R Z5290 u109 109),Z1219,Z1219⟩,⟨Z2210,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2210,Z2210⟩,⟨Z3318,Z6730,Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z5021 u109 109),Z652,Z652⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5368,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5799,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3548,Z6883,Z3548,Z3548⟩⟩,⟨⟨Z907,(R (R Z5115 u36 36) u100 100),Z907,Z907⟩,⟨(R u65 Z1694 65),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,Z6084,Z2679,Z2679⟩,⟨Z3786,Z7457,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z247,Z4441,Z247,Z247⟩,⟨(R u30 Z1087 30),Z5225,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1995 7),(R (R Z5595 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z6488,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4959,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1279 121),(R (R Z5315 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2242,Z2242⟩,⟨Z3355,Z6768,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z5057,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1498 u94 94),Z5387,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2516 57),(R Z5833 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3633,Z6900,Z3633,Z3633⟩⟩,⟨⟨Z947,(R (R (R Z5132 u36 36) u100 100) u114 114),Z947,Z947⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5483 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2719,Z6172,Z2719,Z2719⟩,⟨Z3825,Z7575,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7720,(R u65 Z21 65)⟩,⟨Z983,(R Z5170 u109 109),Z983,Z983⟩,⟨Z1888,(R Z5515 u114 114),Z1888,Z1888⟩,⟨Z2826,Z6264,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),Z4907,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5247 u36 36) u100 100),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u57 Z2093 57),(R Z5625 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),Z6608,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4981,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1347 28),Z5337,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),(R Z5738 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨Z800,(R Z5080 u109 109),Z800,Z800⟩,⟨(R Z1574 u23 23),Z5413,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2634,Z5964,Z2634,Z2634⟩,⟨Z3694,Z7107,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4105,Z7810,(R u1 Z45 1)⟩,⟨Z1015,Z5195,Z1015,Z1015⟩,⟨Z1937,Z5538,Z1937,Z1937⟩,⟨Z2885,Z6340,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),Z4928,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u23 23),Z5273,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2177,Z5650,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6694,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z615,(R (R Z4998 u36 36) u100 100),Z615,Z615⟩,⟨(R u28 Z1395 28),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u63 Z2420 63),Z5771,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3503,Z6854,Z3503,Z3503⟩⟩,⟨⟨Z875,Z5099,Z875,Z875⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5435 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2661,Z6030,Z2661,Z2661⟩,⟨Z3755,Z7292,Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z141,Z4301,Z7849,Z141⟩,⟨Z1054,Z5212,Z1054,Z1054⟩,⟨Z1972,Z5577,Z1972,Z1972⟩,⟨(R u57 Z2940 57),Z6432,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨(R Z1234 u72 72),Z5296,(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2224,(R (R Z5670 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3323,Z6748,Z3323,Z3323⟩⟩,⟨⟨(R u30 Z658 30),(R Z5032 u109 109),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1447,(R Z5374 u109 109),Z1447,Z1447⟩,⟨Z2485,Z5807,Z2485,Z2485⟩,⟨Z3582,Z6887,Z3582,Z3582⟩⟩,⟨⟨(R Z914 u114 114),(R Z5119 u109 109),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1701 65),(R (R Z5452 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2690 u36 36),Z6100,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3795,Z7493,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4469 u36 36) u100 100),Z269,Z269⟩,⟨Z1105,(R Z5229 u114 114),Z1105,Z1105⟩,⟨Z2038,Z5606,Z2038,Z2038⟩,⟨(R u121 Z2962 121),Z6508,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,Z4963,Z491,Z491⟩,⟨(R u28 Z1290 28),(R Z5319 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,(R (R Z5689 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3373,Z6777,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5061 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5392 u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2544 121),Z5844,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z6932,Z3644,Z3644⟩⟩,⟨⟨Z958,(R (R Z5136 u36 36) u100 100),Z958,Z958⟩,⟨Z1779,(R Z5488 u114 114),Z1779,Z1779⟩,⟨(R (R Z2741 u54 54) u61 61),Z6188,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3829,Z7585,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,Z7624,(R u1 Z6 1)⟩,⟨(R u28 Z972 28),Z5153,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1791,Z5500,Z1791,Z1791⟩,⟨Z2767,Z6216,Z2767,Z2767⟩⟩,⟨⟨Z293,(R (R Z4495 u36 36) u100 100),Z293,Z293⟩,⟨Z1118,(R (R Z5235 u36 36) u100 100),Z1118,Z1118⟩,⟨(R Z2053 u36 36),Z5612,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6528,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4969,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1305 30),Z5324,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u76 Z2278 76),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3385,Z6802,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z5068,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5399,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2576,(R Z5854 u114 114),Z2576,Z2576⟩,⟨Z3661,Z6955,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,Z7730,(R u65 Z33 65)⟩,⟨Z989,Z5176,Z989,Z989⟩,⟨Z1903,(R (R Z5521 u36 36) u100 100),Z1903,Z1903⟩,⟨(R u63 Z2836 63),Z6284,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4915 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u121 Z2119 121),(R Z5630 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6636,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4986,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1359,Z5343,Z1359,Z1359⟩,⟨(R Z2396 u109 109),Z5745,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3469,Z6826,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z817 1),Z5085,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5423 u109 109),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2643,Z5984,Z2643,Z2643⟩,⟨Z3712,Z7168,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4197,Z7827,(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),(R Z5200 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1952,(R Z5551 u109 109),Z1952,Z1952⟩,⟨(R (R Z2904 u54 54) u64 64),Z6368,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4933,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1208,Z5281,Z1208,Z1208⟩,⟨Z2188,(R (R Z5658 u36 36) u100 100),Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6712,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z625,Z5009,Z625,Z625⟩,⟨(R u28 Z1403 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5786,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3521,Z6869,Z3521,Z3521⟩⟩,⟨⟨Z885,Z5106,Z885,Z885⟩,⟨Z1659,Z5440,Z1659,Z1659⟩,⟨Z2666,Z6048,Z2666,Z2666⟩,⟨Z3763,Z7346,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4323 u36 36) u100 100),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1074 u69 69),Z5217,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1981 7),(R (R Z5588 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6460,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4950,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1265 121),Z5304,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,(R (R Z5676 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3333,Z6753,Z3333,Z3333⟩⟩,⟨⟨Z683,(R Z5043 u114 114),Z683,Z683⟩,⟨(R u30 Z1455 30),Z5379,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2503 u128 128),(R Z5819 u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3608,Z6893,Z3608,Z3608⟩⟩,⟨⟨Z926,Z5124,Z926,Z926⟩,⟨Z1729,Z5470,Z1729,Z1729⟩,⟨Z2701,Z6124,Z2701,Z2701⟩,⟨Z3805,Z7518,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,Z7630,(R u1 Z12 1)⟩,⟨Z976,(R Z5159 u114 114),Z976,Z976⟩,⟨(R (R Z1815 u67 67) u100 100),Z5506,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u126 Z2806 126),Z6232,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4633 u109 109),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1126 u94 94),(R Z5239 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5617 u109 109),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z6580,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4973 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1339 u94 94),Z5329,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u100 100),(R (R Z5700 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3413,Z6807,Z3413,Z3413⟩⟩,⟨⟨Z774,Z5073,Z774,Z774⟩,⟨Z1554,(R Z5404 u114 114),Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5860 u114 114),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3668,Z6988,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4053,Z7778,(R u1 Z37 1)⟩,⟨Z1000,Z5183,Z1000,Z1000⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R Z5525 u36 36) u100 100),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨Z2852,Z6300,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),Z4921,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,(R (R Z5256 u36 36) u100 100),Z1194,Z1194⟩,⟨Z2136,(R Z5639 u114 114),Z2136,Z2136⟩,⟨(R u28 Z3091 28),Z6656,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4991 u36 36) u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1386,Z5347,Z1386,Z1386⟩,⟨(R u63 Z2407 63),Z5754,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3473,Z6833,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5090 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1611 28),Z5427,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2649,Z6008,Z2649,Z2649⟩,⟨Z3719,Z7223,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4263,Z7832,(R u65 Z70 65)⟩,⟨(R Z1044 u23 23),Z5204,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1959,(R Z5559 u109 109),Z1959,Z1959⟩,⟨Z2923,Z6400,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z427 65),Z4938,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1213 87),(R Z5287 u109 109),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z2196,(R (R Z5663 u36 36) u100 100),Z2196,Z2196⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6718,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5016,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u28 Z1412 28),(R Z5365 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2461,(R Z5796 u114 114),Z2461,Z2461⟩,⟨Z3545,Z6880,Z3545,Z3545⟩⟩,⟨⟨Z901,Z5110,Z901,Z901⟩,⟨(R u1 Z1675 1),(R (R Z5445 u36 36) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2671,Z6068,Z2671,Z2671⟩,⟨Z3780,Z7393,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4405,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6476,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4955,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),Z5310,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2239,Z2239⟩,⟨Z3351,Z6765,Z3351,Z3351⟩⟩,⟨⟨(R Z702 u94 94),Z5048,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1495 u94 94),(R Z5384 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2509 57),(R Z5828 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z6897,Z3613,Z3613⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z5129 u36 36) u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1743,Z5477,Z1743,Z1743⟩,⟨(R (R Z2716 u100 100) u114 114),Z6152,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3821,Z7562,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,Z7679,(R u1 Z16 1)⟩,⟨Z980,(R Z5167 u109 109),Z980,Z980⟩,⟨Z1873,Z5512,Z1873,Z1873⟩,⟨(R u126 Z2818 126),Z6248,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4904,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5243,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2083,Z5621,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6596,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),Z4977,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1343 28),Z5333,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z6812,Z3425,Z3425⟩⟩,⟨⟨(R Z783 u12 12),Z5077,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u63 Z1563 63),Z5409,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2623,Z5869,Z2623,Z2623⟩,⟨Z3689,Z7032,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,Z7792,(R u1 Z41 1)⟩,⟨Z1008,Z5190,Z1008,Z1008⟩,⟨Z1925,(R (R Z5529 u36 36) u100 100),Z1925,Z1925⟩,⟨(R (R Z2872 u103 103) u127 127),Z6324,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4925 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,(R Z5269 u109 109),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),Z5645,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6680,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4995 u36 36) u100 100),Z602,Z602⟩,⟨(R Z1391 u92 92),(R (R Z5352 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2413 63),(R Z5761 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3498,Z6837,Z3498,Z3498⟩⟩,⟨⟨Z859,Z5095,Z859,Z859⟩,⟨(R u30 (R u28 Z1618 28) 30),Z5432,(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2658,Z6020,Z2658,Z2658⟩,⟨Z3737,Z7247,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4271,Z7845,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1050 87),Z5209,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1966,(R Z5566 u114 114),Z1966,Z1966⟩,⟨(R Z2929 u128 128),Z6420,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z436,Z4942,Z436,Z436⟩,⟨Z1221,(R Z5292 u114 114),Z1221,Z1221⟩,⟨Z2212,(R (R Z5667 u36 36) u100 100),Z2212,Z2212⟩,⟨Z3319,Z6736,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z5023 u114 114),Z653,Z653⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5370,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5800,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3550,Z6884,Z3550,Z3550⟩⟩,⟨⟨Z911,Z5116,Z911,Z911⟩,⟨(R u65 Z1695 65),(R (R Z5449 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,Z6086,Z2681,Z2681⟩,⟨Z3787,Z7466,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z259,Z4443,Z259,Z259⟩,⟨Z1088,Z5226,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5596 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z6492,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z483,(R Z4960 u114 114),Z483,Z483⟩,⟨(R u121 Z1280 121),Z5316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2243,Z2243⟩,⟨Z3357,Z6772,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z5058,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1499,Z5388,Z1499,Z1499⟩,⟨(R u57 Z2518 57),(R Z5835 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z6902,Z3635,Z3635⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z5133 u36 36) u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5484 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,Z6176,Z2735,Z2735⟩,⟨Z3826,Z7576,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7723,(R u65 Z22 65)⟩,⟨(R u28 Z984 28),(R Z5172 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1893,Z5516,Z1893,Z1893⟩,⟨(R u63 Z2827 63),Z6268,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z311 7),Z4908,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5248 u36 36) u100 100),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u57 Z2095 57),(R (R Z5626 u109 109) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6612,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4982,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1349 28),Z5338,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),(R Z5740 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6816,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z803 76),Z5081,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1580,Z5415,Z1580,Z1580⟩,⟨Z2635,Z5968,Z2635,Z2635⟩,⟨Z3696,Z7122,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,Z7812,(R u65 Z62 65)⟩,⟨(R Z1017 u92 92),(R (R Z5196 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5542,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2888,Z6348,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),(R Z4929 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1204 u23 23),Z5275,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z2183,(R (R Z5654 u36 36) u100 100),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6696,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4999 u36 36) u100 100),Z620,Z620⟩,⟨(R u28 Z1396 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2423,(R Z5775 u114 114),Z2423,Z2423⟩,⟨Z3505,Z6856,Z3505,Z3505⟩⟩,⟨⟨Z877,Z5100,Z877,Z877⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5436,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2662,Z6032,Z2662,Z2662⟩,⟨Z3756,Z7307,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4303,Z7851,(R Z162 u12 12)⟩,⟨Z1056,Z5213,Z1056,Z1056⟩,⟨Z1973,Z5578,Z1973,Z1973⟩,⟨(R u57 Z2945 57),Z6440,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4946 u114 114),Z460,Z460⟩,⟨Z1235,(R Z5298 u114 114),Z1235,Z1235⟩,⟨Z2226,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2226,Z2226⟩,⟨Z3324,Z6749,Z3324,Z3324⟩⟩,⟨⟨Z663,(R Z5036 u114 114),Z663,Z663⟩,⟨(R u30 Z1448 30),Z5375,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2487,Z5812,Z2487,Z2487⟩,⟨Z3583,Z6888,Z3583,Z3583⟩⟩,⟨⟨(R Z915 u114 114),Z5120,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5456 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2691 u36 36),Z6104,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3799,Z7496,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4485 u36 36) u100 100),Z270,Z270⟩,⟨Z1106,Z5230,Z1106,Z1106⟩,⟨Z2044,Z5608,Z2044,Z2044⟩,⟨(R u121 Z2963 121),Z6512,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4964,Z493,Z493⟩,⟨(R u28 Z1291 28),Z5320,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2269,(R (R Z5690 u36 36) u100 100),Z2269,Z2269⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z5063,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5393 u109 109),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2547 121),Z5845,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z6933,Z3645,Z3645⟩⟩,⟨⟨(R u87 Z961 87),Z5141,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1787 u36 36),Z5490,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6192,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3830,Z7586,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,Z7625,(R u1 Z7 1)⟩,⟨Z973,Z5155,Z973,Z973⟩,⟨Z1805,Z5501,Z1805,Z1805⟩,⟨Z2770,Z6220,Z2770,Z2770⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4529 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨Z2054,Z5613,Z2054,Z2054⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨Z519,Z4970,Z519,Z519⟩,⟨Z1322,Z5325,Z1322,Z1322⟩,⟨(R u76 Z2281 76),(R (R (R Z5696 u36 36) u100 100) u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3386,Z6803,Z3386,Z3386⟩⟩,⟨⟨Z728,Z5069,Z728,Z728⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5400,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5855 u114 114),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,Z6968,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3884,Z7732,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z990 28),(R Z5178 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1918 u103 103) u109 109),(R (R Z5522 u36 36) u100 100),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2837,Z6288,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),Z4917,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u87 Z1177 87),(R (R Z5253 u36 36) u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2123 121),Z5634,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6644,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4987,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1379,(R Z5344 u109 109),Z1379,Z1379⟩,⟨Z2401,Z5748,Z2401,Z2401⟩,⟨Z3470,Z6827,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),Z5086,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨Z2644,Z5988,Z2644,Z2644⟩,⟨Z3713,Z7170,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4201,Z7828,(R u65 Z67 65)⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨Z1953,Z5552,Z1953,Z1953⟩,⟨Z2910,Z6376,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z418 65),Z4934,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1209 87),Z5283,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2189,(R (R Z5659 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3231 63),Z6713,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z631,Z5012,Z631,Z631⟩,⟨(R u28 Z1405 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R Z5790 u109 109) u114 114),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3522,Z6874,Z3522,Z3522⟩⟩,⟨⟨Z891,(R Z5107 u109 109),Z891,Z891⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6052,Z2667,Z2667⟩,⟨Z3775,Z7350,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4369,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z5589 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6464,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4952,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,(R (R Z5677 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3335,Z6761,Z3335,Z3335⟩⟩,⟨⟨Z689,(R Z5044 u114 114),Z689,Z689⟩,⟨Z1458,Z5380,Z1458,Z1458⟩,⟨(R Z2504 u128 128),(R Z5821 u109 109),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3609,Z6894,Z3609,Z3609⟩⟩,⟨⟨(R Z938 u23 23),Z5125,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1732,Z5471,Z1732,Z1732⟩,⟨Z2710,Z6128,Z2710,Z2710⟩,⟨Z3806,Z7519,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7632,(R u1 Z13 1)⟩,⟨Z977,Z5161,Z977,Z977⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5509 u36 36) u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2807 126),Z6236,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4683 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),Z5240,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5618,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u57 Z3022 57),Z6584,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4974,Z535,Z535⟩,⟨(R (R Z1340 u92 92) u94 94),Z5330,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2306,(R (R Z5702 u36 36) u100 100),Z2306,Z2306⟩,⟨Z3415,Z6809,Z3415,Z3415⟩⟩,⟨⟨(R Z779 u12 12),Z5074,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1556,(R Z5405 u114 114),Z1556,Z1556⟩,⟨Z2613,Z5863,Z2613,Z2613⟩,⟨Z3670,Z7005,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4055,Z7783,(R u1 Z38 1)⟩,⟨Z1002,Z5184,Z1002,Z1002⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R (R Z5526 u36 36) u100 100) u114 114),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u87 Z2855 87),Z6304,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u7 Z341 7),Z4922,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,Z5264,Z1195,Z1195⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5640 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6664,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z4992 u36 36) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5348,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2408,Z5757,Z2408,Z2408⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z847 65),Z5092,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1612 28),Z5428,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2651,Z6012,Z2651,Z2651⟩,⟨Z3722,Z7227,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4265 u36 36) u100 100),Z7838,(R u65 Z71 65)⟩,⟨(R Z1046 u23 23),Z5205,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1962,(R Z5561 u109 109),Z1962,Z1962⟩,⟨(R Z2925 u128 128),Z6404,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4939,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1215 87),(R Z5288 u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2198,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2198,Z2198⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6720,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5017,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5366,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2463,Z5797,Z2463,Z2463⟩,⟨Z3546,Z6881,Z3546,Z3546⟩⟩,⟨⟨Z902,Z5111,Z902,Z902⟩,⟨(R u65 Z1689 65),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6076,Z2675,Z2675⟩,⟨Z3782,Z7398,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4421 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1081 30),(R (R Z5223 u36 36) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1992 7),(R (R Z5593 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6480,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4956,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1276 121),Z5313,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2240,Z2240⟩,⟨Z3352,Z6766,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u94 94),Z5052,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1496 u94 94),Z5385,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2512 57),(R Z5829 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5130 u36 36) u100 100) u109 109),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1756,Z5479,Z1756,Z1756⟩,⟨(R Z2717 u100 100),Z6160,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3823,Z7564,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7683,(R u1 Z17 1)⟩,⟨(R u28 Z981 28),(R Z5168 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1879,(R Z5513 u109 109),Z1879,Z1879⟩,⟨(R Z2821 u114 114),Z6252,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z4905,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5244,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u57 Z2086 57),Z5622,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6600,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4979 u36 36) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1344 28),(R Z5334 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5723,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z6813,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z796 76),Z5078,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u63 Z1566 63),Z5410,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2625,Z5956,Z2625,Z2625⟩,⟨Z3690,Z7034,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4081,Z7793,(R u1 Z42 1)⟩,⟨Z1009,Z5193,Z1009,Z1009⟩,⟨Z1928,(R (R Z5530 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2878,Z6328,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨(R (R Z2162 u46 46) u58 58),Z5647,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3121 u92 92),Z6688,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z606,(R (R (R Z4996 u36 36) u100 100) u114 114),Z606,Z606⟩,⟨(R Z1392 u92 92),(R (R Z5353 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 Z2415 63),(R Z5766 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3500,Z6838,Z3500,Z3500⟩⟩,⟨⟨Z864,(R Z5096 u114 114),Z864,Z864⟩,⟨(R u28 Z1623 28),Z5433,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2659,Z6024,Z2659,Z2659⟩,⟨Z3738,Z7261,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4297,Z7846,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1051 87),(R (R Z5210 u36 36) u100 100),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1968,Z5568,Z1968,Z1968⟩,⟨(R Z2930 u128 128),Z6424,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z440,Z4943,Z440,Z440⟩,⟨Z1223,Z5293,Z1223,Z1223⟩,⟨Z2220,(R (R Z5668 u36 36) u100 100),Z2220,Z2220⟩,⟨Z3320,Z6737,Z3320,Z3320⟩⟩,⟨⟨Z654,Z5024,Z654,Z654⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5371,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5802 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3551,Z6885,Z3551,Z3551⟩⟩,⟨⟨(R Z912 u114 114),Z5117,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1698 65),(R (R Z5450 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z6088,Z2684,Z2684⟩,⟨Z3789,Z7484,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z267,Z4453,Z267,Z267⟩,⟨(R u30 Z1090 30),(R Z5227 u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1997 7),Z5599,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z484,Z4961,Z484,Z484⟩,⟨Z1288,Z5317,Z1288,Z1288⟩,⟨Z2245,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2245,Z2245⟩,⟨Z3359,Z6774,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z5059,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5390 u109 109),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2521 57),(R Z5840 u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3639,Z6914,Z3639,Z3639⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z5134 u36 36) u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5485 u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2738,Z6180,Z2738,Z2738⟩,⟨Z3827,Z7582,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7727,(R u65 Z23 65)⟩,⟨(R u28 Z985 28),Z5173,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1894,Z5517,Z1894,Z1894⟩,⟨Z2828,Z6272,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4909 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5249 u36 36) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u57 Z2099 57),(R Z5627 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z6620,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4983 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1350 28),(R (R Z5340 u36 36) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u126 Z2391 126),(R Z5741 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5082 u114 114),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u87 Z1581 87),Z5418,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2637,Z5972,Z2637,Z2637⟩,⟨Z3707,Z7127,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,Z7813,(R u65 Z63 65)⟩,⟨(R Z1018 u92 92),Z5197,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5544,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2897,Z6352,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z402 1),Z4930,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u23 23),(R Z5277 u109 109),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2185,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2185,Z2185⟩,⟨(R u126 Z3197 126),Z6700,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,(R (R Z5000 u36 36) u100 100),Z621,Z621⟩,⟨(R u28 Z1398 28),(R (R (R Z5357 u36 36) u100 100) u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5776 u114 114),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨Z879,Z5102,Z879,Z879⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5437 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2663,Z6036,Z2663,Z2663⟩,⟨Z3759,Z7320,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4313,Z7852,(R (R Z163 u12 12) u36 36)⟩,⟨Z1058,(R Z5214 u109 109),Z1058,Z1058⟩,⟨Z1974,Z5581,Z1974,Z1974⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6444,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z461 u12 12),Z4947,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5299 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,(R (R Z5673 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3325,Z6750,Z3325,Z3325⟩⟩,⟨⟨(R u30 Z664 30),Z5037,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1449 30),(R Z5376 u114 114),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2489,Z5814,Z2489,Z2489⟩,⟨Z3585,Z6889,Z3585,Z3585⟩⟩,⟨⟨(R Z916 u114 114),(R Z5121 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2692 u36 36),Z6108,(R Z2692 u36 36),(R Z2692 u36 36)⟩,⟨Z3800,Z7498,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4487 u36 36) u100 100),Z290,Z290⟩,⟨Z1108,Z5231,Z1108,Z1108⟩,⟨Z2045,(R Z5609 u109 109),Z2045,Z2045⟩,⟨(R u121 Z2964 121),Z6516,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4966,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5321 u114 114),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u76 Z2272 76),(R (R Z5691 u36 36) u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5394 u109 109),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2548 121),Z5847,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z6946,Z3647,Z3647⟩⟩,⟨⟨(R Z967 u67 67),Z5148,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z1788 u36 36),Z5492,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6200,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3831,Z7587,Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41998 ok41998)
