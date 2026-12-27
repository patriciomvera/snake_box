import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 1071971074080112714) (lf 57349)) (node (lf 125905692565667) (lf 837769597523804200) (lf 125905692565667) (lf 125905692565667)) (node (lf 50032947060803) (lf 8265006138411358617658) (lf 50032947060803) (lf 50032947060803)) (node (lf 16174948529) (lf 1130525563267301412) (lf 16174948529) (lf 16174948529))) (node (node (lf 756683911430455428) (lf 102263910547514) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 864791195556511788) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 1116998269160849472) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 7674593206973476683784) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1080987063388209163) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1116992775226589236) (lf 12282405043) (lf 12282405043)) (node (lf 1777879) (lf 123152416637018) (lf 1777879) (lf 1777879)) (node (lf 3277119) (lf 1071965572361142284) (lf 3277119) (lf 3277119))) (node (node (lf 837755303000948874) (lf 7527109337371195686940) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356162593) (lf 1026922981836488762) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676933) (lf 1130507969470382092) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 891817184522125344) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 1026919680415924276) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8264979106917989695528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 1008908578226700346) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 123154362794056) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 1117018059967332424) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 6272559594774731063308) (lf 3277079) (lf 3277079))) (node (node (lf 10182836931262867980292) (lf 1117019159478976523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148048020) (lf 1026919677798449204) (lf 12148048020) (lf 12148048020)) (node (lf 794701) (lf 1117024657037197402) (lf 794701) (lf 794701)) (node (lf 3293515) (lf 7674737328758622568468) (lf 3293515) (lf 3293515))) (node (node (lf 2214846487) (lf 8412634117704157593628) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 12214550600) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 1130514567077117972) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035913683047514123) (lf 7674593222366639472676) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 2483134469) (lf 12214919240) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1116985074618269736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697804) (lf 8265060184905422045248) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 1130517868430622782) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 117656804606038) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 8855446073854818779212) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227943) (lf 6272586616372495335436) (lf 3227943) (lf 3227943))) (node (node (lf 1252047976952643590) (lf 8855193845887406506012) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 171528109326376) (lf 8855401024664405458996) (lf 171528109326376) (lf 171528109326376)) (node (lf 123160269275294) (lf 1117015861346893920) (lf 123160269275294) (lf 123160269275294)) (node (lf 3514795) (lf 1071953478404145174) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026932878448541828) (lf 1080981570527821910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131956832239784) (lf 1130493676758532122) (lf 131956832239784) (lf 131956832239784)) (node (lf 92368037019688) (lf 1071971071932629034) (lf 92368037019688) (lf 92368037019688)))) (node (node (node (lf 188423) (lf 131953610285168) (lf 188423) (lf 188423)) (node (lf 11879653543) (lf 9150611973642008690728) (lf 11879653543) (lf 11879653543)) (node (lf 16040714443) (lf 1116998268757950528) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 138004682850378) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 125351037190155) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 1035922480751755308) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260721) (lf 7305676342096147333132) (lf 3260721) (lf 3260721))) (node (node (lf 14496743572) (lf 810733701947621404) (lf 14496743572) (lf 14496743572)) (node (lf 35738356244527) (lf 8855464075059188760628) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709958062288) (lf 1130507969201946632) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408241) (lf 765696601867157530) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 8486276985408123666472) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 1080989267109216356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436235982) (lf 138001460477984) (lf 131957436235982) (lf 131957436235982)) (node (lf 810742500255236140) (lf 7674737351848366751806) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 548869) (lf 94567329153068) (lf 1071978771064275024) (lf 548869)) (node (lf 125905692598437) (lf 963870387090407464) (lf 125905692598437) (lf 125905692598437)) (node (lf 99739700883462732043010058) (lf 102260621770810) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 1130507971215212582) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 963875882702389312) (lf 352267) (lf 352267)) (node (lf 102266125508746) (lf 100067101720620) (lf 102266125508746) (lf 102266125508746)) (node (lf 123709085556881) (lf 112158642372680) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 7674638242969750470664) (lf 3162383) (lf 3162383))) (node (node (lf 5570256915) (lf 123154363039840) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 7527136372163099492404) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 1035953265466703962) (lf 16711950553) (lf 16711950553)) (node (lf 3178821) (lf 1071975467965939724) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 7527136358968959959068) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581246) (lf 918839889314283584) (lf 1581246) (lf 1581246)) (node (lf 1612353544697692230) (lf 1130517865075179532) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3441023) (lf 999903577189629984) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335435) (lf 98965375500340) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7896071247040891846696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448837) (lf 9150620990736868098106) (lf 5436448837) (lf 5436448837)) (node (lf 8523817079) (lf 138004682588202) (lf 8523817079) (lf 8523817079))) (node (node (lf 112710479093893) (lf 112159246467148) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125925) (lf 864785694911365164) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352197) (lf 8265105227498765598796) (lf 14564352197) (lf 14564352197)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 12147925139) (lf 136348770959466) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322663) (lf 918833286070501428) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 1026943867457142880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244369) (lf 1071971070456234004) (lf 3244369) (lf 3244369))) (node (node (lf 4228112411) (lf 918820094346887196) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 131953610063944) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 137998775877654) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1116978478823964700) (lf 7969885242734605287460) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9463472261) (lf 112162400985164) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8265105207707556298792) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 9150503900445091135552) (lf 5436465227) (lf 5436465227)) (node (lf 2056379) (lf 1130512371275055172) (lf 2056379) (lf 2056379))) (node (node (lf 1187975) (lf 1008923970718318603) (lf 1187975) (lf 1187975)) (node (lf 35737416622121) (lf 94565114265644) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 8855464088253328293964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 1071941383104970764) (lf 3195179) (lf 3195179))) (node (node (lf 12282224791) (lf 7527046286976412385308) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 1035926877187555380) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338129) (lf 1080989263351119972) (lf 6510338129) (lf 6510338129)) (node (lf 3457381) (lf 1071961174985654294) (lf 3457381) (lf 3457381))) (node (node (lf 87046201075363972919820304) (lf 1008892086894460956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 125356540199002) (lf 56630687883331) (lf 56630687883331)) (node (lf 58830516477995) (lf 1130507970409906202) (lf 58830516477995) (lf 58830516477995)) (node (lf 1008898684568207400) (lf 1071961176730484784) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 1237127) (lf 864793387331960839) (lf 1237127) (lf 1237127)) (node (lf 11342749833) (lf 1080956278002286632) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 1008911876761583680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 138004682965080) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 136348502523994) (lf 5435957257) (lf 5435957257)) (node (lf 106114751733905) (lf 1080958477025542188) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3391797) (lf 1071950179198124044) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 100066027700252) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 8855473082258443518004) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181492323) (lf 1130517864806744072) (lf 7181492323) (lf 7181492323)) (node (lf 3506545) (lf 8191120065332397817882) (lf 3506545) (lf 3506545))) (node (node (lf 1351717) (lf 774711503340535848) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1080990366620844134) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957436235982) (lf 138002668584992) (lf 131957436235982) (lf 131957436235982)) (node (lf 94564040146951) (lf 8191291221909447508030) (lf 94564040146951) (lf 94564040146951))))) (node (node (node (node (lf 286739) (lf 98960878764043) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 1035927981128466472) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 963872580879171642) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 1130517866820010022) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 1008911876090232843) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 7896044227642150830124) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 117656200593480) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 7969885227341442498568) (lf 3293455) (lf 3293455))) (node (node (lf 14161191059) (lf 1035953267949748324) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8412580087702768582708) (lf 12550824083) (lf 12550824083)) (node (lf 6376087627) (lf 125352782102618) (lf 6376087627) (lf 6376087627)) (node (lf 3227975) (lf 882786895388737556) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 864776897476165660) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1026926280371372096) (lf 4765294659) (lf 4765294659)) (node (lf 15504007335) (lf 1130488178797658132) (lf 15504007335) (lf 15504007335)) (node (lf 100066028216348) (lf 130855037599776) (lf 100066028216348) (lf 100066028216348)))) (node (node (node (lf 1597603) (lf 98964502642699) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 864783494545932328) (lf 100616656707747) (lf 100616656707747)) (node (lf 114912724082829) (lf 963875879145504832) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 1130514568956166192) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046280383705464964) (lf 1008918476045942860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 94566456295468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14497235092) (lf 1035940071327088716) (lf 14497235092) (lf 14497235092)) (node (lf 3178785) (lf 8191020978444014092300) (lf 3178785) (lf 3178785))) (node (node (lf 1220741) (lf 136348502573176) (lf 1220741) (lf 1220741)) (node (lf 1107989974220161174) (lf 918833287144243252) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364451407) (lf 1035951066711900256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3342681) (lf 891795194289324054) (lf 3342681) (lf 3342681))) (node (node (lf 6375858207) (lf 1008892084881145884) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 112162400583756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081639) (lf 1130500273559961622) (lf 16712081639) (lf 16712081639)) (node (lf 774711503944515624) (lf 8191246172719034187814) (lf 774711503944515624) (lf 774711503944515624)))) (node (node (node (lf 10000375941) (lf 12214952026) (lf 10000375941) (lf 10000375941)) (node (lf 3288670245) (lf 1080956277062582312) (lf 3288670245) (lf 3288670245)) (node (lf 6375989323) (lf 8486466149786613104704) (lf 6375989323) (lf 6375989323)) (node (lf 210015244697662) (lf 138004682801220) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1695883) (lf 1035945568885194763) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 1008900881645305900) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110882003) (lf 1080976069211586636) (lf 122610110882003) (lf 122610110882003)) (node (lf 3375405) (lf 972854491231813644) (lf 3375405) (lf 3375405))) (node (node (lf 118209782210711) (lf 8412490002516081475612) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814563866) (lf 98964502954036) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332689952801) (lf 1130484879457419272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457383) (lf 7674737329858134196246) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 6641602578033813061672) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 136351656640602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 1130517866014703642) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1035920282600914984) (lf 7969885249331675054128) (lf 1035920282600914984) (lf 1035920282600914984)))) (node (node (node (lf 40134926016521) (lf 102263910252602) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 810742495758942252) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750395977) (lf 9150611986836148224064) (lf 53331750395977) (lf 53331750395977)) (node (lf 3383707) (lf 7305586267904576503816) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 8456454155) (lf 9731940489) (lf 9731940489)) (node (lf 864788446778294416) (lf 918834391621926964) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777753) (lf 9150611998930776129622) (lf 1777753) (lf 1777753)) (node (lf 3277113) (lf 7969786150348663422988) (lf 3277113) (lf 3277113))) (node (node (lf 85232590831888008332066826) (lf 1008906382558887964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327646) (lf 9150666023434607001652) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504007363) (lf 1130484879725854732) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 855777391849848864) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 7527082322370501181480) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 12214845546) (lf 44535120437257) (lf 44535120437257)) (node (lf 24696987696) (lf 1130494776941264932) (lf 24696987696) (lf 24696987696)) (node (lf 1008900880973791243) (lf 1071971073677459524) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1138821) (lf 98965106933812) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 100066833449000) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113263322349706) (lf 102261695660090) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 105561572507659) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 837764097147093036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 8456454216) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 125352782102539) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 864790092957876276) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 126452293746778) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457353) (lf 1071953478269927444) (lf 3457353) (lf 3457353))) (node (node (lf 86321998758028) (lf 1008892084880998428) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624713411) (lf 1116998272918945856) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 1130496974890811412) (lf 15503777959) (lf 15503777959)) (node (lf 85771235835932) (lf 130855843004448) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1409359877) (lf 102266796335162) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 918826688061177896) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724033677) (lf 1035933474257174592) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 138004682637360) (lf 16712130743) (lf 16712130743))) (node (node (lf 253963) (lf 1080976068271767563) (lf 253963) (lf 253963)) (node (lf 1062946280693858444) (lf 963864884297777196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 112158642487372) (lf 1761367) (lf 1761367)) (node (lf 3293473) (lf 7305586270103599759372) (lf 3293473) (lf 3293473))) (node (node (lf 12147925125) (lf 7527028272577902870556) (lf 12147925125) (lf 12147925125)) (node (lf 4362510377) (lf 8265105214304626065460) (lf 4362510377) (lf 4362510377)) (node (lf 123710025162911) (lf 1117015860944126048) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277151) (lf 7305676347593705472022) (lf 3277151) (lf 3277151))) (node (node (lf 12819095703) (lf 1080949679992815644) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 1008923976489762902) (lf 15369609413) (lf 15369609413)) (node (lf 16175112361) (lf 1130517865746268182) (lf 16175112361) (lf 16175112361)) (node (lf 100066833522728) (lf 8191210146121038413866) (lf 100066833522728) (lf 100066833522728)))) (node (node (node (lf 13221666949) (lf 125356540198923) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824421) (lf 1008898682622050344) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966989007) (lf 1008911876090445888) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 138004682817606) (lf 3187075) (lf 3187075))) (node (node (lf 927828394321723526) (lf 117657073336406) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 91882494649641645491191824) (lf 9150611975841031946284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441649815) (lf 117654858448982) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522861) (lf 7453223273088327909388) (lf 3522861) (lf 3522861))) (node (node (lf 14563860617) (lf 7527082315773431414812) (lf 14563860617) (lf 14563860617)) (node (lf 1126004372998078618) (lf 8855446060660679245876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179345) (lf 1130493675550572552) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457387) (lf 1071967772055519254) (lf 3457387) (lf 3457387))) (node (node (lf 12013838499) (lf 774711499716657192) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 123157516992608) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906676941) (lf 137999715434528) (lf 15906676941) (lf 15906676941)) (node (lf 1116985075893731368) (lf 1071978768916791344) (lf 1116985075893731368) (lf 1116985075893731368)))) (node (node (node (lf 9740205152082650513412) (lf 102263910383674) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 58827831861283) (lf 810742498040643628) (lf 58827831861283) (lf 58827831861283)) (node (lf 62127843385361) (lf 1035933475868033088) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260681) (lf 7674584199774221926408) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 1026943869671735392) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564830864) (lf 1026920782679015476) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 66526963769417) (lf 1080981566769725526) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473723) (lf 1071964472849498124) (lf 3473723) (lf 3473723))) (node (node (lf 102814874558611) (lf 1116992773615976476) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192414) (lf 102266795786298) (lf 105015844192414) (lf 105015844192414)) (node (lf 195719848542244) (lf 1130493675819008012) (lf 195719848542244) (lf 195719848542244)) (node (lf 3449251) (lf 972874282441244704) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 8412526037910170271784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460469257547055112) (lf 864793387868880954) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507191877809) (lf 1130511269615927332) (lf 132507191877809) (lf 132507191877809)) (node (lf 94567328989228) (lf 1071971073811677254) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 90117) (lf 94566456066055) (lf 1071975472126689354) (lf 90117)) (node (lf 125906229436579) (lf 864791195288076328) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 864793390150582330) (lf 58829979623499) (lf 58829979623499)) (node (lf 1085498367919390896) (lf 138004682539044) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1138699) (lf 105562444988480) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 100067101442092) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595533) (lf 112156226453576) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 8191102041038283653128) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1117015861950873696) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 100067638755380) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 1080987063388209242) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309887) (lf 8191264172823892541452) (lf 3309887) (lf 3309887))) (node (node (lf 837756402512576650) (lf 837755298638151708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362477601) (lf 102266796064826) (lf 4362477601) (lf 4362477601)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845)) (node (lf 3359103) (lf 909831583300042784) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335431) (lf 1035926877187244043) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 837761896781660200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167996997) (lf 8855446063959214129210) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 126450682888203) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 8486367059599694495788) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 125352782102600) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 6493920523659648335884) (lf 3293463) (lf 3293463))) (node (node (lf 12147925139) (lf 126452293746699) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 1035926877187407924) (lf 105015642841255) (lf 105015642841255)) (node (lf 794653) (lf 131949851967578) (lf 794653) (lf 794653)) (node (lf 3342667) (lf 7969885233938512265236) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 8486421093999130017820) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 123157516910664) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 1130517865612050452) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235967004) (lf 8191102056431446442020) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 4630618117) (lf 12214403083) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 92367433039912) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 8412634137495366893632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147481) (lf 1130522266477199422) (lf 8121147481) (lf 8121147481))) (node (node (lf 647215) (lf 117653784674315) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 963864886713696300) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 9150593979034708475980) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711))) (node (node (lf 1252047977422446598) (lf 9150341751067296202780) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 171531867521076) (lf 963869284760207412) (lf 171531867521076) (lf 171531867521076)) (node (lf 1008928926440472734) (lf 8855473108646722584676) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375461) (lf 7305766419586253045782) (lf 3375461) (lf 3375461))) (node (node (lf 10625612834976808796176) (lf 1008892085552283676) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 1117010367546851414) (lf 1630279) (lf 1630279)) (node (lf 136354878750888) (lf 1130494776270176282) (lf 136354878750888) (lf 136354878750888)) (node (lf 92368305455144) (lf 1071975469979205674) (lf 92368305455144) (lf 92368305455144)))) (node (node (node (lf 319495) (lf 136351656640523) (lf 319495) (lf 319495)) (node (lf 11342766217) (lf 1116985074618548264) (lf 11342766217) (lf 11342766217)) (node (lf 14966972615) (lf 105561572720704) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 1130522267685158992) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 125353654517850) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804116066455) (lf 8486511197877514797142) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873))) (node (node (lf 118757323341960) (lf 8855247889082935050268) (lf 118757323341960) (lf 118757323341960)) (node (lf 69823350956091) (lf 9150611980239078457396) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101264080) (lf 1130511267736879112) (lf 15101264080) (lf 15101264080)) (node (lf 3441009) (lf 855768595756744730) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 774711501998358568) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1117018064128245860) (lf 44535120453701) (lf 44535120453701)) (node (lf 16108085478) (lf 138001863180320) (lf 16108085478) (lf 16108085478)) (node (lf 837764098019508268) (lf 7969885257028256448574) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 155659) (lf 100067638149131) (lf 1071978771601145944) (lf 155659)) (node (lf 99517145063557) (lf 100066833154088) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 1080966172667084858) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 1130511269750145062) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 105559156588555) (lf 614411) (lf 614411)) (node (lf 837764100167843978) (lf 100067101884460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132505178579089) (lf 117653784674376) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 10134659219) (lf 123153758814219) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 7896071253637961613364) (lf 12282388643) (lf 12282388643)) (node (lf 1843417) (lf 125351439925338) (lf 1843417) (lf 1843417)) (node (lf 3195205) (lf 1071939184618553364) (lf 3195205) (lf 3195205))) (node (node (lf 15944730714125) (lf 864776896402423836) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 963875885588070464) (lf 12953567408) (lf 12953567408)) (node (lf 1612353544697692198) (lf 1130525561656688652) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3473791) (lf 130854634897440) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597579) (lf 1080962874132037643) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 864783493472190504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 102263037968442) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 1130507971886301232) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 112156226453515) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 963864884029227052) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 8855401037858544992332) (lf 14161584277) (lf 14161584277)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 10537312389) (lf 9329164394) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 8855464099248444571744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342673) (lf 1071975468502810644) (lf 3342673) (lf 3342673))) (node (node (lf 6375596059) (lf 963856088204754972) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 136351656640584) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 1130493676490096662) (lf 16175128805) (lf 16175128805)) (node (lf 85770967695388) (lf 1071975469576552484) (lf 85770967695388) (lf 85770967695388)))) (node (node (node (lf 10000343173) (lf 117659959091286) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 963862686348263464) (lf 3288670247) (lf 3288670247)) (node (lf 5436465223) (lf 963875879414054976) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 1130517868833275972) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 1008923973604081750) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 1116987273641672748) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 9150611993433217990732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 792710503452639244) (lf 3244331) (lf 3244331))) (node (node (lf 14429708439) (lf 7895981168451274506268) (lf 14429708439) (lf 14429708439)) (node (lf 34638576050203) (lf 98963160776756) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 1117018060370149476) (lf 6510338081) (lf 6510338081)) (node (lf 3359079) (lf 7453367393773962166294) (lf 3359079) (lf 3359079))) (node (node (lf 10625756967207516225552) (lf 9150611967044938924060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 126456051843162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 199018786078794) (lf 1130511268944838682) (lf 199018786078794) (lf 199018786078794)) (node (lf 1008898684836642856) (lf 7305793455477668479024) (lf 1008898684836642856) (lf 1008898684836642856)))) (node (node (node (lf 1368199) (lf 963872580610506763) (lf 1368199) (lf 1368199)) (node (lf 11879653513) (lf 1116985075021316136) (lf 11879653513) (lf 11879653513)) (node (lf 1712209) (lf 9150593972437638709312) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 138004683014238) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 136347495645195) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 1116987274044571692) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076770979996205891734) (lf 1008923972731666518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3424565) (lf 7231916387398939181068) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 918834390011314204) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405495) (lf 1080962874132480052) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 1130522262853320712) (lf 15504023779) (lf 15504023779)) (node (lf 3391859) (lf 7969849208440028119066) (lf 3391859) (lf 3391859))) (node (node (lf 55528894275619) (lf 819754099502645288) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 126456052039782) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 138003205521440) (lf 16040902862) (lf 16040902862)) (node (lf 94567060422700) (lf 8191327250706466537534) (lf 94567060422700) (lf 94567060422700))))) (node (node (node (node (lf 548883) (lf 98965375221812) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 100066833285160) (lf 125906229502117) (lf 125906229502117)) (node (lf 927853687049044106) (lf 8265105217603160948794) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 1130522264866586662) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 1026926274868150283) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 837764094731173932) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 123151745499208) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326223) (lf 8191246156226359771144) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 1080989262411497483) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8486367063997741006900) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 126450951569498) (lf 6376087579) (lf 6376087579)) (node (lf 3260743) (lf 130851816079380) (lf 3260743) (lf 3260743))) (node (node (lf 86321998758028) (lf 9150449837458353291292) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 1035933479626129472) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 137998641659924) (lf 16577847527) (lf 16577847527)) (node (lf 100066027339787) (lf 936857579513495584) (lf 100066027339787) (lf 100066027339787)))) (node (node (node (lf 7158066364012550996100) (lf 98965375664180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 8855301938875533361192) (lf 127004935774371) (lf 127004935774371)) (node (lf 130305886871749) (lf 105559156654144) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 1026932871938015243) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693907620) (lf 8265060173910305767468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118761350267028) (lf 112157300310092) (lf 118761350267028) (lf 118761350267028)) (node (lf 3211553) (lf 1071938084570038284) (lf 3211553) (lf 3211553))) (node (node (lf 1482901) (lf 6346436651858344083484) (lf 1482901) (lf 1482901)) (node (lf 1107986125593821334) (lf 8855355988668131672116) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418639) (lf 8855473106447699329120) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359067) (lf 999881586956828694) (lf 3359067) (lf 3359067))) (node (node (lf 10671579287) (lf 1026906483659063324) (lf 10671579287) (lf 10671579287)) (node (lf 13758931139) (lf 1008918478931624012) (lf 13758931139) (lf 13758931139)) (node (lf 16175128745) (lf 1130507970141470742) (lf 16175128745) (lf 16175128745)) (node (lf 774711497837576203) (lf 8191291208715307974694) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 11074117765) (lf 123157517230176) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1116985074618417192) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 963875880487796800) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563509310) (lf 1130514570432561222) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302663) (lf 1117010364392734806) (lf 1302663) (lf 1302663)) (node (lf 62126769446953) (lf 9150593961442522431532) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311441748119) (lf 1008923970718351446) (lf 119311441748119) (lf 119311441748119)) (node (lf 3391789) (lf 999876089398689804) (lf 3391789) (lf 3391789))) (node (node (lf 7896026205551422750854) (lf 774704904928591900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 8412724202890844700724) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510223393) (lf 1130485978969063432) (lf 6510223393) (lf 6510223393)) (node (lf 3359083) (lf 7969885235038023893014) (lf 3359083) (lf 3359083))) (node (node (lf 2886000675) (lf 819749701456068648) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 12214845530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 1130522264061280282) (lf 16175177957) (lf 16175177957)) (node (lf 92366090600455) (lf 1071965574777061424) (lf 92366090600455) (lf 92366090600455)))) (node (node (node (lf 9740061023700435124228) (lf 102261695397895) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827026571307) (lf 7896017206044386557996) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843418185) (lf 1026926276613275712) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 8191029983444245594120) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 9329164378) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863656) (lf 963870387895713844) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332287348809) (lf 1026938371241181270) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309881) (lf 1071953477733056524) (lf 3309881) (lf 3309881))) (node (node (lf 85232590957989897477251082) (lf 1026920781068402716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583414) (lf 1080962875072053300) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007331) (lf 1130485979237498892) (lf 15504007331) (lf 15504007331)) (node (lf 3375481) (lf 130853292556320) (lf 3375481) (lf 3375481))) (node (node (lf 55528894341157) (lf 7896017203845363302440) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1117024661198012528) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723467824) (lf 1130496975964553252) (lf 202317723467824) (lf 202317723467824)) (node (lf 1026915279751708683) (lf 8191327254005001420868) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1204357) (lf 1008905281637974068) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7084387486198430908456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 1080966172667232314) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 112155286896647) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 864785691287486508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 1026943867054456904) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 666609712812425228) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 125353654730852) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 963869282075738164) (lf 12148162724) (lf 12148162724)) (node (lf 794715) (lf 131948912394330) (lf 794715) (lf 794715)) (node (lf 3162443) (lf 7969849205141493235732) (lf 3162443) (lf 3162443))) (node (node (lf 10537304204) (lf 7896125283639350624284) (lf 10537304204) (lf 10537304204)) (node (lf 14161584323) (lf 105565331112000) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1130500273425743892) (lf 131407143526599) (lf 131407143526599)) (node (lf 1008892087766876188) (lf 999917870841004064) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 2483101701) (lf 105565330604043) (lf 2483101701) (lf 2483101701)) (node (lf 1035920284480454790) (lf 92365017120808) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 105560230395968) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781975) (lf 1130511271360757822) (lf 16577781975) (lf 16577781975))) (node (node (lf 385035) (lf 1117004865827602443) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 8265105209906579554348) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 8412724216084984234060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178789) (lf 7453160222693544607756) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 756690505345335324) (lf 1237015) (lf 1237015)) (node (lf 8120705077) (lf 8412679166894570913844) (lf 8120705077) (lf 8120705077)) (node (lf 123160269340878) (lf 123153758896224) (lf 123160269340878) (lf 123160269340878)) (node (lf 3318163) (lf 1071950179869212694) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 1116978477548650524) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 1026938374999277654) (lf 13758931077) (lf 13758931077)) (node (lf 16711983273) (lf 1130525562327777302) (lf 16711983273) (lf 16711983273)) (node (lf 100066832744459) (lf 7674737340853250474026) (lf 100066832744459) (lf 100066832744459)))) (node (node (node (lf 13221798021) (lf 126456052113510) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 8855446054063609479208) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040730831) (lf 1026926274868363328) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 1130517869235929162) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 123154362794074) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1026915281496997932) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976631495) (lf 1080981565830021206) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178801) (lf 7969732107153134878732) (lf 3178801) (lf 3178801))) (node (node (lf 14563844233) (lf 810733700873879580) (lf 14563844233) (lf 14563844233)) (node (lf 1126004372998013082) (lf 9150593965840568942644) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709958062288) (lf 1130494775062216712) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539307) (lf 1071971070590451734) (lf 3539307) (lf 3539307))) (node (node (lf 15235063971) (lf 7895981175048344272936) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 1080987068085960800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676909) (lf 137999849668640) (lf 15906676909) (lf 15906676909)) (node (lf 810742494416699399) (lf 7305793463174249873470) (lf 810742494416699399) (lf 810742494416699399)))) (node (node (node (lf 9740205152083120300038) (lf 1116994970222805003) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 9150395803058917769260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 1116998268758081600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 8191093033839028895752) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1035927981933772852) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977352) (lf 1117010363788755030) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3506491) (lf 7453376395475658784780) (lf 3506491) (lf 3506491))) (node (node (lf 6862900449933387776138) (lf 100066028142620) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 918836590779400250) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1130494775330652172) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473785) (lf 999895880608120864) (lf 3473785) (lf 3473785))) (node (node (lf 95119098552483) (lf 810740299017388072) (lf 95119098552483) (lf 95119098552483)) (node (lf 12101460473106039078920) (lf 7527136375461634375738) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177937) (lf 1130512369127571492) (lf 16175177937) (lf 16175177937)) (node (lf 1080958477897957420) (lf 8191327255104513048646) (lf 1080958477897957420) (lf 1080958477897957420)))))) (node (node (node (node (node (lf 155653) (lf 94567060717612) (lf 8191327260602071187536) (lf 155653)) (node (lf 99517413531813) (lf 100066833006632) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1130496976098770982) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 918839882200645643) (lf 106507) (lf 106507)) (node (lf 102266125508770) (lf 100067101589548) (lf 102266125508770) (lf 102266125508770)) (node (lf 132506252353743) (lf 1008918473160097864) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260685) (lf 7231916385199915925512) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1117015860944044043) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9150422829054728552500) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 1117015860944044122) (lf 15101272279) (lf 15101272279)) (node (lf 3350935) (lf 1071967771384430604) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 8264979100320919928860) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 1116994974384062522) (lf 12953567408) (lf 12953567408)) (node (lf 1062975421309026468) (lf 1130512367516958732) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3383707) (lf 936853181466918944) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 98965107064884) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 864783492264230952) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1008908579568877626) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126035161941164210) (lf 1130522265135022122) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552868493) (lf 136348770959432) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 864785693569187884) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 8456585288) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 1220755) (lf 136348502524010) (lf 1220755) (lf 1220755)) (node (lf 100617327796375) (lf 98963160629300) (lf 100617327796375) (lf 100617327796375)) (node (lf 630813) (lf 136347898544218) (lf 630813) (lf 630813)) (node (lf 3375437) (lf 1071965572898013204) (lf 3375437) (lf 3375437))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 125356540198984) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 138004682407956) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116978478555529244) (lf 7969759141945038684196) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483200005) (lf 12214952008) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 918826689000734760) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027648652) (lf 8486421113790339317824) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161176) (lf 1130525565012131902) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 117657073041494) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1008900880974168108) (lf 4228243495) (lf 4228243495)) (node (lf 65427317907527) (lf 1008918475173527628) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 10256777031044682629126) (lf 6862963500321660567580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171531867521064) (lf 1008905279020679220) (lf 171531867521064) (lf 171531867521064)) (node (lf 122609909481630) (lf 9150621013826612281444) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391845) (lf 7969849206241004863510) (lf 3391845) (lf 3391845))) (node (node (lf 10625756950164884652048) (lf 8855446047466539712540) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151028807) (lf 117659959017558) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549855912) (lf 1130496975293464602) (lf 136355549855912) (lf 136355549855912)) (node (lf 963862688294420520) (lf 7305766433879904206896) (lf 963862688294420520) (lf 963862688294420520)))) (node (node (node (lf 581639) (lf 12214845451) (lf 581639) (lf 581639)) (node (lf 97318121808009) (lf 92367433318440) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 8412724209487914467392) (lf 16040714439) (lf 16040714439)) (node (lf 3285391) (lf 1130525566220091472) (lf 3285391) (lf 3285391))) (node (node (lf 2214731785) (lf 126450683035659) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 94566456573996) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 1008923971389489238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326257) (lf 7969759128750899150860) (lf 3326257) (lf 3326257))) (node (node (lf 14496743560) (lf 9150395794262824747036) (lf 14496743560) (lf 14496743560)) (node (lf 69823216705583) (lf 1026919679543509044) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 1130512367248523272) (lf 6913040483) (lf 6913040483)) (node (lf 3457393) (lf 972862187813208090) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 8855211866882985787432) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 125356540412004) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436235982) (lf 138001997414432) (lf 131957436235982) (lf 131957436235982)) (node (lf 864785695783780396) (lf 8191246185913173721150) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 286731) (lf 864790088797028363) (lf 286731) (lf 286731)) (node (lf 125906229469349) (lf 1008906383364194344) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291233317385788735498) (lf 918836584605384762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 1130512369261789222) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 105562445135936) (lf 1155211) (lf 1155211)) (node (lf 102266058326154) (lf 7084387488397454164012) (lf 102266058326154) (lf 102266058326154)) (node (lf 132506252353681) (lf 1008923970718318664) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244303) (lf 7674701293364533772296) (lf 3244303) (lf 3244303))) (node (node (lf 10403094675) (lf 123154631475296) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 864790090541957172) (lf 12282388627) (lf 12282388627)) (node (lf 2040025) (lf 1080989262411497562) (lf 2040025) (lf 2040025)) (node (lf 3162439) (lf 7010456383720266088468) (lf 3162439) (lf 3162439))) (node (node (lf 1946378261) (lf 8265006121918684200988) (lf 1946378261) (lf 1946378261)) (node (lf 1581232) (lf 105565330817088) (lf 1581232) (lf 1581232)) (node (lf 1612353544697462822) (lf 138004682342412) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3539327) (lf 972885277557686304) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 1335443) (lf 1335443)) (node (lf 10847144907794660253702) (lf 8265006128515753967656) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12248998395249496195084) (lf 1080966173606936634) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147479) (lf 1130511270421233712) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 112159514902604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 94564040376364) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237461) (lf 1008918473160212556) (lf 14564237461) (lf 14564237461)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 12147990677) (lf 1117024658043895920) (lf 12147990677) (lf 12147990677)) (node (lf 855784546461073558) (lf 8412634130898297126964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 9150612004428334268512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359063) (lf 1071978767037743124) (lf 3359063) (lf 3359063))) (node (node (lf 4228112407) (lf 8265105201110486532124) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 12214845512) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 1130494776001740822) (lf 16711999717) (lf 16711999717)) (node (lf 85771236130844) (lf 8191147093527231856678) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 11074084997) (lf 117659959124054) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 1008898681950912552) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 8265105220901695832128) (lf 6376005711) (lf 6376005711)) (node (lf 2048236) (lf 1130522266879852612) (lf 2048236) (lf 2048236))) (node (node (lf 1695889) (lf 1026938369496236043) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 94566456442924) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 8855473095452583051340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 855760899175350284) (lf 3260715) (lf 3260715))) (node (node (lf 14429905047) (lf 774704903854850076) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629418) (lf 1080962874132348980) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 1117019159881777254) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408231) (lf 7674728322658879438870) (lf 3408231) (lf 3408231))) (node (node (lf 1335331) (lf 1116978477548781596) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 12214681690) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 199018786078762) (lf 1130512368456482842) (lf 199018786078762) (lf 199018786078762)) (node (lf 1026913083346157608) (lf 7674728336952530599984) (lf 1026913083346157608) (lf 1026913083346157608)))) (node (node (node (lf 1630343) (lf 102263641817146) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 6862999537914772619308) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750412361) (lf 1008911878103760960) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 5460866824533992112136) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 136348770959450) (lf 5436088337) (lf 5436088337)) (node (lf 132503030800529) (lf 864791196093382708) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002144061472918) (lf 8486529212276024311894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473717) (lf 7453277316283856453644) (lf 3473717) (lf 3473717))) (node (node (lf 50031738740763) (lf 963870386285101084) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405471) (lf 1116991671688314932) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3473779) (lf 7969885237237047148570) (lf 3473779) (lf 3473779))) (node (node (lf 29140078370853) (lf 7084360464600666636328) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 131953610063978) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 138003608223776) (lf 1974385) (lf 1974385)) (node (lf 94564040146955) (lf 1071975471321382974) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 548899) (lf 918833285130780683) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1080963977402253352) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532298) (lf 1008908577555562554) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1026926277485690944) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8412553061706957799468) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 7114276936) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178773) (lf 8191327221019652587528) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 1117018059967332363) (lf 12013723795) (lf 12013723795)) (node (lf 3557187621) (lf 864790091615698996) (lf 3557187621) (lf 3557187621)) (node (lf 6107521051) (lf 1080990361923141722) (lf 6107521051) (lf 6107521051)) (node (lf 3293511) (lf 1071950179734994964) (lf 3293511) (lf 3293511))) (node (node (lf 10537353364) (lf 918820090991411228) (lf 10537353364) (lf 10537353364)) (node (lf 5033746499) (lf 105565330948160) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 1130493676355878932) (lf 16040911047) (lf 16040911047)) (node (lf 100066028249116) (lf 972886377069330464) (lf 100066028249116) (lf 100066028249116)))) (node (node (node (lf 1089541) (lf 102266795671559) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 9150449844055423057960) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713566560397) (lf 1008911876090298432) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 1130522265537675312) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 1035940071326973963) (lf 253969) (lf 253969)) (node (lf 1062946280693907596) (lf 918828889097732140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14094467220) (lf 1080976068271882316) (lf 14094467220) (lf 14094467220)) (node (lf 3244321) (lf 6272568601973985820684) (lf 3244321) (lf 3244321))) (node (node (lf 10537312389) (lf 819747501627473948) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220062870) (lf 9150503893848021368884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105784551419033653416149022) (lf 9150621011627589025888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473755) (lf 130851950297110) (lf 3473755) (lf 3473755))) (node (node (lf 12819095707) (lf 1035913683048022044) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1117004869988712524) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711999657) (lf 1130512368188047382) (lf 16711999657) (lf 16711999657)) (node (lf 774711504212951080) (lf 7969786166841337839658) (lf 774711504212951080) (lf 774711504212951080)))) (node (node (node (lf 13221601413) (lf 123157516910603) (lf 13221601413) (lf 13221601413)) (node (lf 2751766537) (lf 8412724196293774934056) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 8855401031261475225664) (lf 14027448523) (lf 14027448523)) (node (lf 210015244501054) (lf 1130517868967493702) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1695879) (lf 117656804900950) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 1008900882987483180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 1026938369496268886) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440941) (lf 130851279208460) (lf 3440941) (lf 3440941))) (node (node (lf 10134659209) (lf 819754098697338908) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 8486511179185817124916) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1130488177992351752) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391851) (lf 1071965573032230934) (lf 3391851) (lf 3391851))) (node (node (lf 11208532131) (lf 6862963506918730334248) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1026943872557416544) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177933) (lf 1130525562596212762) (lf 16175177933) (lf 16175177933)) (node (lf 92368305733672) (lf 1071971072335282224) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 9740205138888510980100) (lf 102263641948218) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 810742496966901804) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 1035933474525855808) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 1026943869403299936) (lf 14026940557) (lf 14026940557)) (node (lf 1080961228892078224) (lf 100067638460468) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359035) (lf 7453340366678639755276) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897410068490) (lf 100066027978780) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 1116991672091082804) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 1130488178260787212) (lf 1876069) (lf 1876069)) (node (lf 3408249) (lf 882802288551657504) (lf 3408249) (lf 3408249))) (node (node (lf 55528894275589) (lf 810740297943646248) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 131953610178672) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194321) (lf 1130500274499485732) (lf 16175194321) (lf 16175194321)) (node (lf 1026915282369413164) (lf 1071975471724036164) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1335429) (lf 1008905279020367883) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 837761894499958824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388921925) (lf 1116994970223067194) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 117656804573256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 7896071249239915102252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151123) (lf 1117015860944044104) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 6051198665889813790732) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 126450951569419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148162708) (lf 98962086887476) (lf 12148162708) (lf 12148162708)) (node (lf 745549) (lf 136347495776346) (lf 745549) (lf 745549)) (node (lf 3195211) (lf 8191237155624174780436) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 918820091930968092) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 112162400469064) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1130507970007253012) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906486007955484) (lf 130856379940896) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4630585349) (lf 105565331218496) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1026913080728682536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062963875027697860) (lf 1116998268757803072) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 1130512370872401982) (lf 16577781943) (lf 16577781943))) (node (node (lf 385031) (lf 1117004867103031372) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 8412679162496524402732) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 8486511192379956658252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 7674521151578461880332) (lf 3162407) (lf 3162407))) (node (node (lf 1252017190627065862) (lf 8264898035527627112476) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8120606761) (lf 8486466143189543338036) (lf 8120606761) (lf 8120606761)) (node (lf 1008928926440472734) (lf 9150666047623862812768) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342687) (lf 7010555464011580047382) (lf 3342687) (lf 3342687))) (node (node (lf 14966841503) (lf 85770363420700) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 1035945574254035030) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081577) (lf 138004682424342) (lf 16712081577) (lf 16712081577)) (node (lf 837761898996252712) (lf 7969885246033140170794) (lf 837761898996252712) (lf 837761898996252712)))) (node (node (node (lf 7231862348606289805445) (lf 12214919274) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766245) (lf 9150593959243499175976) (lf 11342766245) (lf 11342766245)) (node (lf 13893198023) (lf 1035933474257322048) (lf 13893198023) (lf 13893198023)) (node (lf 3219847) (lf 1130522267282505802) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 123151745499147) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645356941328) (lf 1035922479409578028) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118211661586583) (lf 1117010363385856086) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211569) (lf 7453232280287582666764) (lf 3211569) (lf 3211569))) (node (node (lf 10067542152) (lf 8264952078723155656732) (lf 10067542152) (lf 10067542152)) (node (lf 1126002723126591642) (lf 1008905281033994292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101313240) (lf 1130496974085505032) (lf 15101313240) (lf 15101313240)) (node (lf 3285391) (lf 1071975468637028374) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 774711500924616744) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575395639430) (lf 1117015865104990304) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 138000118136864) (lf 15906480301) (lf 15906480301)) (node (lf 810742499986800684) (lf 7674728344649111994430) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 11342520453) (lf 1116994971498381370) (lf 11342520453) (lf 11342520453)) (node (lf 90068884478223274941366282) (lf 810742499382820908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 105561572851776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 6494001586253917896712) (lf 3326217) (lf 3326217))) (node (node (lf 936845489248239752) (lf 1035951066443415563) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 100067638591540) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 1026943867054456922) (lf 15101272279) (lf 15101272279)) (node (lf 3522875) (lf 7674737324360576057356) (lf 3522875) (lf 3522875))) (node (node (lf 711654513434574986) (lf 7084387479601361141788) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592305) (lf 102266795933754) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1130496974353940492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3187075) (lf 130853695258656) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063587) (lf 8855247895680004816936) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663051) (lf 7896071256936496496698) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 1130514568150859812) (lf 16175177905) (lf 16175177905)) (node (lf 1116987274648551468) (lf 1071975471858253894) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 286725) (lf 94566456066059) (lf 1071975472529342544) (lf 286725)) (node (lf 95119098552453) (lf 918834390816620584) (lf 95119098552453) (lf 95119098552453)) (node (lf 58829979607107) (lf 864793391492759610) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 1130500274633703462) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 963875879145439243) (lf 221195) (lf 221195)) (node (lf 94569476931722) (lf 1008906383632629804) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353741) (lf 1117004865827602504) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326221) (lf 7305703361494888349704) (lf 3326221) (lf 3326221))) (node (node (lf 3422773267) (lf 1117015862219309152) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 864790089333997620) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 123153758814298) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 1071971069919363084) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 837755299711893532) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 105565330669632) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 1130514566540247052) (lf 1892455) (lf 1892455)) (node (lf 3408255) (lf 972881979022753824) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204363) (lf 98963160465419) (lf 1204363) (lf 1204363)) (node (lf 10846892702916925472774) (lf 7527136365566029725736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5167996941) (lf 9150611983537613340730) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 963882476215304203) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 963882476483821644) (lf 14430134419) (lf 14430134419)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 10537312403) (lf 136347495776267) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 1116991671688036404) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 7674755343157132083220) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 126456051843144) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1130488178931875862) (lf 135805189808295) (lf 135805189808295)) (node (lf 1116978477548142603) (lf 7969786163542802956324) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630814725) (lf 112162400469003) (lf 4630814725) (lf 4630814725)) (node (lf 2751782949) (lf 9150503887250951602216) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 918839884214009920) (lf 1695823) (lf 1695823)) (node (lf 16712122584) (lf 138004682752062) (lf 16712122584) (lf 16712122584))) (node (node (lf 1187979) (lf 1008923973335646294) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 1026915279752085548) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 8486529206778466173004) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7969687071156861091852) (lf 3326247) (lf 3326247))) (node (node (lf 12282159251) (lf 774704902646890524) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1026919677798596660) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1117018059967381604) (lf 1843297) (lf 1843297)) (node (lf 3424613) (lf 8191210135125922136086) (lf 3424613) (lf 3424613))) (node (node (lf 10625756967207516225564) (lf 9150593952646429409308) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 56630687899719) (lf 123157516910682) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549839528) (lf 1130500273828397082) (lf 136355549839528) (lf 136355549839528)) (node (lf 92368305602600) (lf 7969849220534656024624) (lf 92368305602600) (lf 92368305602600)))) (node (node (node (lf 1122439) (lf 12214952062) (lf 1122439) (lf 1122439)) (node (lf 11879653541) (lf 9150666016837537234984) (lf 11879653541) (lf 11879653541)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 138004682899536) (lf 3293443) (lf 3293443))) (node (node (lf 3288473609) (lf 7114276875) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 8191327264458147414166) (lf 8855446079352376918102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375413) (lf 8191120057635816423436) (lf 3375413) (lf 3375413))) (node (node (lf 14496727176) (lf 864791194482769948) (lf 14496727176) (lf 14496727176)) (node (lf 11732417495893935505438) (lf 1035926877456089140) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 1130514566271811592) (lf 7181475939) (lf 7181475939)) (node (lf 3482023) (lf 7674611231267590848538) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 9150359772062875484200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 126456051875942) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085454) (lf 138002265882656) (lf 16108085454) (lf 16108085454)) (node (lf 918828887084204043) (lf 7969930293024530235454) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548875) (lf 864790093830291508) (lf 548875) (lf 548875)) (node (lf 125905424130181) (lf 1026920781873709096) (lf 125905424130181) (lf 125905424130181)) (node (lf 113813212455107) (lf 918836585679126586) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 1130514568285077542) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269899) (lf 1008911876090232839) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 837764093523214380) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670284) (lf 1026938369496236104) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3260687) (lf 7969849198544423469064) (lf 3260687) (lf 3260687))) (node (node (lf 12013707411) (lf 1035953265466703883) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8265006135112823734324) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 1117018059967332442) (lf 16711950553) (lf 16711950553)) (node (lf 3211591) (lf 855765297221861396) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1008911881861857344) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 1130485979774369812) (lf 16040911075) (lf 16040911075)) (node (lf 774704907143184412) (lf 999906875724562464) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 8412580081105698816040) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 918839882200711232) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 1130512369932877872) (lf 8523800679) (lf 8523800679))) (node (node (lf 7526974222789667537028) (lf 1008918473160097803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 1116987273641525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235140) (lf 1026932871938129996) (lf 14497235140) (lf 14497235140)) (node (lf 3326235) (lf 7969660049559096819724) (lf 3326235) (lf 3326235))) (node (node (lf 1286293) (lf 131949851967499) (lf 1286293) (lf 1286293)) (node (lf 1107989974220161190) (lf 8486421107193269551156) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451415) (lf 1026943868799320160) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490135) (lf 792716001010778134) (lf 3490135) (lf 3490135))) (node (node (lf 6375596055) (lf 8855401011470265925660) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 963882482657837132) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15504023721) (lf 1130496975025029142) (lf 15504023721) (lf 15504023721)) (node (lf 774711497837576199) (lf 7969885243834116915238) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 13221568645) (lf 12214550539) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 92366091010088) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 8412679173491640680512) (lf 5302214727) (lf 5302214727)) (node (lf 210015244697694) (lf 1130525565414785092) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1302667) (lf 1026938372113596502) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 8412724198492798189612) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215052822) (lf 1035940072937799756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309867) (lf 909804095509102604) (lf 3309867) (lf 3309867))) (node (node (lf 118209782145171) (lf 8264916049926136627228) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 1116991671688183860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1130480481410842632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424615) (lf 1071964473520586774) (lf 3424615) (lf 3424615))) (node (node (lf 2617548835) (lf 85770363551772) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 131953610063962) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 199018785882154) (lf 1130514567479771162) (lf 199018785882154) (lf 199018785882154)) (node (lf 1035920280117379083) (lf 7674737344151785357360) (lf 1035920280117379083) (lf 1035920280117379083)))) (node (node (node (lf 1122313) (lf 102260621656075) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7084360466799689891884) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 8486529200181396406336) (lf 62128917192783) (lf 62128917192783)) (node (lf 3482023) (lf 7453115184498247565320) (lf 3482023) (lf 3482023))) (node (node (lf 5436219409) (lf 9060728922) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 100067638313012) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 8855464093750886432854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178809) (lf 7674638245168773726220) (lf 3178809) (lf 3178809))) (node (node (lf 85231410240267290920763402) (lf 100066027847708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 98964503085108) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 138004682309640) (lf 15369789603) (lf 15369789603)) (node (lf 3506547) (lf 1071965573300666394) (lf 3506547) (lf 3506547))) (node (node (lf 55528357437477) (lf 810740296735686696) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 136351656640618) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696987728) (lf 16846274592) (lf 24696987728) (lf 24696987728)) (node (lf 94567328858156) (lf 1071965576119238724) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285632622644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1116992774421282856) (lf 125906229436549) (lf 125906229436549)) (node (lf 112163810721930) (lf 1035930175722438714) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 138004682555430) (lf 2023603) (lf 2023603))) (node (node (lf 24740152582149) (lf 1116998269764829248) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 837764095804915756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898653840) (lf 136347495645256) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 8855301945472603127860) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 1117019159478976602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 7231916391796985692180) (lf 3342663) (lf 3342663))) (node (node (lf 10537353356) (lf 85767947354140) (lf 10537353356) (lf 10537353356)) (node (lf 13356277955) (lf 1080969475899916352) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015)) (node (lf 837755301926486044) (lf 130855171833888) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 872488965) (lf 102266795671563) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 864783495888109608) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1026926274868215872) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712130775) (lf 1130525564072607792) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 112157300195339) (lf 647185) (lf 647185)) (node (lf 1062944631225090188) (lf 9150503889449974857772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14497120404) (lf 1117004865827717196) (lf 14497120404) (lf 14497120404)) (node (lf 3277089) (lf 7231799293808627335180) (lf 3277089) (lf 3277089))) (node (node (lf 12147990677) (lf 7084306414808068325404) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 963869282344288308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162959) (lf 1035951068054077536) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490139) (lf 8191102048734865047574) (lf 3490139) (lf 3490139))) (node (node (lf 14966579355) (lf 85769021243420) (lf 14966579355) (lf 14966579355)) (node (lf 15369543875) (lf 117659958722646) (lf 15369543875) (lf 15369543875)) (node (lf 16712081637) (lf 1130514567211335702) (lf 16712081637) (lf 16712081637)) (node (lf 810740301231980584) (lf 7674701312056231444522) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 11074183301) (lf 123157517262944) (lf 11074183301) (lf 11074183301)) (node (lf 3288670217) (lf 8486511172588747358248) (lf 3288670217) (lf 3288670217)) (node (lf 14027448519) (lf 963875881829974080) (lf 14027448519) (lf 14027448519)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 117656200593419) (lf 1695903) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 8486529189186280128556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1035945568885227606) (lf 122610110881943) (lf 122610110881943)) (node (lf 3457325) (lf 6272631652368769122316) (lf 3457325) (lf 3457325))) (node (node (lf 14563860629) (lf 810733699665920028) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998078634) (lf 1008905279691817012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738332016672) (lf 137997836353544) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3441003) (lf 7674755344256643710998) (lf 3441003) (lf 3441003))) (node (node (lf 11476967587) (lf 7084324435803647606824) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 1035951071812173920) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 138004682457114) (lf 16175177901) (lf 16175177901)) (node (lf 1080956278874701864) (lf 1071975470381858864) (lf 1080956278874701864) (lf 1080956278874701864)))) (node (node (node (lf 79791760605864921497911300) (lf 102261695397899) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 8486313016404165951532) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 9150620994035402981440) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 6493992579054663139336) (lf 3227913) (lf 3227913))) (node (node (lf 11879456905) (lf 1026943867054456843) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 1008906384169500724) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426882121) (lf 1035945570495938646) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391803) (lf 7969849200743446724620) (lf 3391803) (lf 3391803))) (node (node (lf 102815008792731) (lf 1080963976596946972) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935550622) (lf 864793395250855994) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542276) (lf 137998104789004) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424633) (lf 891809487940616224) (lf 3424633) (lf 3424633))) (node (node (lf 88253503491431971867082756) (lf 8264952085320225423400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101460473106039095364) (lf 136351656689784) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175194289) (lf 1130507971080994852) (lf 16175194289) (lf 16175194289)) (node (lf 1035922479140667403) (lf 7969930297422576746566) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1597573) (lf 1026919677798285323) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 837761895707918376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436448843) (lf 102263037837370) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 1130512369530224682) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 6040387595) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 864785692495446060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761491) (lf 123153758814280) (lf 1761491) (lf 1761491)) (node (lf 3227927) (lf 6124985642184786214924) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1080990361923141643) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 1008905279020531764) (lf 99517749035156) (lf 99517749035156)) (node (lf 745501) (lf 8456585306) (lf 745501) (lf 745501)) (node (lf 3260747) (lf 1071964473386369044) (lf 3260747) (lf 3260747))) (node (node (lf 2214846491) (lf 8265060165114212745244) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 117659958689864) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1130511268542185492) (lf 127008828350631) (lf 127008828350631)) (node (lf 1026906486276390940) (lf 6494001601647080685604) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1409392645) (lf 12214403079) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981128999046) (lf 92366090862632) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 936861435992506508) (lf 918839883140268096) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 1130514569895690302) (lf 16577650871) (lf 16577650871))) (node (node (lf 385055) (lf 112158642372619) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 963864885371519020) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1008918473831350348) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 1071939184081682444) (lf 3211559) (lf 3211559))) (node (node (lf 10256777031044682629126) (lf 8412471988117571960860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 963869283418030132) (lf 8120705065) (lf 8120705065)) (node (lf 123160269340830) (lf 1080987064327864416) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490145) (lf 7305703369191469744150) (lf 3490145) (lf 3490145))) (node (node (lf 999903581552459926) (lf 8412724189696705167388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369543813) (lf 117659958853718) (lf 15369543813) (lf 15369543813)) (node (lf 136355549855972) (lf 137999044313114) (lf 136355549855972) (lf 136355549855972)) (node (lf 864783496760524840) (lf 1071965574374408234) (lf 864783496760524840) (lf 864783496760524840)))) (node (node (node (lf 73735) (lf 12214952042) (lf 73735) (lf 73735)) (node (lf 97318121824393) (lf 1008898683964227624) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972619) (lf 105560230543424) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 1130525565817438282) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 123154631229530) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766697) (lf 9150620983040286703660) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068487) (lf 117656200626262) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244337) (lf 7010528436916257636364) (lf 3244337) (lf 3244337))) (node (node (lf 118757323341960) (lf 8412526031313100505116) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 8486529193584326639668) (lf 1564735) (lf 1564735)) (node (lf 15101313232) (lf 1130500272620437512) (lf 15101313232) (lf 15101313232)) (node (lf 3375473) (lf 1071978767171960854) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 8264916056523206393896) (lf 12013854883) (lf 12013854883)) (node (lf 1035945575865442438) (lf 123157517156448) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080994217999302828) (lf 138000520839200) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 810742494416699403) (lf 7969876249829001691198) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 11342585993) (lf 102263037575179) (lf 11342585993) (lf 11342585993)) (node (lf 90068884532267570048622602) (lf 837769597792239660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 9150666030031676768320) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 7305658325498614562824) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 123152416636939) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 1080963978207559732) (lf 3959840787) (lf 3959840787)) (node (lf 16711885015) (lf 1035951066443415642) (lf 16711885015) (lf 16711885015)) (node (lf 3244351) (lf 7969885229540465754124) (lf 3244351) (lf 3244351))) (node (node (lf 837756402579759242) (lf 837755297430192156) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592289) (lf 1008908583326974010) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 1130500272888872972) (lf 195719848296484) (lf 195719848296484)) (node (lf 3219847) (lf 882809985133166624) (lf 3219847) (lf 3219847))) (node (node (lf 125905424130211) (lf 810740300359565352) (lf 125905424130211) (lf 125905424130211)) (node (lf 50033081294923) (lf 864793389076840506) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057660081) (lf 1130517866685792292) (lf 132507057660081) (lf 132507057660081)) (node (lf 1116987273641295883) (lf 1071978770393186374) (lf 1116987273641295883) (lf 1116987273641295883)))))))
set_option maxRecDepth 524288 in
private def p35135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd280ec6492039422632482888447421c6f7421b843600741115087833a19240cf81a11bae36f4842c08f203940ce0e98226a03b044c0c14aeb85aa2b8e0628ae18db62b7e3be86888ce303bc16a86db0cb21a240628449089627820a7c14f13be19c43b2864906e6192c30c8379019e035c0ce81bd037206d41448e6b1b7a375c7148061020a1994730841907321614558c267071919966eb8def155e279404386490a2e2b245498277129a05c40cb81950d521ab402880b10cba199420d868b0e3e1024062839301da394421c8e66955f06140c381891b4a3634554c05101592796229845113c339648298e6093bf192406983788ce3053c3b2864906f206f40dc8e6b13b235bc338861b0c2227a44ee852f0a56276c4ef850509d1276655480808ecb192406583788ce309541278e031c2e19be035849783aa08e21fdc4970ca1053e0a785bb0cde35bc0338aa907f519be0a7835f0b6e16b433789e513b227a44f08ae113c519be12782551c2e380c03581d5047519b63378764829f053c5758ae306be2abc5588d6f2066279c33885ab15be15a4317901d0e9e19b43c48650a03b162480e858a8ce3279c575835f15ce095c71c85f105ea1d7c07d86711cce1e0c23b865515a6149c2af50338b7216bc5738adf15c315a431786510f061e24338866d0ebe1d3c2f783eb0b112ac63fe8aa907f609ac71c8def071a0e0c55343fb8c9240ca0a7c14f09e219241af8ac1100a0fec315862d15c22b0c2d585af13d22ac46b78aa920670204065902f81ee2ba61c6837495632ba4558861b0c2214140a68ad508ee399c81984ef0b32093c70b4aa98c961864026804f0b090fee1af814f09e22b045588ae5100a192c32287730ef619c4337874b0e322aa457485b90b5627a457085690b12162c80e8d6f07f611ac1f186031ca203dc027808087f735bc32586191cce0fec07c83ab010201342c2501d87d6093473386011c712aa60a784f10c8a1ddc33687630ee619c41af8ac1156217c42f782c708ee2b5480e8ae10b5e27a4169838d155140763a58ab115ca15a42c483c70a0a2b0a560c6290ca2251e80e8644829f251c843814f15c52a5600f80310431053e4a38e69155e2bac0a78ae70b7216ac56f862f0ad22a543c4866d0e9e16241f683e907ca35bc7338e51155b013c8154a9595d60d7c328414f928e2b2c575835f0c36184454a85ef0ebe19c43a987830caa1944293852f0c0a2b042e584e90a2e06e40a78aab95ae375a54ac7fd155e39a4325846b07d20fbc1fa847308ee39647288d6f156e2b4c8298aab009e11042d78a9181e202024a3ca950372053473486490c36051c56b8dd715222ab4547816b20d2251a548c6490c3613dc55c8a9102d612c4097894a95b711ac21e4ad78c922b3e0478182952b2a544a84ac788c6151255ec16b1bad2a56734861b0c220c9c6de8a95157a13ac72c853b097e39ac55d8ab90a562b0a55ec06b0c9618642cc8abd00620e5c11d825d0b092af630d861107b60f7423184e8952b01ac3258619157a08d4131825d1ade16145558a94957b39a46de861d0c36184455e84eb1cb212fc4ed833d20ca29ca55ec06b0c9618642cc8aab047607542c24aab872e40bc1ed84630ab52a566de8e690c3618442758e59097e0fb455547f5a10a1fd455e89518c3a184419947f5a10a2b3c56c8adb06be18a432887830ce21dcc8448649152a2b1c3fa861b0372051c0c18dd702d612c40978950957b42145678ad915b60d7c31486510f0619c43b990890f1219b43a78225064e2af41e185990b1a2b5a55ecdbd1cd2186c30884eb1cb212fc55e508995b618a42788644959f2b3c28490878c22191a842cac70c920de40de81b51cd6144c6eb41e18c9217ac06b837483bf077c0f08624a1071434323505da0ba0362840c14d066541fe3158644a0fb18a432946e98f021ba283dc12d20f1132631983c7099141e6180831ca0ef06f41ba50758c72191a839c6370a0e191a838c12d20df0c0c18e506d825e0652835c49f0a0241a609784b0a0cf0c0c832c13306392b3e567851b158d418e18e805704391cce3c287328e5b1e1439650618c920d641ad830f050d1bae3bc86eaa0bf0bbc06c505d8146065a82dc5d9077210f282cc64f092f17bc3c187850ebd123e24780cd092d07660ec81d706b9415e1ae90558122075c1434411873e1042829c09308ba0e7c20c50518d7a1df436d435d8c920d72827c713209b1d74350504b86060c6a824c0d101aa00ca0edc1d903b61892823c06d08ba0f62822c45f0831410e23380d8a083116424a503f8b8e170481ec6350c8d40ee03380f704ca020281cc06704d2020281bc3cb08f640d638684ed8efa1c9a208c09308ba1042273c4ed0c2a139a819c459092a032c2a050319ace145c6b6502981260e64814502f88ae14fe036839707b514ee29f80d70a7540b622b8494a057019c07c8080a05310bc22a8410842f115c1ec4203842e080c01950278eea1d163c08744a04b186c811c5dd0c9940863118615046a0cca80fc6230c2a06cc0da8330a03b1dcc80dc7850f05406608d817ca02f12842518032a02b0b3c2f9501383ba0902618cc3109ea13dc61a4c31986213e46265011a0222e7c27c8bb8a02313d427b8ba2a01f403c19f8a0d09ea2822807cb8b09ea2e3a806c33f1429) (ReplayFast.packedGroup 6 0x26c33f86590d4e425c1ba80d7037a06e420c8e6b1b7a3984082851702e1425e3ed8e03029e0a3c1bd8d8d008237bc06f9087010a375c0c4809b0d02197435981c2a12b192c32482b505724236048908ca1270ae4846c1d7051940de0a7864901960dd4171838ca05f106c8298435086239647288e6700ca112c1c883e30e3e39ac22f85410a8a151c25c903698571df4386471f889601940d580c50d121a3432c86610e4e1c4423d8529079510063bf868a829f053c5558e29011237bc84384010196033c0de81b9036a39ac6de8dd713ca1fbc0828c2b01be03940768d8d1ade399c02480b1083610c421c8e611ca2145c1c9817108121ab43ae871e9857041403080890c921f74062827104e630ac0b78c190d4e14ac32c86b103891f7608280610fb9201604482bb070603ac56144019bde1924200880515d127764ee8690955f19248174401955638a43f58401064e385c16081d300c637bc8438649155e036c1ba837b071a070c07b86b11ade196412786bd044d2abe5558e29029e1e5c3f58401064e385c16080631bde421c3f48089155e41123cbc649011a023c0cb87a304ea1e5a822c64906ea03641bd84471587070c0628adf0d612abe2008def01be03946c68d6f011a012480e80ad14fb05540ca44018fd637bc84387e90c9218743088dbd00c20ccc1ba837b071a100409e869b0cb21ac440281c301b6037c0728d8d1ade097c536c049010120160c288031bae1fbc0c480f31b19200e32487f5811e05fa3f7caaf031202346c647eb8c920de23f4c61d0c2201a4035833313bd1f76344868b0d1a196432e86610d621aa434f81c502e214a409f47db836a2b5a3d9c2270ccb1a84241c75d0d850d0e09e8073050b1a6c13cc77d0ce5053e332848306f60a1413c82430446053c3fa8aab1c520224324835f0f66086c70181f104aa09443ee8a6d14f21f843ed8d6f1c7209dc07b80d905ea37bc22386011cce03b406286890cb21ac437781cb0686155456047b3850a09e4121814f0c921874308831b063a015c10e81d51c2e1ecc1bc4665850a09e4121814f0fea192430e861106f2199418d831d00ae08740ea8e170f670ccc12781551add1996121821b14fa07c47014483a1160a1624187b3100909e63248285090609e41ba44838fde1fa41118aab1c52186c30880cb037a06e40da8e6b1b7a375c08286651cc2414c4014279850a1fbc241901d1bae2aac714864915262b2413b82790fd61fa4111808906f241141938e6b1c2e279411386bf0d82197433086a90e3a1a3406280db01b237bc06f80e501da2abc6c68d6f1cce05c40248455002602c4730841b0811120e2418a998c9218743088379066627a6130838c9007396427784c715710a164018aab1c520a1484588058c3618440de81b9036a39ac6de8dd70a2e39848298ac31cb1200e5558e290c920a1454c8ae504ee09e44048803100a120c11180890c3a18441c682e91bde42341bc80d9088e098470b8333044e40743608dd70cc21a3406280ed1cce411422a89e91cd542361b78a8a958713bc2638ac2955719244a9c09105110a164a982850f662aac7359045811201a4241864906f20c9c70b806303a60b0411386c10cc21a341c6822305d237bc82280d9088e1164062905d81da399a822cdef011a023c6c681971bae06243c74aab81120a1403487b3044619244f28379064e385c03181d30582089c36086610d1a031406d8def01be03b46c68e67011a407406c8dd708aa27a628b8e6093ab10c420a49538f66422a142c7b30c920a141ba440181fe0414555428586f627547358dbd0f66120c111814f0fea192430e861106f20ccc0358231050a38a44f48dd7020a2ad44a9838f0802398455ec0932089100620387f90801254e34e865d0cb61a6c32c867f020a02240308953006a005c0e88e0300ae014c12d8da51b1a35bc06e818b01352ad6030813c92a70dec030869b0d3a196432e86ef0cb62ad4110834112a6380c0f58016956b0dec189834092a708841a081f51c0510066eb8649080e0e542008a971cb22ad40b5846320ba254a4f4c0610c9218740478183003603fc0868da5063a088409e8e030d360c5c32c86ef068127566de80610f66088c0a786490c3a14bc4ea85171bae023c0c19089003600b407f810d1c5236940a2831d0d36088432c8e030d76074418b804503ed277611389db8cd21b124eac52b0a5e149c3d986490c361844730809320a613bc55d85131bae060c0178419129711542af47b38c36184406580cf01ae06f40dc81b51cd6375c6f7852f0a56145c5578e6120a61054277894b1576065c218855e8907186c30889e913ba1ecc24181bd036a39ac6eb852f0a2e276c730905309dd120e324848306e924ce4f284050caa1ec62e587af8f0e1d563c08754890724cc3d98dbd0c921ed43d787b10446053c30e837b071a120c0c1801b005a043410e8da5063a380c18b89d0890737bc0c28dd7032e0654082805101e604f406c80b105ea1a6c24186591cce1ac407681c292671ed432489d513ba24cc0bf8abc8f67278c32489d50f6a4224714827704f21ebc3d887b313ba088c0dc901d1bae05ac4998def032e0654028908d071a06e432480f306f2036405882f5064e111c2418e171cce089c07690918d8a423e06286690d2142360dc908b8c92)) (q (ReplayFast.packedGroup 6 0x178c000514b88b617d42f347838f0a1e0c83e5145a28a0002557c0cb155d45161638649228a2ba28a4c24b1c1d451e1258dc2a06340c46aa5145858e035c0dc85eb0b2e436289cc1052225053e1638649029e44e4163861d0c22192419981b915d1450e23291418b2a17aa89fc5eb0b66179a89ec45b01b144ee15d82bd1c0944e61638001071a44da863c0611c4e387c86381af0d7544de3248373046a078288ac45308a2445289ac0f115bd44ce08687daa263032c0678aa8a25f44bc8988d71030e35d2898c18f03123642897cd931b7e062c6bb512d8bc617ac2f68447210d44268848da7033e36a288ec13d020a04046c84401818a10043645107a23a441c6be512b837a0362867d0cf221944a671090531c3d449e0488649051a07348545125806e0272891c7710d81448609e8daea23f09141268d58a23b0a5c1498df2a2371ad488cc7710ced445e6b390531ac94286031824d2141445670790531c19444e0309111818a42dc0a2510f87321112886c09320a610546c284311ca9442e07580e71aad44260d081a71b7d441e1488d78a20b1dfc3404ae395c60b5a881c0eb1bb5440680d8742a1ff39548798e64a1fb03d487dc053015929f653e8adea1f3022403181d321c209f435f877f0d9143de22b80d8a16b42d436050f580c64382879c46321a143c60cf8189018a0274877c6890efa19fa876c05501612b7e046804901590666024804b0331275622a89d48cd71c5c334c0c50cd61a4a32cc6bd0d8a196433486730e2a2b7a875c68d01892b7e56f8076a1d31dc438850e7854e0a22872c06300ca3832871c1cd051943860e98228a1bf03b46ef50dd81ca377a4eac08d13a9425684a86c2a1b71b0c0829094a1b3192430e86110666053a86bc395098e0f4a86ac02d0519434e0318649044e40cc0e6828d1c3143462708544a19f00dc03950cd9c62414c717501d811e4072205c3950815432e8298e56a193018435650c781fe04143ed8dc4a18b37348298dce8cc301840738257018a1a2434686590cc219cc34f90c380e6001409e5039809a40e2843d08701891b763bf86dca183024c22a80d8a17f42dc06250bd8ee21a7a85dc0eb07062baa85cc06b010142de34f90b58ee21a3284ad04d0279421e34882d9206f19a43714dfb84ae35526fccd951baa06bc6d34d95834e06ac6dd4adf80120f32536c08701123712521c341027a1bbc51fc77d0d3528f60468185030e02b40288d949443018401d80e512a301cc062893395be19ca35dc4c702891ab6062869d8d1a198432ec69f027912b63ae86ac83f319240658ae883ef37e46ac83e71bf5053e1c68372808f19240fb40018c9619240a78001011a42541118047056607de0ee828c808f088c0358001011a053c3248951008e0dcc1bc82df01ae06f40da82391cd6375c01884191cc2145c505404792a2088c6f79087212a380c1938dbd00c228f409e869b0cb219cc023825f1ade00ec0728072808f053c1478001212a380c1518e2903a2088c4a883271b7a01846f79087147a04f434d86590d7607dc34e865d0cb6022404684ad1cce011c0fc803b205635ba0fcc1f9002e15d41c784171cc20e4c1e08e5083ef00d402881f7062e3692023c1d1011210e42188e511cc2011c1c98016895b088c1938dbd00c237bc8438a3d027a1a7c330868d12a2053c00082a31c520224324846b01da12b41bd8375037a39ac2af89e50aa2031452c8277144112b61118def210e0c9c6de8061147a04f434d86590d6203b451f8dd700020d7c81b909500d6053c1518e2912a224cc72881cb038615540c38e69095a369251fc649036a200c1ba818506f6070a51ec0ff020a1f6c6eb49339c06192c30c83ab0b0a29b40238def01da36f40308089210e19246b7807307e219cc51f8a1d1476290c51e865904ee159c34489330189254684a822300d6380c0009037048609545368d6e844742547018e17048e088c4a850aba0a20b524a8d0951c06385c0e780630002023481b814f215638e41518e2901120b044a890b5044e1b043b887e90d1a036422380c4a16b053c00082a31c520b040448063037a39ac4f290b3818a42c634690ad8cc21b048194951829e00048558e391bde40dc32480e501da35bc7338067009242b40dc895106e642be16f8080a15b19241ba82df205542ae84a8e031c2e073c000808d029e192c32482c705660a3401687db1bae021c85590a901d637ba855c649000202341468023206e111c4f280d9037a39aa854c2bd214f018c4eec9dd0189425684a819d0002053c1538e2901120aac71c82bb037a39ac4f281b91b7a01846f780eb018a1a34330869f036a375c852c105027909e613c86bca147069c09e50a1807201ca84fc25b010142761c182d4a1370b548288226a1331df435e50958002053c15587dd8c922ba2000c7dd019e00023eecd8d1bde037c04290951c5200040de81b9036a39ac6de8dd7032e0624082806113ca421c3ee80c5027a1a6c34e86590cba1ac435481c502e205bc2958277139d00060a78def1b1a0a3c324837506f600040c281891006375a000c0df210e02140e186b10d66196432e869b0d02026c0008005007e00dc09e8da51ade05546de50978efe1aa284acd8d029e42546f780df210e0214147864905420a34701802d006201043ed8dd70312) (ReplayFast.packedGroup 6 0x36ca0e3c649029e288c53281c706be0d8c2a541c78c92053c511861d038e0bfc6df91330de60c743c389fb0f020bf437b834e85ff071c0a7872105fe1924511861d0de61fac3c387810dee1f4c08f831d0a6627ea3e9c721029e293c53287d3203a05346c88a4b02ae14bc28d8dd514b221ce2a287f988b2158a3e9cda72266363a17fc1c70c920bfc1bd83750e43053c5278a65036a06f43908dd485ff06840a786f30f0e1e0437b8649029e288c3e9834f05fe0bf452146f3949e29943798a6320fa149c390c52b0a5e296452586f58a0a1572379ca650c22191c283850f14960d1452c454b871228c2299c2fd069d071e6e4901d029e187430883311425053e299814f038e40742a58e471bc236cc308861b227e116c23384651c8239142af8e3d09de15442638ce48ddf19241464697851a386a2a5d01d0d2e152c30e861106611a5e30e861106621a561bd86490dce2e0a2a5c3870a63192434a41c7829e14cc0e3854b0a62370a2a5cdc90a9619240238697152e2b941b1838715491a5e325825d05651a563738c028a6314cc0a78225070e14c22a5c64b0122023415a87f88a6314cc6e3814f1b921924298814f1b921874308832f0dcd09c603186492066089c8718dc4829f14cc138814f1b8d14ce0e3861d0c2219242998695038e152c29986490d2e0dcc1bc82df05d606e40de8ac9155637546e2852f0a561bbc55f8ad104be14140b24697838e14cc34b82df05d62aac6e282610ddf370c16090f90b0e178c1114697838e14cc30e86110c921a5a2a5c5330c3a18443248ae505be0dcc1ba81b904c20cca299c5330c3a18442a58dc90dde0b7c8ad86e68de308d419746ef8c3a18448ad8a888dcf2fc41b18b948a9740741c4861d0c220cc45ca861d0c220cc4133861d0c220c6c57e833b21062fba299c649152e0b8416f85330c920dd406b83418bce00020e3c61d0c2219241a0854b038e1a5680e915d036a0dd419982eb229d071e1478aab068219240e3887710e637141308dc30582074c14090ad0d95152e1a081c70a671874308864922b62e0a1a0c1c7068214cc80e861d0c2219241988b828a67071c1a086491b92371c1c3853186fa300a205c5ed0bc50d06000861d0c2219241c6837306ea44dc0dc833284e319240da8ae8838f187430886490de6071c80e915d036a0ccc4f4837484cb07cc14f41c7838e347c28f906d139d071e14786f3155637141388a6d0fd22abc34a86fd0e0e1e341328291052a371c6ba808d01e636fc1a08da7221201840e3873b0d8a40cc6e1825f1aaa039401d8a2100e6111c33980d90efa06f434d8dd50a66050a0e3cdbf1b4e018488480f3011a187430886490d461ae488e814300a202b40c28345038e07141bd80e506e6355412f8332868b18c4296865286832aac6e2864903720de41ba832706f6370c03190330d8a1af439d877d0d721bbc0468345068241f418b81a51b22152c02881c7030a02b2132c28f0de62aac6e2827114da1a5437a87850dce19246e0853103720de41ba83271b86018c81986c50e7619ec390840b04ca36fc6aa80e50de201cc17e80390631102e1478aab14da37143f480011b8e0a4c6ba808d00a607e405880d90836111c23084651b9e102c6e645318c3a1844324853106f2097419945319b4e1874308819d037a37546df8531179a0ccc11a836f03c20002298c0610a5e14c40a186a10eba1a3c36180c5206603946e1825b1aa91bce5578dc9203a36cc030828f2112386c138915f1c1240cc362873b0d4618743088337179a1bcc8b08ad7033a06dc722852f028545865578dc9203a36cc030828f2112386c138915f1c1240cc362873b0d461bcc34a86fd0e0e1e3407f813d028206bc3188652a2bf407430e8611066209847158387172a0e0c6f05089811e42228aec64922af06d41bc46958d2a2abe1af915722ba4074557515d851e19248acc9531b89455e1af915722b20d8c8ae826722ba18743088387172a0974197515d8c3a18446e082911b8e456c54c515986be2fc48ac8dc10522371c30e861122b70984197515986be1874308832f04b2371c1c3837d18f9455e80e835f155f1bcc1b1901d0c3a18441988a9987122e52379c61d0c220cc45f84695869e0d4417f82fd04e21a5234bc37503720ccc89b80008d2b1a5c34a8a991aaa0a3c557861d0de6065418e8adf225e25828aac2911b811bce6df86f3033a06e46d38061027a1a6c350877d0eba1bbc361834120660e0c6e1825f1b8d1bce30e86110c920de41ba838d04be05541994695851e37246b086f31b0240746d98de10342433c6ce8061027a1a6c350877d0eba1a54361915520660114704825b1bed1bce14a82931bee099471546978de637246f080e50d2d40760d9901c8d2f454c02f828f00e619cc33a877d0efe1af434b90331c1245546c08295052637dc12c8e2aa2ab023c32490cf1b3a04840c2817f0302032c00d80aca19f023c32490cea2a7023c3248037007236046ce90cf821a06440c046f380be02243248a990de20dd406b819d037206f46d38dd51b7e039409e869b0d421df43ae86730d1e03142298451089a433c6e746f180be0dec1c68dbf01ca0d0437986f10e761d7433d86c300e640cc01d8dc304b2370254cc649036a2a641ba5151812a066a54cc1b5203a2a628a7c235229b))) (q (q (ReplayFast.packedGroup 6 0x35ec8678d96a34f0aac88a919501ae033c02f9053083238341c78399098e0f2c1f38e0aa34b46044f251a38e4237ba8d0c38105b5465680e82ab1b5a46046de51938aa211fa8c3c37b05f1460606b88778b2e17aa155c1b7036a40740ce80d700be0aac6d48db31b760394162917f10ee4604062868d0ee21b0487182491b5643ec6d781d3045e161c2f58dbca1c7033c3249033044e438c6d74877a03a06d41558db3058a36a4072861d0c22089419b805f071636c41268381107621da155c06f0556461c8c5c0e52216377a8c3c2ab203a06d430e8611044a0cdc0db819d01ae017c8c3824d049238ac71b8ddf22da45e43ae86a10d6e46648ce917ca30f06748c3916b858a0d0a84ac0cf0c9240cc11390e31bb90d0e02f90c30e761b141138011000e0d0a155c1b7033a033c02f86490556461c162909522d6430c39d86c52066089c8718e26a187017c33d86a3218542561559187058a067402f80e501ba35dc86791631b2637740809095206545ae1559187058a067406b805f23161d7434786c3044e08b4006916aa317462c8cc9192a16b42d4116519381ae46228c5c6b70d420aac8c3901d036a18743088225066e035c505919d171a45f417585e71bdd461e80e81b50c3a18441128337036e0674067805f0c92454c6f08e4501ca01cc33986770cf21df43b8875d0d361ad48cc813d02862f4c07f852d23250aae0da8243232a461c8c580cb0486465417c8249055640740da861d0c22089419b81b7033a035c02f919122f21d748ce81b7233e46642fb8e6aa33f17dc6f7519d8c922f4c1b18b7ca337379c8298de4a3331adc350819d019e017c324813d028603fc2949193830206140e25191a32e43ec8c9518b8196090c8ca82f904920aac8c59191232f17dc70151958486092415580d706f6462c8c88df321120b942f38e02a32343ec8c891938bee38a28c8d0fb01ae179c714518f9bba43ec6ec42ab8196039406e80e91bb235dc6f482ab231b180417a518b836e067406b805f22f21d7435086b722fa46268af8deea2fb0674067805f0c9204f40e180ff22f9461e06582f90bee391a43bd01d1b5206d46d98381036e36ec8bf819d018a1a243be86db05b617b443b51859b721c846de518386f60a3c1785181811202146d791631ae545fe22884531b6e414c6da517d830a06028bdc451018945e616081d301121a3c36180c5045e161c2f5917793ca39aa8bac105034e02241a5917382de45c685290bd0d551b3e39d86cea2df17dc2f1516d8c9237d48468e18a2d703142c385eb13c945a68b48dd6a1f7075c87d5169869638a28b3c7050e2d45962fb82f8a2c7023432482a3051145862238e1722bf17dc2f350efa1de0312276c0c508fe13b4344515b81ca376a8a7c1030202370c80e8daca26f38641a58e2aa23b0244023511b81e60bc287dc64901220a8414550f9a236070a856c1d5043137ee1a5816e9b23017c06e809b00ea363e88c8682994b0d2c13d4c218c9214c25abc08904f51f4e3e980c482ff023c32482f1019603cc0bf8ae995ae04340cd4aaf869e071c552c06f1533407430e861102ba44cc1984a658f0e1bde3c086f6939f017c07281a1038604f44e6d0bd0d6914c60da8374838f14c46e389cd1b220d3c0e38dbf14ca2a646aa815b02aa451c1c68da70706273c6294a99838e14c412b8dc694cb371c6fd814d1b8e1874308861b02b6451c1c6833109d600042d281e08a6327346c881c7048614c452cc067009603dc0404531838e090c6aa85310fd209541278dc11b86075411d85971bad1c6e25c853b1ba914c61c485310e362962521c61d0c220cba38dca6500be071c12186491b7e0dd452180e5033a06e40de8da71baa01d4339877d0d361c6c0a1813d098e002c0098dcd20a6373c228840d0a5e3292532c531069e071c121864914b20dd406980cb03720be4121861d0c220ccc12a8dc103aa180411d8dd10b320fac6e64a59939a36441a7861d0c22055c198453194b2374c30886490c3636fc1ba81b9037a369c6ea84e90aba14c252ccdc914b2374c32480fb1ba236fc2b18555184234ec1b18c6894b3071c527c24305f2292e2fb8dd6948700dc01d8d75142737044f4c0f305560bc24e7c06b1ba612e425e84bf1baa3734231859907bd27360e389e906720cf450989cd071a143463d49cd823e071c4f4833d1426065418b8dc1139a141c287853b1baa288c89789cf136e14ac4e14a23811a288a4e6c195125227348978a2381e60aac87d4a13823e186c25849e9823e187418e861b0962071c4f48b6d067e2c545b78b4b142613c4314838906be251c83e4a138a5614bc5ab8505167d27a65a58b6f0c22191c283850f167e14ec2978dd48cd319a439549338e76199a43bd01d01ae179c6de485d87d6031449980748fd7006c024819b03011f4e3ae868e8a6312f42a78ce4869f0d3c34a85310f1b0d7c1c447218bf2179a1a7c64917061c8442e81c70486187430886490c360d3c57e831b063a44cc24b8dc3049e35541bc815b02aa06f46e984e91b4e375425e8bbe869f071c17e834f0dfa1c1c3c6833d17de2fc430886470a0e143c5df834517b11c863908a988eef146c5ab4721838e19241bd83730c220cfc5f78bf1179a191c283850f177e14ec2978e448de71de43bb454b8d22031217fcdc9203a) (ReplayFast.packedGroup 6 0x674067805f0c9206240e191250d6e0d2c3ae8e050d0a0a241478037013544960828087149e05ba34bc0cf0c9207340e98696838b04ec15581bf224a39040e28e3b07ce0fcc71e8e4309aa156429d512587d60fd48b08e3d09aa390a0e2c2ab1b920414043813b037e03940ce80d70196017c89b813f0d361df433f86b122e607142a38491083610e48928d80a2e7032c0678187031236746c08051087202ba89bc0d701a612e429d85591c8612fc89b8e3ca2c3035c06983eb07e238f471d9137872e0f62527c6ab0d521dc43bf869f0d6604fc0e282c98972151c29d41f786f60394155819d00be07dc1b48dc3010e429434d86a10efa1d7433f86730d1e293c06282c91be200ec12a80728593039406580cf00be0b240398035006e35ec51180ad1c0e0a9c89d42c98556370c043837b01ca032c12182c91c0e288c1788d7b051e00dc89b4a4fa22a38540de8e0907024584703436981ca0aac0ce80cb229e0da46e389e91b8243ec6e282c1149e0d0a4f4c0e50556067406b805f0492073c861873b1bae1b148b94369833a453c1b480e500be429434d86a10efa1d7433986c313d235fc1b08037049201ca8a7c0e5049a0af41a149e980be067485286a10eba1b0c34d877d0ce6039406b89e9229e01cc003803b1c1645ce115915b8b0e17aa8a7c0cb048609248c882f8a26f062404d4e0b9c5243ec70149e980be067485286a10eba1b34361808701ca035c06581d305820d0c11782430b0e0bc42f5828f04f645e41a581bd1c8d0da60ce80cb00be0da4852869b0d421df43ae86730d86284c121824d04920d8417c89e9232d0d8606b916d03a60b0411785870bd638e20fbc37b0556065c1b08369010e0aac0cb805f033a0da4852869b0efa19cc350875d0d86284c124824d04861a7c3b886ab020a06140fb817102de145c705916d1c6e09bc0de91369c17458c4f48e011be606f48ba8df6942703940ce80d700be0d0c03982bd0582001c01d916d0456458c2c385eb1c510da607282ab033a0da41a182bd0582371c8b18dc486d30aac121824d0492284a0fbc18501ca0aac0ce805f03ee1d7435086b7214a050c0e28dcf0972151c829853b1b9a131c6ea41f78556065c0c280e50276067402f867906d201cc121824d0492284c0fb810522e5284e5098dc686d31b0c34782ab032e03940ce80d7019e017c324803d06d2414c20a89d5086a02ac7248e4b0512112c70e82c101890da601d80071bfa382c121824d06d1382e072819d01ae017c1a1822b058a161c71f85eb044507de155819700be01bc03980750486093412481f71bfa0da64f48e3083ef035c067864920a6105421a81f7015627a414490d9226d0d861558197030a039409d819d01ae033c02f8dc3010e0414852869b0d421a7c3be875d0ee219cc34786ab02de05c41b08e0f20a610544ea84351c1a384470583eb007a01d21b0c087033a187430885171c2a06f419b8e090d2a0d8420280c48557067406b80cf0c3a1844324901d036a06dc155919506d20cdc8ad8e091c2a376c8d491a71c0a4224146828f005a00c40c08419030a383c045914f07024674703919922c61d746bd86850135453e8d4915b0386273c35b914f0eba365c34290cf013635ea1b4d195036e407488e91af0cba46941b4465d8c22186c0448085011637746be8e212252414c4ea84c709de157c711855111910da68d7911d232a06dc0da901d033a017c1b48e1b1bba03948c580c50d1a45f43b880050cb9462e88e8ddd01ae1844324861b057e38a470c85eb0bce17e42d2855f1c4613bc70f8551098e33ac1b28c12a2fb465488e8ddd01ca06d470d91af033a032c067805f0c921a24346877d0ee219fc33986b10d3e01cc09e917d048603fc1bd8381030238640c282f1236a0a3c04d43698d0246540da819d00be0da40029153027a0b0c85f43698d0246bc8ca81b5033a035c06980cf00be19241b48181005a00bc07f8419027a1a6c350877d0eba19cc347871300e6031412182c3047638fc72385870b4a435c71e468180de039488591a31bbd0da603791b1231606d48d891b9030a46bc8ca8169155e067402f80c50d121a3434791b50efa1dc43ae86810d621a7c380829304ea050c6ef8e2b038a14b41b451b985860aec71551b1830a46bc8ca8169155e06dc0da901d033a035c02f86110c92186c8d891a3236a031416182771bc2391c2f585e70bf216942af8e4109de38f48dbc551098e304a8dad195036a40740ce805f0c3a1844344868d0d1e1df43b8875d0d621a7c09e8143020246cc8cc81c50a5a0cc45e951b39aee433c6c951a381ae039407491a31bd146c60c28169155e06d40ce805f01ba1a041478273018a1a243be867300e6090c1c4817e8d0303748d79195036a067406b80d300be026c34186810ee21dfc34f868b0286031425c84c7058638f472385a507bd46be88e9195036e06d40ce805f1c8a37b471380e501120b0c8d780c50d121a343be87710d621a7c1bf917ca35f44740db8e270112035c0678649235a397c82984191cae00bc1cc844b0302393c7328e6b030a00f41f389d50bce362c2fc8d91052638da8d6c0d7089e395c73591ab8b4a17aa8d3c2ab222a46540da8e0922b6067406b805f01120b0c062868d0ee21c448d38e0f1c2e17ac2c390d70b2a38328d4c0370072)) (q (ReplayFast.packedGroup 6 0x39642278e608e3f39140dd8db2838b17b415581f7223a29b48c7871f22fe06ec04a8037032e4664149919b1b9236cc0e281891b21466e3248a8d1bad466615581bb03ee44746e28e1b1b5e06241c08105139d463e02f803b04a601cc33b87710dbe0b5c8d082911c3545fe0fb911d05560674065805f0e3e06ec8bf8dab1bee37046bc8a3d1be60d2c892517f83ee034c30e861103aa097488ac33104711c7e0698e0104ba1c7a831c68901892a361c0834b15190d860fb91a50bda0aac0fb911d14da067402f86690002120c12b83608e3f18740ea823b0b56418c10d4669a30207da241d1b9057e386a1b0c0c50d121df436d838305b507de155819d01ae033c02f864906c2120c0dc871f0bce17b48bf81f71b86376c7048e15222a021c07286690716381c1c09087051e0a242fa8e050abe38448bec34b0aa23002334c2a70e3d07de38f8361019e017c32481f70cd237b4072918f054e38dc1c0918b039a074c8be518f8cd21c7c1b0824d054e38da8bec28d1c4d19a68bf80d70e3e17ac2c382ab033a033c02f8649231e19a46df80e5218a45f41468031039a1064848808b1b9d45f65368dc503a64242862c45108a64312334d18f22fe035c38f85eb0b0e179c0ce805f010e19a4570917d21221144229919aa2fb039c0748ddf0bf237a2570c0cf0c9207340e9917c8cd30394043918f03ee45fc06b871f0bce17b40ce805f054e466433480c507022b8416d519981ae17ac067864908a2114c8ca8381231607340e9828d225146562ca8e2ea31f035c38f85e7049a465415380e50bea19a42268e328cd30aac38f9197010e035c2f3919522fe067402f8669231d465e1538dc6a32b467c6ef518f81ae1c7c2f385ed0bd60a9c2ca85f51c5e38cc2a8918587d611fa34bc34b182907de8bf80d70e3e17ac2c3848303720d840fb819d00be0bfc6f086971c8a021c072918f212209348c2518f88a2114c71f90531c7945fe38f8483037245fc16282bd230b0a9c715517f8e3e120c0dc8e09057e0a9c703471f890606e438f90f19c2e0b14723471fa1c6120c0dc836105560674067805f0c92385c6eb8def1c8e39ac4f28087018a1a243be86730e3e38a414681d70d0a380a38fc2ab1bae021c0ce805f13ca0314345877f0d921aa406b80cb019e0d2c0e9827b051e1fbc0b781730026001428b8e6120a6105420c8e5908360e648788e511b1a0f9c4ea871f1ccd432e8658e5ea2f3180424a51738d0a35e2871c0e51bdd120e0fb8dbd03ee0aac6d383611b76033c06b864921c636bc1468031083236dc28b8dad03ae36ac124828922fe120c043819d00be17ac2f3858722e6424415e8db10bf20b846d48db90abe15445265091a12208a2871c1f706c236ec8bf8dad09060aac6d38087033a035c02f82c11b7a17ac2f3858721c608a4362873b0d2203148b9c0e701d236c42fc8db8a1c709341538db086c307dc0dd8dad06c209346d882a71b790d860fb81bb037a36cc6d4837f06c1120e0678649039a074c1468dae86c3017c0fb81bb037a36cc1558da71b5a36a40728087058a067406b80cf0c92438c36286bd0d821cec3be87710d221b6c37f80c506ce0d2c6d7828d051200c4147841905aa36dc6d88449230907de0ce805f03ee0d848bc8483058a093c8c7919501ba45cc84a8d770d82458c3b88ddd0dfe45828cac24f058a06741a15173a31e0d7c1c59172a323035c2f585e70b0e17b4828d0510459463e1558dbea3170af406b85eb0bce161c2f6822920a3414416d448383ee462c6f68361055636fc1278482a2fb0a346ee517983ee0aac8bc918b22fa36fa8c5c1bd1bc145f61b0824f03ee120c6f6476b8f021dac3074483820a0d840fb80d700be192c2418de70a2e45f415e82c11bbe37746f78aab22c6179c6bb85f905c237a42208421148945f602f819d21b64252241c19d01ae033c32490530832379401884c7051a05146ee86a10582120c819517986f60d840fb82ab22e636fa500c363140145ce04382c5033a032c02f90a50d421d7436186cd212a090c12682491bbe463c17890d983a60d2c147827a9497180417c49e98d3e42921b0c1f71bb50a9e06b915e83ef27a40fb82a706c206f470a82ab1b8603940ce80d700be429434d877d0d62072c2a88e110e42385a4f4c2a7027643621b0c0e5055606748a7836113d2371c6e090fb1b8a284e1608369849e0d0a1b0c19d229e039402f8105214a273c34d86a103121df43ae86730d861a141b483608d0b017c124803b00e50da6072819d06d235e487d824f1afa0b041a14369849e284a153c1f701ca0aac0ce805f054e453c1b48dc91c56041485289cf0d3606140c4877d038a36043398075144600ec6fb4369833a0a9c8a781f701ca033c02f8649058a0d0c12182490d0a0a245258105214a273c34f818503121dc41b486ff07160d9c1a58d7d144637ca525c2ab0196371c52582f48d0b0a9c0ce914f03ee0aac06b86851b8e0da417285e71bad1a160ce80e5058a0d0c12480d700be429434f877106d21bfc1c582e506ce179c1a58e0a854f04ec15581bf03ee03940ce805f1b86382408290a50d0a273c34f8d7b030a061c3b88d970dfe44c41538e05058645861a58366854f0a3c02f9163054e381c6f882bf04a600ec16a8073226f446436f46858556370c04381f701ca) (q (ReplayFast.packedGroup 6 0x381a8f3ce4f08ce06a4043805f018a1a343b887110d82479c8f591eda2b647a28f5c467228147a602f86491c1a387c7178091051a09340e68228a3cf071423385450972017c8b8839522b60f4a8f2ce230ab238928b8d14b22e1393e233915e8a27393c2898e6aa3c7067c6f651e1819a0be28efcde923bb024c8ec51db81e611128ecc45501f642ce8598418a3af000472351d580be385c72c8e391ca2093401e83e700ed309672d86490abe379c2a88c24a3a3017c12790329c9f071428991d10126414c23084150832395c20d838f0732393c1f391d31cca122e04984610832009424585e6a3a7112c07485e70bd617b42c3847d206a473a8e8c5130a2a397a8e6c44900be0e548e651cf80be47361f583cca39740cc35e865923771df42c386db2376178a876c28f21d9449602f8649008e0a3470a81d7058a449470051c981ce03746bf4a4f949e03128e3c72708f947160e9824d2121417e3f4905ea387024c20c8025091546d63248091051a008c8da51c19b0e0ad48dfc2931519122e049848b082946d6325864901220a2414680d903ae46d2554c185019a03440c381891b422aa46c351bd8bce46ee2f682daa167009406c42ef857619820fcc24f038a19241ba805f1cca03a417781f91cbd0bbe732808708920bbc71382c121650bbe732844907fa021c0b4864b0c92024414491271c6e458c16f8d8b0882065c210893883f3024c23080d90bce0bbc0fc448b89160362854c08702d2071432586491c4238fc72d8091008e0a241ba80e9051a383c0e6824f215238c48b182e505be065c22089410abe24f423a8938a36b03d415c51b18c9246b6048828d0062118420c51a3812603628b8c05f0c92388472d8091008e03a414683eb1c1e075c1628dfd224b0314124803b149f1a3488c8076947b179c8d58e2f0bf23952340ce6b098e36f2155cd8d13aa399a0fbce271afa388c28b89d51c41071634081f70556035c51e81c51b9a46ac8d14669869605d20e2c669038a06ec0de8a4f055607dc88e8a6d033a017c8928dbd1c8e04141a5917102e9449633481f70ce3447471441c5947a07dc06b8669038a00048c741c58cd207dc0e28a3d0ce2293c155911d14da067402f80c500021a2c3bf86c90d5229b40ce912502e638a41a58e46a24b06740658e290fdf37bc72387ef06960a3c0ba801104f537ee34980c49b0736ec28b8db6949f28f40fb819d01ae360c0de81bb0a3e46a452791ab1c8e0d2c6de8def00be4492527c1bb037a28f415581f7223a29b40ce805f1bca36d46fd8105149d46a688e8e1f235638a28c7d18f058638f48d58e46a31f447470d8e1f2356466a6fdcdb51c3e38f40828dfa9cc71dc432f4d9fa336391a338c0d71b3e279472b91ad0ce1367e2f391ab0bf2395c2268e549b0728f43348d799cd6145c4f04a3d8cd2000451e86691c8d28f651e8669234528f60fb911d0cd238a46c18d79055607dc88e8a6d231e067402f866923360314345877f0d921aa41a5816f0022041413d828f147a0fb41f58e631b72055c0818da29b070aac0fb911d14da463c0ce805f0cd2466c062868b0efe1b2435481c50196034c06781850a3e360c89791870696469c0ba8011020609ec6cf828f00aa02b28c3cddd030e36626c1c51f030a35e415581f7223a29b48c7819d00be19a48cd80c50d161dfc36486a9038a032c06791b10696461c0ba91a90022360c13d828f015a28f41f58d88a36306146bc82ab03ee4474536918f033a017c334919b018a1a243be8673038a388c6ee83eb031235f45118df3007601d28d7c05f027d46a60c48ddd1bb2074414a827a9b0707dc88e86692336463c0e282ab14da067406580d300b201446be91a71b05461e0fb835f01a6187430881d504b208e40a483309af307dc88e86691c5219a48d1834b055607dc88e8a6d231e067402f919b018a1a3c3ae8701038a032c130911d233618048c38366947b0aac0fb911d14da463c0ce805f0cd2466c062868f0eba1c04345877f0d521a243be8673038a032c8d4824304b201dc0028037007605bc6ec8a3d1af146a6178837b06cd469e02f80c50d1e1d74380868d0ee21c44345877f0d921a243be8673007a0f9c1c883cd00ee161c121823b039a09ec8c1d18306cd466602f801d006a46628d2c4c71b6d468e1558dd6a3370b0c714519980ee090c11d518f8cd20f0c0fb911d0556067402f8453089636446eb8e29000239ac73389d51c8e06ec6c6834b1bde36f40c49124a30312e48bfc105027d3016394872b0ee21c143888693079a03141c783950586106471044ed8aa213b250dd1190e5125fe0c4897e93d30b0c1a58013002a05d42038280838b07140fb91811c7107160fb9181038a37ba38fc29105a919c68298e5e86c3131c88941c5870607140fb80d70bce00041c583610e3e447424182ab14da067402f864b0c92391c6eb8e2922d22a345ff8c03056a095c5758671080a399c4ea8e608e3f035c2f38e47059a0b3c06b85e703ee4474324871f143638a4148825d1c051c7e06b85e7055607dc88e916886c307dc88e80d7038a179c000838b05560e0c3248c0522d2391a0e2c2ab03ee4474536819d01a6017c32585ed06c219a400086030716120c0e2828f05660ad40ea825d13aa08ec2cc8d91018a421c34683810ee237244f4871e9b23) (ReplayFast.packedGroup 6 0x157c82880c505860b148b88e151c0a376c8b18551088235ec2108caca0a31184225868b0d1a1dfc3b886a90e2209fc8e7902f8b0e45ba4bfc0d50a2718743088513065e054a289c1a901a2021c324802d01fe042c146817502e20d2c8c3427f835205b40438013072a05d41a5917082db0714289827f02da036c07280dd01d237846bb808d1bd211644bf470b8d62072a0b6c70b04fe475c8af816d0fbb07143ee416d84fe1c2c0b68e4da28238f2725c50509d5287626a85628e2f15042a2861d0c2219241bc856309ae0cca372c1c500be19241ba85e70bd60dec2f685870b2a4654706824d20a105b6385827f02da21dc8eb43cf80ea00241e5416d84fe475c8178e4d0a26071438585410e2e05b422783cf07ce397404984190732179c8e18e4a879f1c2c726902f0a2607142a284b904fe1c5c0e2805f0c92179c2f585ed0b0e17d47208e111c6646041ba824d079e0dec37247178bce17d470882bd1c6505b68178e4d0a26071438585450972150413f805f0c9205b41f68a1d06ea179c2f5837b0bda161c2fa91811c2238cc1e9824d0dcb1c5c16d87050dc946061c78395151e396a50ece410ab2390a0b6d02f1c9a144c0e2870b0a8a12e4043805f02da0314344868d0efa1dc4339871107960e3c0048395151e01dc718824d1c1d05b60cf816d1bbe19242f3913f0bea28741268e10a21305a4324819f22123784886c32706f140d62828562a05f0714289870b0a82151c2a284b904fe017c1f591d7128b112c2f385eb0bda161c4a24e4d8e1609fc605d15f23ad2a3e049841892ff1fa406c494587a240d423f470b84fe144c155c46723ad09fe13f80e501ce377c15591888d2b01ac06c46759bba458c6bb42c99b12458c71142ab84fe03a48f2851284ff144c34a834b04fe0ff422f82ab05920ebe43b89e08593024c289845f08320e648298e49071e105420d826f02d2192c3248e0d0592457c71783af221a025414982b51bca065c0c48944875f093401e805f07e201dc33a877f0e160eba164c3fd13c10aae164851304fe117c34a834b0586112c155887710eb024c22f8419073207142a08415069609bc1af864b0c92457c43a89d50ab2121c15a838b12fe303c6058a8f059e2fe2607c3ed07ce39324bfc169032e19247168d7f1bbe0f9c4bf48758586017c7088e331c96093401e83e700ee19cc3be86bd20650aae049851308be10641cc81c5082a021c0b486491ca240bc15583e71bde065c4bf42c98a26071413f845f0a82151c2a284b9012610641cc838f082a106c8298695058606a4043805f018a1a24346877d0ee219fc39387110592392401e83ff1c5e21d48868293013d21d61f8847a87ff024c20c8399004a105432591dd23b60362164c05f05920f2c1f683e71c9a1564725427f8d2a0d2c0d48513010e071402f827f088e15142a084b90a8e46041ff8e5300da43cc6db8105027e1a6c34f877d0ee21ac4355816f1bce072c0c483811b0e38c404691fa87ff144c34a827f2302071422385410696192422483ff080a303c43a887923e2399c24480d8a3e3179c2f584870b2a39528c0c3c3089e112c8f88d9084ff1a5416181a90a26021c0e2805f018a1a343b8869f04fe145472990f308c646046db517f838a48142a284b900be45fc904520b80be161c848824d2329482672c90f31b79481e0d480872271481623184671cb139761f683eb1cba156472d51858a8e11fa13fc513230a09fc900ce6123ff119c43b5185a30a1a5416180870352017c062868d0ee21b049008e0f1c62093481951858d2a0b0c04381a900be0314344877d0e4e144c0e2920504fe398423385e7229615042f68e5b0a8e461213fc06b0d2a0b0c04381a900be031434687710e221a2c3bf86c90d521a243be87270ce60d2c28981c50c9227a48ff83eb239a0b241e585870836100c21084b9233221e413f8545051e033423380b11b19481628992011c9e3982900c6950586021c0d4805f018a1a343b887110d161dfc36486a90d121df4393834b0a2627a490091fea4070fb47345201838a017c1f582c90796100c25c82810a8a074c2338e16a3ff071402f91e50a8a150425c83cb07a60fb42c385eb1cce156473451e588b2119c73342c980be0fac1e582c908f51a560d48513010e192434a809308be106401891e5051a122a6c7cd8f013d122e0e283fd2252112c714848b1c45479622f8093083200c4324828d038a117c2a08547012610641cc838f082a106c1fe805f225238748f283e70e1a1c443be87710e4e1a3423d80c51c46122c8cd51e5838a017c2a2854109720f2c1f683eb23c946068c08544a3fb0244344877d0ce6017c324828d03ae37c401d825300e547ee23185450a82036426a80fb0ac5439e22c85448d2b144c8f3835f038a187430886491c523984048804721ce364420290f3066e36f434a81051bde2e0c0b589cea1cf38a404880471c2e0d7c87881a9010e071402f80c50d121df43398e0b1c72093401b8e5921e6118c6de8545020a12e48894037838a00dc1f683eb1cd2399c22c85590a8100de048805f0c9201dc01b803b1b1a439c7014e0b8d121df43398e290122011c70b86851c15479e233887708ce393c8f791e723f345048fa51f7849a0d0a8fad1f31ca611248a58e54a3e7113c22591f1a296396a8f7c2bf058a))))) (q (q (q (ReplayFast.packedGroup 6 0x43642f585870bce17b488e852707d611ac0b6808700be19242af8c0523123772602c5512326237c60250d983f2071432490d906be0dd41bc910906f60c9c8b9800100be119c2328e571b6a37942a890a5139b27340e55173a1b245cc00051838796004c1ca81451b6d45ce1f590d903f207143248379064e0dd41bd835f2212017c23391731bda36ec08290a5139e1a6c0c281890efa362c3398a2300f6095470051738c3643640fc81c50c920de419386110786119c277846b0abe0d7c884911d02da021c02f9173230603148f182771a3e34042968cd8a3c7192460f8c150a5a30428c1c46121b207e40e2864906f20c9c1af910900be1a343b8869f230636dc08286baa3071a343b887110d161dfc38e86890efa19cc1f590d903f207143248379064e0dd406680d100d605b4043805f072a47341e584090b0e131c20d84210bc646646b982e5016145ce30d8611078613bc235855f1bba36bc2a884c719a543668c190d90352467c2318e3ca1b345cc8eb81f9223a45cc6cf808700be031486c918383f207148c191cf835244228c1d17323ae07e488e91731b3e021c02f80c50d1e1d74380868b0efe1b2435486890efa19cc1f580cd02da382c1a58175000a004403b827b0486460a8cfc1a9035639128b9c1f9216b165c8b750a980be01ea155c46b0aa2157c15547c782da19248b8834b0a5a307a155c649182a341c680827706ca386a13fc68d0ee21c44345877f0d5247348e7827f1c7d07e615581f90e2f111c1a0d15f000107e615581f906821c5c708872100011c5e0fc87c705550d060fc8649055607141ba816d08d61c5c2af87c71bb638542a888df20be0d023e3c649038a0dd41af816d23ae179c82f82eb049e1f1a709c05f049e01cc003822683f30aac00080d1038a0aac324837502da021c0b4805f08ce116c50e81f91c2237a4127902f1b2e0b041648e23012a0624144819705be24ea6cbd0b5018907e61558467143a116c2af846501a219240e2837502da07e472b8e0d1bca15441278c151a02293416f8289158a09d470f4a1d8356478a0fcc3eb08b60aac233855f0c22187432481c506ea0de4199837b02da017c0fc8e151bb615440e5814d0d6a334c3b884bb0cee384c03a81570072365a0fcc3eb08b6119c15587e900be28746f681f9049e062403d8d8b0ce6458c3be8e270d7a2aa61609032943b116c15584670abe118432481c506ea0d7c0b68087143a0b0481791731bce42a42a88aa9049e0b7c5265173872a473432481c506ea0dec0b680870e1a1c3c3be877f0ce61ac438e84090842467c87d916322e5467e6ee91778aa2072a50ec3eb00be0314344868d0efa1dc439387110d8228748e78015045d28762c385e3233e17b48c942ab8556287472091770e42475a8bbc2ab143a390422d91d6943b0aac0b681c50c3a18440d48a1d088e45dc2a0915f0a8e480c72c90f3066e46748bf869b1bde1df43855203838a0f0c6c89181a3ba399a8bbd177088e457a50ec1a90556021c02f8a1d23ca457c87880c50d1a1dc4388869f038a151425c854100be399c8bf85592406460250ec1a9010e017c50e915f21e2483c062521381f64832907d0f105561a2c3bf86c90d5206a40b680871cce382c07d834b0fdf1fbc0b94a1d85562874878920ea423396422b8e66a41f06a4043805f018a1a2c3bf871d0d921aa40b68e671c161154730834b13d248260b98c0b8a4a102250ec1a9055605b404381c500be118422d84651cb639947088e55072a0b14062868b0d1a1dfc3b886a90e2240bc86b83d31b72144e25c897e8557287428982ab181536163bf871c943b2874223844b0892457c4f04a1d8a2611ac0e28d850a8a15048af90f1143a4822906c09101b148260e285450972457c04381a900be031434687710e22482472c441581261052904c05f07d646026c2c51308ce43c46c283eb2409361623380870352017c062868b0efe1aa4344877d0ce605b46c2834b02ea001403a4d85810e06a402f8e0b0189144e2898d852196482460550cb889a112486552099b0a457c87880870352017c34b80c4a3e30f6c2c3822ea3b7093c8e1c05f018a1a243be867300ee001c84851878c92024414482e785ce03626c2c5131b0a38f423291d69b0b111c289816d010e017c0d48d8521e2031486cc68b0efe1b2435481a9010e278470589e90d161dfc38e86a90352111c06680d102da021c4f08e0b08120d2c20d841d084205cc7288d8d030a01540574d858352111c06880870c9211842328e531c1a0b1406286890d161df43bf867f0d521b2438e90d9081200244f48e1f22c60a246c2828f013d436616280cd01a2021c20d841d084239246c2916300aa387c86c80b08a27144c8af91d70a26457c878844b010e017c0d49187018942ce04990b2a3130d2c6045187a2be1a5e235855f02da19247358def1c16154434b518187960e3c1ca8a8f1cc1144e2898e451c1206ac8eb844b02da021c02f84611c7e0e548c0902f2399460638787110efe1dc438e868d0812031421082c120a336048b18e1a8a27112c043805f0352414487880c50d161dfc354918109721a0406a816d038a144a8c0c68d0ee21c44344877d0ce60fac22583cf80be0f3a8b8c05f0d161a343bf87710d521c4413f83caa0a311840d4844b08d605b4043805f0c96) (ReplayFast.packedGroup 6 0x467c7298e3d1c3e0314345877f0d521b2438e89e9081b107c2044107806e102c0e2840d020e06a40d3919f1c7a04268688db2820f00dc205840d1c9a00dc20581f902da021c02f8649057e0314345877f0d5211fc1a58c19183e05d40088109020e195c60b85690c5e162433bc76b0e99195e2ca920b1c1911fe0fc808700be00dc20582bf018a1a343b886c1081a45048f6440d83f2021c02f864901a2119c232919f1c1a38f4162824d018a1a343b886c1081a161c2f185ed15c60a3c14490331c3d1036706805f21c247a2205c1f905bb450c7174037806e000401b83ff006e475c01b82dd223a367c043805f018a1a2c3bf86c90d521a243be867303f211ac32586031c720fac714834b04fd0b760fc8037010e017c87882dd07fe031216ec3eb0d121df43398e3900be0b7470b4037806e0fac0fc816d10ee44fc51d8257049e381a16ec24d00f502be0b68649181100de05783ff03f200dc88e80af000211ac32586031c72367c1f5808700be0314344868b0efa1dfc33986a90d9238a413f834b23ad09fe0b6808700be19240ba8c1b000a004403b82cd04f502be01b81c50c92119c057919f221a3652057c46108ce00dc88e83eb078607e40b681c500be1844324861b015e0dd41bc837b064e13bc13f840b05760b7466c82771821102e1f581f9010e017c062868d0ee21c4434f918305ba102c3308dba8817102c8d242dd9c6e131c6d8427f8786389c7108daf072a431c26386a522ce0f2a057c46108ce00dc06680d501a20fac0fc816d010e017c16e91b9018a1a24345827f0efa1dfc2c386730e4e1aa42f191990bda11fc23e841b081a397c72284210696362c0b98185015d103634687710e220fac0b6805f0f8e38fc1ca897f07950b762308467006e44741f581f902da021c02f8e1b1c4e386415f8a3c806f0b7401b83ff8352475a01bc1f905ba0d0401b826f07d638e470b808700be0314345877f0d521a243be867302da05a41268077000a475c8b481748683088c87840378c9607e4068864908d60b747148289051a075c15c80310786021c02f80c50d121df43398e39068211a470b824d006d0d061e18417086a475216ec3eb03f2071402f864908ce0b7405f81ab233e385471b8375049a0dec1a091cb1c4d0d060688649051a0a240e6828f21350b7623381f9010e017c1a082dd1c2a38dc12682bd018a42c452742dd83f20b7413783ff22760b0470343ff85ba0714324834106ea0dec23081f9010e017c062868d0ee21b041ff840b23a2383a205c08700be031434687710e221a2c3bf871d0d121df439383eb02da0e548e6840d0796161c25c85e3225a17b413a847f0a8e478a1ffc0d11c0e093c86942dd8c9207141a0837506f6118406883eb03f2021c02f83ff051a0a240e681d7051e293c32b82bd1c1e37c401d825300ee19cc33b877d0ee21c3436f91cd05ba161c205465783f2021c02f8e071c6245b41ca803b049201dc339877d0e1a195c1e58017098e12ec0818db11c6a055c6cd4a4f81a219241f581c506ea0dec1ff8289051e118402f80c50d1a1dc438886c1149e44b45758587049a47347074a4f81a2381c8b6824921a50ffe02f8e191c0a0af412680c5238646ec344434188ce03441f5816d010e19241a08e45224a44221a0c46101a20fac0fc808700be19241ff8341051a075c6058e091c5637dc15e824d0076293a605c3eb03f205b4043805f23de28f6062868904fe45c43be85870e4e178c2f6847f12ff14b464c43ff88c2033406883eb03f2021c02f91b9018a1a2413f877d0b0e1c9c2f185ed08fe11f43e3841b1c1238fc7158421083a09345718d8121da38ea1a0c46103f205b404381c500be386470d82bf018a1a2c8b8877f0972131c354897f1b5d07e60e282c703f201ac1a084470cd20ffc8d48a3d23ae27940b681c50c9239ac1a58e5910e247ea1ffc669088e0f0c22783ff23ba1c846c843ff87fe396a334c447089611244f091ab07fe394a1a0c1f9038a473c1a0866903f2447403582c702da07147058a3d23ae38a43248c0a9c1748444a2c45b08ca39521a0c945068225140fc81c50c920de41938669223a05b470580009b0b03146c2868a9c170f0c04386110c36119c22d8c050abe13bc7118db923c604142638cd904ee444a4a2c94522be475c043805f03f24474334894522be367c062806b02da07143248e0b18170d2c43880d901f6399a602c46708b639924a2c66903f244740b6805f128a367c8eb808700be0314345877f0e3a1aa4066866903f201ac0b68e0b0696469c0ba81731ca2004c7339029181639824a2c08708c2116c72d8e411c460e54161834b018a1a2c3bf86a90e3a4822334c1f9038a473c33446978aa2237a334c66921b20d02334d0d903f2021c02f8669231e031434687710d3e1a5c43b917f1cd51a5e043805f21b207e4334918f018a1a5c86c915e8cd343640fc911d010e017c1f58c05128a367c06291d70d1a1dc4388868b0efe1aa40b68087038a017c735854509720f2c70580130cd125161f581f9223a25148c48e44928b0fac0e2805f0a8a150425c8547128946260b68649221346247134c0583f24474043805f180a367c0628697a3ae149c34b4c0587d643640fc911d02da021c02f85e70bda30148848de0a2e7108445651098a4e0aac2764c0583f2)) (q (ReplayFast.packedGroup 6 0x60c010810d147a00dc17f8dc922a62abc02f844708c2119c2328e3f1c8a287c71e4a43811e200c0c18021021a28f652180d885931c8433582c922bd19ae07280e91bd10b2601b846703f21194230844701a20b2416180890e42071402f8649018a1a343b8869f149e19ac6e88c05203a060c51e8db8949f00dc0e2805f0c92373480e81831b6a03fc09e466b806e071402f86490cd6373c72f901d030636dc51ec0ff0d7521b601b846703f2118422380d1038a19243358dcf1cbe19a680e81831b6e03fc1b042c98e4200dc0e28649059221b488e8e231b8a19a404788030306043451e8695148703cc0cd4a3d806e371480e8daf0c92023c0e28183021a366401c8aaf00be118423384650e1a389c43a8a1f880e27a61f584c700ea25fe1e58945985619ca390c45b0e4119d6047867490db457c164803701a21184233846510da21d438681f9058a2512164c0dd01d20b224a2c08b088e00dc02f80c50d1a1dc4388866b1ba23014817901d21ae36e243ac037038a19246e686751c3d21b601b81c50c92370c33a8e048e1b00dc0e286491b9e388433ad0d5030519ae01b8aaf080605b20fcc1ad036236ec80e8dd482db022c1f5805f00e203142c386890bc61df42f691c680e3017c045866b239900de0388037021303a406e80e501b607146f48d77011a1fa406c845b000101c601b80e701ca377c01b807101ca3782038c675069605b4084864900e1042608491d702da19d41a581f88ceb00dc07390dd006e0374072867485bb425c3874109838a0b7422d8721006e03a407381091c560d2c324816d01b64724046886d01b10b7601b80e901ba039c0b686491c663904164834b03f201c60388261143d01c601b816d0c9201c460441f98c3a1844324832f16f900de0fc87dd03f205b432482dd006e38e4386834b071637bc3e3c38117fd1c367238037a29600da372ca43020f0e1c32b403785ba041c223803702da071430e86110c92390443b834b0dca39548298e5b08a243fc19b8b7c8dcb041c2238877006e113c2298e5b10ea399232bd19d17190b760fc816d05ba0bbc71c448b87022e32177c61d0c22475c7148091008e0e2c6f78381065e2e3216ec10704fe386c16e912907fa11448f38e2685bb122c8f9427f888e46c48fc4109821238ca083c27f000209fc0838037038a19241bc82dd05760bbc8a580871c220c9c43b8db9128a3014205c105034e0d82177c10705ba0aec0e2827f0c920dd41bd8037010e017c12690330d8a1af439d877d0d221b6c06282db035617b460285e685bb09fc083803722960714324837506f6017c7118091008e2aac1468e11051e073412682bd213509fe16e91d70cae0b7401b82ef010e017c08381f904fe447424180c50d161dfc36486a902da19241a5887102ea05cc0088103030a09ec14782930522399c6d28d8d1c06015c205465785ba19c413f42dd806e0bbc043805f020e07e413f911d09060314345877f0d921aa432b86e505ba3902372c03702da021c324834b10e205d40b980110206061413d828f05260a448a58da31b1237fc43b8057019a02b232bd11d1c460b7622d887684ff0bbc083808700be0b7487880c50d121a2c3be877f0ce61aa413f91d71c2e0bbc043816d069605d4002805f049a01ca205c0f5015909fe16e82ef010e017c87880c5020e09fc8fe8e0484ff07e401b82dd1cce071413f91b51c5109fe16e82ef21e2041c32480d11c5209fc14642dd85ba0bbe0d4819f1bc10b7616e82ef03f246e4083816d010e017c32480c50d161dfc35486c9081638241a5887102ea05cc008818504f60a3c14982911af643f46f8440b8d1a1dc4360845b00be09348708587075f17d42f042ef83f200dc0b6861d0c221924720834b065e0e1c8ce8bfe85bb452c08380370c9238447118e41058a024414681a904ff0734205410783f2041c71c4109a36a3862083c1f9006e452c719403783f205b40e2861d0c22192401b84470186112c22490cb13c20ebc372810920a643cc71f810723cd0426225844913c2111c0b686491c7a394c04984192362122c1cc834b1c920fc46044107866e02be1a58b7c806f041c0008107015e44746cf808700be05b401b846b03f2192c30182dd23ae06a4062868b0efe1c7436486a90d121df4339827e815f02bc0838037038a396417781a9034e04248cf42ef820e475c08390f1010e017c06286890efa19cc01b82dd1cb201b40578e17049a0bbc03b83f507e239a4728839707b212e426c92071b790bbe003840a815f0b7408380af223a367c8eb81a9010e017c062868b0efe1c7436486a90d121df4339911d08d607e432581070c0600dc0b6827f82d219244f08e2922d227a4177827e815f041c01b8e5908c6467c08382dd21e202bc8eb447f8512386a057c10701a21924057828d039a385c205c08700be031434687710d82093411340af810e017c062868b0efe1c7436486a908d607e432581070c0600dc0b681690c922784714916913d202bc177cc1b08e6102216ec1f91c72041e01b81f9010e05a40e28649020e0de416e840b223a21dc193846708ca37e46da82ef1c3d102e0fc82dd08161b9415e91411c19102e043805f08ce11947068e57049a0af40d59127018a42c470f4107806e07e40b6808700be102c083911d10ee120c233846108ca) (q (ReplayFast.packedGroup 6 0x3fc164870d011601c4704911d0906475c05a816d035e47fc722416d80be1a7406240b5888e113c8d58e3c80e300dc01c82ff00e206846f04071859200e4715803705fe3724324808f038a060c0868d9d0e1a4284339877d0d361a2415e808b01fe017c062813f088e114425c85451c8900e6164803700e202d488e8483018200e40d1886d203a36fa01cc3fd13c2024c0e286490cd2060c386802f021a1064223845500be38a46d28e67011200e442e40c188c221da05ac07120a60b2401b81c500be05b405a80c103f2117c2a28a8f10da12e41c78399203a135c6e58dc71b9a370c607803d049a25fc03b416d859201c48f7810701260714324816d030600bc20c8a3d08aa399a0b6d1ef0cd2041e8298037038a017c23091b1151e00bc1cc8ad71b96371c6e68dc314da371401e83e701ce093403b86730efa1a2435e80c521c2112c2c383af1ba101c60388669203a293c0388107223a19a4324808f038a060c08680ff05921c3480e919b02da017c03782ef1ca636dc71080890d3a031422389e50d02397a34ec05f0d390bbe0388107223a19a4324808f038a060c08680ff005e0b24386901d233605b402f806f01160bbc06284471b22114473586818a8a13540af42ef9b7a1a343b8869f00d6017c72c813f097216641ee410780e219a480e886d059201c40b690f10cd21c3480e810714764332083c07121e20b240b68669011e40743868649038a060c01680ff020e00dc557868104de21d471c840505dd21d60458649011e07140c180ff0e1a407402f89e88d03192404781c5030603fc0178021203a21d20b6c071059205b488e8669203a1c3471c8a4f0cd2192404781c5030604348cd83c31b22017c3408a1f1c4236840448039018a1a243be867300ea0fac72e91e50a81287e8cd805f01160314344877d0d62071440181851bde0e040e146818cd2192404781c5030603fc80e83c31b22017c50f808b018a1a343b8869f1b7a1a0409f4a1f80be38846db8e5f0112131c888416d80e219a480e886d059201c487886690c92023c0e2818301fe00b4308901d0e1a0f0c30d81070cd601c4878866902da0f0c6c88c1082db022c73041078c920a3450f4071820e21dc0388107059205b480e870d23de17ac2ca91951c1a21b48fb8db482db00dc8a08dcc80e3041c43b810702da4074164861d0c220cdc0384a3b9c1e47dc6db486d835a068c6d4470d81ca039c6ef40718c92023c0e28183004200b480e83c30c22186c2f585e7227e0364146858701b617d4038866b8a8a392c2a04071a3de0f0c01b86110c3607e427780711c62383c6db8e5f049a131c504407180be022c22780711c4638448e28e3282db041c01b8dcf10ee0b2401b8dc7006e370c1268395006e2abc2f3913f0bea37441f591d3080628ea083c2c9006e071402f864901a2111c22d846708ca19ac0fc816d203a060c01680ff051a120c0838e531b6a022c35641078592192406881c502da060c016901d01aa041c2cb8ae2890746e42418e18820f192406881c5059205b40c1802d051a043407f901d006e119c0fc845b0cd6111c02f91ef0e1a022406286890efa19cc083866b1c22368c8508e32820f0b248f7803708ce07e422d866b0c9203440e2816d030600b4146901d01fe1c34044861d0c220cdc436810682db00dc23381f908b619ac2328447019a034402f8dc71b9e37446e682bf011605b4038841b083a10842c38dcb1aea0154058828f06fa44b2164c2c91816475a43ac05f1b7a38a470b8e59035a074c43a86a10eba1b0c8f84c118c92023c0e2818301fe407401b81f91b7a1a04871911298170b2460581c50cd2290e3248a429817304406a82c90cd2407432480d1038a060c016861d0c22302a60bcdaf139e3772608cc1123ca0b2460881c5230200dc0fc82c921e203440e286490cd240740c1802d01fe0a348718a1f888e017c50f870d888e034402f870d0116031485b912098230b2451e86689817098488a4a3d8c9203440e28183005a0a3407f901d147a293e0d68dbc947b466c074844700be38a450fc08913d3031434687710d3e21d602f813d1b791aee2a88dee8cd300dc6eb42c9806e071432487210cd60b246e48e41011e200c0c18021021a28f401b82ff1b92454c02f844708c2119c2328e3f1c8a38f41ca89e885930b248af43658c96023c04680931aea11048b98dce85930b24390866b006e071430886490c360344223846108ce11940fc86bb0cd237446028e5b203a060c0458db909de03fc2638cdf18220d9488946bb806e119c0fc8465088e0344390866b038a017c32488751b9a0224161901d030603146da80ff0d3919a601b846703f2118422380d10e4219ac0e286490d761c346e78e5f01120b0c33446bb949e447401b846703f2111c06a80d10e4219ac0e2805f0c92287c80e8183005a03fc5718587239a01c438982c30eba389c6d786a10d752b8e30e86110662090250fca4f223a00dc23381f9088e1c843358dc50586287a527c03708ce07e4230844701a21c8433581c50c92293c707870d1b9e397c16280890cd1293e01b846703f2111c06881c50c92293c0c1802d051a2b8c1618c09858a3812571c7210cd6287a527c03708ce07e422387210cd6370c1628a1fa05e01c2164c7210cd600dc0e2864905923724720808f1006) (ReplayFast.packedGroup 6 0xdc30e86110c96186c3908441020e119c23280971baa37346e78d551ba235d40fc8421066e369c27784c7175d025e01c810708ca119c32591630e4211043248091051a09bc01b86110c36025c6b08e3f1c8241447228e3d03f2108428b8db309de131c65341078c9202441468023230e179a04bc087012e1c8401c80910c920a24147828d22c643ec8728e4f23ea041c0fc82731c1e36dc7298e5b1b0e397c1628105098e038c88942739c9e184430e833722be0334872808722c61c843248091051a0734011801d05120a3c87d8273020a0d8428b90af0cad0d867328e571c02362c1ca80410842038c04f80171cc61a0a139c64b0882360c6dc8d7308422ec2083c037020e359a0fcc02d00461874308861b065e09cc0a94107806e356c6b48d591a9e0b14020842101c602be877809e807300e404b83ff1bad025e04b8dc91c9e07e204bce4f233d00e65368039020e375c1b280af012e475a0a2c2430101025e730861d0c220cdc03883c3059203dc1a58649106a20e45be8b83080a145c6de8407020a385c735920503a6151425c9207028a1a8434f875d0ee2198c36686ab002e09ec0b78035012e0a3c0c280ad1b1902be08391d7020e39841b281071bae18743088039066e02bc1d7845906c10ebe308861b0cd50d861a582c90c922df406680d50c9619245c1840316f60d8422040af815e019c2894365820e38a21b0c049068309ac04041078c3a184401c8337006e192c3908107038e373c6aa8dd100ce03dc1a0846501b2023420c83648683369c308861b1c9e37342778dd5098e14445db410780720ebc8a1861d0c220cdc0388a6d0c36393c27783411c7e38f472281071b650d06727915f0e420d2c22390e50cd2360c33081051ca6397c1a083608cd319245be4661888e145c6c18ded180a041407686ac815f18743088337006e19246b09031015d0ebe390861d0c220cdc01b864b1aba388403380f7075e119406c808d10be214420cc441080621221d7cdaf0c22186c7278e1f09de389c083c4c70a2e2eda01cc1070072375c20c83af0592475c6eb834b21e60f0c07b80690c9235e443880d888d311a473543af8592475c73086110c3216a407b80690a2615042a284d7075e158a289c6110c3216a407b8e6b0a2e0ebc234c55f08d2399a20cc0391cc200e45368069020e0b2420c90f308b201c48eb90e5088e03341a58e670a2a37bc07680c50d161dfc35486c90fdd106620c83c308ae39842af8e6b0a2e382c8eb84698c920d2c35d8c148833033430c86110b5211a41d7c26b0c0227642e042c9806e35ba01cc72100e20b246e88dbf01da00e48af42c9a2be1c84083807108ce119401c81c506820b246f680ed18090d0672d80ed1bcd0b261a5816d0abe184430d851723c609ce0ac84e4838b39040768de082db00dc6ab80ed1ad1041e71487211c4600dc6ae80f71b8a388403480711bba03b401c8e4f01b2157c71385170d2d01c603882c305823822038cc091c3500e623290e508ce111c3908a6d018a00e41c4844708ca4394062868d0ee21b0406680d100e2370c138824322c901c6223846521ca031434687710d82119c30e8611065e01c412190331c12383c70a85170cad01c6066916480731a3c3ae87390d161dfc35484471c3638846e28e231c4e377428b85510a2614d201bc039038a19241ba838d006e00e40e2864906ea0dec521810708ce000201bc039006e07143248379064e01c46fc91ff0cd100de01c80370fb9041e324808f038a060c07f8803030a40740388107139e06bc6f641079b5206946dd403780e200e401b81c50c3a18443248379066640746df81a51baa01ee727800080e300e4038810700f603040004107838a039407491df0e1901ee0388093038a192403d8183005e10642238461068205b203dc07100f600e401b8dc31b8e0af4083800080f7414c0498039006e071402f861d0c2219241bc91dd066640746e18dcd1ba2093c1f5807b0ce61df435e8271058204266e291b11bad01c601c8109007201c40e2864906f20c9c88e82c90c9209cc0e28039154a0de2139c649007207141ba8037155e19a46e282bb04ee09cc6e38721075e179c82f82e50fc50ebe6e88dbf1b4e1844324861b08ce11946ea84ef0abe46dc6e642c9807201c40e2864906ea0b241c68649011e07140c180ff1006061401c8379064e0dd41bd911d00d6017c5218c17019a111c0449045018a1a746d442c9807201c40e2864906f20c9c88e80371b9e19a45368da70592371c3308447089e46ac6e642c9838a00e4324837506f600dc02f87211b7e374422480c50d121a343be87710d621a7c0e581430a8e154438d407180721874308807105920bbe80e833322b90b2607280371b7d01c601c81c50c3a1844324807106f20b2480e8332859302ec01b8dcf1b860af41608dc71b8a375c87d916315561c846e08d75051e374401d86850842363a0b6c649011e07140c180ff005a200c0c2901d0072017c1ba828d06f6305c04480c50d121a343be87710d621a7c0e1813d1b5101c603887dd007101c601c8037038a017c30e86110c920de4199901d1b9e370c04580710e2e0312038c6890d1a1df43b886730d82384a01cc037038a192401c8dc9011e060c01780711c7e106423091d680e300dc01c82ff1b92192404781c50306)))) (q (q (ReplayFast.packedGroup 6 0xd9201cc0971b9e00e46e491ef1b8e0e2c6df82711bae03ac6e483811b86018c0e3861d0c220a042278449080a37346e8848b05120cdc8c890f28503022c14080eb0346018c062868f0eba1c041c08649210e0a3c8ac81c704ea0d9a138c039012e371c6df80eb1b920e040d1838b1b86018c6e7808b23de18743088dd5218a031434687710d820cbc8a3883d04e10a2601b8d5501f2091481c8dc0812f025c01c8e3f23ae38ac6f080eb033e0e2c70482bd00c6021c1c1824b0512391423382a7018a113c72642a788ce03ac15e86890efa1b6c8de4289810e1924228851715d622345ff8c5f051e09d423f428188ce17b42f3427b8c922ffc28b8e6a812f025c73080390a2a1b920fbc1890a2a262a0b7c063045d0516048864b0c92424c1444097812e1924048828d03ae0a24147803923de06a404381451c1e38c46fe8de700c609141c080eb04fe2baa0a2c039012e0244324828d03ae0734011801d028a032c06b85eb0bce05bc2f080371ab6355c885911f00c60e048c5416f8046007401b85e11abd051632580910c920a2414681d705720734011828f23de06a4043803704fe051423380d901e207dc6af4145871647bc0d48087028a07dc07880d908b611942af90e502de38446ed82a71c2905be04381a923de11a434687710d821a243be86db045e161c2f185ed02de37b470080eb048a46820fbc0371ab6355c885911f00c60e045754145806e19246af8ddf1c6e03c428b80d908b6157c719855118b230541b18d06812f00e404b8145006e359c06b85e70bd6032c069838b1bce198c0fb4145812e035c2f385ed0bd6161c06580d3007247bc0d480870c3a1844324838b0cd206ec19b865706c205141a5866b00920204121868104f6376c8818dad070246840308c030dc61014847427b869606a4043806303a6438436286c10e761dc434886cb050209ec202828f018a2b7c075818522ea36a2340d1ef0352381c6d8806321b64382335c0370c92357c6ab838116ed051606b85eb0b0e179c8f785f502890d8630e8611012e034c06580d70bd6179c33481bb066e17d41b0466980720e2c0e085130cc701242f0c5b30101025e01c861d0c22192404b8e311c420d2c197838706fa2dda200c64917fe301c72f852f0a562ff437a8c0083ef3884718864b0c92470204bc09708b600e48f781a9010e19241c581f71c0a381c6ed834b070203ac4348c0317fe101428b80c51c2a1a242a0877d0a8e1c2a0fbc0390716025c22d91ef0352021c03181f70a8215142a385590972100407a86630696074c334866b00921b943408deb06fa116c3248c0308062fec21c84871bc617845fc83e50b2a3792340c06700c6116c324838101d6300c201840517f6121c2f080810b0e090c848466b8ab200dc3248d571ad6442c1c08c0317fe100c2028bfb240e10e46a98d6317f243cc1f28d648cd300e404b806303ee47bc1c5845b0a8a15042a384010cc60d2c2ac8ddf1c6a1b941bf845b0c92300c2018bfb0872121c71685e117f20f948ca466388b615042ac8547071647bc3248e191bba38941c080eb0dca198c601840317f647ac21c8e1f1c3a0f945fc46638352021c30e861102d6072435b875d0d1e031420291f50dce43cc19b44018972018c0d480870c96192415a81970cd20d2c0e9866b0cc61a046bb829301c22a5c13d840508011a06340834b0cc6065c324838101d62a34601897d05261014897920702aa35ca340c0370c92355c8df8d4e8cd70d2c3248ddf1afe06241bf897c8cd306a40438e191afa37740c480e1070207244c8898b0d6e10143e946618d1e03120fbc06300720e2c8f781a9010e192428981f70696198437285171bda0e040758c03080a0314347875d0e024582330c16f1c6d07de04a846b03ee1b92289c64b0c920ad40cb85130696198433185171bda46fc6c546638c922ffc5498381052635da330c6491bbe35fc71b81890a2e260a289ce191afa377471381890702145c4c541c1806e19246ae8d5f1aae40c41a587c6812f025c702834b0072381c324838b1bb60e045ff85170a2638520b7c5170dc9025e01c809723de0e2c0e0816f0a27119c0b9c541206a15120b7c0f100c606a404383af0696074c234868b0efe1aa4364827b051e2b7c20c818502e605bc0828d8288d311a47198de91cca03ac8bd44698892031407790de883303c453e43af8abe38646ee8e271c460a9e1c085170aa231620e0c03907161874308864b0882065c0e084670a8215142b184d7066e0d820e0c64b056a19242af82a706960ebc28b8983181a30545ff8a93013207046bb42a78abe38646be8ddd1c4e388c21083810aa2310204bd1ef0352021c01b8d5b1ad235746af806301de1124062868f0eba1c040d480371aae0e048b040398072025c6eb82c7232d025e04b82a723ad025e15380971cc10ffe28b8468854f0a9c01c4145810e067406580d3006e35747118ddd1c0a012422480ed00c605146cb43618c9611040cb83ff06960d821ffce231bba35f4210818912d50ebe3248d8b1bda39940c4842113010d962af80370c9240c46b68d691aae154460a43618c922e0c5be840316f5025e308861d065e0e2428a86568073025c324803901220a3416480f7004600741a0427381f643da0fcc0fb020f116406c40978c9200e4048828d22c6) (ReplayFast.packedGroup 6 0x1df43534045806e356c6ae82c1012d00e601b861d0c22192c324803902d24074038838706620d3c0228d671c7e38c4033837d16ee02d488e8e2104ea02bc15a82b3009203c484f40b5808a379c02280711c62452470783870c3a184401c901d066236dc71f837d0c922ddc41d81ad00c20afc0b4834f01d602d47109089051e42ec13f8e60816b40cc13a90aa815f1924023ca8114fe0d8c5454045811600e40b4861d0c2240741988071070e011c0a28243008a0bfc6f08e2b00c206840578e09223a096c2418e1b1bee0a448eb80b5217502be1c1816905fe0684030808b069e192415e8b8d16ee101485d828f04ea422470d4045828a090c01c8071008e022c0b4861d0c224074198834f070e192c32b84050806011488e825b09060acc0c181c5015e37646ee837d05222a02057c1ad00c2120c0b4861d0c224074198834f070e02bc867817e838b19246ef83651c3105fe0d6806102fd060e045901d045e1002022c03900e205140238269008905fe32480eb07022bac0628b770d1a09d43b88d990d3e04f20a2c03900e2011c01c83af00ce05140658080829f192c8158440828b00e41d78067011e19244018183021a2a440cd40478c3a184480e8331070e023c01b8d611abe09c415f837d02fe280c023824b1ab501161c5901d05121874308833704e2022c1218169029e47bc32b8405080e100c20081ad008a032c0a28ddf1bb6376457090950d8a1cec3488667018a03848d98101038905160d691ef203a0a2405790cf081a03ac1c080c515d61a24147877d15be1ac40c281c2815f0d840a280af0702441c57540af9afe37d470c8295008202ba022d01d051247bc200808f0c92060c07f810d08d2376c6ec8d93039e0114113801712661b12234c649011e060c0868803030a06b48f7901d051210340758381158510361448e071b3637d40e787b30279100680e8da91b6236ac0d180eb07022bac1478291211236ba138c08b048605a40a7901d011e00dc30e86111ac2357c6a982bf00c206b41c5910b1aae05fc1c09089008e0a3c19b8aeb080a122a117c0651b6a09c46de417f8116407401b8d5f2216354c6ab8061035a0e040bf8d51020208bc0db8d6d08a21ab2117c037203a354c030808b100606140e186b50d6e1dc43ae869f0d1e04fc06284b9088e11442a28d6c82ff00dc6ae8d5f0c96433c0868d4f056a2b5c1498a9f036e14446b6413d820204f2038c07102fe097c117417f80e244740358039203a1874308864b07120cc40bf849704720adc117801d01e60202117c07103ef00dc85a8d6e838b011400b4071807200dc0fb8d611c7e09ac01b8d611bc2407430e8611066e023c324861b00e2458c146802d15ae06040db819b1c8a0e240ad8e430c8e1574274900f0a9e2f72038c08b1bc205a417f81a11c124074144807123ae1c8472081c50892031434687710d3e1b04117813c83ef00e40fb826b007207dc1d780f707ff019c04043af8096023c32487ea86cb0dfc5bb827515010aae026903a851301840318dac845f018c07f801115ae08bc06b915a83ef023c01b8d5b1ace355c16281a3012f35bc0458063006e19243908d6902da1124062868d0ee21b04817822f039a074c1468d5c807300e404b8dcf1bae09c46e6844f072a07dc6e382711b9a01946e4911d1b8a0b0c01b8d5514da36fc0d180eb07020a24121825b22aa2baa144d11d14da37246df81a304e237340328dc50586371c07580c50d1a1dc438886890efa1ac41c080371aaa01ac30e86110512075411c823b0662161c0e58159079a0f4c2798dd28513371c1388dcd00ca44746e28a6d1b820a442cb912c83ef025c01c90b51bad070653a8acb06762a7a0ccc06b0b2e08fa0b9c4670d29025e01c911d14da025c0b98e3f23ae452c05a8de1033e38ac075911d090609c471e8065018a1a2c3bf871d072a390443b84671c8a145c2064173812e0e2c01c911d02e638c46f38e2107020d2c900840082e700e404b838b038205cc0fb834b0332098c07c90b884f7075410e41f781f20e2c88e806b1c3237741c082891bba065c0fb8d7c82e700e404b838b0382098c01c80970716070488e82ab1c520d2c0cc827b00d6020406580cd02e509ee1d783ff069638dc6f6838104f50d8607580df1afd06663258649009601240cc804f225e110c4c1898708062602155c039012e0e2c0e0911d00d621dc06684670a260a2602482630101070688e81c123fe0b2204bc0970512475a04bc28900720b2404b82a720ba37ba153c601054d025e01c911d14da025c14482c901ee06a46cf806b0ce20a9c155836108c60d042cc801f07b50d866c880c500ca3962155c0f704be01ac345868f0efe1d74364870105560bc41478ca5039a074411d85e1009a380a155c1a906f64582153c0f704be0e2417c42899c9e025a140c2811bd2038c6bb428181da037c6c4409780724474536919f012e38fc722851723ae391422880371ac2378488e872104e239040e28e3d0556154403280c50d1e1d7439c8535098e12ec6d981591c85025e01c911d012e38841a58e61006e359c72f8de70c22192430d872104e2157c72d8c250aa230542978c1309ca056427740978072447404b83891c520d2c13d837f1bdd025e01c911d0e42025c07b825f07124592138c4652355025e01b8d5d0696)) (q (ReplayFast.packedGroup 6 0x28fc33f474b831e026a1b3c2bf07020d9a04fc0e1084a010c04f4749807a0f9c1e68747928a01d23a0c5f90e7f116c2f2473d8bba110a39dc26723191c7607b804f0e39076e31281db006615b41104739835a2ad239bc21b043a0c1418e473181c6010c215809e8b43021c03182c5035227722cdc59b0b4218921d1c3a307421892397c07b0cca089a395c66515691c8e24f84ae8e3b09ac1ff471b839e1a1413c82268e3311941ed471786020c6a388c0fb14951c3622686888d9b01a4366470b80320ffa383c2c103a6022485347058bee0bd2381c601092517fe2ff864c8e030ab432646fd86ee0c241ae46ef837a07e2373c1bd20851b961c883ca8dc71754326410b8216054a36ed1050d651b6602683fe8daf119c2f446cb872e0f62345c4630d95048604d81210d161a0a369ca1b08f51b360dc80d88d9713841ef46c98b0e17a21a6c2fd069917ee2fd864c8d8b00c41e046c187ea42a235ec4c7027d1aee88c80768d6f0e441e646678e4e11ea234c66708d11ab607883fe8d53446485446a781ea10e4058439d873a0e6c31246a193b619ec03943358496089a196c32d0c2e0cd234fc06321211a760318d968cb3019432c469b8342288232ec5270cb91a6622890d6827b068409e434180da0d02139c06d04e51a5e0d091ae8d2706848a74037806e40c203bc05f00ed01ce02f807280f3017c03c407580be01d2113c063044d027e042809e84fb022413e4171810e05c20bac08702e90f3603283cc8137021404d43cb80ca0f2a1e9c06507a50f4603283d08457018c115422980c608a2116c063045904fe030813e828301840a0414380c2050a204c08b08110276042809c8d231de43a7468f8ef21d1a346c7810da5005e3b880168d171dc434c46898efa418a340c7070df919c638386d88cd71d0439f46698e821cda333c7410e5d198e3b387588cbf1d9c3a8465b8ece1c6232bc7670e91183e3c287528bc31e143a545138e0a1cf224bc7050e61122e382872a88ff1d7435b44178efe105a234c76f0c1d10663b6860e802f197c00b44178cb6005a0a7c0e500be053a209c0631551103608280612145085e0368216880f03e481640b3811a02ca058c08d016108e60358238880b024c20944018126105a120c06b048108f6035823c847701ac11d423f80d608fa146c09105190a1e04882868517024414543598c920d621edc06d07b5054e0348152815b0234056435b8c920d6a1abc64906ad0f86047901882fb023c0be417b811e05ea0c0c08f03010f7603683dc87bf01b41ef43d980da0f62020c3fd00810ebe01b911686cb0e7c823436181f240e21a7c06b20250bfe01b8d6c85df00dc6b44289806e359a140c0371ac909fe01b8d6284ef00dc6af4271806e3572117c0371ab5088e01b8d56838f00dc6a941c5806e353a0c1c0371aa905fe01b8d6082d71764326414fa1f201ca062c7670dad02d62ee82b2815f0afc075838105a9020636e86c880f706a403190a480e301b41f040458e761c0a020c0390c3a1844177803900e21d944ef864906f2011455580cf0dde0074045819d037206f487d9163051e0d0401b80411aa501160388045179a01140e380390c9201c41bc81b9051206f40ce80370c2240c46c185171c2a389c16090a517061a840b5875d12ea1b0c0ca812d2066056c57e8647067a2fba022c03900e219241bc80cf033a0114135803900e219241bc80cf033a011403d804913be1d94040407b807219240388379058e01ec8cb8dd680f700e4038864906f2033c0ce804504d601c401c819700f619241bc80cf033a06e402281bd01ae0dcc3b280b504461c842f3855f05ca02bc4c18275129902be308861b225e0314057815b09d102d605a8ddc818b37b40c48d8a815f478c13a8acd158a025e2968ab880f700e43248379037a192c20185171bda39ac6c58721031211044b54071807218743088649066606e41ba809700e2024487d916315561bbc0cb82df003a05540a7912f02b2191c03d80af038d01ee30e831b00f6100c4ac89a7067a24e203dc95b12760cf44dd4071812e184430e833300f601c40e3819702aa44bc057c515136d01ee01c86110c3a0ccc3f48419007206e407b80490c9242bc1ba4071807201ec0cb80970c221874199864b00e236fc6ea8dd71aea1c842208dd10abe154421080c5133d01c601c8197012e1924308861d066606e41ba80af00e205fc6f64071832e01c40bfc5170f3203160aa912e80e303447138e6b00e2362a057c039143a025c07b86110c3a0ccc0dc87e90116036422380af1bb637b46ee8d7700c60b0428b82230e4211941408de91bca031421083950d2610240a2c7050e4502be01c8a1d012e184430e833303721fa4057826b0072184430e833303721fa404b80f701b2065c0458649016a088c3908465050243940aa912f130609dc82240b59c0a35f40c4893b048e40e46f940af81ee287404585171c2a389c6c580630582062406f9044812f192401c86110c3a0ccc0dc83750fd200dc6aa8d571ab6025c04890fb22c62aac6ac81971a9e0b7c17182470312036449d903108ce35ba04bc0390c92184430e833303720dd401b8d5d1aaa355c0cf8045011a03446b781971a9e01c62f3818905ca1e5c3c74041806e35546ab90311ab2353c08280410312037c04d81710cfe) (q (ReplayFast.packedGroup 6 0x35d602a80ac9abf007c1ec4b57839e357a50dc5590a79037e5ab86cf1435026e06f809a830f063c0c38ec689cf01a403684e701aa034c2a04d73835e1af26b7c18f01be02726b6c61f096935ae29380d501a601b40348067004a008430d8611038e2a3c56b84ef098e00dc4604d69839e089a6b3c6230c2e13ba6b2c0e7049a0af434491130ce600140394d63858243d238dc2490e35079631f81e49ac3175c3264d5f848a307a6adc0671ab609da6aec1a10395356e06a806b00ce0094547804180820a226acc71321d24134875800b027d355e30f861309d5354e2e385c50ad616126a8c5650aed200e24f880299b318a4327489d858a239242dc1a7227121063a287c583e615fa3a7c015000e1d3a3dcc50d0f711f06034806702b91ee63e087b900da019c6a88e951ff60fac83a88408f8301b4034885b113a1f246a884e70f8a13cc3e0489d9aa2191c034806d09ce035431a86390b7a17a466c884a90b71ee4036806b00d23544273889d1aae3ec442d8f36913b01a403684e700ce093c7498d5307d222723a4c3910e91355e036806b00ce0fa41fa8e7e866f0d7c19b4d5580da01a424f84ea9aa701b403480671d2a39cc25f8e928f731434036806900ce354427387b91d2a39cc74984bf20ea212a3dcc50d0f72191a66cc06d00d2402c7ff84bf1ebd216e25f889c8f7314346a886350c72354c3dc85bd19b2216a6a9c0d5019201ac12782571f6645e47d64d5181aa034c42f85429a9f05bc332813e99b3161c06a80c9092a17a480448698bb6084c434831a88d318cc23484c8994b007411c43cf8cf21c4c1f583ce86cf068c1b34c25850a050a60fc2bd0d3d196632c82289833187c31181e6982f0a34184835898270e441f283ca8d771aec3944c11803e00940158031202e12ca607d04907b5303606685ea9587068c1bf8ac29817077c11c4c098a2e05d2603c3a70c493016160816e980707741434c0186762d025ffc06b047600a406c4bfd8eea1d142bb4bfb8c9219325fcc49f0c7e18925bec4a107812dee2b38576911b159c44685ca96ef0c1c094831e95d715a42e54ae38bba02ac15a4ae1858e17c256fc5db0c992abe34787629557023404885db04260ada554c72d09952a964768a4f0a3e1ea2486c9070a3623b2210c4211d7a107475b4421884210947a648f3921a237c29688f2921b14a4297890c953f143c32345038a06217a549d01b0ca1292e2ea8a928ddb195c37642e5811a02441728a4a952f13f43f44a938126023424384409523159c2bc458f8b1e1892546c7a90a3e23b2525c5d70569219e33186f8907b219c1b1883c831302340478189149529fe78d818b1ded06260c48f0f03163b32525ca4b1ec529f628f879a94eb1254220485190a2293c28f8794949f0234047819683270234047819294973c340c78ec28313061c0c48ea49487062c7684a3d83ba08ea51dc5d30c9928860ea82590475287e02a80b083cb053424f84af09d213ac231853e83c7078c0f28624943b18940f2835c9437022415d854a93d3075412e823a93cb022c228868880a301444ef49e193c215342aa8f8e93c33fcc2a88f8c93bf03cc15180b093bb18bc32849d988ca0f7a3c1c7830ee515f62b3857c939f108420e8ea6932317c44c3c66d0ef51d1e3a383ca9303145c204497f8202041474c497d82322b3a4a2c05b006524e62b8863d0c4924ce06685e681030aec16a808116ad02ce2c285d90bb602ca13ec2bb03a20a4413e4923819a248611d891f803a0ffa48ec1b30226054a487c4d511fb118c1ef473588ba1cd2472c1a1217e050a1b8c1b506aa0dc245ac5cd11470d7c137835690eb0dac1848356907302ac0cd46ef871a1bbc2b147f78aca15e23e7c58b0f6717843a147978a1e15723b8c12d06391c9639288e50ee2146c47e47718f2e14244904735873e0f6a392c7250e6a1fda3acc5630aba0e3437783888e4b1dc4392890f0bb61f3c32647259146022c04289230c9a17742eb88b5123e24741d687248e6b1dc43d9890f010a0224257862310721cd406288750eb20a72491c7710f9f186c25747b38f2e24840458085011216dc2dd891f0f9e0b3414d86d10c1e1eca468c4af0c2a191a3b8c7710772243c1d5891d0ace1744446c57710ef1a3c3ab4875810a022414e81e906351dc63b888b48e4b11cc216c5d10e4a10b2438c431091d21b607a80b090d318842c2485f8c6e191a42ec30306b9212632085be9073248c043808b0932127c47288d1104714bc28c47978f2e1dd43aa8822906b0d8c1a84823811602243d94803877212d23f7c14d0fd718fc2774797924618a445186450f2e13c427b88d10fd3127c25847e38c5219123eec301063d1f4e30786d08f2f1e5c47247c7877216123cbc51f0f2d1ece2e7891c8e4b183c39247a1875612ba3ccc63f029a14042744797825e1e823c7c2eb07191e1609a84b48f0315bc2b680328eff04dc18f477d859e0a6a3bcc0c50df11dc628e88e48edf0b941c6476d86060d5a3b3c2e50c050d4e17e83528ba3022c04485d08ecb04dc190475d8de61d5a2e8c5670ba11d660f988228e2b0d548ab46dd80c61c5487489db21d6003411446778cee162a04dc1c30dba026a3a9c415221e2a3a3a8d1050e1d037607480dd01ce3bba3a7c3cd128a01da3a5c03f00c2037c3a5813d0cff) (ReplayFast.packedGroup 6 0x27ce19f89f29ccb0a1c1ae4e39968e146c5a94cc5998a257428f8b44998b146c291895a92933994714841508aa157c714840107320e9473489489973331428d8521197125267148767082a11542308e43080200c414383a7005e035c82983fd02fa38241ae86171c72252272bc33d141d25264d08e57129139a609784b49ccb38a420a894b1c52398e19d8c40998b331428e8d069883398c620851d18b1398e28d8521187d30ce6198e6189f215e472fd0270c8939764c5851b13192fe61848bf89cb708dc2d44e578a3e148c5e346fd880200c420a8287005e035c37e4e298baa2fea4d1c3ab09691d5e318856715d60f1c3ab86910b1125264a48521129e38a44e0494993462524714c1f31c511d6628587589c5338a457547a58a461e9272acad503da297a729c13100653946285855a9c9f0eac08f84b49c97392c4d38521138d392e29285231985268672585210a462682726ce4d188214944c64e4d8a42148c4c44e4b997614944df49a99352331429289c89353148429189a89c933924595852512b93926290852312b1391e57587af13b939162978e409c0b192418486390c4936c66d882868ecf174c20a840108aa11843b38e049c87175c3b34e4195d61ebc6dd4a8983e62a2271fc5d717f538f62e98bfa9c7707cc0f889d69c7316a42d982389c6f146c4db4db18ade36c2716c4551c59381e1b582351c0d294e630833914a538d619f89f49c670cec6364e31867e27fa717c031050d38b624384149c570cec51746fd82fa1bf41ad4e298eae1a3c3fb4e25861221d41b586391c47300c1974e1f8a5a193a43bc8771521387619d89789c371dec32f85889b6715a46d94e1985d60e1a70bc63d0665385643a836b1c1d384e31f814d09d13846243855e9c1f300c214498f8676263a603c3a5180d383619d8aa09c0b00c400f8e049c1703ec17847b18f621942704c30906d60d62703c63d085138161d383990b0a16e410c46ed8dda0c62516c33d145937ce19d8df29c0708241594c578c5a315a518c33b1461380619c8a46988b0cec6224a27867a289a6ffc33f13e137de6fb86509bfb11542024df993ba37de1af838698870cec6214df58c920c2449c4df38672297237ec17d0df9250e19c89429be303345474ded8126405c25784b1073237ae09380328ebb1d745754a15867a28526f4ca8f08aa11126f3cdd717c531ee06b837694c7298c63d4de58a5a33523c2c3bb0f0937863ab868f16f5377e28684ae9b93035c6e44ddd98fe0ce45334a2b867a28aa6edc33b067a28da6ecc33b18c5375e19d8b909bab0cec62d4dd3804a03545474dd18c6e13926e7c46b0abd3736123858a9b9718443264dc9851a00c45474dc78676317a6e2c1b3022605f26e1c4610bcd370628d8b4e9b7f0f942c44dbd88ee17ba6dcc52f1b7136ee317864e9b730f1c7ff4db7867228626dac4a70c49298e19c833b14c536566ca81649b670f1c2c44db183ae16126a5c7e30c8a18b45a14c4f8676313a639cd4b18e5314e19d8c529b5b0ef46d5c2150b09352e19d8d4a9b530cfc4fe4da79a7231a619d8c689b4b0cec63248e580c223926cdc5cf0ebb1d7483f4a31867a28c26cbc3ff02b936260ee828c9adf1bcc3224d6b94ca19426adc629160530261f38d9a94db18bc2c443cf81d20f3a0f2c50103c922ce075909c8e5f0b14397482b8356302239dc0fb0e75208e24d88228cbb04ec32e469980ca1a62413c25b1b2d207e02d8d88872711241c9481d836e35e23fac1b702f90d0601f8d6e827b018409e418181ee0d02084c0870116373c044810881a719240c0802f0fea035c54781b50071008e3248023051a00840698ad714da01a403381c7030604140368281004a03545478289089e356c035822f057a35ac17f85450972069c8859112902b06dc6bf46ad80921ab21f0c1b707c1204628d8521115510b62e985d50bda10b4459480d80a608821a9c08701120d4a3efc2c7071519c60f9829c885b10b404280890fce07cc45b829d0fa61742216c5d70bba22e2214c309065d0eb64088671105610a40458085103a20542398da5101a0b3c3ef85db103e209c1d6842c9b4b10a4418c2c7071920766d2881d102219c441585d9103e209c2e885670eae1d54379868f0ec215dc1d588310bde0fbc3f1882d0a1223426d2c8110ce220ac23b8521102a176440f88270ba2368e3aa8da18ec217ba338c8270ba6207c2e887570d1e159c2ea8da1102910a60428089085220ac2eb85d30fbe209c40f85d10eb619c414d44298116022441385cf0eaa1d843ad86710eae1a3c413808501120a6c3ef85db0bba207c40a8567085215da6d0c577075a2042214c4290be5367e3b085f09b3b075411e474f8e9e08aa6cdc391007a093c03c8673185642641e680c304591a86350822c850b0a1403a4d998c460cca6cbc04d2159096612c866e9b2b042c0b34d9388c2179232cc74f0cb136460e78247044d363e2338c05837a150253fc1d31809290e53f8f6a830f061c5218f649a9b18cc31686311a9936361ae82a120ad362e31f84e106652b1e26d8ac69b13099c150858303ae08726c3c625073a360e2b98032928f18a44a3864e87270e4c20e84089b03165438c4d7f82362b3a6bdc0e500e535e622f85409aef024c034832b064a077c31283a700651f3e2b287cf0fed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261c83f4aed93d60cfc5764de98ade07fc2c24dd38c12371e19d833d14050e9e06783a694eb023404980c701a229d26dcc06700d205926d8c195123a05826cdc06900ce058a6c3c08f0052399269bc6290c562faa698c12f1a13143468484b09a3313d458d4d15969e13d459b4c698ad2173214ed07105392d0e66b8b510a522d0a14ecc69053a252a66bc52d0a562cda58ec51b1639252e658894a963338c458c4cb18a42146c5944ca9956600cc0bcc1791cc9325628d8aca98c7318c7f485551f11318e2a7854d1f092fe67c38fe70aa23faa559c30f062200ca50bc19b01e2057a46dc47720291bc6290851b1761182650b8339173113fe6f48442884718b45dc429d853a41ac29d429d884618241dc829d0de238f4247851b0a4213fa454d06b19b913fe1df83b70772192465b8cb5115222b464184ff08ee329c29684f3201240142f184a90ad618d46318d288c13236c378829d1c7a31a43048ab30a5a18c4327878b0cda14842f7847719052ace661860d0a42329a46dc51b05391bc614e8c690a36236c290894709ea1bc246dc52d0a421bc68358ca68c13148465a45818c524162213c12f03350a7614e842398d232e218bc63d0de10a763248bf90c12160414e8cbd1a090a7618b8e3d158a340c14e833b188232b45e38e0910ea09bc60184290c2a18f425784b50bc633fc27881911b36109c2118ef888530dac214429d91b6237c2ec905b088611ac04a80a915661f1c0f485ef0ec21a3414f829d059e09bc62c8875178d2ace30f856f0ada37ac25a46098c1219242c0c5810c9913fe1df83b70c92127c64a84ff0fd2049c559863700660c3c3124ab38ade15ac60746098c1238f46348cb10a3a330c3068ca90a5e2acc6208e2517652ace65486310c9e1e2c3368ab313bf0b3c2f846098c120ee41df8e630a3a2ecc43a836b025e066c4ef8384996314746604609862e32c43048db90dd518262ec8443011a02a419e8609141a214c09784b50c3e405c0ff87c6996331a47314bf997f23402631c3110c492fe66348bf88c1b127c27f84ae88672f7419d8b8e862f024c18b845f103a15041d3c1bd20c10c5e1898dd3062e31a42008031003e14346f64317874e0c5c28d81c10c1a2a121d3c31720a610cc1fe83a7192a31a42d68cb90a3614846538ec319610e9e1d38433062e318c66b851b17a5335e28d906b17a22edc636c52d09ea251a631c60d18da34c41af8dc30b5a0ff428d8cd718c6348c68c82cf15d61d546cf4cd78a36414c2d68c9507fa391c66b8c5d1a2a14b41678fd90b760bca636c60d0c92371a18bc433074e0c5c30686490c9a1764375cbc70a3a2eca306c8750c1a38bc200460d87721764304cdb110e90c5e3248317158a05ac28e8ab2862f414c32483fd1b0e371c64a86eb0c120c5c30685bb1ca918363068bc6862f18248298c9507fa34c41af8dc3062e16b47078e4719fe338c297812f1e591ec61848eb68dd731646368c4d0a5e16b47208c668c13182409783fd178e2f7c28e8bb3100618362d68bb91c8a2f5a304c3090c7234dc75b83fd06be381437583190c1a18243d88e0f99720ee465ec50d1979381609786d49a6f0ff42d68d369ba3172c30286509a6f047c1678195033605a404a829f0da21ccc3078aeb19fe34dc411906b19c51b5616786d522a20a7a6e3c64d0bb2398c6614d879a0614746348cc09a770dac43a863f1c1d34c618486391d6d34a63248033061e361a672c4770c5e32ce2969058908319045688d291a7607cc6d38bd906d621d4601832d0852053431e8ce51a6215943fb87430cae406c2f0877b1b7629b425d907e8eaf0dac1c44433886632cc5fc8d00886710cc3ab88411b8e12bc28d850d1a39371e30a851b21063472420cd01108239a43ab8d391a1318548414cbf8732100264ac49f1ba12fe628e8cbe9083147c4e147578eae34245fc83ab0a362b246858d1f192a13e442087e297f31d5c5fc851b198e2f346dcc87506d604bc60184b50c2a10a2684c757196631a62ec8bfa8eaf31a43ab8d09086710cc5fd4d099a122a3c1d284b5095e2f6443a836b02ae300c1964d0981ae342425a8bd91c120494097817c9a1318543118bd910ea0dac7114757880200c414387568eef13c4259475790ea2f621d3ce510eae0e9c37ec77716950e9e7148401074e0e943ab86fd196634e47028bd88dfb38a420a846108aa1bf4721875718d21d5c65946fd9c521d5c2008031050e1bf443a8cb317b11bf671486fd08020e641d28e689967148428d8cb2998f148c71b4cbd825e12da5fcc51b1b8d25864b08525166121064208774929319245fc475792921d5c2848e2d0ab51d5e4a48e29082a10041d284610b6e0e9c82985b11c0a37441fe8cc719723b1c65e851d19fe334c3ab8c92998f2f946dc8de51c82342428e8cc69b73326c6708d271b7233f2763c5210a36329c6418757196137962958de4995f148428d8cae997b32a465e87571909374627f8dd09d8714b47204949929239467168e50929325247148cc39d86147428d8cc29d8734142908cb69d7b183418c4eb79c1e0d5a74ac63d0ae61892749cd0f0a3634b273fc52f0a5633a2739cb2b1a0a147c4e34b2b8a36148c4dd494b965614745a249499c5210544a589491c5210041d283991cd2392272dc61f0c2a396a735c51b1691) (ReplayFast.packedGroup 6 0x298e0a6832c946f188c1974a2d86c635ac1a84a1d9a6e19124ffc37d06fe3de2088c3631709043e08781110c4927de58c8b7493c706dc0cb47b193fe36dc51b46d5867a28ca306cdf3145a31aa304cb5b13ee0cfc58745118c5633da244c1f10c122c020f8cdc715d905e60bc84f103e1103e19d8a70874f121c2b1433788821d4c2078abc82f319240bc864d066e177c543826f0c92158c2ff838c866f2a1c0f8c64904de19342b1855d086e1ec4257849f091105e60bc8623150e41a20bcca8702f218341d3826f1c52192454b849f0c7e04d471784ae82f305e4543860d0a2204bc3f484b1096e18541d5892d0eea1dcc3a28b7b0aee15fc3e28abf0daa15940f88ae515ba278c11a8336925b1f8c322833b18ad23a6314862d19f11ff648e81948a232a1c0bc90710a222dac58a8a7916de0b3c43a45118ace04bc3f484b71a960eac5fe4179a0d605e454383a6890b2cc428e8b4a874f09bc2ae85630f62076e242854482f32a1c838826f0c920e9c30683091b0e05e42888a97093e18fc09a84af143a35541ce8d2902ee076c2f1892d1f561ff4474492d853a158a288c5110bbe2fea288c60d0612361c1d38a8704de04bc25884b7032a066c28884a1077610e40bb8ca90ac2151456384671cb616fa244c4890ab91836543906b1b050e9e5438ab7150e41d413786490c9a177c54383a70c1a10dc2b143a784de19243268a870bbe0e9c2ae8177091124963178cf491d32d3c28e8b34912f032c1bb47fd950a07cc28e8aca8a2324c449688e9124a225c28887fc9083298c5b643a784de19246e883a710812ade30b8646950f142c1374a85956e07cc59a4991872e0f72483c5670b9523b623090b2866f18c419b48b59582228e43a87df86be1f7a43bcf0f063521d64c887e29083065c326843b0abd20663a28da08a230b3c28885f08dab1b5462f47b182ee0e9a3d7c8310be1144645a851111451b5656486d503d207cc18f8b4a891315142408562885303342a243118a1e158a14ec48909020362137c26f053a0c44214829d04de34c41888d2d0ee22d4c19d8c650eae2f52214c30917a90c46214826f053a146c5e48d3b04de0a7428d831119aa344427a8de5128d10a6188826f053a10a4188826f053a146c62d8771067638e2214c3090606108e6eb8af8862309bc698829d1d2509be137830908522f641378623062213c4834431188460c44214826f06122a1c0f98d6f17bd108e188842904de0c0c68f8b5c862334c4214826f0c46240c4838311061e108c661442984de10a418486ed8a362f32214d06b085115f60f986ed0af910a6214826f06121ebc3d8851b15722b3427a8a848f63146c78d88188f5f09bc18184291a62146c66b47858a363b32214cd3104de188c188830f0a36330c47688e908471e1401983b31cd109be65887b104de34c469c829d108109be8358ce90ace1ec468e8cb1084621d41378c030852189c43b8abb158a2b5429787af0c9d21de68e8ce919621ec4211887504de07cc2b388770b99108e54381f308462a4c2788d83825e36c268eccb10f6234c46d3906b19d232c43d88e0d19d232c468e81f3067630c46b7c629152534766748cb10f6238ca674d06b19d134562b88d8299d334c43d88d05196233a45698bdd1a8239fc31881f31ca2194c6dd835f1dee34d2658ccb10f621dc468e87b10ee232c468a8d1fa0d62d1459c852f128d34768358d1689973a5401943378e5a406c24d852f0996194c09d83369a2f2ce427b8b1e9a2b1ec43b88b5c9a270ecc25a4cb18f6234c43b88b5a9867016c1e0803104391ec628d87b0915304ec19647b1a0d61ec240cc56703e639845d047b18f6222a43b88d3119ae206461984f109ea04bc2588bb70c2a3852619ca8510ea300c214863d19622b2468981f30aca41fc8138578950b2f343148c331509206645488191a621dc44548cd7159a347c66f81f30c5a2a4a66bcd1516a22d0c4a34cb18c5230cc04b8946986707cc54947b1a0d61dc469887b10381206627a84f919151ec63d881f3103222a4314833b18be159c61948198f62376445447b19a2e22a43b88d871a62192468e88191a2a335c59b8cb10f621e146a58773203636ec5a489391d2a32a23d8c6290c2a35bc3c487b106892aa655487729a3b1dc45a84d1791521dc476648a98a3634c468b84b91151345e7968f371a621dc45a78acb1a3a33740f9852d0c6239443298dbb06be3bdc68b4f379a623492796cd3117a13c6e3168bb69e1f07f410580329e1b2c0c19d8b9a8f630d7c3d84ef78c7a1ec2777c63f21013b462ea84448f5f1ebc2e64da59b4a2d4a766cb8d06762bd26f0cde11a353b1e0e980df8576037a761c5d508853ade1378298952719148138a908ebf2a4c3af4179805a05e2731c0a9033539563118e429ca344045484e4583d20c7a66dc52b0a5a336a04bc52b012d390e097850d0961390628d8acc9a37159c2e64a1d8c9228747324d0b8a362d3236acd0b1592346c2bf868f0da938de2308c07151d38c60f987f69c5f0e741e04e2d874601c2712c4e909d6118c2a04e23867e281a56dc3fd15b5105622f84149c1f0b342f844a5894a189222ac455082938162968dba9ba30ddc1ac48b58ec21d7c3aa901b0c9e195430288b491471d843af87552036173c4518dd09bdb117c2024deb8bde)) (q (ReplayFast.packedGroup 6 0x27142bd85bd138d15ee0f489711c320bf431485b9137e0d7c2d98999138215942c686530a4e15ec3ba864509e213dc4d6849f1c2515ee17e87450dd21dac2bd83190932393a2c6c7870f121d14374876b0de615ec18c84990c8a0eac08f8776899b1594314865115821e1c3c487450d2236fc2bd4479927a11e44e3897103d2099c26689c10b5e26fc4cc86291bee13963c387890f161d14379866d0afe19141f785ee899b09a44c282fd03d213343c387890dd21bcc18c907f023e13c40b18999029a13dc4d644cd84ce37e223cc93d04ce16d42f68387229a19320d8c98d127a06c44df878f08f20b1c16f89710e2e25744a789c51b3e07cc3a28a91138511e61c6898c87f30dbc1c243f78cbe1e2a0d8c1b1127a16e44e288d5138e16bc1fb861f0ada25c445a899909e213dc56489ac87ef24f42d789c1133227142c287c7133e11cc6f584f109ee0fdc4d6861b229a00e41db84e487ef1e6c06a84f7135a127c1df83b70c4a2b1c4b841b1927a16e44e288d5138e18a430985850b5e0eac4cc89c112e218fc4d684f7078e2b0432289470ef61dcc0d8865b0cbe1cb41fb83f914da163423c916b0c16133246ac8d511eb16ec4df48d591aa16d44e088f5058e0b7c2f8894f0ec21d143fb81f312ba1c5c4b848f58b6a2704477878b1bf123be2b286570cbe19b42bb8a6d0bde0f8c4cc48d38b6a27041c3835f11a523562de89c491a7277488087f68f5f18a41c4835f0ca21e2c33687ae8b97368c2e547b18f622c0c19c8b9a918f0d6c0488bfb0bba41823dac091011a0ac43da48c18b3214fa450c21920de0a2a429c25b0cdd041e07c8067037a041a40dc44f072a0f2a33fc1130fe90d061a0867f0279124607c855909211fae7bd8f77098e3cba3e4c06900ce22823e0c0e700ed1ee62f7890716f51e463e087c90f721e446dc47ab8a5a1e0a3c8c0d50f2204bc29187aa8f231fac09787908fd714b4278881a8f931ee46dc88d509e201ac034884b065a0d7c3f587828f7303543e087c90f7204bc3d247c99b72035428687c89037206c42948a1825e0572429c06b00d20cb240dc35f0f051fae06a88ef0a5a14ac46047c9926214b446947918a461e42261c66d15c10356035806910a60cb41af89091b7213c406a8ac1120510663ba83ab1add03563dc852710361f24036806b00d203544298639066616d42dd862305f623ec47a88a10fd615944638633078e130c20c865f14da242206ac81b0f920354064806d00d2019c2de8dc7114212547a88e7107ea14347a94dc790361f2445085b511f60f1c6e3481b90a6206c4818dd98a1a41d26ebc6352105241e20e890690370cf440d88531ba30c048324dc7a0e6231a60bc1e3182d36de83c821e8f9f18bc3e74db581561cf26d6c5dd1b591f1e2ec87c68fb719243ed4da18c722a7a6acce590002414c01c489d80c622723a3c0611ab11a5e1f8803d00e90f3e361867900e6001c1144005879e0fac8268697002600143a34d87810e216a6c1c5db17f535be3a2857e9ad703ec1c64d6583d215fa6aac50b09612f36102904a92eb25d428f8bcc9a77142c2ae47838f061f8a69cc0d70bcd07862dc81e09a530234049844295db2b1c57647858f0a10ca633c1470665317662e851b18cd03c607880b093ff27fc7e383831f0d10ce2198af69a3f188430983309a3b05241ba49258c522492682c03f0346026a2d1c5a30c4907860f0842699ef0c345674ab99cfe2ae46824cf586123bba252c63f094914466a6851099d30a3415b4c5f826e0c8418e862318bd27c6674833f067614844f84ce98a42289a514cce9067e28a2674cb07067a2892584ce011669289e5138b08969f294c5a74b0d843207547774a2b94562c3266bc30112710a6613a829899ab451413b4cb1876e128425a4ca9811e02441ae4c6b812631aa14bc1bd06b10a5614b8fb51de20a547d3429799520a4414b8ee499533b6c1498fa4990311642a14ae98c9a2ba40cb42f1819a0bc263bc1b5159d008e01181970336023c3ed810d2266016401c8c6b873200ca200c4010ada0e642c24c5f8b0612d20f0c5d303c21934356838d0bee0b223edc031005a2b3c3ed80d718af2a3c01c4c29826e12d4610c6230639078671e81e097fb04bc5ccc50b096d2e1630f858483c304bc0f084b5094606543568191159e06cc0ae4429819610a2492cd4d1249139639a8ded09c92de623183da959b03cc5664b75867e28621f3ce891f9a0f9c7e74b5b800200e20f0c5ab03c12cc631e8ac70c4904460888b9896330d8c5bc4a4186722902514c33b13dd28065008a0293e727cc585833d14512c3e08b8624960b032c1ba4a87960a09d45b641e1950e446c0f04aed8c7e36d2572c9d10676275a0f0ca8703c20e6421a8df1143d2b7618283070065078654385d303c21a9c3014ac786162b1a0f0c1e10c992b3660686028d4f01543534acb83760592564c63f029a389427580d707b52b1e18680328923116424841e183c200e255fc19102cd195632786550c5e30a41b18c769577018c6b24a87815632fc54349f3867627ca55cc52d19b92a1e2e9812f0c9a00e4610819494cb0104326460d86c6194c53283508c1318343044a6b80721932477c90911de14a446a49f793ee376c535833919012a1624d852f099129e680b8033024e12c2538c0ab0881) (ReplayFast.packedGroup 6 0x286a034c8a100d23ab2450c14d0896112475486db9d563acc2ca807080d301a423ec0f902cd01a60b3814d029201a422388b51d52113c8d18eaa873b0e744a2406b80d635c437980731d3a00d40ea803d00660e7475342d980ca112404580ed08fa0f8c1f48ea71d5e013c38e8ea31bee228434486b10db6376c23b838305b60b641258251051e3a7c74e8583116522860d081591d2d11f607680650892022c23e8ea31bee22848758dbf8342067c74b8e99033637126c7c3271d3d11f66df8eb10e3a273c75380f704d603b41ca84491b8e0f34874872908f611f42a385ed05f23acc6c783889b8f11ac1fe871d087e273c07b826b0b0e40e41ff8a391d3a0074123823b1d3d36fe38e89cf01da11242a8847b0e5243a46e348a1a1d2206c4508dbf1d6122866fb8449072a43a41e68587103612e489180671c02068c0d0819f1d4a3a5c74c808f123a0c9c74f8d910496089c2098eb31d3a073475086d70dce013413488a106aa1dbc5824e019bee1124874881b097203b4032808b0d121ac47008e9d2072376c06580cd1c1b151c29e4e019bee0194045844901da1a2436d839521d20f342c3838304a20b6c6fcceb30bda1b5a6f9c08b07c63a9c38e8ea31bee3a6c076844b00ca06943448df29bef0aec15e8ea11d3e3acc0ee82630f3537ce74d8551034a0f8c753871d1d4603b46f24ded857a112c03280ef08ce11847588eab01163a6c0d285510d1237963588ddb8706072a6e3c81b1b7f131c25d8e971b5705647574da385223a826cfc1531d2d247e48f80cd006216641ed4d6f83aa096c11d4d6d9d4e098c5564d0781d201da680c1d51b6d329612f8ca507fd164e0ce81a503423ac42c98e9695c308b434e909900062b821a1c3431d2d19fe74c819b0cfd31ce6b8864c9703067c74d48b384b609ea1e2c087037201a45c08e6d02b23abc74d83e907ca067c7568ea701f20d8455684590e3a483474e824304c63a8c75082911d3e0af407588b31ac60f1436d4b8183720fb41f58eaf1d5a164e26b81c988b2286a057c0af0702068c0e4458f8b26163a050c0a103352d966398b6489bf2e441b18b8089b7136c26f81de822304445fb4ca982a218fc274442599523c9c2128eac995310ac20e8eaa8d7703a435d847c945f068425f814293f3040486449ed9c5627e2479c06b241911f620e847c91c7013c1ff4013a2261d1c00983ca91ab0d740da83568fcb27b471d8a2e8f6f0cec3db4193825a064a3f0c7e106761f92409c33b1025231647988c4916317641dc8d28915b2354458851b1159235628e852111bd1e7e471851f0f3d217647c851b11c51c2e063870a8fab0c2465447bda2ce235234cc091011e217216ec69905ba20aa3dac7d50f6a09d43de4cc7877235b43e34c158c5a261672f8b7a9307261460a85231305261628f851b130926f64de85231a0d2236222844107560ff44464c599cba148c28f8c5898c704bc41c4c578bb60efc6d54bf98ade08043e349c3998e270c28f8d00968315440d281ca96372d0423b8b1a95db0cf457b4aeb839e092411541b183622722570c67300e51c266158708959301240b348178676205a557c1bd0ab92a462d48c0b0646189251bc4d506c9273608780328d8b007436249c7860a0c6a4c6c3b9095d25765768032852f06dc14b493180be01840328e708eef1bcc12987769213127c31f814d09d503c62958cd880930124078490798ae0e6401c4799893e1e6202cca9709fa016425749038bee364a47dc62f20b123d630a8a3691df096c0ea8327047123560d180ed1bf5234e22b83de916b03e410b802b01b11bce01d86f28fbf00ec03a41c9839211fc37047b9849a0f3a1e2c065078a1a223cdc59704751dde89b82d48de7094c03946dd81a6060a2ffc64d086e17fc07d84928d3f032c06b84928cb7045c0a9464f864e0e12305c089010e3b02040c1d1052202022f0c1a1139a2ad22efcc6317f101c622e839f00e1163618080570639005636e83cd001e005434f457b97120cec578449d829a059220bc49d082d11f6224847c88f3016c110441f95ba00cc091831c880718ac32743878bde2abc2bb41b1927a26340d8857b0c16100c4e385bd138a27041c382c705be253c20f899f0bb226fc4e185e11b3d107e20d89c1070e0b7c2f685bb0bbd0e1e1c3835f13ba1e2c47788f48807182c4e0893d036215ec4c68479138a16342ec89c3133e100c163838706be2774723878b0cda107c2f744038be21d843aa8aeb080626c22c6c60b138224f44c681b10af611e4320858c8ca704cc19044798bae174c4a789bf138617843c384788c1724f42d9893d0b5e24f44c681b10af616d42c6c9c7138a26fc31489c30b1a17744a785e10ec21e1c2f887df0ca117863a287551522346c0f9827512ba412c4c2458d938a270c4e389bf0c52267c2ef82df070e0d7c32887870f161d143aa866d0f7115ee558898c8987099c1c3447985d637e20d8c98d127a06c423c84c312b9139672f857e899b08d419644c3841a26fc0f48999099a27042da89c70c5216cc4e284e50ca20d7c2da89c70af619141c284c30ef515ee27884f7135a04cc3f444cd8af627141758e1911a60d7c26689c68af718bc2b287f70e8617842c487450ec2195c3bd85ef0be20fa4163907f11a6271a23cc1b1131a24f45fd898508f2))) (q (q (ReplayFast.packedGroup 6 0x13b42f680d70d91039e0028e9702b2039a0b9c3e30dc9039e03d8ead000a3a5c74d81bb1d621544757856107d212ec0a58c8c800b01ec756844b003a3a7c0ce8e9b01da00142638eb1037a06dc7528e9912fe0b143ee400580f63ab474d80ed0896039c75281b51d32361c00e8e9f057a3a8c0738ea500f63ab474d844b01da0014736801d1d3e0aac74e82470391039e03d8ead1d36112c07680051cda039c75780cb207205cc74e40e79d3612fc03d8ead07d2155451786a5092e13ea03dc0e71cda3a6c00e8e9f1ae2078c75182bd01d601ea0f1c0cb04d6180417a90230d3d01ee03d8eb1079e0a84043800b1d3206cc74b840b03c501ee03d81bb1d2d01ee0db8e99037a3a9400e8e9f00f6102e332840a879f114c1e78ea88817007474f80e71a0239b2150c0e71cda0d8474e801d1d3e018c0ce854b13b600746c88e9e83c7067455a40e781ce3a940dc81b51d2e3a640f1904d0819078e0738ea5037a3ac40da8e9b01ca0a8475483cf1d32021c00e8e9f00c6067433c86851d3a078c33043cf88a23acc1e78eaa83c7007474f82c1057a078a150c0e71d4a06d474c80871d3603940de8eb103723a5c4bf801d1d3e067422984c71ae62aec205904d1d460b0433c8ea10d0a066474e40e7803a3a7c0ce80d701960b141508e97036606ec74c8eb11d36021c07280e71d4618041bf85f90d62072c2a384948bf3007474f8063033a27943448eab08a63acc75483cf873e3602073ce9b01ca007474f819d01ae032c126838101ce072c2a384950bea3aca073c2a11d2e3a6c07281b31d32021c0dd8eb1003a3a7c1628063033a1ac423f8689079e114c2c380e71d510a8600e8e9f058a067474d80e506d1078e7508ea303330a8439d40e983c60a32073c4511425007600e819d03323a8c12f8e6d0de630940738ea51d6219e423f8e9b01ca0dfc0e580e90a8e3ab442d85f91d65216e06b80cb092906660cc871f81d63a6a379c01d0372216c74b419983321af61c18e9a8333066436f91190de506660cc801d12421af4754825d1d3a16641a78ea105761c7a35ec91f147e007449086bd1d4a0afc16a825d051e329474e46bd833a06e40da81bd1d2e25fc35e8eb0923f19cc379c0e71cda098c00e40e7803a098412e8ea31d3a039c379419982923a5c42d801d83320074759479b923e166411d401d8f36032c00e83ff1681357e01d8e9c9a9f035c0658d5f07fd06660cc8eb2924324846a74d6d8d4a459c1e84921983e090c06589209a9f39b460f89e9054d347e8278142984b06ec5a0c72f1d2d06660a48198961f131c1e8485b84c61cba3eec08721911cbe09d815c88131b2c75342a784aa3a720b8c1710a4a1022074c0e916810376121846b04c6098412e85971cda3a8c06e8e9d00760a9c75483eb1a0e19e423f85e908ce3a6c75881a50aa70e0c8bb42a78b2e11942f241c99d3603b403381c90b0e3acc16c8eab054e03dc75182bd0706364439786c2854f118404986e701b23ac40da84c71d32021c42d82bd12063a8a0e4c1cf1d360684033822b0d8641343978143156a0e0c263897f1d463ac40478eb301ee1b9a0b9c1c91d5a019474d81a1089603b41538e9f06fe1cbc0b990bd0d6a154a0b9ce9b034201940a18ab5098e002c4bf8eb10cc2023c0db82bf1d463acc07b81728e5f3a6c07681a108fe154e2a981ca854f073c12382c5044e1b0c891904d21d6002c55a41c99d3606841538e9f039e091c16282270e5e1b0c74c904d028612e42638eb1036e0722153c2a71ad9070e0e5852303850a9e07c8e9b06fe0d7c0f4813b07562c3c3ee8d1f04c60a9c751838504a230942c285db13ae32966018da2984b3a8c12881e90fca0ac451e8c1f8b2e3aca5abc25f07092c3e6528ea3070a09441318a0294271cd47554011835a01843ef90eb2226448c008816e8fbf002c0068d4e83a702240e98b57183e3a74121824d0db239b234dc1a1034609e674b8249864e3a92114c32702a6045458741d183a20b04124822880ef09e403b432981ee39b401d8e9b01f63ab406d81a114263a7c19484490896136c7558ea9047601c412184b9184a01ca194c0db01ee39b474d8a131d3e068401d8089019a35c43ef8ea91c2608ec120824300e61a6c33982c3147e3a940a18323065212e471647df9d3603dc73680fb1d5a036c06680cb07d6001426387df09723ac433e848b1d661b5c2f691850a85384e01880cd07b5136e6b88449089611347558ea91d62136c0384a138342284a6cfc4b9098e367a700c1a51d3513b622684ec9b8f06f42a24a3987de28e2680c3611b223a72491c24320720ffc74e801f1246091c74f49238b32248c1ed4a1b80ce03dc06c403580de0574034814d01f63ab406d80cd128a1b2c75491cd07d6459c33e90a90fbe01d4121824f1d3a00d474f85831a01251607d8ead1d36036c06680cb1d4e273c34b83f10cfa122c23d85470aa214f475846a183460afc344422d864a0cac6b88e36816f022416190ea80d301a40b380691cda02dc0618447029a1a84756844b08923aa47558eb30d9601c475385870b4a1a5c74f8673049e426411646a180d239b405b80c3088e05340a483a31d52114c50d8eb0874735c436588d307b23a9c2c3863d074600f41928e9f049e1a82034c15900d122ce15e82c11d46484c75048a188b6) (ReplayFast.packedGroup 6 0x161c1ec80170296046475884d51d5e00447368141022e0fd475186a3209a04544ed86791d3e01d4003816e828300bc1ec81191d6213547578017022e1a8c82689db07ea19e40a281411d3d04660a5802f07b6161c1ec84a7097201c474b801701fe35c40d7844d2226021c3ef8e991d3e046417641458e3e1a5c4608ea6822b009c0168003022a1a520a0c24d081a001c113411780e23a5c07f84b90281045675985a50581044e0178a8e80e33acc0a28117022a00bc6b885eb0b0e166c7548071151e3aaa038c175004e0084001814501b2036c0388ea5039e3a7c0898e99002e113c0d48eb11702018c043854b002a276c1e241a9810e06ac34e41759d66045408b81451ae2073c74f858f0bd217dc1258ea2828b073c74f806302263a64043801701fe111c0ba8171028a3aa20b8c4651d650516759846708c23ac475581ab0a2e0e543308dfb095a05140b8417589da3aca038c1131d32045407f802d06be3acc03884ad02ea119c23083931d6105d6017849702ea2af4755417582263a640d4811500e212b41af80ff005a0d64750834b0a2a05d224bc1131d3200bc08a8071095a0d7c07f802d1d622a3c1c9ceab10560d2c1c941f9892e3aaa038ceb309da044c74c81a9039e3a7c0318087022e045400b802f1ae2198427d8eb103f2112c2248ea91d5613842cd807083f300bc08a81171d66044c74c81a9010e005c0e78e9f00c613b433080270042000c22380d909f63ac437086c306be00b475681f901f23a6c7518e6d0702093416d85ed0bd2161c6b1839289f735c42298ea90b361c62276c021004e000c06d814b01b2116c75643939d420d661ac828c839f051c0e742ed8b3e169c31241cf9ae2045c08a802d0482073c75942dd93d23a72161c2610475046e010802701f243da00bceb301fe046c22d846508ce11847568ea91d623aac17380171d2e131c6b9904f1035005e016801705ba09046b88113022e0cac1938ea5182e0b0a173c3eb1be639b216ec597002d046e00b8021004e00b400180d902360a3475082bb1d46165c160c5e505da08ea08dc0270042005c017801b1ae22acc08d85eb039f16742d1411b805e0d1c00b80ff0006045c08d84a71d2e2a3c74c8eab0bd6161c2d28ea905ba151475840178042009c01680031d3e0af41608eb31d463a8400b80d9050e0b9c49940179d3e0b04750802d051a3acc2308eab08ca3aa41ca84671d6200842768ead05823a8415e8ea3058a3a9405e80bb01fe00bc00d8027068e2acc1aa8e990a2e20ac35586af028a0e4c7538d8d1d3a073c00b803b0e3a39b2276ceb30006116c459449788c22a3a248c06100c6363c74b42c385863a82236c523039510963608eae881b09343e0418188ca000c50d80190301102e07d826b0006019c385913d1d65101e072807480131b1c84c91670ce60f3400480788543117c50d42858bee3aca115c5871d360b64755806704563034759422b88be024c00180d881cf4834750407b8e8e0f2a008c0670006118c0088397073e067403d80e702c1067600f81811d4637dc74d80eb073e3aac04583971d4e0e8401780031d5a10fc2128449033a3abc2aa83ef08f6226c39386890d4206840cf8ea51d2e3a6434584e102a637d463b419d8392243a073c4e1116901ee2ac84911d86101a00ec5991d3d00460e48b78800b36047594003833a007474f807b1d5a052c0018e9b000a3ac40dd81bd036e3a5c7528e9912fe0b1404390c908da039a002c07b1d5a3a6c2a8844d0296007474f8063033a001474b81b903663a9474c82c5010e198423f81e2800b01ec756844d050a39b474d814b000a3aa400e8e9f01ae08ac0da8ea5058a00442c383df0e6a12e4755808b11c908ae00e8e9f050a39b415082bd1d460aac74e81cf1d3201ec7568e9b0aa211340028ea9033a035c20682470d461a944ed85130456161c1ef873509723aac28b853485433a64043897f00f63ab4226814b033a4322142c00300f63ab40028ea901ae0fc4753853f03931654759400380f63ab400184491d56113475880051d52072451b8eae839301ec7568003089a3ac40de8ea503763a5c74d81b712fe052c2aa80e786fe1782001c07b1d5a052c0738e9b000639b40e48ea503723a5c0de8eb10aa206d44bf8e99003a3a7c20685e10d460e0c4ed8ea305563a740e782470455072603d8ead0296039c0018e6d03923a6c00e8e9f00c60674162866108fe004474b81bb1d6215440f1c37f0395004600e8e9f00f63ab40a581c9033a0b140028ea900221a7425c82431a9d072603d8ead02960014754801d1d3e035c045808701763aac74c839f036606d474b8ea5002212e41ec400380f63ab40a581c9010e000c0058e99036606d474b8ea5050a1ce20e4ce9b00f63ab40a580051d52007474f80d71d66165429f8ea703920b1415e8ea51d4606f44818eb10d2e10942a886d2839301ec756814b01ce007474f819d23b5052e0768e9a81cf161c74d80051d5201ec756801d1d3e035c1ed83df0e6a0e5c25c8eab087e022c4e7814b1d2e227475281b5037a3a6475885171905001600e8e9f000a3a5c0dc8ea5058a01ec7568e9b01da039c73683eb0896078c0e48eb283c7093c32c41c980f63ab40028e971d3603b40d98e99010e067400e8e9f00c606e475282c503763ac40738e6d07d6)) (q (ReplayFast.packedGroup 6 0x39b46b881171d5a3acc38284611d5647348b3867d00ee00ec3808e9c8013090c13382611d3a3a7c0048eb280ef0fac6834009801e39b40048ead02960fac03b40ff80da036401583da80f7161c8b78eb280ef2bac01d8076802b08a4752401185220b5a007ce9b00223a5c03081a1022e3ab40a5800f048609ac13182691d463a7c74e8df707063644361912313b6413423f86df156a005416d800b08de152a007c1171d5a052c74d80111d2e068403080ff1d4637dc759800f1d5216546c08735033a3aac75889e50aa23792007c0111d2e001c00784c71d6201ec0438e9903361fd203dc0ff1d4637dc0088e9700c23a6c0d081171d5a052c22586890d62003c2638eb109723acc16c8eab08c2000c7068dda801f3a6c0088e97022e3ab40a580ff1d4637dc22588e501fe3a8c6fb80111d2e045c756844b1d3606840a587470016003c09f83d3217a1ad411585531d61004e22581a107d212fc03d800f002501ee1f4807a81ff1c2c75981171d5a3a6c001818101fe3aa416c8eaa8023004407bc1171d59005638f8dda80233a6c6df8003002a3a8c135870b0232004474d8eab05b23aa426c80f71d5d046675980ff88c2286a008c1591d5e004408b8ea91d5a03fc1f481191d62158425d8c8c8233000c08b8ead00223aa474d82d91d56046400a8ea301260a8208cce9b034a067c33f8eb0822f00247594011800605647578e9b00ce00441b28eb1034a03dc7568457116903de755846b002a3a8c135871d01ee3a9c21f89cf124628e200ac0ff1bee0b1c74d814b08d6001c00180151d520e0c0ac801103963ac42b086b1089a045c1b281531d5627942488385111d045e74d8d710706072c3588df7058e053427184dd022e1a240318e9f04c6302a08bc089010e22447508e99022b1c541c24015802a0fa46d54015802a03fe74d85551b55005674d838305b23aac00380151d4e019c0278c6b039a37dc08a912302b203fc19a8e9e822b052c35a81ca802b05641f18e9b05b23aac2258df702963abc2aa8383022a072c74f86b9049640dc00a82db1d66161c2f68d92822b3a6c16c8eab07c603fa03dc1a1097e01ea07fce9b07060b1c131809300ce001c6b880ff04a23a740ea804d00660e944298d7702c103fe1c68a2481bf112c1f186b680df3aa474f8ded1d6501ae75984611d56119c75882e7072a022c0e680650296111c0038003044a07540ee8e9d1d420aec1488e010a9643ac06f86cf21d209f41e583cd0b92367c26284c1098e19dc74b8349049100860b8807300060082022cea3012208c411a838304ae1c7c0378ea5057e0114145828f0eee0b72022c69b0e3e001c1a3830906ce1bfc0229119218601ac1958e9680df01bc193815c80e701cc130823e80e7288474e803b1d3603ec756805f01b61a6c12a807304c2446411d8a3d09b63a8405b832904f1039601d84071d3501e6126871f0d5100161cb800480eb3a9c01e83f5049a37e435d8a1280e33a5c0d683428013002475185f508b6000c03880c7019203e474d8e6d00ea3a7c03c86931d2e039475080ff034a3ac426b88a081ff095c1c1871f01fe3a9c01e8d7b029e19e423f846c81ff0af438f871b1d3a075c12b800700b631ac0198eab072e3aa422786c915c1039600480711d3603e4736845b0bea01d474f807900123a8c12b83830e3e104c361847f0b26070a03cc47d00e33a8c2fa845b000601c46cd80d901223a8403c80751d3d01e61258eaf0bea116c07286bd00f103963648d6280f3092c15e871f2246426436f867305aa0a4474e83611cda42a41f983ed1d4e3aa41cb8d8080e317d422d84951d4615647588e9b079e069403a8e9f0d9201c203ac5970bc901c638f8003057a092c0e98ae11d4239b4048806701b100262fa845b1ae203ec3a085870816165c2ca8e6d1d3e3aa4249849500123abc2ac8eb11d360f3c07287490bfe3a9a004c24f07da3024753842f1d56113c1ca83cd0012459c6b1867d1d4201e40cc8d5e804309845ff401d81f644f200bc0070052006401580931d56113c7548595181d001e0018027004200bc0038ea9003a3a6400b844708a6113c2258eb11d563ab4202829d1039005e08a8eb11d6601d408b811900e23a5c00b80ff1d3606848894119822a3ac408b80711d2e046425c80711d2e005c07f90c9022a3ac401080270006022c755845f0852036208dc243215104660d08e9a822f0084013800301b6052c06c84591d59045675980711d2e06bc0038ea9098e005c07f84ed222601d6017808b03f1007600e8eb300ea3a7c0388e97034e005c013800309da045450d83691cd9045675980711d2e069c04380071d52018400b844708c2119c22d8dfb1d563ac47569167072a131c17383ca803b3a8c38f80751d3e00740038ea900e23a5c01080270006111c22580d91d5a03e473686931d3501d60168c1f00ea1c7c1618ea280eb021c0388e97034e005c0308169183e01d4330904d01fe2ad203ac0071d5201c40108027005a000c22384531d62090406c830d023a129c214401d80e23a5c04381a701fe005c8644007800e118c75880711d2e111c0d784571d5a052c07f801708ba3aac04590c8800f000c0038ead003a046c736401d80ea3a8c38f802f07b6161c1ec8017022e41343dc801c80eb001c7568027000609ca003c02f07b6) (q (ReplayFast.packedGroup 6 0x8a0bcc57502f105ce225817284b31404484423f8c8208fa126c0850c15016624f8058849306cc842424199b2195211fc6290a2108ee6458c990a5a324a116cecd17a108ae30a8d98842f14242ad4211826601c20fcc1df04dd07768b380de80ff01fc37e41db846e079a03fc1db16ce01fc10b41db80fe2db40ed846b0621076e0ed8b6b03f2149c47d8b6e8217196c08584b082371bbc1c4407f8a1607e403f816503762bf424e887303f101fe0ee81310a16046c03f8afc823740ac2b1407f845607740aa850b03f2149c0ed8825105201fc08d814f0ac60844249411b964a2dbc4128829162a08b427b8b3f0c7e127c275811b0a7e12ba116c78306be27fc130832c8457142c3fc81f883bb2dbc0fc8527152e2cfc0ee8946845304bc0b3422795521912112c50b20d107e60fc86f5167d085e5b6850f207907e60fc8afc84230dbc14e41f996de076c6e78da116da07e42978b4a83f32dbc2c08b6a83bf17745fd41db890a38440f1848703be076c0de845514d5076e0fc81db03c507e60f18559093e41a40f1848712c1078e285856283bf175424241dd89ee2c920e9c5db05be380a0e8ce4115a9073e4208a3113f60cfc58a41cb95fe2e5c19d8bf283933c345fb40e781ce107a0e1c5651b760fdc53641a990322dea0d3c2fd063106960da8376833b2adc18d419980920572072c14d152a03945638b0c830307cc3a286e91d7a15e20bec3ab182905d61b183448193117c064417188423d2a0b4c4511301053e5ab832c829713dc1e38e1b20fd051609984b10c4612842518f0f063d05061808cd7099504fe3c0821300dd0476086817c823718ec11a908114c6053467a862309d213ac58284632255046658d8b38822f2ae46a040ff86aa205207ec4750bdd03de1dd84b481cf163438b402186020082072c057009a058a06ec3011ddd03662ee82b881930e6454740b78a5233e203dcd0319b6348a03cc30919ed01de30a8623066101d62b2838680e7127c4c640718a021fa2037c5db0b0901b61d583fd1b6901ae1d58d6480d30b7c1c640458ffa057201ec1bd0a8500d6108802182720c7a00fc7a501a9005e01990171a25005607a80ac80231774538400f8c42184c1974009886a32fa003c43110da007c6fe400581da1c32001c0031d2e003c39740038006003c00880071856001400480fb1d5a000c25c800f1cda0fac225881b07a23acc7558587120500460b384d91d51001e002800901f63ab400180db001e39b46b8867300223a7c039863b000e3abc26c84d31d52077c1f58015023608e200ac005001203ec7568e9b0006001c75784d71d6215440088e9f0d62036c193869b03c63a92003c003000a003c736800900223a7c039863b0ce603ec75680db0192031c0038d7107ea039434b8e9d1d4e09640ea832507390046339800f1cda093c002800901f63ab400180db001e39b43608eaf09b23aa41f590a88007000c004c005001e045c07e400380123aa4003800302a601a400280db001e39b407d8ead07d6004475283271d3e093c8548673213201ec3a74011800a002475480070006054c03480db001e39b40088e9f058a1c6c74e80150b0e3acc2fb8267002e25146c98eaa802f160c2e04015800a036c0078e6d058a1c6c74e8e9b0346017c3a48ea7103e02dc7504011800a003c73680070006054c0398587006a3aac1168eb28013001c001815300d20014066800f1cda1b2c00480fd128a1b6a004c0070006054c00280db019a03240078e6d1ae203ec1d18ea3042e234c45982bf0ae218f400a8e9e800b0084754806b000a118c022400580423aa4036800900223a7c0078e6d049a000c00286732132104c0734005800a045c75680211d52003c736800900223a7c126803d0811001608b8ead00423aa4036800f1cda00240088e9f049a1c7c001920d1d4200142c38d63213219cc00b84d90849005e00180211d5201b40358e97034e3a6404780d8800b01ac08b8ead00423aa40078e6d0012004474f80051d2e06bc75884d51d5e14fc03a4005822e3ab400b80211d52004474f80090e3e003c73684d909c23abc75883f50a9a1cd403c8eab0e5211ec00289ce80d701ac750809100423aa4036800301b200840b88ea880d7005c00480111d3e003c736824d0e3e1c1a01ec03d07e2341a00bceb300d63ac400480111d3e0af438f800f1cda093403780711d4a0084754806d002e1b9a035c0211d5201b4001806a80df0084754806d000e000c034815309c23ac4035c44d08a23ab48608eaa808b3804758402181ee004474f800f1cda002412682bd08961c7c1f586590b0e3acc1e1806f0bd5004607b8c1f00423aa40048003002208ec0358bfe80230084754800913d23a740078e6d04a600ec03b867b206e3acc38f80dd0bda00447508045069d004615d8010808b0024163800f1cda011474d40219d661664001846501fd00260078e6d1d46002408c8e9f0b32008208cc00f1cda093c751807b023a0464004806d000603640e487d0823b3a8c0b880088233045c7568ea3001201b403d800f1cda000c13382611d3a3a7c08c8673213207447508eb308ca483208cc00f1cda052c3424009850a00242f38eb2816f02dc8918a7e801301ec75480091ae2046408e82f50bfa193208ec00f1cda31cc15682a6823301ec7548009001e) (ReplayFast.packedGroup 6 0x167cb8061010a000c278804d04b61ab40ea823905560ffc6b7863d0b22027c01f80f901b606842aa80bf08d20f147f784211e4a010c087838308a2357408286b30d623dbc8828005013a10247ff4003800601940ad8ffc80cb000c12d86ad1e02000c7cb80bd00060194026825b0d5a075411c82ab1ade18f42c8809f1e4a02fe2308340817b000c032825b009a0ffc07c82ab0d5a3f3c77e8ff71f26056c790874b051e0a4c6018fba8007096c02683ff1ade075411c86ad055603e431e8591013e000c783825b009a35bc0ea82390d5a0aac31e8591013e0194001825b009a0ffc07c82ab1faa096c02683ff01f21ab405e828f0526300c7e0409f83aa160c13d821f07b60d62001c06504b635bc2c386ad013e02fc06f8713209a000c0ad8f088007000c09e8ed4817f027c12d86ad1df1027e0ea825b0d5a013411c82ab07fe036c6b78587007e019404f844b018e164431e80cd0196021405080c302b602fc6f18f11020243240d681af1efe3e3c54884d1085102fe22580610342239434490c90972131c3588101017e3c72061c44b0276018403384251f1a06844728689098e1ac47f980bf8a86151c1c18d5c8143037c05f870f0aea441413d828f0e61027e026809f02b63f5a04fcdb70aea027c0018ecb1dd6040c09e409f8896021405f8f751e2e06844fc4065809a096c1ff8d6f03aa08e401f809f00ca161c07c86ad0142056c6db85750b063d6c75f8f4f017f10ac02183e30722037c38483b081433d74032c25b009a0ffc0ea823901f2036c06680cb0d5a23bc0aa8159029a15147ce8f2b1e120214032818f20163fb4803844d1585027e155809f1e7e05647e8409f84b6075411c86ad013e0a3c4138c03062641ec050815502b237147918eff1f7a03847b640a19d720a4c79c409f9eaa096c15586ad11de05540ac89ff1e463bfc7f18f95031e341201fc2ab007e11bc12d804d07fe35bc03381d50472164460182a9223a18f43568407018e0c2423f409b8852158201fc1d504b608e401f88270556300c23e809b02b641e204dcfd705763f0a01fc0c3017e019c026825b07fe35bc06381d50472161c07c82ab0d5a0a3c050911d055200fc04d82bf013e02f40738f9d02b636dc789858302023e440818ab481cf096c356804d07fe03e40ea8239051e02f46b785910c7a161c06382ab00ce039c0ad810f1fda0e0c19183a5073a101c21f8ff5083a0dac1f18c2e81cf36dc2c180e70e9604f477c810383ba1a92073c0031e3e0d9c06f40bda00e3e64783815b0e963ca204fc0c3017e12fc0a186a522ce0f4460983d307d23fc41c7858301ce087a04dcfd51efa122c1f48398807f019c026825b07fe35bc06381d50472028488e85910c7a0aac01f809f1e8100fe033804d04b60ffc6b780c703aa08e4050911d051e030c05f85910c7a1ab415f803f0136027e192847e813702f412d804d07fe35bc06381d50472164431e858701f2036c3568f5b1d7e3d241f483231522058408183a5071e0e6c7ac8171079a027c7a7403f82b2056c79a8ebf1e1600fc0c78383013502f67ae88ef1fd9028614780c3017e02f412d804d07fe075411c80cb05561ab423e848d090a23bc0aa8159064a051c1ab8f2b01423e747eb8fc302f6061c402448d89160aec7e18ee91ee6056c3a58f1489173f5c7798f7d02b61d2c78c44858556122a23ec25b009a0ffc6b7858701f20334155847d090a122e79d82bb1e81121612d804d07fe35bc2c881d5047218f406382ab00ce23bc192848308ff405c312447d818602fc25f81430d4a459c1e983d1071e0e541f48a8f200111be7e982bb1f7d09e60d784c71a3e09e2236c08501163b121d2c0930c4a0e94081446988be11840098ff508563c22230cfef08563c0222fcf9108563b5220ecff5083a400a22ed01f0239115e067869906e911461c185e0884b18fc2758d570c36188c212444f867a2922165c2cb05a62b9a150c62d054110d6044808501163b8a218d01709691096252895c878b0f147be44219bde35640098e66883f107c26384bd1fc5107e7f284bf1fd5104e5048bc3067e2e2a206c27d0965102e1bf83831e7910260c287f4880f362415a43f797c6283c19f8b9087e724d44b3833f12f10f6e325911d056905c621081711d7610ac7ab43cd8d061a1c874848b079a11ec7a985551e610f3e1a1896487972c2462443c580263f4a1d1ca6713ce0b3c51a4399945e12fc6b643938a4214940d84387891a180a1bbc20506410bb617689a50a4633021b4c2630f350d9e3a8873083172d742978b38824314ac2948c908207019c02589cc81c300fc07082930206062c0904359860241e42558624869f02240428ee0869312ec25e8f42822706dc22f811315ad0d1e2208d7508790d0e4a18992866b263430f87c6866313cc24d852908d10cae28f8c928653127c038850104b209f41cb84ae864f14e4654431f955a12720c4c1890f510c6670e895485fb07ec103803285db148429289c485cf37745b842dd98862cb216dca6118e20ce45b142d9944e0cec6ff42d79a6a36ec6a042d584c2362415842c38af62ed2160c4df17c90ab661b8b2106763282153caf709f22bba150c62917890a4629289b0851718b43148cde850b2ae4692427d824a394a13cc453161d004e076801284e718c470f40238c92))))) (q (q (q (ReplayFast.packedGroup 6 0x11c168837302660514285808f011a064c43c883d14861e8a168c2a10c8a1dcc80d8b8317b22e540ba8bbe859f13dc26a90108583419c00f82a105820b3c1b98133028a142c047808d03261eb4440883d14850b3e322877b0cda2f7c54588db17350b0627b901111b20512040c51f17a5011e3f187750eaa18a456088750582011c68d82d115260b3c13a808089b726f428d851f1391136628d85231365135e0998c211aa9135642681448643188c68984d2831f25cc28f8bc8825304a40c7832089a70c1409480f7035d13463ca852310ad08ce63b838883cf08cc0f344cb942a2bfa262c133152d13060de8378897b147c5e740e181c241ba259c389095b36540dc816483cf0a0c0f344ab8a36267a253c4a7138a147c68144a789ea148c4d744a58a4625da248c62d178106ce0d9819102b91236315848c841b1244291820c892f2dd45cd447f860611fc825449192d614844b8448d8c5a2ef2033c1371962019c258817b894605ea245cb330a4a258a030d06b025e0182038c501093e037c12d8070890b149428f8bb088ff41540d2420d8a4a2eca05ec20d017911f6291893488f725cc2918bd488df142c1d3441d883a158a0d2c76d034a415a18cc31912cd11a65c5833b15e51186024819a80af014c02b819a88630edc218445f829e0572229c4a3041e07fc01944518ada15bc094443f81960bd2218c56b077e0f6a215c171084b096c6aa413986de04e2210c36f0711058e19d8e48809f013c0b1440f881e2a6a039c50100e5107e097850b053a12dc2b18e3f083b1a9c0cd4105820a30e220ccc19017d103619d8b3c88132d4c19e8a54809705840b2804b2055101e0208cd487b705c410f413982920cb2094c13902510f4e1e884b1095e0ecc12d43d1894205c412d83bb096d0f062b983c082bf238c0af43c18c3e15c412d84b080b301641e08722869b300462a4129825200ca0a0c2e90709008631e8235061a00840a0430d861a319a14cc2990ef20d321e6cc4f1675082e4c7895e8043082c01043c598de0cec5af4359970e0cfc50241b597522eb43d781b48207040c1ac8996823b235408e41b5836a419c0a143b1963e148c4ab41458a1605121d2c4fd0e450e768359010873708ec295852f19190d5e0558196836b2eac1cd81b506ae21140c5439b836a1e344228bad20d6062c5cf8ba320221eaa0dac1430682007c5c38193026e0cfc329831d140a08140fe81b480ab20e402a43998c461dc21c8ca4f0237046c2ae438f832a09240b0437783360654356824902bd0da6097819b032a01241b3c24902b9007e099801f01790d6628e899486af25a42918ba2868325a428f8ba086530ca4292852319090ca64cc85211329050e0a18baa80ab12c425b84a1078201540cd42f985f20ac2192c12f0a16066c2b186a7096d016e09b8067096e12c402d8b7c8287050c5c343238a36325a17ecb1d163d0afe219851b045906d618381b48577016c39b41b5826e1d941058017036a032c058819a836b2b3c8364123836a048c2af843b032d0aae0da8194853b0894097850b0aba20540ca40bf817e10c2149c0bf084909f605f840c817b02fc05e427b817e0ca213cc0bf05f9096e05f827c81cb02fc072411b817e046a0a2c0bf028904fe05f813e847302fc68a4141817e050200ec0bf0039005e05f8016843f02fc5984203817e1e020eec0bf14f106be05f8adc835b02fc14e4199817e2b1a0c7c0bf1e1d062e05f8758830f02fc373417b817e080a019c0bf006505c605f901682870cec577413d8eaa1d3209dc1df02f1048e34f855e821f0d7c299410586762c8a081c5250a3e320a080c0f50925039e07982f681c3048c05f887681bf0ecc25740db86762eaa06cc5f3130e191205fc0bf0f2203642828db881b314042734067826e019c3bf40d586f20e22061c255049e3e8a05fc50b1b71027e20f8f46813b02ac06c40658aca0f1c2bb87b314d901361258e76804b107c7a2401fa0ca0c8404e809f20f2188c18381e909e2142c2868501004a3c3c3e480d5003e02fc3228065009902fe316884a80cb1dd43a289a30afd0136291879c804b0ddc83286231a26019404e850d0a16392c1bb90650c46344c032809d0a0241e4012862d175e14944b640258642082c1bb90650c46344c0328025013a142c27881e9013e01344d08645083210c205ec0bd013e41941838623009a04cc19084b500b600cc6588736817b419430b908302660c84109837701431dbc2e3409f826641e4428409d82664194033c62309610196099907920d601860ca819b123a0662026c30520c9010e5a1818b168900fe69e851b1a41004e64b851b1939000e1b48d6f0b2e000a002c005160e289419e8c3c800b001419d8a40800b2c9c19f89ee80070754026825b04720ffc6b7863d0b0e03e406d80cd0196031c15586ad00ce164401f809f000613c40218425000a01840098ebf01423d3a009c44b07d2004c25f827907a243a4394806508be11ea032c4f10a8e14f476980a113c101867cc80c709e2109406d80cd0196018403285630a7901962788561201212ec2298c8d11920f944728f4c80c3151c2a7853d2011001612d804d07fe03e47fc825b0d5a3c040018043000a3d52021c4f1009a096c35681d504720aac1ff8d6f0c7a164404f80c700ce05540a38c110065) (ReplayFast.packedGroup 6 0x40c210839c86cf11ec1c642e3825e2b2421341bd837a13d427c8c90837b06f464f41c7838e0e3432081e108d2176c16f82e31b06354c4718366814f029c01981db0b890bae16f85db1aa60b8c47182eb0b890d9e097836720d911a60e3846908fd04d609a819a88ff09bc1b4443183b610c2234c1c703c203ee07d838c83ef07dc02042eb8bb60adc048856b00de315c1db82831b12100453240fb9a76078c07d846884070534101850514b205920e3c38d08f60b1c32081c705da0e3423d82eb072d11ee69d81e301f6116438142838c920a0c1ed41db8616076a1cbce49067a0e5a1d1cd3b21ce078a1cec49f0a0218fc0a68e2486f309b4327815c840714140e9c14d02c1040e1488102837b13dc67540fd85da19041ee80fd0af6050c1d140fd87ba06f41ce81bd05da0f7423f81e1022a132c07e833d08f506f61ee847f03c2176c176838d07120e443268bfb05be45741bc8401099606540de820302b600da08ac1d305be0454836447f80c20f7223dca0d0a42281a101c7af17a503f657880fd15ed03c660d8c2301e230b2053c5db0ade080c0538ce881fb356c322898701f90e165768a0c854f0a9c19e8a0d09f22812199c55d1b8e0e12081c33309ee040a228c5490bdd104e68b84f91a310e8e290843285e30bc430142ed8e2e0bb2165c2cb0745089e316822685f3024404680c705f10b2e1658c7f0596104a15dc0310575104e1668aa687cf2954291893e847b00c411e8d9d138d0e6e28d893a872f08e428d852114890e3e0b88d54870f136426e430787ce0e6c1c7430388e61142142cccb0a4a272a022c0451a8d069614285250a3a26ea079c0ad01e60692018cdd100610a1e2f78adb0eb9005600a843c83fb12f44bb41a5981a0e1a0c4c51f139504465658d9481c33e041c18fc4808b309c13a8ad8806300c43b28269025a41ac02240318222412c34c80e100622f34181801f050e0692094cf8b07063f22088c4d7003e0dcc0998653063a07f430b830705da420c088818902520b4472542ed803e0082158c51f0a4632b2142c9a70a3e32da127c62f07f5045e55c8117050a14a467d41c785da392c43a89a881d303a4158405989fa0e941cb80588343192c209419f833e09541278fa0833f39e41238e808307067c0d08183203a071a234c45909250fc64e5851f1a1d0e6e1f883eb1f95048e0de812284af091c741423b84ae09541278f9e82430e6c11d8121193d11766e5864688271d4c01c438f9d0a0f8c743435d88b2157205bc2ef04fe0f8c140407b816e339c69f852f00f502de66d80b700f5007e00f86528667329c28f899a81eb03d4663409b943e21b404d42918a42147414840f591620ee42ec8cb109fe014c05f8bf9015a033407a8a8f20b50816255852504090c6e18d8c3f0a3e262218cc12f08fd0b3e4e0851f19fd08e649e851f149905ee49c8239043d057e315862d18a100860108975028600843768bd880d70df42f8402180d600840a1815f02f60f720afc06b0042050c0af807307b9057e010806b0286142c320815f063214941614143a0d61172035c021028601aa0a2c179071d050e28584c5026612dc1d58143031e0d041678bb70a3e25b20a1c4c5028901ae21180210c8201ac1ae831880d71904285906b025e11a425b806b0285008632084e1004205ec1dc88b1024a10cc244820f03fe148c0b88e69063108464b8851f178d04964588cc70f8e049409882028043104c246841309c20844099802105a2135423d84d115260ccc722448d84224042209c6410f09008631686410826008424644e18de21baa0bdc8b1026605ea182caab04260c1226fc5010e450c6e292851d13150c162ec831b0c420c1c1828585076a0ef4019414582661ff40a244dd99fa147c4df44d5832604cc16883330ee1057e2ec8399066a124422e83b9152a057c25b44d38d5a1c7415c415f82be13fa255c9590a3a256a253c9630a3e2d3217bc0c705ed12464588bf907a226321ccc5d911620ee44c68de907a10d7628f8ecc82f70ee41cc82d102f612d20afd131226a365208ec11d06b90516527850b096e051450b815e88ff066c0538839044a142c5be84b688db17646a9445d825e142c6d841af935a147c669403584262aac01a83b7077e06ba15dcc5f0575115e825876d03d23ada0d7c1af0635049e09a812704050aee3b28137057630a20f7ce3b0fca07bc537445188ee32ea1eec48512d614744b743a182e20a0c60c43998f8e22c42288cc6827f12ac4ce403596ee04fc037862100690d961ee83a1095d0cce31184d28453142c1c840e1860603820dac641036902f6285822880cf064c033401f817a007a180c08708d90b462508d1280bf017c4a840eb81d61a82057c0eb015d0b3e27b8c14827f2aac09f42c18c6636ca102c51f165106e61b2843c82fb187481140218042081432940218b5e16cc010404781520172010c04703720084023406b89ee05f2023c047042201ac430814480d712441608be10c8a1dd43a282cf12ee1d940358c28859f148c5ed42c1826613c42588399094d011e023802103732ac438b4021860218f411a832f066606e4010904b06e9008631e823506020cbc22b907903fa0c0431e8235065e0ccc0dc908b20f6008422e8e6506e9011e32081b50422011c3d782c0808f11fc1608243059e)) (q (ReplayFast.packedGroup 6 0x57c32287750e8a071c0a287f718b90516210815f0c8a1dd43a28641081e05145898b0b0aca052a0a2c1f3154615940a241c78676107c210815f0c8a1dcc39681c70676107c21083ab1cd2126417e81d70a362ce40ea8b5483af2cdc5a481d5808613220e3c6450eea1d146a88e6b16a904160828054838315d40f7415986760cfc4fe88db13a1041608e800f02321084007811d023204120a2c1f3062a2a8c54e8aa10662070208cc12f0a160512082c11d001e04640e3857f0af21fdc1d586051cd219143bd866d03aa04140ac8c5c83ab188c8108317029207e41ba41c7823a003c0f480e70aea212208cc00f0cae1d143bd87610c8a18b41a68119189a146c62541198676046480a8a7282b30cec5aa8a7711b62da2073c12f0c7a039c11a83bb061a005c0ed817912a50476007857502b2142c08e80310e2e04cc61984b6823b05640078575017a03ec05e850b083212bc25b86230942096c0ea81d711ea08ac08e8d1c817b04bc23080bc82b3374423d40e7846a04bc73484b7204205640cd80e704d9059635686d901f211120b1c817111104163fb810481bb0eac27240a18f3209642318501180a298c001849c809f3114597400f82c602840a68505001e1c5c06e800302c9003e0b180a1001e080c050800f0c8215d418d804e8143374400786410aea028400789f30c5a058c2ba850b038e107c51484f703fa0e9c07d41fd8c8207a40e7ca93039d071e32085c682c737440078163038e19042ba81fd009f053428082590b860ddc1ea830b033209f412d804e83fb003c0b186410ede27cc304842113ee14b44a341c785ca0c6a0b1c00f00ab19042ba85c6801f003c02a81630bae141412e849d04c63bba0b1c0690aea19042df8055001e01e611a8505029a298c67a9021064e0dd202ac06900a9017612c879907ae150202ac0550bba003c26f82590f3207941d983bb0b32362c2d98a750331015602a906b001d01560188162801f0154631800e80ab01a40078575063219040e38031084208d40078575025e293c10382790542015413681fd0c9a1dd415282af0e8a01741d58b7b00fe0cec6d38521188d015611a8279025e01540ac8e1700f241b2150c61d21160c5a13cc12f02920aac1964207806207a40fd8207017e0eac2bf86570ef607f212ec61d0c99071e00785750c8216fc17085d7083e071c12e823105662fec14641c780621084097815f038e2a4c4c281e9075609b473484b702b208aa0e3c42103fa071c3b9400f80d2003a0fec92d1a95071e0e3807e801f00c4150863d0b6608d40fe82df0a16037c03380cf01a21f542f3837507b2003c2d440678a16037c11a863d061a0f0413c839307361924184806707a218921cdc375029208d470b816500fa06621c9c235062e23d4185842485bf316419d8cc4854319042ba85bf03fa11bc150803119890a8619d8c58838f1cb480d833b0842057c3208c3b18fa369c0e38c75068a14b41e3835f1152133a0fec0310409058600f801d803a0e343b782df09961ebc1e5401d810208a4040812f20d6065448e816109e20a8413781fd07560074155838883fb19143ba8745130a15fc544807e803b06546bf84b4802334e400e8dc3002104ae0958e628393190424b8031039102060fe808112f507f6108839b072613c41d381e308d634ec293862920b207f21cdcd3b0a4e251a125c24b0f9d08461088523081908e611c8523073511a6234851b0a3e2712234cd030a4626e2218c4310a36147c4a74431958a148c4a6440d8a3625ba1c9c40d072600c42188e23171110363208393086200c42064431803e0e4e1c9848512d50e4e1c9833b0a4a25521c9c5250725106636284788727255419e83930f2a062c4b343dd84623bba07dc3dd01f608121eec71707b9016602c8258881f30e45838e31081d103629283f2880304442ae43978aca1a3c3488dcd0fed0c7e578833d140d03ee18f80fb072e0f721e5ca19067a2c0a1cbc717072d0ede52b833d16a90c7e12180fb06f60e4c09f40fb81f60f740f18d3b08b20c7c2a280cf03150c7e285831f0749080e101838c81f71e3c07d438f82921512187ce5715f1079e07c849280cf15cc03341db8ae6076a06fc4a101bd019e18781e680b7019c02d42f985b20f2a16ac25d05a9052e316814a80bb12d402e841881fb065c0cd810d18ed026e291895e80df0bb4053809b0b5611fc2d782f901fa01bc234828304090dde12c85991ddd0a0e097850b06ed01be2b5806f076e315c32482830861026e320840d08fe029c07e809b025e0e3c200409b83c2026a23fc2ed014e1034192847b98820cec4a544698c8227c430444018bb62b7c200803905560dd21c7cd8304dd026e835812f044a142c25184b7077e066c046809b071e41b42e2846904620e82234cacf0d3e06dc2b0435d86ba158a0b1c1631c991086618833b0825103605382ed04090c6e18d833f0f6d0c6e407833d0f7d081618d833b04090bae5c284ae85631404210427d893e140413e413f856204fa0eec6d5162d071e629807e82bf18b4315840d02bd049e19e8a6e8207187c09384b4814f071c27880fd0c820e3408181e108d2176c16f8d531b060efc1db82eb011a0a8c0ee802d014d11a60e384f105c6040a12fc25f02c9108624f879904b22de41b3c3b7095d040e07e81c706ce) (q (ReplayFast.packedGroup 6 0x1e66ec800f0a4601e4099810720d6392a099d06b139501e66ec8078820f176459583b9024a04bc6f4820f017d01e608180790b5e04ca081c00f1d25017602e84771bb216bc28d81031b8213e42f68106820714842d78dd9020604e409a814900e6333a0a4c4f920fe1dec3368dbc826b13e423b823f026a191209cc4f908ee1f8c09ac77b0cda17ba081c51b1a4a16bc09984770bde1d8437485210a362cac65b88030772040c2ec811f0b0a25240f481a7183904ce23b8925022e416207bc0df066a114c4c6405d826604d411a80f700b904d60f281339bb2003c099863d046a0c341c38017195d04ce23b813319da33c427c8dea8267146c23b8d4d19663442073c5d915d1030e07380c304ad011e1da83bd033100b670b8157029218f4197837503b20f840d68560801f003c0999079001f376401680470aea003c20f85c6801f003c6ec802d026a15d402389650a4a2cd423785c6826b011c09c841f026904e6007802d1bb204e41a1851f14a5054629282f88273011c0168203005a04e4023414f887e0fe209cc50b03c6012c0a483a2808f011c6ec8139005a18240078dc08273011c6ec802d0c12003c09c414793ce0ce45534047826a00b4023813f8ede050209cc51b14a504d66ec8575005a171a023c00f008d01b60d4806d0b95049e31783970ec617c4128824a823b02a43fb41198a46250207bc36f02a20cb2073c0c31cf50136073823b009a39d2073c251048e095473e40578ec21e1c02b402d81ce00b40078da11549039e6ec802d001e2432054c7430e8a406c3b0805680ff1d7c4ef40778a5a18c482c406b9c0a44046a8405780d62772016c02d0a1601dc016850b00ae0e9c007802d00ae368420f81a480af00b402b807f0aea368403385be80ff003c01680571b4215d418c81a480af00b402b8575028a01f66d085be80af003c0168da1034a046405e405583f608c41d080e6802b0054221402d801e00b4023cdd91ce5010e148813e805b00b46318042805b04bc02382d1005a109c05481990f1e34c42ba8017028e01542df4047805a109c02380530161011e016812f032a109c02481b30f1e34c42ba837905d2287c73480571afd00b6021802d001e049c64a8ad2805b010c0fc800f0086011c01684a3006204bc2ba807d046223d463b819480fb203409a8170805b00c40f4906b0a7604bc1688575096a390c07b83ab08f2045c2bf802d0e86406c03c8241033205ec13482fe80f3350428d8d24808f05e4023807901ce05c203cd06b00fe16cc0938117006204bc25a83ab00f204743c382d70a3630746928c6102ea3372023c12f00fa0eec02340e7846223d468e822a80ff049c073807e824f143472183d3046209e447a817906e901fe2ba85be80f301fc5438de08087003c6988cc2801f010c00c8029001e19042ba8079043a049c52780fb1496171a093c079008602342138575001e010c00c8029043a1c5c0ae407980f2003c02181270c8615d400c80290062088452780fb024e13c42ae85270ac611ac525810f029a127c54b83a503ca047c1d58235099a3bbc1af82fb02721fec82c8808827304e483e87870e8a04745bd807e827320cc2be892a824f15d400c80290062088404680911a76142c293810f029a079424e84cd06be09ac3c182951011043e06783a280f3010c0078079019e0234213839d021e04e409388ca827313d453e88de821f023c704808d084e0dec0188cc5021e136a03cc575001e010c00c80290062088409c814f00f207920a7c08d0a1600c43f08091149e03ec52582f7052a058c27b8813110504e60188043149e0b7a083cb491bd62d3202ac2351c2d010e02a801f027215d402181e31a7601642858459071e012a03bc55d0ac6116403b814d093a041c0a7413980aa010c2ba81e31a760164285845900ef0ccc2a281390292097a021c04300ee057611c833d198901de2ba805900aa010c03b824306f6049c0d781b109ee0caa093c5230a3613d44d540778aea003c02c804300aa057466287e30eea0dec087836b1c12371403b811d0861043e3f187750dee1d141218431130607cc08e81810fee1264311812703620b3c0c6810f062d049e3f187732036148c28d89ab024e26d20aec4db008701540c58043001e05060978195084e1ab40ae826f0491049e11a81048087003c02a818b012e13c4021409785c60f4c016801680871e3c0c581270c5204bc320906b0aea010c0a080b1002e00b40a380bf08be0eac1af89850f06025c5684141884e02a41b480579c0e16fa021c18b024e1f8c3ba868d084e04bc83580570162005c0a384a308be04741af80430f0502c6213836901620dac0a04057812a01f4054805706f2252c1638264824f04bc8358cb90256005c01680bf075607440de81270a362d7467581f30c5a1392093c28b16a207cc2724017825e04ac0ca8017046204e41378ace823b1d140c08e4f0f89028609389d680ab01542ba805880e30c2c1ee405980b20794038830b046e3bba02cd06b00b2028407d40559ba20152082c3450a5a0d7c454822680ab015408e846f0209015602a811d0c8215d4082814b8b7e051628583d304620c2c70b8149035a158a082c2df001e1904082841f084205144f9862d029607040e7414b883e1904304833b067e146c4fa4145820a107c210800f0b66) (ReplayFast.packedGroup 6 0x11606380d1092a17940678bff003202440148219008a0bd43eb87cb0f861ed423b8fc0808b0bd410c804c808722c4456402d8e222b8a00bc8d307be276417840059ba2003c0168da1002e010c02280050a16124402a851d05f1011607882da8087062c016c05900d215ac0168067000a078400b8045025e109c8368cb10d5a2afc54c821f07b612a4021406980b200b403381e1002e1712033cd310059016600b800f00b200b400b8dd9027e171a02cc0f11bb20b6a02ac0b1169d01162ed8215077e354a021c5db0ade08042c2402d802e37640ae8e72802f016400b85b9002e00b42de800f00aa010c5b282ad09ee1f8c3b9872d01362a142d9804480ab01a4002402d802e16e401680170b7a003c20f83f0805b00b42dc8016805b005c2de8102802f001400b8209005a0494037402d800a00b40348da1002e176c104850b009e0bac1df809500aa08940d2402d805a001400b8209024a01bc661402d8b76005e0168005002e36840348319001e03dc0078284805b005c007802d1a561484664402d802e00146ec800f00d20ab4021802d060601dc5b24017800a005c034806700fa005e0028c63002d01161e28d4480870f34678402d9b4a34b200bc00f070d00160078017008601c40028505008a03c4072833500dd001600b8005083e01c4021820500f200160218071008a01ec05089f30c5a190400b800509ee19143bd866d005a0b6423985f3202a0b3405e8525126d00b60388043008a003c0788017012e00b2058ca2b067638d2016c07100860114320800f01e2005c28583b9024a0f4c4c68b990b8a0c2c11b802c808b01142dc8045002e02c420f800f008601c407bc2dd0a4a082a058c04500f311bc00b4045802e011403c8097808e02f203cc0450086005c03c80fb041e07fc04ac50b085605c41b34079808a005c027c50b01ed01160228325002d0116007804300e2082c022852505b9011602186410296005a021c043002e02f400b80450086011e09783b91731010e03880450086005c6d083cf00f2013c28280e502a216ac0a6846d077a011c77782370b320a4a027c079008a16ac0218071002e36841e7815100e2010c00b80451b42013c17382cb05e6176400283b908da07a454a8165012e11ac24085f30ec21a3414f8095151e110a04bc1b9060d01e60218071002e36842e283cf08de0542038c18b002d011600b804300e2003c03c8b6315b229840f68757184e351c022838d07120b1c1af829880e3003c6d082da80b301c413d4043802e3684021850b01ee02f40d24043802e0c9402c800f0b7a272c00b846f008501e66d0801680b3003c00b8da1139601640a2804280b301f400b40438a4a332a01fc5ef0a9236ea00bc03f01620164021803f002e2c7c19d8c350b5e079464f807909e203dc04b832880f304844a340598086005c0078c9a808701640a4804280b3010c01f801700b10176322877b0cda0a1a02cc059037a148c28d852100f2322202cc51b18da322a021c00f002e00fc651805918da323a01fc0171bb2327400b8dd90645005e0078017007e010c08281070812017401f8043020a04cc00b811f020d04ce27b844f0825047e00784090b560edc00784090b5604cc32287730e5a047c19e8b5d16722a145a2411f801e10242d581330c8a1dcc3968a4914be2a14526410794b60cf45ac4105820a16e401f80590086003c082803f1a5e16cc0ab8ce0820b010c01f8017001e34ac2d781e51a7e16bc6998ce709ee41fc3b9872d150a340a050c1dd067636a203dc0a1067e2b92021c03f020a01ec021805903c2057401f410580f600fc27c8017020a1f8c3bd866d020e05640ee410780f6010c0a7839c820b29a419e8b7280f701ec2d781e50085026e62d833b168d01ee0218059007d010e01f80430136078403d815c8137003c03d803f013603c64f6833f067a2c4204dc043027e0f9c19e809a80f7010c2dc803f001e01ec28d810680f71e3c021c017008605042344043807e005c02185af046a13e447486450ee6406c0078d4919de041424d8d0c8087005c01f807b008604f203dc017007e04f427c88e90c8a1dcc396901b0eea1ba4290811f00f603c45b9840316d1047e0a38ccc81e317641dc81251bd207a410780bf023e130c0d3836b01e1051e6558cd1150a32d209ec4f911d219143b9872d001e35246a18cef150a343209cc13d0b9900fe01f8dd9002e34f40078d2d03c239ca01fc00f1bb2005c01f8b2b03c23a4a09ac3df1ff501762d582b0802f005c02e8243016305040ae405d802e090c6ec81411ce5013e0a38a7a802f017409c80170292016200bc00f009e04e400b8da5008704d423d4017802e16bc09c804f02be11fc021820f0161057e09985d901ee0ee409284f11bd2083c32281710ef639a432f81af059e0b044e140178272013c0078ce102be381c007801706d2268200bc2350c7a0c340078017070d057e0078d2f02af18b427b86450ee61cb46938a8519f905262d781e48273013c6ec800f1a5a39cc661812f025617641dc8de9017d04ce316862b19c5013e027805d828208e2027c05d009d01e62ec83b91bd2049410781711cd200541fe85af136e1d744da404f826601e427c852108ee16bc09a8deb009d04d62ec83b91bd2049410781711cd20b7a099c0790a36003c083cdd51c71)))) (q (q (ReplayFast.packedGroup 6 0x36842b1855d022240ac025801b0376054a053c01f0072299a052c0010025028600980a5067a0282052c005002616e450240a38b7a004a050c5b700f5027e0028ba4813b00142194093800a2bda048c0050709014e0028161086501060168005141900b60028b8f06722bda013c00516fd000669d85b90b6e00a4022801f000201bc01384290db200b451d4027a06a000420a85d30bea18043018b5b0bf500060f08e11090e174c02985ab0c9a372c30d86190c3a000401380c90081014e2e9864d0002014a016c767005901e62b481390b1101b600282c280c70db41c54053890e17542c185ab1da2014c07940418baa11045668346806717740194039800a132a017c0410916190401c802f16c2010400284cb022a0182020c04116c200be0178641007101060208d0b16b1010602384a6802b13fc0568df1002900e600281ca8067159c055888d08d601b2008c01117ad0076002801d061d00be002801c8023114466c4009802202748468ae280072b7c000c0230bb6186c32486110c32187400182430b5e16e410485e3004e000401c8907001210bc22382b919d20b5438e81cd045e1b740e282ef02fe038c2d0402d8072101c002866e80071924001802d04020a32016c6490006362401180d30212187430c86110c36176c01383b509a61b7401682b9008246b4164402d8c92362411780630122106c00480a508720a8c01c828905de09dc22480ef057a0b246c0818705020bfc1ca816903563612001c6191b5a008c2ed8003056e02cc05a80090e3a07da001c5db0b0634a40168003056a1cf48ec8444800700bc0118a230bb600b4052828f006601e42c1843d20a60ff400190e50d5a09dc36e827102fe0bbc0b683af045e0d2c2258ec68007030400182c880f3160c21e88ed000100be3568183044500b62ed858301ae00b40178a8f087a00ce1b0914b059100b62ed85831a52008c019802d1446024c1c680788127186430d89d507520f0c8a58d5880f3160c51180d7019634a406981090c9210f41fe839f00f2024c04f86cd0d5a1b74138827702fe0bfc1778223070245f204fc0d30212160c51180930c9202340df409381ae032c29d8c05037612e42419039075e09fc0bf893105de088c22587bd02e501e606586490836151c2af9039037641dc1d7827702fe24c405b82ef044605b422580eb0ccd00b62c185db056a111439083610591008e2ed80ab00f220e41ab810d03be408c812817d1b96039c63b861900461f6c06b81a1004e0a34104802c80ff001415f407990720d5c0868d83046500a6002802880b300141fb40278b0a192c3124025804e009202bc005084500de19e8af28057275401b4013800a00ac02b805900f2004c03f81b5014e2e74104852500c225a203fc01300ae321c452802b0a42062c64e401380ae001403f81b5005622940c5801280ff001403e8005068101f6039812511620ee4095812f084e02fc0ca80a303fe24746cb40598056007c03840578056007c0028aef00ae41cc03e40579bae024c002883f10862e9c5d680590f16015c3368ba50b7628147078a830bb6143422e40599b76381429387971745015e2b286330f0e1e243c587450d2219b43fb8a6d0b1617c418a81eb03ea0f2402c876b082e1afa015c093005601c402b800501b600145c3405780e200145c38005067228142dd85b5174a2e9c5d6862f0aca047405480571aa20c541d5876b0932377a015c005175a0014018835917562814049802b174a049c286903d174d00ae002807f00620d645d5802b000a2e8c0188a050126176c43483050426134c2478b9d0b5a08f4050402b800a2e1c0498031140a0b4c1ac8bab150600ac2d68ba680570014317802a80ff00145c380930062281416983591756143c54f8bad0c4e18d42e08ba7013e2a0c015c07f00ae0d7c0158b18814311d40cf409f8426067204dc6350b81026628381d2812700145d4408f84260bb2046c00506e501f60028b9e80f301e403dc005175501e619e8077800a2812038c00515dd00ce10a8201006501a600281f080cf00142444059857a09146b4405584de254a026c00502c20082022c0050041010e14b854480571a3422b402997a2146c5ee851f028625e2013c349013d00665008a18801f301c2024005800a033c0078649012600e41ba8029000a033c1d18005001e00ac063801907fe034406785450126023c17f80371189003e6e88027008600146d0800f008a22c45278005040a2a32022c821112a0cec48b4043800a010c02a40298056080c0264027800a016401380290b56034406388b10926078a014c00500860162013c02b000a034406780c717fe00a40a68203045615040134029800a0164015808f1c12023400c80910052011417285b70432019c5278a4b00de22f443e882f12521f643d48801013209d40f68ed680cf00ac02c800501a2033c0638bff003200a417282190b6e001406880cf018e0064458806f0a8a0ffc3ec81170185011600280cf0746001402c802b018e023c704801907fe2b7c02240598056001400788210f9a0cf46ec8916805700ac2d78005149e003c3cf4055800a003c42e402b83ca0014087800500863764002800f1222245c015804d800a033c1ce402b800a003c47c88cf09ea41fc3b9901b04e6246a013c02b004e00640148c0f0fdd) (ReplayFast.packedGroup 6 0xf6029807a806f03841be837f1eed00b60028bbc800f001c02f402998f600f200ec02d00520cfc00e800500aa2e1a016c027003a01e4038401d84860074025802d0486016c033402d848600b40149067018204b43b8819b032a1ab40d9897c805b090c025801d803a009c0398037005901ce064801d80aa090c014800500a60cfc00e8b9700b22e3c0f085230179015600f805a803b090c002801d0106021400f805500e600a42908523063e01f44aa408581060074121800500ce00a405a833f011e18a45c78a8108ee13e416680d88107007400280790192009c2d68b03005a2bec672907315e5007612180050106007c00e807901922c02041c2430106016402980288107001401b8bdf17aa420c093863517ad01e6039803701920c4c121804b008101ce12180b30626016a01bc51b006d018e000855d0a6e078c6b580730925016e02d8063000a0e44053803700f2147c4bc40798722001419e851f12a9016e03180a700b5018e286850b00b700dc121851b00ab00140488bdc80a314ac2978bb8806f001401b80c917a20cf400f8af4806f00145c6833f00520ce457a8027a106185c8324023800a282a007c005067a282a006c00517a5002e0028037141100261b6817700c606540cb88c700a20d6a003c0050012001c19d833f101600c43dd4009801a001c002816110b2213c004851d0a36211c02788548013007c3dd8007000a0cf44054007800a001c28f884e800f030c063802300b601e4002883710ca0024003800b06e6022c1b18f83010e022441a86f9018a003c3f8851b0fd9003e042808907060a6a005c8910a36222a003c0051076001406e80070a4e021c0458089106e20d430686fb0c0e19a428c884e800f03740038005106d001e0058089010e001c318860d001b001441d40078112002c0078007010a3b9c0c8800d110e026441d400d801602240078363011a3ee2005c00900161c9402a8083001a009c295886e801b015400587250012021c04483510df2198c057800d11fe17442d588f6815f003c005872500aa021404480050b620dcc76f88711ee215447db4083810e02140448899100e21fc1a886f9018a1df42d8892e80ab015406e400ba0e6002a02ac00510760d8c41b400b8012002c02a80db11ad015604380890a5a18bc4358a2d110d003e065800780120154003400d810e021404488911216009c3f88901106a1de43be4007810e02247b48009000d002e04380850112224448580270fe228b441a862f0df21c9406285b10efa2402003c24d010e02240038f67001615447b0400b810e022c04488911216009c47f883510ce173a004c08b001202140578f0520e602bc042808b001201e418085311dea092475d80d31e06033c2638efb13b20214045800d001602e405d85870b4a3b74395816e8013034c03c80af01be03441268085011235f404185311dbe003c3718008801f0224042824d04923ad47738d7d0822003c1a784c7019d034605780d081bf01e48d680cb015e021c0428ec881bb001443240db8a5223c2069c0af13c602bc6bc80d320e614f2069c0850116119c782407983f201e2068c08501123ba2067c88711ae0d8c43540af815601e64088078801f092420886371ace13bc00780d71afd01e6457851d11b9016e011805b00f2358481180af0a12033a057c079204602bc0688434815f14242ae80850116034c18080790c9a0aa476c82a51dda0a3c06d8ef5060206dc042808b0a8e061406e8edd1d9e0d742b180af11e6094c07c8e6e81bb151c0c2808b010a09140578ece81b703fc1b883550c7203a2069c0792046034620a8455042d032e6e4867480f304243ed8649051a042480e808b011236bc710865d0226389a02dc08b010a022402d8109211235f471089d50226157a02dc0230c9a032c02d850f033610ec2b1405b8a1e016c03c40cf8ac60d7408040cb825a01e60678503053a1934042808901960344000816b0b5a1c9403c8885117222dc3be87d318d101e6044851d113e230c47383c70c6601e2068c0d111262334069851d11c1034e043808b010a022421689130efa1b44470873310462462068c08701160214044867102761b4439980d1114e22ac41188be81a314746d0884e819703443f9813b019503460b580cb8fce14743f640238196008c28780a6819f0eb4326402380461e9c28f88ea8047249c00f882d0712008c48a85d10eb61a041a9887b06d6218a011c0cf004623ac28e88ba819f1ffc49380850112033c36888310535033e04580890c1e173a065c0cb0192146c47540cb920a032628680a6818f001443140c3800a1e4a029c00502c202d4314808120d6014c01887651852030c0f480dc80a70014320816100a6190428d80b080db01b428e80b080d3015c0348b62814f217c83a84b3014e2342056c6111ac1029e38e838c808f043c0c540158922011c06f80f50772176409880148137026c54f4037800a00dc5e14039814e296c08c812f0072342453340398072031c0568a67026e395418e40ad815a007c51940c79282147c52840c3800a403a060c0050101013e458804e817f00141e540bd800a0fca05bc0050f6101a60028de6803b007403440b5800a0722059c0051ba500be0178b708163001411640a78096299c0538a33015b001480640a7814e012e839801b8a1e)) (q (ReplayFast.packedGroup 6 0x2404186110c2a00d4003800f1a7612bc1ae811100a6079a004c0770012001c007806f0056216c02f804902162f046408d95004a0dfc1be826b0fd5002603b8068800f01ec002846b00a201bc03b80070ac60024018803b008e004c02c804513ba1e2434885890aca2f5202cc05b00b1011602e8071008a002a038c37f00923e5202ec1c3010a0dfc038404780760024235805d1782007c00a852d010a00a4023837f00d100a603e8029026902167ca88fd1f35011e01788fd0bbd001e002846b00a201bc03b8563000e004c01dcbd700ba2fa2003c07708d601442b1806f000a0eac02c899104863e540768047010a3f8c0d1871d1d22044413382611ff63ea47d7844d00760b14003408580ee01bc0288005075611ac2b1899100b23e54023871d0959011e7e883831ffa1b5c7fd8551008d016602c807480cf019c00540799fda0df47eb4009801201745fa40138026007c03a4059802a00245ed806717aa01645eb4075801600b45e08bbb1aa202a45e24055805a11ac1d5807480a710dc326404d803a014a01ec055007a01340198e8a80ab3a347f080551fcd00f6747803d1fc500be0178fe31fce004c7ef402f80f23f840178fdc80f3016c0198fda80db01b40378079207d014e01c805d008100ae0158052800316dc0004029805600a2020c02b0081012e02580008037006c0004083953e0002040c02b23c1005e0158016803300ac00c407f8056382a03ec02b18f501ee42f800080f316c400040778b7a0002039c02b1405002e015800a80e300ac632406f8b6a0002036c5ad000101ae0158b9280d300ac5cb40518b760002023c02b171d010e0158b9a804700ac63c4021803a0014504400f800200ac01380210046010c00780408047007400280231269008600080210b6a00145f58001004214342da804900be00145e2801f1fee00542b18008804300042de800500d616d401081e300be1434024804711f6014400640479782011c5ed4021800201a41bf837d000a2fa402f85f30ed219ac188802d17ae008400a855680d700042de80050b6a01ac127805f0a1a01245e0801f1fee00540f18bda80d7000418880010056017c016850d000a2f5c0108015200a00a47f3406980021434000903d0002217c0158069000a002c0358ff7003e2e4a035c9d9200d01a600090730056002c002856300cf00ac00a8b8e80cb0004015802701360102031c50d000101860158027016d012602f899106c9011e00f80151fed0116297800c806b140c00040318c5e18c4016402b81920002013c027000100860168bd70a5a2faa008c037005e27fa001c64700030004001803500020114008804700d9000e001800d0042146c0008047012e0272001c2bb004100060108047000200ac001832500fd00ae097801d009200c43b8819305060c8401540018042011c189800100fd011e022805f008d0116002800d0a36011202bcaaf00ad017e839906b0041015e439855c809300040fc8056805701240154053912e31ec24a401387c6004a019c3e9002500be1f28012803f0f1c009401589e6004a008c50b002900260028bde8007000c01785d70042003428e851b00a6024c24380ab066e157a001c00d003e000c00480210a3a00cc029400380060044029405d88ee004a02cc0a91aa10086006851f000a0082027c5d70c020d8435682b880931484024401f800a013a000c001003d0026000800880af0004661405380022cd2027c00117dd01260008a5c808b00045ee402b8002291a010c97900030014000401f86320a74004850b025e066c0b381790091002600f8c7100123a4c1f88005008a0e441c480d5024600aa004ce930012007c63889170041002600681891d26007c638850b0011011600e878f14c100fe2388012803f0dec02c803100d1004628e800c801700145c540018002014c2dc8045003e014c00085af143a1dec3b9866d2036002c5ec8bf117da00fc5f3400b8016014c00085af0772011400f85d900222f6c03e84a4802328743b9901b0ef619b469b805d00222faa022c0530016013c000402b97f619341c480fd01aa13048ae800d0556157c0ad802a803f014c005800109e20e62005c00100a601bc0ff820f10a20254000805300de0824030820c8003002c00f864100ce02fc314801d0c8a1dcc80d80010072228c3284001803e0074029800103c211f4048400b8c82007c0338053002613dc153805f0015007e00f804480a70204097805700a602042858bfd0632107202bc0630c82015c018805880c705840c78229001a058428d8bd48047147c006400f8a360036002801d1416003c031800d004641ac65e80430b6a2edc1d58bc700d62f2a031c00f000a007450585bb1791010e72186230a1a41ac14e879706ba010a007c063000a0194006800f0f1e1ebc5e7400f803a003c00f89f480cb007400280b10062282a004c55d0ac600248734063800a2f42011c07100c602c403980230026003428785bb00ee2a7c31a86150a0600145e58bb70f42019203bc005179101ce002821080e3001404080c917a1008e00e802280c70014018801d1415017e282806280b70fbc009405587da004a026c3f5002500f61f580128043141408d4013802600740518076802701ec009804d013d004e052803d013e01ec0028013014200840f0801f0761) (q (ReplayFast.packedGroup 4 0x27aa001c005001a02b4001400d800e01b400c800d00f6008400983df003e178c7fe4019803a2842009c02700f6001c010801500360102006c07b000e0084036807d001a004c04085e30032192400a8adf00c9006600e800700f201ca009ce3f001b01f40668007003a01b400c800d01021804024803d11c600ba006c01d000e006403e807b00420024009845b08ca119c007800d0a5e3fac0198fe48027001c06b807b0026175c301804f1b29004e00e8007003201f4066800900f601b401880390026008c2b14025803a281a011c46b07f5004e013807b000e00840048041009a0054296800f20823faa008c01d141d002e00289d280130184003c00500f60044037806b000e003c03b800910b60044005806f11a6007c6ca80f9092a116c0338ffc8013004400480070006189c2ae80230026010a011c52700220024003806f20b2008a009c8fb0a4e1572008c0770022001c007802b006a015a008c07b000e003c00980f900de234c012803713fe002402880770022149c82080830c2a12bc25881550076011425f802d00aa23ec679404588160df4797403b8e7e04a2008c007001e01dc03788d3004a00dc4ff801100a200ec03a84bf0976102c799403b80ee001c007855d10b6042a012c26b0027001c00780770802216c6ca400980ee) (ReplayFast.packedGroup 2 0x63000201b403d80050006002400380270016001c025400b8042006400f801d00820054296802900e601fc4ff400180da003c001807b000e009c002801d0042002c00c801f03c601340208001002a00fc10d8011004a175400b8fa903e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35135 : (runProg 6 (evenMask 217) (s35135,get4 s35135 0) p35135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h55 h64 h76 h80 h87 h94 h100 h106 h109 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,(R Z7836 u55 55),(R u1 Z3 1)⟩,⟨Z897,(R Z5088 u27 27),Z897,Z897⟩,⟨Z1876,Z5514,Z1876,Z1876⟩,⟨(R u116 Z2923 116),Z6392,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4420 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1049,(R Z5209 u27 27),Z1049,Z1049⟩,⟨Z2058,(R Z5652 u127 127),Z2058,Z2058⟩,⟨Z3373,Z6813,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),Z4663,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5325 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z5819 u109 109) u117 117),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3610,(R Z7021 u55 55),Z3610,Z3610⟩⟩,⟨⟨(R Z650 u109 109),Z4968,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1614,(R Z5425 u27 27),Z1614,Z1614⟩,⟨(R u116 Z2598 116),Z6068,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3875,(R Z7454 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5108,Z915,Z915⟩,⟨Z1928,(R Z5568 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4486 u100 100),Z287,Z287⟩,⟨Z1103,Z5240,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5696 u100 100),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3427,Z6889,Z3427,Z3427⟩⟩,⟨⟨(R Z461 u12 12),Z4703,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5357 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5835 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3668,Z7153,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z710 7),Z5006,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5446 u27 27) u100 100) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6148,Z2656,Z2656⟩,⟨Z4103,Z7496,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4322 u27 27) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u87 87),(R Z5136 u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1974 u110 110),Z5601,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,Z6584,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),(R Z4590 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,Z5735,Z2200,Z2200⟩,⟨Z3501,Z6920,Z3501,Z3501⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4918,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5387,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5852 u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3763,(R Z7247 u55 55),Z3763,Z3763⟩⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨(R Z1761 u100 100),(R Z5478 u27 27),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6240,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨(R Z4142 u100 100),(R Z7681 u55 55),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4360 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1003 116),Z5181,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2019 71),(R Z5630 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,(R Z6672 u55 55),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),(R Z4627 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1221,(R Z5306 u127 127),Z1221,Z1221⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z3548,Z6975,Z3548,Z3548⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4948 u117 117),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1555,Z5405,Z1555,Z1555⟩,⟨(R (R Z2505 u80 80) u128 128),Z5996,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3827,(R Z7295 u80 80),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),Z5068,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,(R Z5496 u27 27),Z1817,Z1817⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6316 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4192,Z7777,Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4252 u127 127),(R Z7847 u55 55),(R u1 Z7 1)⟩,⟨Z903,(R Z5093 u27 27),Z903,Z903⟩,⟨Z1893,(R (R Z5524 u100 100) u109 109),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6416,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4436,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5218 u27 27) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2071,(R (R Z5662 u100 100) u127 127),Z2071,Z2071⟩,⟨Z3382,Z6834,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z405 1),(R Z4670 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),Z5341,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2280 106),(R Z5823 u109 109),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3632,(R Z7033 u55 55),Z3632,Z3632⟩⟩,⟨⟨Z654,Z4980,Z654,Z654⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5432 u27 27),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6084,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3883,(R Z7458 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5118,Z940,Z940⟩,⟨(R u46 Z1935 46),Z5579,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3019 57),(R Z6492 u55 55),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z291,(R Z4522 u109 109),Z291,Z291⟩,⟨Z1109,(R Z5246 u127 127),Z1109,Z1109⟩,⟨(R u106 Z2164 106),Z5718,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R u106 Z476 106),(R Z4716 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1385,(R Z5365 u109 109),Z1385,Z1385⟩,⟨Z2402,(R Z5839 u117 117),Z2402,Z2402⟩,⟨Z3691,(R Z7166 u55 55),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z719 7),(R Z5011 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R (R Z5451 u27 27) u100 100),Z1706,Z1706⟩,⟨Z2665,(R Z6176 u80 80),Z2665,Z2665⟩,⟨Z4116,Z7548,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4328 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z973,Z5158,Z973,Z973⟩,⟨(R u7 Z1981 7),Z5606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6604,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4595,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1187,(R (R Z5288 u109 109) u117 117),Z1187,Z1187⟩,⟨Z2210,Z5740,Z2210,Z2210⟩,⟨Z3519,(R Z6931 u55 55),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z525 76),Z4926,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1458,(R Z5392 u109 109),Z1458,Z1458⟩,⟨(R u46 Z2456 46),(R Z5861 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3780,(R Z7264 u55 55),Z3780,Z3780⟩⟩,⟨⟨Z782,(R Z5041 u127 127),Z782,Z782⟩,⟨Z1779,(R (R Z5482 u27 27) u109 109),Z1779,Z1779⟩,⟨Z2738,Z6260,Z2738,Z2738⟩,⟨Z4162,(R Z7704 u55 55),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4369,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1012 116),(R Z5191 u127 127),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2024,(R Z5634 u117 117),Z2024,Z2024⟩,⟨Z3326,(R Z6700 u55 55),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z4642 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1225,(R Z5311 u127 127),Z1225,Z1225⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨Z3564,(R Z6981 u55 55),Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4954 u27 27) u100 100),Z599,Z599⟩,⟨(R Z1579 u27 27),Z5409,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 Z2518 57),Z6012,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3831,Z7340,Z3831,Z3831⟩⟩,⟨⟨Z864,(R Z5072 u127 127),Z864,Z864⟩,⟨Z1823,(R Z5500 u27 27),Z1823,Z1823⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6332 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4221 u109 109),Z7788,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4267 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z5097 u27 27),Z907,Z907⟩,⟨(R Z1919 u109 109),(R Z5551 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2954 121),Z6432,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4443,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5226,Z1077,Z1077⟩,⟨(R Z2078 u100 100),(R (R Z5679 u100 100) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3388,Z6865,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z422 65),Z4676,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5346,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2297 46),(R (R Z5827 u109 109) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3645,(R Z7074 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z683,(R Z4987 u117 117),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5437 u27 27),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2643 116),Z6108,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4062 u27 27),(R (R Z7467 u55 55) u80 80),(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4311 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,(R Z5123 u117 117),Z945,Z945⟩,⟨Z1954,(R Z5589 u100 100),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6512,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨(R Z1123 u94 94),(R (R Z5257 u100 100) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5727 u109 109),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3469,Z6898,Z3469,Z3469⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4730 u127 127),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1390 u92 92),(R Z5369 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2415,(R Z5843 u117 117),Z2415,Z2415⟩,⟨Z3732,(R Z7195 u80 80),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z725 7),(R Z5029 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R (R Z5456 u27 27) u109 109),Z1735,Z1735⟩,⟨(R u116 Z2697 116),Z6192,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4122,Z7615,Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4340 u27 27) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z981 28),(R Z5169 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1992 7),Z5620,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z6628 u55 55),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4603,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5294 u117 117),Z1198,Z1198⟩,⟨Z2216,(R Z5751 u127 127),Z2216,Z2216⟩,⟨Z3527,(R Z6942 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z538,Z4931,Z538,Z538⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5396 u109 109) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2463,Z5960,Z2463,Z2463⟩,⟨Z3789,Z7273,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),Z5057,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5486 u27 27) u109 109),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z6276,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4172,Z7714,Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z160,(R Z4392 u109 109),Z160,Z160⟩,⟨Z1025,(R Z5196 u100 100),Z1025,Z1025⟩,⟨Z2041,Z5641,Z2041,Z2041⟩,⟨Z3341,Z6757,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4647 u109 109) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u87 87),(R Z5316 u27 27),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨Z3585,Z6988,Z3585,Z3585⟩⟩,⟨⟨Z621,(R Z4959 u27 27),Z621,Z621⟩,⟨(R Z1600 u87 87),Z5415,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u121 Z2547 121),Z6032,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R Z7425 u80 80),Z3854,Z3854⟩⟩,⟨⟨Z879,Z5077,Z879,Z879⟩,⟨Z1831,(R (R (R Z5505 u27 27) u117 117) u127 127),Z1831,Z1831⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z6352,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z4227,(R Z7811 u55 55),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4282 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,(R (R Z5101 u27 27) u127 127),Z911,Z911⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5562 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,(R Z4467 u127 127),Z267,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5234 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2083,Z2083⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R Z4691 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5351 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R (R Z5831 u109 109) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3656,(R Z7127 u55 55),Z3656,Z3656⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4995 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5441 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),Z6124,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4092 u109 109),(R (R Z7482 u55 55) u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u87 87),(R Z5127 u100 100),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1963,(R Z5593 u100 100),Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z6532 u55 55),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4543,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u94 94),(R Z5277 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R (R Z5731 u109 109) u127 127),Z2189,Z2189⟩,⟨Z3473,Z6910,Z3473,Z3473⟩⟩,⟨⟨(R u106 Z486 106),Z4910,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u28 Z1405 28),Z5383,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2434,(R Z5848 u117 117),Z2434,Z2434⟩,⟨Z3754,Z7231,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z748 71),(R Z5033 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1755 106),(R Z5474 u27 27),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2705 116),Z6216,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨(R Z4130 u27 27),Z7657,(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4347 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,(R Z5174 u117 117),Z997,Z997⟩,⟨(R u71 Z2012 71),(R Z5625 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,(R Z6652 u55 55),Z3318,Z3318⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4620 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1206,Z5301,Z1206,Z1206⟩,⟨Z2224,(R (R Z5792 u109 109) u117 117),Z2224,Z2224⟩,⟨Z3534,Z6953,Z3534,Z3534⟩⟩,⟨⟨(R u76 Z581 76),Z4941,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1496 u94 94),Z5400,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2485,Z5976,Z2485,Z2485⟩,⟨Z3806,(R Z7282 u55 55),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z845 65),(R Z5061 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),(R (R Z5490 u27 27) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2815 126),(R Z6296 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4184,(R Z7731 u55 55),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4408 u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1041,(R Z5204 u117 117),Z1041,Z1041⟩,⟨Z2049,(R Z5646 u127 127),Z2049,Z2049⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),Z4652,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1233 u87 87),(R Z5321 u27 27),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2259,(R Z5815 u127 127),Z2259,Z2259⟩,⟨Z3594,(R Z7015 u55 55),Z3594,Z3594⟩⟩,⟨⟨Z631,(R Z4964 u27 27),Z631,Z631⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5419 u27 27) u100 100),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6048,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3861,(R Z7440 u80 80),Z3861,Z3861⟩⟩,⟨⟨Z887,Z5082,Z887,Z887⟩,⟨(R Z1842 u52 52),(R Z5509 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2914,Z6372,Z2914,Z2914⟩,⟨(R Z4240 u117 117),(R Z7826 u55 55),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4249 u127 127),(R Z7839 u55 55),(R u1 Z4 1)⟩,⟨Z899,(R Z5089 u27 27),Z899,Z899⟩,⟨Z1879,(R Z5517 u117 117),Z1879,Z1879⟩,⟨(R Z2928 u128 128),(R Z6400 u55 55),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z194,(R Z4424 u100 100),Z194,Z194⟩,⟨Z1054,(R (R Z5210 u27 27) u100 100),Z1054,Z1054⟩,⟨Z2059,(R (R Z5655 u100 100) u109 109),Z2059,Z2059⟩,⟨Z3375,Z6815,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z4666,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z5326 u27 27) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,(R Z5820 u109 109),Z2274,Z2274⟩,⟨Z3611,Z7024,Z3611,Z3611⟩⟩,⟨⟨(R Z651 u109 109),(R Z4971 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1623 28),(R (R Z5427 u27 27) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 Z2602 116),Z6072,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3880,(R Z7455 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4295,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,(R Z5111 u117 117),Z916,Z916⟩,⟨(R u46 Z1929 46),Z5569,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,(R Z4495 u100 100),Z288,Z288⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5697 u100 100) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3428,Z6890,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z469 76),(R Z4707 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1378,(R Z5358 u100 100),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5836 u109 109) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3670,Z7154,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),Z5007,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R (R Z5447 u27 27) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6152,Z2657,Z2657⟩,⟨(R Z4108 u117 117),Z7498,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4323 u27 27) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5137 u100 100) u127 127),Z970,Z970⟩,⟨(R Z1975 u110 110),Z5602,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u28 Z3081 28),Z6588,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4591 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5284 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,Z5736,Z2202,Z2202⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4919,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5389 u127 127),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R Z2452 u127 127),Z5854,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3775,Z7258,Z3775,Z3775⟩⟩,⟨⟨(R Z779 u12 12),(R Z5038 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,(R Z5479 u27 27),Z1765,Z1765⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6244,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨(R Z4144 u100 100),(R Z7684 u55 55),(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4363 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1006 116),(R Z5188 u117 117),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2021 71),(R (R Z5631 u109 109) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,Z6676,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z338 7),(R Z4628 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨Z2235,Z5797,Z2235,Z2235⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4949,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1557,Z5406,Z1557,Z1557⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6000,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3828,(R Z7298 u80 80),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),(R Z5069 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5497 u27 27),Z1819,Z1819⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6320 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4200,Z7778,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4255 u27 27),(R Z7850 u55 55),(R u1 Z12 1)⟩,⟨Z904,(R (R Z5094 u27 27) u109 109),Z904,Z904⟩,⟨Z1894,(R Z5529 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6420,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5221 u27 27) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2072,(R (R Z5672 u100 100) u109 109),Z2072,Z2072⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z415 65),(R Z4671 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z5824 u109 109) u117 117),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3633,(R Z7052 u55 55),Z3633,Z3633⟩⟩,⟨⟨Z657,(R Z4983 u109 109),Z657,Z657⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5434 u27 27),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6092,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3884,(R (R Z7460 u55 55) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4303,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u27 27),(R Z5119 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1937,(R (R Z5583 u117 117) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6500,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4523 u109 109),Z293,Z293⟩,⟨Z1114,(R Z5249 u100 100),Z1114,Z1114⟩,⟨(R u106 Z2171 106),Z5722,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4720 u117 117) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1387,Z5366,Z1387,Z1387⟩,⟨Z2404,Z5840,Z2404,Z2404⟩,⟨Z3696,(R Z7169 u55 55),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z720 7),(R Z5021 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5452 u27 27) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2693 116),Z6180,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4118 u127 127),(R Z7563 u55 55),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4334 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z975 28),(R Z5161 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1984 7),(R Z5617 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),Z6612,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4596,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R Z5290 u109 109),Z1193,Z1193⟩,⟨Z2212,Z5741,Z2212,Z2212⟩,⟨Z3521,(R Z6935 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z526 76),Z4928,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1461,(R (R Z5393 u109 109) u117 117),Z1461,Z1461⟩,⟨(R u46 Z2458 46),(R Z5862 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩,⟨⟨(R Z783 u12 12),Z5045,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1787,(R (R Z5483 u27 27) u109 109),Z1787,Z1787⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6264,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z4164,Z7705,Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4387,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1015 116),(R Z5192 u127 127),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2030,Z5636,Z2030,Z2030⟩,⟨Z3328,(R Z6708 u55 55),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),(R Z4643 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1226,(R Z5312 u127 127),Z1226,Z1226⟩,⟨Z2239,(R Z5801 u127 127),Z2239,Z2239⟩,⟨Z3566,Z6984,Z3566,Z3566⟩⟩,⟨⟨Z609,(R Z4955 u27 27),Z609,Z609⟩,⟨Z1580,(R Z5412 u117 117),Z1580,Z1580⟩,⟨(R u121 Z2535 121),Z6016,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3835,Z7366,Z3835,Z3835⟩⟩,⟨⟨Z873,(R Z5073 u27 27),Z873,Z873⟩,⟨Z1825,(R (R Z5502 u27 27) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6336 u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4222 u109 109),Z7791,(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4268 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R (R Z5098 u27 27) u117 117),Z908,Z908⟩,⟨(R Z1920 u117 117),Z5552,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6436,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4447,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5227 u109 109),Z1079,Z1079⟩,⟨(R Z2079 u100 100),(R (R Z5680 u100 100) u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3390,Z6866,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),Z4683,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5347,Z1288,Z1288⟩,⟨(R u46 Z2299 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3647,(R (R Z7081 u55 55) u80 80),Z3647,Z3647⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4989,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5438 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2644 116),(R Z6112 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R Z4063 u27 27),(R Z7469 u80 80),(R Z4063 u27 27),(R Z4063 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4312 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,Z5124,Z947,Z947⟩,⟨Z1956,(R (R Z5590 u100 100) u109 109),Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z6516,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,Z4531,Z298,Z298⟩,⟨(R Z1124 u94 94),Z5261,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z5728 u109 109) u117 117),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3470,(R Z6900 u55 55),Z3470,Z3470⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4904,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R Z1391 u92 92),Z5370,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2418,Z5844,Z2418,Z2418⟩,⟨Z3733,(R Z7199 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z742 71),(R Z5030 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1743 106),(R Z5457 u27 27),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u116 Z2699 116),Z6200,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z4123,Z7624,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5170 u109 109),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5621 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6632,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4614,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1200,Z5296,Z1200,Z1200⟩,⟨Z2219,(R Z5789 u109 109),Z2219,Z2219⟩,⟨Z3528,(R Z6943 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z545,(R Z4933 u117 117),Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),Z5397,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z5964,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3801,Z7274,Z3801,Z3801⟩⟩,⟨⟨(R u1 Z823 1),(R Z5058 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R (R Z5487 u27 27) u109 109) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2809 126),Z6280,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4173 u117 117),(R Z7717 u55 55),(R Z4173 u117 117),(R Z4173 u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4405 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1027,Z5199,Z1027,Z1027⟩,⟨Z2042,(R Z5642 u127 127),Z2042,Z2042⟩,⟨Z3351,Z6761,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4648 u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u87 87),(R Z5318 u27 27),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2247,(R Z5806 u127 127),Z2247,Z2247⟩,⟨Z3586,(R Z6991 u55 55),Z3586,Z3586⟩⟩,⟨⟨Z623,(R Z4960 u27 27),Z623,Z623⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5416 u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6036,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3858,(R (R Z7433 u55 55) u80 80),Z3858,Z3858⟩⟩,⟨⟨Z882,Z5079,Z882,Z882⟩,⟨Z1833,(R Z5506 u27 27),Z1833,Z1833⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6356,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4231,Z7812,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4286,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z912,Z5102,Z912,Z912⟩,⟨Z1924,(R Z5563 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,(R Z4469 u100 100),Z268,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5235 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5687 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z6886 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R Z4692 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5354 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5832 u109 109) u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3661,Z7141,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5003,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5442 u27 27) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6128,Z2651,Z2651⟩,⟨Z4096,(R Z7483 u80 80),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4319 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u87 87),(R (R Z5130 u100 100) u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1966,(R (R Z5594 u100 100) u117 117),Z1966,Z1966⟩,⟨(R u121 Z3058 121),Z6572,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4547,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z5278,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z5732,Z2194,Z2194⟩,⟨Z3488,Z6911,Z3488,Z3488⟩⟩,⟨⟨Z493,(R Z4913 u109 109),Z493,Z493⟩,⟨(R u28 Z1407 28),Z5384,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5849 u117 117) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3756,(R Z7237 u55 55),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R Z5034 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1756 106),(R Z5475 u27 27),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u116 Z2707 116),Z6224,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨(R Z4131 u27 27),Z7668,(R Z4131 u27 27),(R Z4131 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4350 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5175,Z999,Z999⟩,⟨(R u71 Z2013 71),(R Z5626 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩,⟨⟨Z334,(R Z4622 u109 109),Z334,Z334⟩,⟨Z1207,(R Z5302 u127 127),Z1207,Z1207⟩,⟨Z2226,(R Z5793 u109 109),Z2226,Z2226⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z587 76),(R Z4944 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1497 u94 94),Z5401,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5980,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3809,(R Z7286 u55 55),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z847 65),Z5064,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1814 u100 100),(R Z5491 u27 27),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2816 126),(R Z6300 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4189,Z7769,Z4189,Z4189⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4415,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨Z2052,(R Z5648 u117 117),Z2052,Z2052⟩,⟨Z3357,Z6803,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5322 u27 27),Z1235,Z1235⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5816 u127 127),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3595,Z7016,Z3595,Z3595⟩⟩,⟨⟨Z646,(R (R Z4965 u27 27) u127 127),Z646,Z646⟩,⟨Z1606,(R Z5420 u27 27),Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),Z6052,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3862,(R Z7441 u80 80),Z3862,Z3862⟩⟩,⟨⟨Z891,(R Z5084 u117 117),Z891,Z891⟩,⟨(R Z1844 u52 52),Z5510,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2916 116),Z6376,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4244,Z7827,Z4244,Z4244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4250 u127 127),Z7843,(R u1 Z5 1)⟩,⟨Z901,(R (R Z5090 u27 27) u100 100),Z901,Z901⟩,⟨Z1885,Z5518,Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6404,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1071 u87 87) u117 117),(R (R Z5214 u27 27) u109 109),(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z2064,(R Z5656 u100 100),Z2064,Z2064⟩,⟨Z3376,Z6831,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),Z4667,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2275 76),(R Z5821 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3613,(R Z7026 u55 55),Z3613,Z3613⟩⟩,⟨⟨Z652,Z4972,Z652,Z652⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5429 u27 27),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2611 u122 122),Z6076,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3881,(R Z7456 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4298 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5115 u100 100),Z917,Z917⟩,⟨Z1931,(R Z5571 u127 127),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u122 122),Z6480,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z289,(R Z4508 u100 100),Z289,Z289⟩,⟨Z1106,(R Z5243 u117 117),Z1106,Z1106⟩,⟨(R u121 Z2123 121),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4714 u117 117),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1381,(R (R Z5359 u100 100) u117 117),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5837 u109 109) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3671,(R Z7157 u55 55),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R Z5448 u27 27) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6168 u55 55),Z2658,Z2658⟩,⟨Z4114,Z7508,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4324 u27 27) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R Z5140 u109 109),Z971,Z971⟩,⟨(R Z1976 u110 110),Z5603,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6592,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4592 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5285 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2206,(R Z5737 u127 127),Z2206,Z2206⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨(R Z519 u27 27),Z4923,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5390 u109 109),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5855,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3776,Z7261,Z3776,Z3776⟩⟩,⟨⟨(R Z780 u12 12),Z5039,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1771,(R (R Z5480 u27 27) u127 127),Z1771,Z1771⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6248,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨Z4154,Z7698,Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4367 u27 27) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R (R Z5189 u117 117) u127 127),Z1008,Z1008⟩,⟨(R u71 Z2022 71),Z5632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3324,Z6680,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z339 7),(R Z4631 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R Z5309 u117 117) u127 127),Z1223,Z1223⟩,⟨Z2236,(R Z5798 u117 117),Z2236,Z2236⟩,⟨Z3551,Z6978,Z3551,Z3551⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4950,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1568,(R Z5407 u127 127),Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z6004,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3829,(R Z7303 u80 80),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),Z5070,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5498 u27 27) u127 127),Z1820,Z1820⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6324 u80 80),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4204,Z7779,Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4263,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z905,(R Z5095 u27 27),Z905,Z905⟩,⟨Z1897,(R Z5534 u109 109),Z1897,Z1897⟩,⟨(R u57 Z2946 57),Z6424,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4440 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5222,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2076,(R Z5673 u100 100),Z2076,Z2076⟩,⟨Z3385,Z6851,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z418 65),(R Z4672 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5344 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z5825 u109 109),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3642,Z7059,Z3642,Z3642⟩⟩,⟨⟨(R u46 Z659 46),Z4984,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5435 u27 27) u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z6100 u55 55),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3886,(R Z7464 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u27 27),Z5120,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1947 u54 54),(R Z5585 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3021 57),Z6504,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R Z4524 u109 109),Z294,Z294⟩,⟨Z1115,(R (R Z5250 u100 100) u109 109),Z1115,Z1115⟩,⟨(R u106 Z2177 106),(R Z5725 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z478 76),Z4722,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1388 u92 92),Z5367,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2407,Z5841,Z2407,Z2407⟩,⟨Z3716,(R Z7171 u55 55),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z722 7),Z5022,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R (R (R Z5453 u27 27) u100 100) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2694 116),Z6184,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4120 u127 127),Z7585,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4336 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z976,(R Z5165 u109 109),Z976,Z976⟩,⟨(R u7 Z1986 7),Z5618,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z6616,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4599,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R (R Z5291 u109 109) u127 127),Z1195,Z1195⟩,⟨Z2213,Z5744,Z2213,Z2213⟩,⟨Z3522,(R Z6937 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z529 76),(R Z4929 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5394 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2459,(R Z5868 u127 127),Z2459,Z2459⟩,⟨Z3786,Z7267,Z3786,Z3786⟩⟩,⟨⟨Z811,(R Z5052 u117 117),Z811,Z811⟩,⟨Z1788,(R (R (R Z5484 u27 27) u109 109) u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6268,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z4168,Z7707,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4390 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1017 u92 92),Z5194,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2035,(R Z5637 u127 127),Z2035,Z2035⟩,⟨Z3333,Z6713,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),(R Z4644 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1227,(R Z5314 u27 27),Z1227,Z1227⟩,⟨Z2240,Z5802,Z2240,Z2240⟩,⟨Z3568,Z6986,Z3568,Z3568⟩⟩,⟨⟨Z615,(R Z4957 u27 27),Z615,Z615⟩,⟨Z1582,(R Z5413 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3839,Z7379,Z3839,Z3839⟩⟩,⟨⟨Z875,Z5075,Z875,Z875⟩,⟨Z1827,(R (R Z5503 u27 27) u117 117),Z1827,Z1827⟩,⟨Z2878,(R Z6340 u80 80),Z2878,Z2878⟩,⟨(R Z4223 u109 109),(R Z7793 u55 55),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4271,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5099 u27 27),Z909,Z909⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5559 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4448,Z247,Z247⟩,⟨Z1082,Z5229,Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R (R (R Z5683 u100 100) u109 109) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3412,Z6878,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),Z4687,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1290 28),(R Z5348 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u46 Z2304 46),(R Z5829 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3649,(R Z7117 u55 55),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4991 u100 100),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R (R Z5439 u27 27) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),Z6116,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z4064 u27 27),(R Z7470 u80 80),(R Z4064 u27 27),(R Z4064 u27 27)⟩⟩⟩,⟨⟨⟨Z35,(R Z4313 u27 27),Z35,Z35⟩,⟨Z952,Z5125,Z952,Z952⟩,⟨Z1957,(R Z5591 u100 100),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z6520,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4535,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u94 94),(R Z5264 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5729 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3471,Z6905,Z3471,Z3471⟩⟩,⟨⟨(R u106 Z484 106),(R Z4906 u27 27),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1392 u92 92),Z5371,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2423,Z5845,Z2423,Z2423⟩,⟨Z3738,(R (R Z7201 u55 55) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z745 71),(R Z5031 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z5462 u27 27),Z1744,Z1744⟩,⟨(R u116 Z2701 116),Z6208,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z4124,Z7639,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4343 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z984 28),Z5172,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),Z5622,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6636,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4618 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R Z5297 u127 127),Z1203,Z1203⟩,⟨Z2220,(R Z5790 u109 109),Z2220,Z2220⟩,⟨Z3530,(R (R Z6945 u55 55) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z574 76),(R Z4937 u27 27),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,Z5398,Z1487,Z1487⟩,⟨Z2472,Z5968,Z2472,Z2472⟩,⟨Z3803,(R Z7277 u55 55),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z840 65),Z5059,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,(R Z5488 u27 27),Z1805,Z1805⟩,⟨(R u126 Z2812 126),Z6284,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4176 u117 117),(R Z7726 u55 55),(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4406 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1032,(R Z5200 u109 109),Z1032,Z1032⟩,⟨Z2044,(R Z5643 u117 117),Z2044,Z2044⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),Z4650,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u87 87),(R (R Z5319 u27 27) u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨Z3589,Z7003,Z3589,Z3589⟩⟩,⟨⟨Z625,(R (R Z4962 u27 27) u117 117),Z625,Z625⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5417 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2560,Z6040,Z2560,Z2560⟩,⟨Z3859,(R Z7436 u80 80),Z3859,Z3859⟩⟩,⟨⟨Z884,(R Z5080 u109 109),Z884,Z884⟩,⟨Z1836,(R (R Z5507 u27 27) u127 127),Z1836,Z1836⟩,⟨(R u116 Z2910 116),Z6360,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4232,(R Z7814 u55 55),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4287,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,(R Z5103 u100 100),Z913,Z913⟩,⟨Z1925,(R Z5564 u109 109),Z1925,Z1925⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,(R Z4478 u100 100),Z269,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z5238,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z5691 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,Z6887,Z3424,Z3424⟩⟩,⟨⟨Z436,(R Z4695 u117 117),Z436,Z436⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5355 u100 100) u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5833 u109 109) u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3663,Z7149,Z3663,Z3663⟩⟩,⟨⟨Z705,(R Z5004 u109 109),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5443 u27 27) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6136,Z2652,Z2652⟩,⟨Z4098,(R (R Z7485 u55 55) u80 80),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4320 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R Z5132 u100 100),Z967,Z967⟩,⟨(R Z1971 u110 110),(R Z5596 u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),Z6576,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4548,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),Z5279,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z5733,Z2196,Z2196⟩,⟨Z3498,Z6912,Z3498,Z3498⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4914,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),Z5385,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2449 u109 109),Z5850,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3757,Z7239,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5035 u109 109) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R Z5476 u27 27),Z1757,Z1757⟩,⟨(R u116 Z2710 116),(R Z6232 u55 55),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z4136,Z7669,Z4136,Z4136⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4354 u27 27) u117 117),Z87,Z87⟩,⟨(R u116 Z1000 116),Z5176,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2016 71),(R Z5627 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3320,Z6660,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R Z4623 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1208,(R Z5303 u117 117),Z1208,Z1208⟩,⟨Z2230,(R Z5794 u109 109),Z2230,Z2230⟩,⟨Z3546,Z6965,Z3546,Z3546⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4945,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1498 u94 94),(R Z5402 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5984,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3823,(R Z7289 u55 55),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),(R Z5065 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u100 100),(R Z5492 u27 27),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2818 126),(R Z6304 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4190,Z7771,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4416,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1046,(R Z5207 u127 127),Z1046,Z1046⟩,⟨Z2053,(R (R Z5649 u117 117) u127 127),Z2053,Z2053⟩,⟨Z3359,Z6807,Z3359,Z3359⟩⟩,⟨⟨(R Z386 u80 80),Z4655,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),(R (R Z5323 u27 27) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2269 106),(R Z5817 u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3596,Z7017,Z3596,Z3596⟩⟩,⟨⟨(R Z647 u109 109),Z4966,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1611 28),(R (R Z5423 u27 27) u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6056,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3866,(R (R Z7443 u55 55) u80 80),Z3866,Z3866⟩⟩,⟨⟨Z892,Z5085,Z892,Z892⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R u116 Z2917 116),Z6380,(R u116 Z2917 116),(R u116 Z2917 116)⟩,⟨Z4246,(R Z7829 u55 55),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4251 u127 127),(R Z7845 u55 55),(R u1 Z6 1)⟩,⟨Z902,(R Z5091 u27 27),Z902,Z902⟩,⟨Z1888,(R Z5520 u127 127),Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z6408,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4435,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5215 u27 27),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2070,(R Z5661 u100 100),Z2070,Z2070⟩,⟨Z3380,Z6832,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z404 1),Z4668,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R Z5340 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2278 76),(R (R Z5822 u109 109) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3620,(R Z7030 u55 55),Z3620,Z3620⟩⟩,⟨⟨Z653,(R Z4975 u117 117),Z653,Z653⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5431 u27 27) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2613,Z6080,Z2613,Z2613⟩,⟨Z3882,(R Z7457 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4299 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u27 27),Z5116,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u46 Z1933 46),Z5575,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨Z290,Z4519,Z290,Z290⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z5717 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u106 Z473 106),(R Z4715 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1384,(R Z5361 u100 100),Z1384,Z1384⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨Z3689,Z7158,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R Z5449 u27 27) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6172,Z2659,Z2659⟩,⟨Z4115,Z7518,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4327 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z972 28),Z5146,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,(R Z5604 u117 117),Z1977,Z1977⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z6600 u55 55),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4594,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5286 u109 109),Z1182,Z1182⟩,⟨Z2207,Z5738,Z2207,Z2207⟩,⟨Z3506,Z6928,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z522 76),(R Z4925 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1447,(R Z5391 u109 109),Z1447,Z1447⟩,⟨Z2454,(R Z5858 u117 117),Z2454,Z2454⟩,⟨Z3778,Z7262,Z3778,Z3778⟩⟩,⟨⟨(R Z781 u12 12),Z5040,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1773,(R (R Z5481 u27 27) u109 109),Z1773,Z1773⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6252,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,⟨(R Z4160 u109 109),Z7701,(R Z4160 u109 109),(R Z4160 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4368 u27 27) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1009 116),Z5190,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u71 Z2023 71),Z5633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z6688 u55 55),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4635 u109 109) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2237,Z5799,Z2237,Z2237⟩,⟨Z3563,Z6979,Z3563,Z3563⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4953 u27 27),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1574 u27 27),(R Z5408 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2512 57),Z6008,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3830,Z7338,Z3830,Z3830⟩⟩,⟨⟨Z859,Z5071,Z859,Z859⟩,⟨Z1822,(R (R Z5499 u27 27) u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6328 u80 80),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4211,Z7787,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4264,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z906,(R Z5096 u27 27),Z906,Z906⟩,⟨Z1898,(R Z5538 u117 117),Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6428,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4441,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5223 u100 100),Z1076,Z1076⟩,⟨(R Z2077 u100 100),(R Z5674 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3386,Z6852,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z421 65),Z4675,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5345,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R Z5826 u109 109),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3644,(R Z7073 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨Z1659,(R Z5436 u27 27),Z1659,Z1659⟩,⟨(R u116 Z2640 116),Z6104,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4056,(R Z7465 u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z943 u27 27),Z5121,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1951,(R Z5587 u100 100),Z1951,Z1951⟩,⟨(R u57 Z3029 57),Z6508,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z295,Z4527,Z295,Z295⟩,⟨Z1118,(R Z5256 u100 100),Z1118,Z1118⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5726 u109 109),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3449,Z6897,Z3449,Z3449⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4727 u127 127),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1389 u92 92),Z5368,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2413,(R Z5842 u127 127),Z2413,Z2413⟩,⟨Z3722,(R Z7191 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z723 7),Z5026,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),(R Z5455 u27 27),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2696 116),Z6188,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z4121,Z7614,Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4339 u27 27) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),(R (R Z5168 u109 109) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1990 7),Z5619,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6620,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4600,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,Z5292,Z1197,Z1197⟩,⟨Z2214,(R Z5746 u127 127),Z2214,Z2214⟩,⟨Z3524,(R Z6940 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z535,Z4930,Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5395 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,Z5956,Z2461,Z2461⟩,⟨Z3787,(R Z7271 u55 55),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5053 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R Z5485 u27 27) u109 109),Z1789,Z1789⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6272,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z4171,Z7713,Z4171,Z4171⟩⟩⟩,⟨⟨⟨Z141,(R Z4391 u109 109),Z141,Z141⟩,⟨Z1023,Z5195,Z1023,Z1023⟩,⟨Z2038,Z5638,Z2038,Z2038⟩,⟨Z3335,Z6725,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4646 u109 109) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5315 u27 27) u100 100),Z1228,Z1228⟩,⟨Z2241,Z5804,Z2241,Z2241⟩,⟨Z3581,Z6987,Z3581,Z3581⟩⟩,⟨⟨Z620,(R (R Z4958 u27 27) u109 109),Z620,Z620⟩,⟨Z1585,(R (R Z5414 u117 117) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2542 121),(R Z6028 u55 55),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3840,(R Z7382 u55 55),Z3840,Z3840⟩⟩,⟨⟨Z877,(R Z5076 u100 100),Z877,Z877⟩,⟨Z1829,(R (R Z5504 u27 27) u117 117),Z1829,Z1829⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z6348 u55 55) u80 80),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨(R Z4224 u109 109),(R Z7802 u55 55),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4280,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5100 u27 27),Z910,Z910⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5561 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6448 u55 55),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z259,Z4462,Z259,Z259⟩,⟨Z1088,(R Z5231 u117 117),Z1088,Z1088⟩,⟨(R Z2082 u100 100),(R (R Z5685 u100 100) u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5349,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,(R Z5830 u109 109),Z2310,Z2310⟩,⟨Z3651,Z7120,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4994 u100 100) u109 109),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5440 u27 27),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),Z6120,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4068,(R (R Z7473 u55 55) u80 80),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5126 u127 127),Z958,Z958⟩,⟨Z1962,(R Z5592 u100 100),Z1962,Z1962⟩,⟨(R u121 Z3047 121),Z6524,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4539 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),Z5266,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z5730 u109 109),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3472,Z6909,Z3472,Z3472⟩⟩,⟨⟨(R u106 Z485 106),Z4908,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1393,(R Z5382 u109 109),Z1393,Z1393⟩,⟨Z2432,(R Z5846 u127 127),Z2432,Z2432⟩,⟨Z3739,Z7224,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5032 u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1746 106),(R (R Z5473 u27 27) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2703 116),Z6212,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z4128,Z7655,Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4344 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z987 28),Z5173,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2010 71),(R Z5624 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),(R Z4619 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1205,Z5298,Z1205,Z1205⟩,⟨Z2222,(R Z5791 u109 109),Z2222,Z2222⟩,⟨Z3531,Z6947,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z576 76),(R Z4940 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1495 u94 94),(R Z5399 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2479 u64 64),(R Z5972 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3805,Z7278,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z843 65),Z5060,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5489 u27 27),Z1808,Z1808⟩,⟨(R u126 Z2813 126),(R Z6292 u55 55),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4180,(R Z7729 u55 55),Z4180,Z4180⟩⟩⟩,⟨⟨⟨Z164,(R Z4407 u117 117),Z164,Z164⟩,⟨Z1038,Z5203,Z1038,Z1038⟩,⟨Z2047,Z5645,Z2047,Z2047⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z366 71),Z4651,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u87 87),(R Z5320 u27 27),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2250,(R Z5810 u127 127),Z2250,Z2250⟩,⟨Z3591,Z7005,Z3591,Z3591⟩⟩,⟨⟨Z628,(R Z4963 u27 27),Z628,Z628⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5418 u27 27),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6044 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3860,(R Z7437 u80 80),Z3860,Z3860⟩⟩,⟨⟨Z885,Z5081,Z885,Z885⟩,⟨(R Z1839 u52 52),(R (R Z5508 u27 27) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2911 116),Z6368,(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨Z4235,Z7823,Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4291,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,(R Z5107 u109 109),Z914,Z914⟩,⟨(R u46 Z1926 46),(R (R Z5565 u109 109) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),Z6468,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,(R (R Z4483 u100 100) u109 109),Z270,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5239 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5692 u100 100) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3425,Z6888,Z3425,Z3425⟩⟩,⟨⟨Z440,Z4699,Z440,Z440⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5356 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3666,(R Z7151 u55 55),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z707 7),Z5005,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R (R Z5445 u27 27) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6140,Z2655,Z2655⟩,⟨Z4100,Z7490,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4321 u27 27) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u87 87),(R (R Z5134 u100 100) u117 117),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1972 u110 110),(R Z5600 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3060 121),Z6580,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4551 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5281 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,(R Z5734 u117 117),Z2198,Z2198⟩,⟨Z3500,(R Z6916 u55 55),Z3500,Z3500⟩⟩,⟨⟨(R Z515 u12 12),Z4915,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1412 28),(R Z5386 u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5851 u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3762,Z7241,Z3762,Z3762⟩⟩,⟨⟨(R Z754 u80 80),Z5036,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1758 106),(R (R Z5477 u27 27) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6236 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4140,(R Z7672 u55 55),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4356 u27 27) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,(R Z5177 u127 127),Z1002,Z1002⟩,⟨(R u71 Z2018 71),(R (R Z5628 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z6664,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z4624 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1219,Z5305,Z1219,Z1219⟩,⟨Z2232,(R (R Z5795 u109 109) u127 127),Z2232,Z2232⟩,⟨Z3547,Z6973,Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4946,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z5988,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3826,(R Z7291 u55 55),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),Z5066,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u100 100),(R (R Z5493 u27 27) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2821 u117 117),(R Z6308 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4191,Z7772,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4419 u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1047,(R Z5208 u27 27),Z1047,Z1047⟩,⟨Z2055,Z5650,Z2055,Z2055⟩,⟨Z3372,Z6811,Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4659 u117 117),Z387,Z387⟩,⟨(R u57 Z1254 57),(R Z5324 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2271 106),(R Z5818 u109 109),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3609,Z7018,Z3609,Z3609⟩⟩,⟨⟨(R Z649 u109 109),(R Z4967 u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1612 28),(R Z5424 u27 27),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6060,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3868,(R Z7453 u80 80),Z3868,Z3868⟩⟩,⟨⟨Z894,(R Z5087 u127 127),Z894,Z894⟩,⟨Z1873,(R Z5513 u109 109),Z1873,Z1873⟩,⟨Z2920,Z6384,Z2920,Z2920⟩,⟨Z4247,(R Z7831 u55 55),Z4247,Z4247⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35135 ok35135)
