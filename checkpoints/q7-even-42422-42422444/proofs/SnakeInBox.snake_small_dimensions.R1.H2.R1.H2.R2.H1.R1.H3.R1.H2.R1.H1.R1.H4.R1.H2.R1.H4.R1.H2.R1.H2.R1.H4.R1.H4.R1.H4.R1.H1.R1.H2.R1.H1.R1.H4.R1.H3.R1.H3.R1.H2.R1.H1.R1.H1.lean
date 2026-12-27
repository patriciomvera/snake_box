import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s44367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 1026904285978066968) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192430) (lf 1035940072535146572) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025113761) (lf 7969714098252183502870) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 819738704393715736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 8855247895680004816936) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 720652914045222924) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 7305703374689027883040) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 8781505937789120135176) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449862207) (lf 7969930279830390702118) (lf 7449862207) (lf 7449862207))) (node (node (lf 5972893705) (lf 702645112806801432) (lf 5972893705) (lf 5972893705)) (node (lf 1499317) (lf 837769594302578742) (lf 1499317) (lf 1499317)) (node (lf 5973385241) (lf 8781442889593360089100) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 8781650082664010203198) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 8412526031313100505116) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 8634085149367948017748) (lf 1613893) (lf 1613893)) (node (lf 1603345245797105700) (lf 7674638250666331865110) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 385055) (lf 85771236081692) (lf 385055) (lf 385055)) (node (lf 8486322021408760414342) (lf 8855355982071061905448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921925) (lf 1071967769841221706) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796814) (lf 8191237162221244547104) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108525670547) (lf 102263910498362) (lf 117108525670547) (lf 117108525670547)) (node (lf 95119165653132) (lf 8043699249423435006004) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369477) (lf 1044953869933281288) (lf 48933972369477) (lf 48933972369477)) (node (lf 3514795) (lf 8781541985277836836906) (lf 3514795) (lf 3514795))) (node (node (lf 972865490711117960) (lf 7896017195049270280216) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309031) (lf 8265105215404137693238) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905995) (lf 1044953870201716748) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309881) (lf 1071984267817238596) (lf 3309881) (lf 3309881)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 8855392004271011168284) (lf 2885984291) (lf 2885984291)) (node (lf 5839052867) (lf 8486511197877514797142) (lf 5839052867) (lf 5839052867)) (node (lf 131407277777063) (lf 8191246163922941165590) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 1053936880133685292) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 7896017206044386557996) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968211596) (lf 7231790284410349322248) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175194289) (lf 1071984265401319456) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517438318590189256710) (lf 1026940571136852058) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 8265105214304626065460) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1044916486805815308) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 7969885249331675054128) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 8633895965198249279512) (lf 120409073868947) (lf 120409073868947)) (node (lf 991287) (lf 8634112154473037873206) (lf 991287) (lf 991287)) (node (lf 6510338139) (lf 8191075026037589147668) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 8781650092559614853200) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92368641532038) (lf 3506557) (lf 92368641532038) (lf 92368641532038)) (node (lf 88253503491431971867082756) (lf 1080949680529866780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399625) (lf 1053962167626055770) (lf 5436399625) (lf 5436399625)) (node (lf 1925227) (lf 7969849208440028119066) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 1026919680147488820) (lf 11879456909) (lf 11879456909)) (node (lf 90067113590792198824411146) (lf 8486457131592242069548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 7969714090555602108424) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 8191291207615796346916) (lf 958549) (lf 958549))) (node (node (lf 1253401) (lf 1080990363735162982) (lf 1253401) (lf 1253401)) (node (lf 62125695639569) (lf 1008905280631341108) (lf 62125695639569) (lf 62125695639569)) (node (lf 122060220711062) (lf 7674566187574735667212) (lf 122060220711062) (lf 122060220711062)) (node (lf 3440925) (lf 7674737351848366751806) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 954846691940007960) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325099) (lf 8634058113476532584506) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708908190) (lf 8781541973183208931348) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424597)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 10805829783) (lf 6641584557038233780252) (lf 10805829783) (lf 10805829783)) (node (lf 860289795624386718) (lf 8265105231896812109908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101272225) (lf 6272631657866327261206) (lf 15101272225) (lf 15101272225))) (node (node (lf 112711552868493) (lf 1008889888743620632) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120682653817520134) (lf 7822239234749645635624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243971) (lf 999876090942701580) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584210991) (lf 1044931881311010848) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801122323) (lf 1008906381418037302) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055082509) (lf 8855256909476329340980) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 7969876220142187741192) (lf 132505178579089) (lf 132505178579089)) (node (lf 210014103650366) (lf 7010555475006696325162) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88520954929289) (lf 6641602569237720039448) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532087) (lf 8486421108292781178934) (lf 1532087) (lf 1532087)) (node (lf 66526963769369) (lf 7969849200743446724620) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375405) (lf 8191246189211708604484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 810733702887145500) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778691653) (lf 8634112170965712289876) (lf 6778691653) (lf 6778691653)) (node (lf 15571132612) (lf 7305766419586253045782) (lf 15571132612) (lf 15571132612))) (node (node (lf 1187979) (lf 819747494782369803) (lf 1187979) (lf 1187979)) (node (lf 26940786663461) (lf 8412670153098246389800) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104516) (lf 5682227753418909384712) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1076488969238724782) (lf 7969885240535582031904) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117110136316053) (lf 1026937272333533268) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 8633995059783214399540) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623764) (lf 5903624713299868942348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227913) (lf 1044957170749915178) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 8486313005409049673752) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512784544503480342) (lf 8855401025763917086774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 7674521155976508391444) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473723) (lf 8781587036667273412678) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 963856090218020892) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 1035945570093285462) (lf 127007486173379) (lf 127007486173379)) (node (lf 130857454854310) (lf 8191327228716233981974) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 1140957193) (lf 819754097288069172) (lf 1140957193) (lf 1140957193)) (node (lf 97318121808009) (lf 8633886968994110799916) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (node (lf 132506789224625) (lf 1044928583044513828) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615582834835) (lf 1026943869671735392) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 8855401024664405458996) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 6493929530858903093260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 1044949474571059248) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 7896044216647034552344) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991285) (lf 7822338323837052616762) (lf 991285) (lf 991285)) (node (lf 6376054815) (lf 7010555462912068419604) (lf 6376054815) (lf 6376054815)) (node (lf 3490121) (lf 1071984269562069086) (lf 3490121) (lf 3490121)))) (node (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 125905424130211) (lf 8264916056523206393896) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973254153) (lf 8855464099248444571744) (lf 5973254153) (lf 5973254153)) (node (lf 1630363545429098570) (lf 7969876230037792391194) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 1053941275965161483) (lf 14026940553) (lf 14026940553)) (node (lf 102816082665643) (lf 963864886311043116) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 6493992579054663139336) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 1071984265669754916) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 126453166309478) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849709) (lf 1026919679140855860) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 7969732107153134878732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 8781541996272953114686) (lf 3178785) (lf 3178785))) (node (node (lf 87971467575444) (lf 8486466127796380549144) (lf 87971467575444) (lf 87971467575444)) (node (lf 104466155389082) (lf 1035930176930496570) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 8781587009179482718228) (lf 53332690018385) (lf 53332690018385)) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 401441) (lf 963886876543598676) (lf 401441) (lf 401441)) (node (lf 7181475939) (lf 7453232285785140805654) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828891648401546) (lf 810733704162213916) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 127004935774371) (lf 8412535045109425029160) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314800843) (lf 882802291840155696) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 7674701306558673305632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004465157) (lf 1053942377691824182) (lf 29139004465157) (lf 29139004465157)) (node (lf 1351106279510409228) (lf 8264979113515059462196) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080978823360118928) (lf 7969885227341442498568) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3187075) (lf 7231979454286396899370) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394325) (lf 7895981166252251250712) (lf 119307817394325) (lf 119307817394325)) (node (lf 1532051) (lf 8043735279319965663286) (lf 1532051) (lf 1532051)) (node (lf 123709622509721) (lf 7305793435686459179020) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178801) (lf 7969930296323065118788) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1409359877) (lf 1409359877)) (node (lf 123705863938193) (lf 8043600157037493141532) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311491) (lf 1053958869091172436) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718357668) (lf 8191210135125922136086) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1695889) (lf 92368037412904) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 981877085797302312) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 6493884492663606050824) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317723713584) (lf 1044946174962384928) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 954862087250813074) (lf 1080980468130512980) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 6493920523659648335884) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7674701315354766327856) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 6863008534118911098904) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 8412724203990356328502) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 7231817312605183361044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375425) (lf 8781650087062056714310) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 1400995) (lf 8634085118581622439964) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 8486511200076538052698) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789404901) (lf 7231844337501482516506) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731785) (lf 918833289358835764) (lf 2214731785) (lf 2214731785)) (node (lf 792726454291169416) (lf 7822239236948668891180) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 7674521149379438624776) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 7231979450987862016036) (lf 958563) (lf 958563))) (node (node (lf 118209782161559) (lf 123153356161035) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 8486484157588052852788) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 5903651734897633214476) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 8265060162915189489688) (lf 18143888236557) (lf 18143888236557)) (node (lf 991257) (lf 8043735281518988918842) (lf 991257) (lf 991257)) (node (lf 123710025195679) (lf 1044931880505704468) (lf 123710025195679) (lf 123710025195679)) (lf 3260747))) (node (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 125905692598437) (lf 7527082322370501181480) (lf 125905692598437) (lf 125905692598437)) (node (lf 1477229061658411016) (lf 1080987063925211232) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 13355938164155175485482) (lf 1044953871141240858) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7674638256168252833928) (lf 98965107179572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167038635) (lf 1035922480349102124) (lf 129205167038635) (lf 129205167038635)) (node (lf 7583965263) (lf 6494019600652427411464) (lf 7583965263) (lf 7583965263)) (node (lf 974903) (lf 7305766428382346068006) (lf 974903) (lf 974903))) (node (node (lf 48929945346057) (lf 131949449314315) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030833297) (lf 8855491096656953032756) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348761) (lf 1044928581433901068) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 7969930293024530235454) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 8265123213309972791320) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 8486457149184428113996) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 5903651740395191353366) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 14966841503) (lf 7822230220953321111580) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 8634058127770183745620) (lf 13356277955) (lf 13356277955)) (node (lf 7181459491) (lf 8781415873493153955862) (lf 7181459491) (lf 7181459491))) (node (node (lf 385041) (lf 1008892087498440732) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 819747499211669544) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 972881980969123902) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192058063) (lf 8781505950983259668512) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86321931657363) (lf 100064887242806) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390243469) (lf 8855274923874838855732) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (node (lf 3285391) (lf 8191210146121038413866) (lf 3285391) (lf 3285391))) (node (node (lf 7969714099905612644488) (lf 6715425574329711493144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387172460461588500) (lf 8634031089679745056822) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119311374647448) (lf 8191246158425383026700) (lf 119311374647448) (lf 119311374647448)) (node (lf 3424565) (lf 8191327254005001420868) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821505680) (lf 837755300651417628) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125358017388738) (lf 8486484176279750525014) (lf 125358017388738) (lf 125358017388738)) (node (lf 13208400242012121219110) (lf 7453367393773962166294) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 819749699509993516) (lf 1302663) (lf 1302663)) (node (lf 2751766537) (lf 1035920281325846568) (lf 2751766537) (lf 2751766537)) (node (lf 936861435992506508) (lf 5534689829625983565832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175194345) (lf 8781587015776552484896) (lf 16175194345) (lf 16175194345))) (node (node (lf 30238650343447) (lf 1026938372113596502) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 14295793812) (lf 7453151215494289850380) (lf 14295793812) (lf 14295793812)) (node (lf 3162383) (lf 8781505959779352690736) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 8043600154838469885976) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421721) (lf 8486529194683838267446) (lf 3691421721) (lf 3691421721)) (node (lf 14698496154) (lf 7231844334202947633172) (lf 14698496154) (lf 14698496154)) (node (lf 3211591) (lf 1044957172897398858) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357437477) (lf 8634112140179386712092) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436399685) (lf 8855464095949909688410) (lf 5436399685) (lf 5436399685)) (node (lf 131957033582820) (lf 8191093043734633545754) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5436088337) (lf 981883683873701940) (lf 5436088337) (lf 5436088337)) (node (lf 1044931881915957384) (lf 837764096744439852) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14027448523) (lf 7010483398720960593928) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 8781505953182282924068) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 125353386246244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 8412724202890844700724) (lf 62125695672361) (lf 62125695672361)) (node (lf 122060287959238) (lf 6493974566855176880140) (lf 122060287959238) (lf 122060287959238)) (node (lf 3277083) (lf 7674728344649111994430) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635340) (lf 8043735262827291246616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 172627486793770) (lf 8855392020763685584954) (lf 172627486793770) (lf 172627486793770)) (node (lf 122610245099679) (lf 7305793440084505690132) (lf 122610245099679) (lf 122610245099679)) (lf 3490125))) (node (node (node (lf 24740957921293) (lf 756688309341978648) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026915284316102818) (lf 8264952085320225423400) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99739700883462732043010058) (lf 1053968764695822438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857655943338) (lf 6494019613846566944800) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812127763) (lf 837769595577647158) (lf 1812127763) (lf 1812127763)) (node (lf 8633859947400709554314) (lf 7527091336166825705524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395921) (lf 7674701293364533772296) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147481) (lf 8191210143922015158310) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972893717) (lf 6715317487938654404632) (lf 5972893717) (lf 5972893717)) (node (lf 8855234388183685070992) (lf 8043618185729653817398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510288981) (lf 7305703363693911605260) (lf 6510288981) (lf 6510288981)) (node (lf 3227943) (lf 8191327250706466537534) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 8855446045267516456984) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 8855419052257054507084) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 7010483406417541988374) (lf 123710025179345) (lf 123710025179345)) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 1035911485232824344) (lf 6375596055) (lf 6375596055)) (node (lf 105015844192414) (lf 1053954471044661324) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321377) (lf 8191075027137100775446) (lf 15101321377) (lf 15101321377))) (node (node (lf 81000834017453136398098442) (lf 837753102903230488) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 56628540153895) (lf 810740299956912168) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 792710508083281932) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 7674638256163890004000) (lf 7584211051) (lf 7584211051))) (node (node (lf 1237139) (lf 981884783385329718) (lf 1237139) (lf 1237139)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 7305793433487435923464) (lf 132505178595533) (lf 132505178595533)) (node (lf 210014640652382) (lf 8191291208715307974694) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88520954929301) (lf 6641584554839210524696) (lf 88520954929301) (lf 88520954929301)) (node (lf 1532085) (lf 7822338321638029361206) (lf 1532085) (lf 1532085)) (node (lf 66526426865689) (lf 7231979437793722482700) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 1071984267414585406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 6509830169) (lf 8486313007608072929308) (lf 6509830169) (lf 6509830169)) (node (lf 5704818755) (lf 1008922872817385556) (lf 5704818755) (lf 5704818755)) (node (lf 13134604253569890156580) (lf 1044931880639922198) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 647199) (lf 810740300963545128) (lf 647199) (lf 647199)) (node (lf 8486322024707362447494) (lf 918826691014000680) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921869) (lf 1071971068376105040) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796782) (lf 1044942876427452448) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 1035940073810214988) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768634421388) (lf 8265060178308352278580) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 8781623031379431981064) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 8191291210914331230250) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 8043591147639215128600) (lf 1269787) (lf 1269787)) (node (lf 4228309015) (lf 8412679167994082541622) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 8781623033578455236620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 7969930297422576746566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 954848890963263516) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 8634085150467459645526) (lf 6912925767) (lf 6912925767)) (node (lf 128108608413863) (lf 8781541974282720559126) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695919) (lf 94567060668460) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 8043591158634331406380) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 6494001601647080685604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546404981246148614) (lf 1035947770391609434) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11745452199) (lf 8412679166894570913844) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8781316788803793485836) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 1044943977012838448) (lf 3326223) (lf 3326223))) (node (node (lf 6862900449933387776138) (lf 8855256894083166552088) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120623129) (lf 1035927977907241014) (lf 8120623129) (lf 8120623129)) (node (lf 6510338135) (lf 1044923084412551188) (lf 6510338135) (lf 6510338135)) (node (lf 3408201) (lf 1044957173836922968) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92369178402950) (lf 3539325) (lf 92369178402950) (lf 92369178402950)) (node (lf 88255274414894044227608580) (lf 6641602578033813061672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973270537) (lf 1080983765390327898) (lf 5973270537) (lf 5973270537)) (node (lf 61030076801099) (lf 8191210137324945391642) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14026940557) (lf 1026919680415924276) (lf 14026940557) (lf 14026940557)) (node (lf 90068884478223274941366282) (lf 8855392013067104190508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8191075019440519381000) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 1044949473765752868) (lf 958517) (lf 958517))) (node (node (lf 18143619768341) (lf 126451891093511) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703057) (lf 8486529193584326639668) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 8191075021639542636556) (lf 1777753) (lf 1777753)) (node (lf 3473693) (lf 7969885257028256448574) (lf 3473693) (lf 3473693))) (node (node (lf 86322065875085) (lf 8043744270026546003992) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325083) (lf 981886981401952314) (lf 12819325083) (lf 12819325083)) (node (lf 1008928926440472734) (lf 7674755343157132083220) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473749)))) (node (node (node (node (lf 155659) (lf 3375461) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 6715371533333206204444) (lf 12819112095) (lf 12819112095)) (node (lf 516145) (lf 8412679184486756958292) (lf 516145) (lf 516145)) (node (lf 15101206689) (lf 6493992586751244533782) (lf 15101206689) (lf 15101206689))) (node (node (lf 112711552966797) (lf 83571944390680) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952419553286) (lf 7896026211044618059816) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 855768599447978010) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960551) (lf 8781442900588476366880) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004497941) (lf 1026920779659116598) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351106279510458404) (lf 819754096281436212) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353681) (lf 8191237149027105013768) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974497) (lf 7305703380186586021930) (lf 1974497) (lf 1974497))) (node (node (lf 119307817394327) (lf 6715389545532692463640) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499299) (lf 8855355989767643299894) (lf 1499299) (lf 1499299)) (node (lf 8120901657) (lf 8191210129628363997196) (lf 8120901657) (lf 8120901657)) (node (lf 3391789) (lf 1044943978355015748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 6863008536317934354460) (lf 123705863954585) (lf 123705863954585)) (node (lf 5704818693) (lf 8855473099850629562452) (lf 5704818693) (lf 5704818693)) (node (lf 15571132580) (lf 7453340372176197894166) (lf 15571132580) (lf 15571132580))) (node (node (lf 1187975) (lf 1035920282600914984) (lf 1187975) (lf 1187975)) (node (lf 2751782949) (lf 954855488033030184) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 5903588682303826657288) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 8191246169420499304480) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 1026937272601968724) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 8855355988668131672116) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 6051198665889813790732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260681) (lf 8781650071668893925418) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 8633886957998994522136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292327) (lf 963870383869182006) (lf 12819292327) (lf 12819292327)) (node (lf 1558297154224209946) (lf 7969669061156398088212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 8191327255104513048646) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 1351843) (lf 8412697168098940895260) (lf 1351843) (lf 1351843)) (node (lf 127008023044291) (lf 1053959968602800214) (lf 127008023044291) (lf 127008023044291)) (node (lf 127558852591782) (lf 8781623039076013375510) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 2214731789) (lf 819754091852234763) (lf 2214731789) (lf 2214731789)) (node (lf 128104984289445) (lf 8855247897879028072492) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 16174948529) (lf 7010555471708161441828) (lf 16174948529) (lf 16174948529))) (node (node (lf 118207768879251) (lf 1035951068926492768) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 963869284357554228) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 7231799293808627335180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 8781587024572645507120) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 837753101628162072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120606761) (lf 7896125300132025040954) (lf 8120606761) (lf 8120606761)) (node (lf 105784551419033653416149022) (lf 7231916391796985692180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443))) (node (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 774711502937882664) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352457) (lf 1026943868396666976) (lf 5973352457) (lf 5973352457)) (node (lf 1630363545429098538) (lf 1044942876024799258) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879587985) (lf 1053941278180196404) (lf 11879587985) (lf 11879587985)) (node (lf 129204361732267) (lf 981879284820557868) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 6494001586253917896712) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 7453250308979743342630) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 128651921129578) (lf 2214797335) (lf 2214797335)) (node (lf 132503030849705) (lf 8634112153373526245428) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106603545) (lf 1044925282898968588) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211553) (lf 7969903271426765963326) (lf 3211553) (lf 3211553))) (node (node (lf 87971467575436) (lf 8634040080386325397528) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564735) (lf 1053944575440011322) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 8191327227616722354196) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 774704905868115996) (lf 14966579355) (lf 14966579355)) (node (lf 175926021586976) (lf 8265123246295321624660) (lf 175926021586976) (lf 175926021586976)) (node (lf 6778806307) (lf 7969741119849947774998) (lf 6778806307) (lf 6778806307))) (node (node (lf 7527046286980976582794) (lf 819740903148535836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 100617059377319) (lf 8486322021404397453352) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768067) (lf 936845487368699952) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 7969849211738563002400) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190509573) (lf 1080963975456096310) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390292645) (lf 8412553066105004310580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 8191246156226359771144) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3219847) (lf 7453340383171314171946) (lf 3219847) (lf 3219847))) (node (node (lf 119307280490633) (lf 8043555118842196099096) (lf 119307280490633) (lf 119307280490633)) (node (lf 837769598329962642) (lf 8265096208204882935862) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 123709622493337) (lf 7969876222341210996748) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211569) (lf 8191291225207982391364) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 8412535038512355262492) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182403) (lf 1080980466855444564) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1044939577221431318) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 92367030124555) (lf 1302667) (lf 1302667)) (node (lf 2751782921) (lf 8855446054063609479208) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 7231754255613330292744) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792661942320) (lf 7969930276531855818784) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954862087519248530) (lf 116556286296071) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 14497259716) (lf 7010429357724455305228) (lf 14497259716) (lf 14497259716)) (node (lf 3244301) (lf 7969849220534656024624) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 7527091320773662916632) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465886920854) (lf 8634085132875273601078) (lf 104465886920854) (lf 104465886920854)) (node (lf 14899962058) (lf 7305604288900155785236) (lf 14899962058) (lf 14899962058)) (node (lf 3408193) (lf 8191291228506517274698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 1351717) (lf 1008892086491807772) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8634085152666482901082) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 7305631313796454940698) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473609) (lf 954862086109429812) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881915957412) (lf 7896026213243641315372) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 7969669054559328321544) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 7674701308757696561188) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 123154631426144) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703087) (lf 8634058110177997701172) (lf 7583703087) (lf 7583703087)) (node (lf 122610110881943) (lf 7010456379322219577356) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162395) (lf 1044957171152568368) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308763640348606488) (lf 8265096210403906191418) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 123710025162959) (lf 8781442893991406600212) (lf 123710025162959) (lf 123710025162959)) (lf 3293515))) (node (node (node (lf 1400971) (lf 100064886702087) (lf 1400971) (lf 1400971)) (node (lf 125906229469349) (lf 7822230227550390878248) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1035953266674679908) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 1044925284241145888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 98964099989515) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 1053936878858616876) (lf 129205167055019) (lf 129205167055019)) (node (lf 6510223437) (lf 1044931879700398088) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 7453340380972290916390) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 131950724448368) (lf 5972893719) (lf 5972893719)) (node (lf 132503030800529) (lf 1053941276905127988) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 8781415867995595816972) (lf 8120901719) (lf 8120901719)) (node (lf 3309861) (lf 8191291221909447508030) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 981868289704280088) (lf 2214846491) (lf 2214846491)) (node (lf 516155) (lf 8855392030659290234956) (lf 516155) (lf 516155)) (node (lf 1585320401457315872) (lf 6272586621870053474326) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 7896017197248293535772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 981901275053113428) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 7010555464011580047382) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 1026906486007955484) (lf 647185) (lf 647185)) (node (lf 127005875364007) (lf 837761897721184296) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 999903578733396030) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192058031) (lf 7305793446681575456800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 981886982677020730) (lf 99516071190675) (lf 99516071190675)) (node (lf 792728653582860428) (lf 837768494790950964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 1044939578563608618) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134356) (lf 6862999526919656341528) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12148056213) (lf 8855392018564662329398) (lf 12148056213) (lf 12148056213)) (node (lf 123159866687640) (lf 8781541968785162420236) (lf 123159866687640) (lf 123159866687640)) (node (lf 3506485) (lf 1044953873959813188) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837821472912) (lf 918820093944234012) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125358554259650) (lf 8634058128869695373398) (lf 125358554259650) (lf 125358554259650)) (node (lf 13208400238163494748198) (lf 7674728322658879438870) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433735) (lf 954857688331354156) (lf 1433735) (lf 1433735)) (node (lf 3288670217) (lf 1053934679835361320) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 5682263782215928414216) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192074449) (lf 8191327234213792120864) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836387863) (lf 117656804851798) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 118761551593620) (lf 7674512144379207122956) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211535) (lf 7674728336952530599984) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 8264961083723387158552) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623157) (lf 8634103147273783115830) (lf 8120623157) (lf 8120623157)) (node (lf 122060489179290) (lf 7305631310497920057364) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227975) (lf 8191327260602071187536) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894308389) (lf 8855473069064303984668) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270597) (lf 1026940569861783642) (lf 5973270597) (lf 5973270597)) (node (lf 128108541542568) (lf 1044925283838492698) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5436219409) (lf 981883684142137396) (lf 5436219409) (lf 5436219409)) (node (lf 1044931881915941000) (lf 918828890037256236) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448519) (lf 7231844327605877866504) (lf 14027448519) (lf 14027448519)) (node (lf 1666396741098553426) (lf 7969876235535350530084) (lf 1666396741098553426) (lf 1666396741098553426))) (node (node (lf 7896026202252887867526) (lf 125352379449355) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7583703085) (lf 8486511179185817124916) (lf 7583703085) (lf 7583703085)) (node (lf 122060287959190) (lf 7010483400919983849484) (lf 122060287959190) (lf 122060287959190)) (node (lf 3293467) (lf 7969876249829001691198) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 8265096191712208519192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 172627486793754) (lf 954865383637680186) (lf 172627486793754) (lf 172627486793754)) (node (lf 1008928926708973774) (lf 7969876226739257507860) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342673))) (node (node (node (lf 42334217805837) (lf 810731504870522904) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026919682362613922) (lf 8412526037910170271784) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 99740291179273090748661770) (lf 1080990362460094566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772237994) (lf 8781415878990712094752) (lf 15772237994) (lf 15772237994))) (node (node (lf 10134659219) (lf 918834388602028086) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695816810634) (lf 7822239241346715402292) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7584096337) (lf 7969849198544423469064) (lf 7584096337) (lf 7584096337)) (node (lf 1693419988264583256) (lf 1044939578295173158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214797321) (lf 7822122132363240767512) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328720) (lf 8264979114614571089974) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769429) (lf 7674638245168773726220) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 1044953873557159998) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1008889887468552216) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 981896877006602316) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321433) (lf 7231844335302459260950) (lf 15101321433) (lf 15101321433)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 1053925883742339096) (lf 6375858207) (lf 6375858207)) (node (lf 105015844126878) (lf 1080976068808933452) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101272273) (lf 1044923084546768918) (lf 15101272273) (lf 15101272273))) (node (node (lf 95118293082253) (lf 954846692946640920) (lf 95118293082253) (lf 95118293082253)) (node (lf 88858040197222780681601030) (lf 6863008542915004121128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 855760902866583564) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 7969786161343779700768) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269907) (lf 981884783653765174) (lf 1269907) (lf 1269907)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 7453367386077380771848) (lf 132506252353741) (lf 132506252353741)) (node (lf 210014640652350) (lf 1044953871946547238) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122774184073) (lf 6715371531134182948888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482915) (lf 8265060179407863906358) (lf 1482915) (lf 1482915)) (node (lf 8120967257) (lf 7453340366678639755276) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 8633886960198017777692) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5704884293) (lf 8486529211176512684116) (lf 5704884293) (lf 5704884293)) (node (lf 1603345245796859940) (lf 8781442895090918227990) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 647215) (lf 810740301231980584) (lf 647215) (lf 647215)) (node (lf 8486322024707295297670) (lf 7896161319033439420456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 127558247948382) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913600174) (lf 8781532972581023940640) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 99516339658901) (lf 112159515148364) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 8412634130898297126964) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 5534689831825006821388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8191327239711350259754) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 8264952076524132401176) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691307031) (lf 8486466144289054965814) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 5903633724897170210836) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391803) (lf 8191291226307494019142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 6644129827) (lf 8412679153700431380508) (lf 6644129827) (lf 6644129827)) (node (lf 98531217821735768159698950) (lf 1008923972329013334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 7674755344256643710998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 94567329103916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 128104984289447) (lf 8264952087519248678956) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 16175145169) (lf 8191102056431446442020) (lf 16175145169) (lf 16175145169))) (node (node (lf 84023517546408279848181766) (lf 119855828107354) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226795) (lf 8486466143189543338036) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 6051207673089068548108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 8781541988576371720240) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 819738703118647320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434217) (lf 1053942376416755766) (lf 434217) (lf 434217)) (node (lf 6510338079) (lf 6494019607249497178132) (lf 6510338079) (lf 6510338079)) (node (lf 3424585) (lf 8781650096957661364312) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 95119098552483) (lf 6862963506918730334248) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352517) (lf 8486529217773582450784) (lf 5973352517) (lf 5973352517)) (node (lf 61030076604459) (lf 1044939577489866778) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 1035926877187244043) (lf 10805715081) (lf 10805715081)) (node (lf 90068884532267569981440010) (lf 954857687056285740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 6125057697579801018376) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 8191327236412815376420) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 126452897874022) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 8634103146174271488052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348821) (lf 1044923083875680268) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 8191246185913173721150) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 8265105198911463276568) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 1008908579166224442) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 7969930269934786052116) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3391845) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 8412471988117571960860) (lf 14966595743) (lf 14966595743)) (node (lf 516129) (lf 8634040113371674230868) (lf 516129) (lf 516129)) (node (lf 1013431976446263456) (lf 8191093041535610290198) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 774704907479523466) (lf 83572212826136) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 88859811120685952352403462) (lf 8043600163634562908200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 855777395541000234) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 7231979448788838760480) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 1035927978913873974) (lf 46731190542357) (lf 46731190542357)) (node (lf 1351106279510458380) (lf 7822257255745224917044) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1080987069898670284) (lf 1044942874816839688) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1966304) (lf 7969786166841337839658) (lf 1966304) (lf 1966304))) (node (node (lf 119307280507017) (lf 6862963498122637312024) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499283) (lf 918834387595395126) (lf 1499283) (lf 1499283)) (node (lf 123709622509781) (lf 1044939576550342668) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 8781541999571487998020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 873787397950750854) (lf 3342703) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88521223381137) (lf 7527091322972686172188) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042086981) (lf 1035944470581657684) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558718357668) (lf 7674701301061115166742) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1302673) (lf 1053934681110429736) (lf 1302673) (lf 1302673)) (node (lf 22542605918217) (lf 8265105207707556298792) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 6051162634893771505672) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856716849) (lf 1044943975939096608) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733705035423890) (lf 1053958870097805396) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 918833288083767348) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 6124985642184786214924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293449) (lf 7231979457584931782704) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 8855247886883911794712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292311) (lf 8265123229802647207990) (lf 12819292311) (lf 12819292311)) (node (lf 1558295504352788506) (lf 5903651739295679725588) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 1044953874094030918) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 8634058096983858167836) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1080981566367072342) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166769830) (lf 6493974574551758274586) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288473613) (lf 819754097556504628) (lf 3288473613) (lf 3288473613)) (node (lf 128104447385737) (lf 810742498980167724) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 7231799291609604079624) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367650955440) (lf 7969786163542802956324) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100615985504407) (lf 123153356161031) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 8265123228703135580212) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 7453160222693544607756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277079) (lf 8191327243009885143088) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 7822338305145354944536) (lf 1286173) (lf 1286173)) (node (lf 335897) (lf 918836586618650682) (lf 335897) (lf 335897)) (node (lf 123710025195735) (lf 7305703368091958116372) (lf 123710025195735) (lf 123710025195735)) (lf 3195211))) (node (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 6715425583125804515368) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061658427460) (lf 1035951067651424352) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1630363545428901930) (lf 1044949473094664218) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027071633) (lf 1080962875676033076) (lf 14027071633) (lf 14027071633)) (node (lf 102815948431523) (lf 1008900882584829996) (lf 102815948431523) (lf 102815948431523)) (node (lf 8781650092566125297862) (lf 7010510420318724866056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974951) (lf 1044931881713664038) (lf 974951) (lf 974951))) (node (node (lf 48930482233367) (lf 128652189565034) (lf 48930482233367) (lf 48930482233367)) (node (lf 97318390276241) (lf 8855473082258443518004) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288983) (lf 6494019602851450667020) (lf 6510288983) (lf 6510288983)) (node (lf 3244321) (lf 8191264200311683235902) (lf 3244321) (lf 3244321))) (node (node (lf 86321998758028) (lf 8855401009271242670104) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341815) (lf 1080966173204283450) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1044953870738587668) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 6715425576528734748700) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8412697198885266473044) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 6494019608349008805910) (lf 7181492323) (lf 7181492323))) (node (node (lf 918828892453707914) (lf 819740903416971292) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 127005338443943) (lf 8633895973994342301736) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 891817187676307518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090831) (lf 8191210140623480274976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801187861) (lf 100064618807350) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292621) (lf 8486340042399976734772) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898653840) (lf 1044943974328483848) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3252619) (lf 7674701312056231444522) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394313) (lf 8264916047727113371672) (lf 119307817394313) (lf 119307817394313)) (node (lf 1482805) (lf 8412670160794827784246) (lf 1482805) (lf 1482805)) (node (lf 123159866687700) (lf 1044942875085275148) (lf 123159866687700) (lf 123159866687700)) (node (lf 3375413) (lf 1044949475913236548) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 725166411895472272) (lf 8633895967397272535068) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377247941) (lf 8265123247394833252438) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 8781505945485701529622) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 92368305848360) (lf 1433739) (lf 1433739)) (node (lf 3288670245) (lf 1008898683561574440) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 7453115184498247565320) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 8191291205416773091360) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954862087519273109) (lf 116557293224020) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 14497259668) (lf 7231790286609372577804) (lf 14497259668) (lf 14497259668)) (node (lf 3260685) (lf 8191210149419573297200) (lf 3260685) (lf 3260685))) (node (node (lf 120407194837147) (lf 7822239225953552613400) (lf 120407194837147) (lf 120407194837147)) (node (lf 450613) (lf 8855446061760190873654) (lf 450613) (lf 450613)) (node (lf 14899962010) (lf 6493974571253223391252) (lf 14899962010) (lf 14899962010)) (node (lf 3522881) (lf 8191327257303536304202) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2751602697) (lf 3219847) (lf 2751602697) (lf 2751602697)) (node (lf 55528894275619) (lf 8486529180390187106332) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575865442438) (lf 8855446081551400173658) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132506789404841) (lf 7453205266386399789082) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957257) (lf 954862086377865268) (lf 5435957257) (lf 5435957257)) (node (lf 8560081976655523119240) (lf 8264961094718503436332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7969849213937586257956) (lf 974947) (lf 974947))) (node (node (lf 118209782210711) (lf 1035953267949748324) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288703017) (lf 8855419039062914973748) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 7231817308207136849932) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195163) (lf 7305793463174249873470) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 918817894920978456) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8412670162993851039802) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7674701299961603538964) (lf 123710025162911) (lf 123710025162911)) (lf 3391821))) (node (node (node (lf 1663115) (lf 702645113813434392) (lf 1663115) (lf 1663115)) (node (lf 125906229502117) (lf 7896017203845363302440) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 1053967665184194660) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973834954) (lf 7674593220167616217120) (lf 15973834954) (lf 15973834954))) (node (node (lf 1543675923) (lf 98965375615028) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 1080958476622889004) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965261) (lf 7231979435594699227144) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 7674701309857208188966) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 6346382606463792283672) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 1080962874669400116) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973401625) (lf 7010555458514021908492) (lf 5973401625) (lf 5973401625)) (node (lf 3162407) (lf 1044949475510583358) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8412724187497681911832) (lf 2214846487) (lf 2214846487)) (node (lf 516151) (lf 954875279242330188) (lf 516151) (lf 516151)) (node (lf 1585320401457250336) (lf 7010456384819777716246) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 1318945) (lf 8043591149838238384156) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 7231916392896497319958) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253963) (lf 1053928083772227612) (lf 253963) (lf 253963)) (node (lf 6715398561535624495238) (lf 8265060171711282511912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 1071961172771455038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 7674728328156437577760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108257235091) (lf 1008908580441292858) (lf 117108257235091) (lf 117108257235091)) (node (lf 96768634470564) (lf 7822338320538517733428) (lf 96768634470564) (lf 96768634470564)) (node (lf 5839151123) (lf 1044949471886704648) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 8781505956480817807402) (lf 3350935) (lf 3350935))) (node (node (lf 972861642219094152) (lf 7527082313574408159256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12148048020) (lf 954863184614424630) (lf 12148048020) (lf 12148048020)) (node (lf 123159866671256) (lf 8781587004781436207116) (lf 123159866671256) (lf 123159866671256)) (node (lf 3522869) (lf 8781623064364780814404) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837687255184) (lf 8412670146501176623132) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125358554316997) (lf 8855419057754612645974) (lf 125358554316997) (lf 125358554316997)) (node (lf 13208400242012120989734) (lf 8191237156723686408214) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695879) (lf 963864887586111532) (lf 1695879) (lf 1695879)) (node (lf 97318121824421) (lf 1080956277599633448) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 5903624711100845686792) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192074417) (lf 1044953871543894048) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447000599) (lf 117657073287254) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 954862085102796852) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 7969660049559096819724) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7969876242132420296752) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 8412535036313332006936) (lf 120407194820755) (lf 120407194820755)) (node (lf 450601) (lf 8855464076158700388406) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 7674566191972782178324) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 1044953874765119568) (lf 3260743) (lf 3260743)))) (node (node (node (lf 756688309946753158) (lf 3441021) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 55528894341157) (lf 1035913684256079900) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 1035947769116541018) (lf 4765294601) (lf 4765294601)) (node (lf 131957033582760) (lf 7010510430214329516058) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940489) (lf 1008905281637974068) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 7305631303900850290696) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 7674755351953225105444) (lf 991349) (lf 991349))) (node (node (lf 7896026205551489900678) (lf 125353654681700) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672337) (lf 8634085131775761973300) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761685827734) (lf 7231844329804901122060) (lf 118761685827734) (lf 118761685827734)) (node (lf 3375389) (lf 1044942878440718398) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305586188) (lf 8412670144302153367576) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 8855401027962940342330) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8265145767599913156766) (lf 1044942875622146068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375445))) (node (node (node (lf 80999653353768227677749252) (lf 810731505138958360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1026919682631049378) (lf 8486313014205142695976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99740291233317385855918090) (lf 1080992561483350122) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857655943338) (lf 7010555469509138186272) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 8633913990596238000266) (lf 7896026217641687826484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7583965201) (lf 8191210127429340741640) (lf 7583965201) (lf 7583965201)) (node (lf 3113076) (lf 8781505954281794551846) (lf 3113076) (lf 3113076))) (node (node (lf 48930482233353) (lf 8412417942723020161048) (lf 48930482233353) (lf 48930482233353)) (node (lf 1080961229026295952) (lf 8412553067204515938358) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332287332377) (lf 7969786150348663422988) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309863) (lf 8781623061066245931070) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 8634103130781108699160) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 1008918474770874444) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179297) (lf 7305631311597431685142) (lf 123710025179297) (lf 123710025179297)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 1080947481506611224) (lf 10805829787) (lf 10805829787)) (node (lf 105015575691422) (lf 8043744303011894837332) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709622460577) (lf 8781370837496880168982) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112710479126669) (lf 981868290979348504) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 7527091329569755938856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 936825696159399948) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211023) (lf 8191147090228696973344) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 8633895980591412068404) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 7674728314962298044424) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640521278) (lf 8781623047872106397734) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119307280507029) (lf 756688308335345688) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482899) (lf 8412634131997808754742) (lf 1482899) (lf 1482899)) (node (lf 6510288921) (lf 7674701295563557027852) (lf 6510288921) (lf 6510288921)) (node (lf 3326251) (lf 7969885260326791331908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 8855247889082935050268) (lf 88521357631641) (lf 88521357631641)) (node (lf 6778626117) (lf 1026937271326900308) (lf 6778626117) (lf 6778626117)) (node (lf 128108474179749) (lf 7231979443291280621590) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 819747500218302504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 7674737335355692335136) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525703317) (lf 1008922873824018516) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 8486421107193269551156) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623812) (lf 5682263784414951669772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211529) (lf 8781623050071129653290) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 8412526029114077249560) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 8634040096878999814198) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 7305586274501646270484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440955) (lf 1044949476047454278) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 8634040082585348653084) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 1026938370838528086) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857454854342) (lf 8781587010278994346006) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 1187857) (lf 819754091852234759) (lf 1187857) (lf 1187857)) (node (lf 128104447402121) (lf 8486313016404165951532) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 7969660047360073564168) (lf 5436465223) (lf 5436465223)) (node (lf 16175145137) (lf 7969759141945038684196) (lf 16175145137) (lf 16175145137))) (node (node (lf 84023517546408279781031942) (lf 119856096542810) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 8634040095779488186420) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 6272568601973985820684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 7969930285327948841008) (lf 3162391) (lf 3162391))) (node (node (lf 8043618172539944263818) (lf 7822257240352062128152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 434201) (lf 1080963974181027894) (lf 434201) (lf 434201)) (node (lf 6376087639) (lf 8781415872393642328084) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 1071984269159415896) (lf 3457353) (lf 3457353)))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 99517145063587) (lf 7822194198753371848744) (lf 99517145063587) (lf 99517145063587)) (node (lf 5436383241) (lf 8634103170363527299168) (lf 5436383241) (lf 5436383241)) (node (lf 58830516477995) (lf 8781505947684724785178) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879456905) (lf 1053941277911760948) (lf 11879456905) (lf 11879456905)) (node (lf 96218878664867) (lf 8043744281021662281772) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 6272631650169745866760) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 1044957170347261988) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 126451891093515) (lf 1677910037) (lf 1677910037)) (node (lf 97318524526761) (lf 8855464075059188760628) (lf 97318524526761) (lf 97318524526761)) (node (lf 5973401685) (lf 7010501415318493364236) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 1044943977952362558) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 8412679151501408124952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12550758555) (lf 1026922977675739194) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 8191291198819703324692) (lf 1843297) (lf 1843297)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3424613) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 756690507358601244) (lf 10671579287) (lf 10671579287)) (node (lf 4228259873) (lf 8855401042256591503444) (lf 4228259873) (lf 4228259873)) (node (lf 6913040483) (lf 1044925283570057238) (lf 6913040483) (lf 6913040483))) (node (node (lf 918820095555379338) (lf 810733703893778460) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 100616656707747) (lf 8264961092519480180776) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509461699) (lf 855780694075883568) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960495) (lf 7305766425083811184672) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 1035927976698888203) (lf 46732801155093) (lf 46732801155093)) (node (lf 1351104630041640972) (lf 7896044232040197341236) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 7674737322161552801800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 1044931881982099498) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 7822194189957278826520) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532067) (lf 7896161326730020814902) (lf 1532067) (lf 1532067)) (node (lf 119311441764505) (lf 8781505939988143390732) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522861) (lf 1044946177378304068) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 7822239228152575868956) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289283) (lf 8855491114249139077204) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369535652) (lf 7969849206241004863510) (lf 15369535652) (lf 15369535652))) (node (node (lf 1433745) (lf 1080956277062172683) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 963862687287787560) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 6272523563778688778248) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317723713616) (lf 8781541979780278698016) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 954848893111279762) (lf 1053958870366240852) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3154468903) (lf 7896161325630509187124) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 6272559594774731063308) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178765) (lf 7305766433879904206896) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 810731503863889944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282290327) (lf 981884782378696758) (lf 12282290327) (lf 12282290327)) (node (lf 12765570287405265141786) (lf 7010456383720266088468) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3350935) (lf 8781623065464292442182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 1368227) (lf 981870488727535644) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 8412724223781565628506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857387475110) (lf 7010483408616565243930) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5435957261) (lf 918833289090400308) (lf 5435957261) (lf 5435957261)) (node (lf 128104984289417) (lf 6863008545114027376684) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 1044931881579446308) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 123154362990688) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 8412697181293080428596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038389123694614) (lf 7674521151578461880332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293463) (lf 1044953872617635888) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 7896125281440327368728) (lf 18143888236565) (lf 18143888236565)) (node (lf 991273) (lf 7896161328929044070458) (lf 991273) (lf 991273)) (node (lf 123710025195727) (lf 7674638249566820237332) (lf 123710025195727) (lf 123710025195727)) (lf 3244363))) (node (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 99517413531813) (lf 6862999535715749363752) (lf 99517413531813) (lf 99517413531813)) (node (lf 1477229060987322376) (lf 1053965466160939104) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1630361895557480490) (lf 8191327230915257237530) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027202705) (lf 98964099989511) (lf 14027202705) (lf 14027202705)) (node (lf 129204227498147) (lf 1026915281094344748) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 1044926382142177288) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 7231979452087373643814) (lf 974935) (lf 974935))) (node (node (lf 1677910025) (lf 131950456012912) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833321) (lf 1035926878395613236) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769431) (lf 7969759128750899150860) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178789) (lf 1044946176975650878) (lf 3178789) (lf 3178789))) (node (node (lf 87971467526284) (lf 963853891194765336) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341807) (lf 7896161338824648720460) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 8781623037976501747732) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 7527082315773431414812) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8486484175180238897236) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 7453250300183650320406) (lf 7181459523) (lf 7181459523))) (node (node (lf 253969) (lf 954848891969896476) (lf 253969) (lf 253969)) (node (lf 127005875314855) (lf 8855256902879259574312) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634004080183119200394) (lf 936853183950094398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090799) (lf 1044939577892519968) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83417800140907063963435012) (lf 100063611633675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 95119232770189) (lf 8633913994989921583156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 7674755336560062316552) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 7969849217236121141290) (lf 3260675) (lf 3260675))) (node (node (lf 720660063086346376) (lf 774702706844860440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557072917) (lf 8486457137089800208438) (lf 3557072917) (lf 3557072917)) (node (lf 1008925627905638552) (lf 7674737324360576057356) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391797) (lf 8781587035567761784900) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505688) (lf 819740902141902876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 116561924366530) (lf 8412697199984778100822) (lf 116561924366530) (lf 116561924366530)) (node (lf 13208400242012121219142) (lf 7305793441184017317910) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 810742500255236140) (lf 1695883) (lf 1695883)) (node (lf 26940786647049) (lf 1026913082071089192) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260804) (lf 7674476113383164837896) (lf 114362968260804) (lf 114362968260804)) (node (lf 202317723467824) (lf 1044949473497317408) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1237015) (lf 116557561659476) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 7305577262904345001996) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293453) (lf 1044939578966261808) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 7896026202248525037592) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691421737) (lf 1008906380142968886) (lf 3691421737) (lf 3691421737)) (node (lf 122060489179290) (lf 7010483405318030360596) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 1044953874362466378) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2751668233) (lf 3375485) (lf 2751668233) (lf 2751668233)) (node (lf 29140078370853) (lf 1026906485001322524) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1008926171352268890) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 8191075029336124031002) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604689) (lf 963869285632622644) (lf 3288604689) (lf 3288604689)) (node (lf 1044928033423917192) (lf 819749698234925100) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449862223) (lf 5903651732698609958920) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1044939578160955428) (lf 974931) (lf 974931))) (node (node (lf 6715326495144419672198) (lf 125352379449351) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 26941055115281) (lf 981883682867068980) (lf 26941055115281) (lf 26941055115281)) (node (lf 122609976533143) (lf 7305604284502109274124) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 7453367415764194721854) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635348) (lf 7896161310237346398232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 8634031091878768312378) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 8191210134026410508308) (lf 122610245099727) (lf 122610245099727)) (lf 3457357))) (node (node (node (lf 1155085) (lf 702645114081869848) (lf 1155085) (lf 1155085)) (node (lf 810742502202319010) (lf 8043591156435308150824) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979639883) (lf 1080989262948466788) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973834922) (lf 7969741125347505913888) (lf 15973834922) (lf 15973834922))) (node (node (lf 1812111379) (lf 837769595309211702) (lf 1812111379) (lf 1812111379)) (node (lf 6862972516324592599178) (lf 6863008549512073887796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 7305766411889671651336) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 7969849215037097885734) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 6641530511643681980440) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026328744) (lf 7822257256844736544822) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882073) (lf 7231916387398939181068) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211559) (lf 8781587032269226901566) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 8634085116382599184408) (lf 4228128799) (lf 4228128799)) (node (lf 516143) (lf 963882478497087564) (lf 516143) (lf 516143)) (node (lf 1585320401054597152) (lf 8191048005539336503318) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 2214830105) (lf 8264952078723155656732) (lf 2214830105) (lf 2214830105)) (node (lf 111063963566275) (lf 8486511196778003169364) (lf 111063963566275) (lf 111063963566275)) (node (lf 1603345245797105732) (lf 7305703369191469744150) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 385035) (lf 85770967646236) (lf 385035) (lf 385035)) (node (lf 8486285992611741450374) (lf 8412634124301227360296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 999907976779907142) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 7969876233336327274528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626131) (lf 102263642062906) (lf 99516339626131) (lf 99516339626131)) (node (lf 96768634470540) (lf 7896125296833490157620) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 8191327221019652587528) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 1044942877098541098) (lf 3482023) (lf 3482023))) (node (node (lf 972865490711134344) (lf 7822230218754297856024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8191327223218675843084) (lf 1794139) (lf 1794139)) (node (lf 3408183) (lf 8781650085962545086532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 981902374564741206) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7674737329858134196246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 6715425585324827770924) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 7010429355525432049672) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194321) (lf 8781623044573571514400) (lf 16175194321) (lf 16175194321))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 8043744285419708792884) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 8191020978444014092300) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 7674737344151785357360) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 8486322012608304431128) (lf 120409073901723) (lf 120409073901723)) (node (lf 450585) (lf 1026920778652483638) (lf 450585) (lf 450585)) (node (lf 53332690034775) (lf 7969714097152671875092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 8781623070961850581072) (lf 3293511) (lf 3293511)))) (node (node (node (lf 83572548509830) (lf 3473789) (lf 83572548509830) (lf 83572548509830)) (node (lf 55528894275589) (lf 1053928082765594652) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973352519) (lf 8855491117547673960538) (lf 5973352519) (lf 5973352519)) (node (lf 131957033566376) (lf 7231979445490303877146) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10805715085) (lf 1008905281906409524) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 8412670155297269645356) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040730831) (lf 7674566185375712411656) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7969903257133114802212) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 1053968765970890854) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703081) (lf 8855446060660679245876) (lf 7583703081) (lf 7583703081)) (node (lf 999917878962077846) (lf 7305631306099873546252) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3391773) (lf 8781532989073698357310) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397525) (lf 8634031073187070640152) (lf 88521223397525) (lf 88521223397525)) (node (lf 172627285327898) (lf 963872582892437562) (lf 172627285327898) (lf 172627285327898)) (node (lf 1008928926708973726) (lf 7674737328758622568468) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391829))) (node (node (node (lf 81000833945388945089052676) (lf 819738704125280280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026919682631073957) (lf 8633886966795087544360) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99740291233317385788735498) (lf 792708309060026376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7231916398394055458848) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 954863185889493046) (lf 1220755) (lf 1220755)) (node (lf 8633913991695749628042) (lf 8043600170231632674868) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298487312) (lf 1044939576281907208) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986864223) (lf 7674755353052736733222) (lf 7986864223) (lf 7986864223))) (node (node (lf 5972959257) (lf 8855139800492854706200) (lf 5972959257) (lf 5972959257)) (node (lf 1080961228892078224) (lf 8486340043499488362550) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120901717) (lf 1044931879968833548) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 1044957172092092478) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 8855464059666025971736) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 1026932873280389196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321425) (lf 7674566193072293806102) (lf 15101321425) (lf 15101321425)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p44367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c486381ca9877314c2e18c3aa17342e4053509b865e426a8a3c0ef22891ee63dc87cd90aa1f328a2c0730676031224cc0750931450e1b880c4a177029c85d8140893b01d424e5141809e0cf4062513d83fa01a489e513f874e1df289ec0f9074e43aa89dc0b106f944de89b849ca27300bc0405137803e0312850d0a1014d44d628480c4a267010c0b48140a2631ce4053509da13a0a1a897c16f0ef920ee42d883b0db544b61f98a84a2571b241be50c580860ab40198058a15705a406882b106521df602190c50ffa1df41428011000a42aa862c0430e5a1d3c86250b9a1720a2a894c6c906f1449e1808374a24b42f43ab47858ffa1e12389c0730e25448e02682170aa60562890c27b04920c7a3e0c7af0f81435686a80a6a23f0c5c88ec24904ed1cee39d80a6a237091c13b51198e521cca88bc0f9027d0b861eb82e0a22b146c2df85a8a127013c8495113867e1012888c06b05c1443e10381eea21b21a43d2c85b0f49442e02580e700c11cde3c287fd0e6d1f6e070831906e9023603780e10632023238ec71d0fb5442619e829ca20f1bf4423885b10b1441633f864e8e431c843f25093867a424a881c8690fe3216c3f85101a17a1e0a424c84b10911d063a080a68fbf1fb4404886e8f63216c3ef47a38f621e8a87fc3c917d543f637785c30e0d43ee1088408a197012c86550f987f20f6a432c86710ca421287bc4df018943d627585e0a1e703743a150f1815a02cc046478185c611e605384790f0143be2fc855ca1db090c31a828c8ef3210c3bc476d8eda1ca64218728a1d7011405390bb028d43a643387a2a1cf03b4303823aa1cb106c26047938f021e4c1b2473190aa1cc23c8c79106c93fde36d86fd1fee20e2871d0df0e0d438636e908521bf1bf47fb88648e47202c39188650e0d43767f2880aa14b1b6c852880aa19f01ac0238243219e0b8c3bb90db90aa1e0285cd0b90ef1436602390cea1af109c81750d58e72214c397474380de023238ec0a70e3a1d0a869c73d014d1eee42187baa1a31df43fe87bea19f090c14350cd83ca08d2865c16100bd432620b85450889431e01382fe8e2b05bc84b4711808a034c15d816f014e1ce439e87110e2a1c943a590c580b2000c09f50c38e621e4e42a8792a18301d426c80c4a17f42ec05350b7a16e029a85ec8430e9542ee3a590b990861cf285bc73f206604fa85ac68b158d1d1e4298746a15f011485750a7808a00cc0688169212f016405390970e491d6641487588eeb429c3ba50b383f604fa858c04b00bd1f4642987748eab012c02e471990aa1d52389c24905fd11e642a873a801306b43aa87590e261c6439d87d1014e002423c50a1a1421d020e3c071038d42be07c80a70e721cec39e87110e261c543b487550e9608940d685bf028142b607d81568e9b1d34414877aa15704fc02c90a98e8e429e4298724a14b219c41c50a38312017a813c075204d4286142871b8e361df284fc8691043216c410509d8efa029c38d8740a13301c484c509b84860a1284cc10103951e460538791212f214c39c5095809e0d24849c2470539018e0258062a12321b441ac6b10e3f1c7c41a508f8dca1c147f3cfe70df542362e085f0a11700ac13b440380e2072a200c403017e1002824c58509f64122390c721109d422637386faa10f069c0eb50858dca1c1a841c22d03dd1e5e42d8796a10303b411c507f8de6110c2a3507d8432101483dc0c30bc541e61c5802ca0db1bf42fa906d10b141de125802c8f631c8c3d850758de21c1a839c12b0a6941c62f8906f8fbe41b642d8802a0d708b4834c12703d1419e2c7902b824e14d23ccc6fd20561e62832c56d08863eba41ec83d0db51f8642587e0a0c71fdc40487aaa0c31f743f7c8670fdd417e3f78867108941762a3905b8fba1f9e43387e6a0b30fa41c782f8a0af212c3cc5055810e08c40f55053868a0bda828c34305f1413e21a84b6a09b122c25b504b8e061abc4328867105d412637d90478be21456424884b1009143628680b10a29411637085670a2e149a821c029086d41066c983091e7940fe07f812ca0231074808503d80ea138420e849ca0771c2c32f5039815a02c42f0503788be345281ac04b01ca063c02f47bd8f7a40ce414874ca06302dc05e802ca05f1b7c312902d8dfa203c815c84b10b940a602884e1089d409e271849ca04b13ac0625023873604ca810c0e50096065402f501f8322167280ec0fb025d08f605580b9047108de11e80ad046d406e30084dd0a25406605f8238a02f012c07382c900c1405602582cd00c1404e1a086a6a02301d42708494a01f09cc318500380ea106c801500d89b6177e028841908a1176e2ef80c10bb5402e26d8512a013012c0748060a00f083430084dd0bc1401602580e900bd400e25784d90929400626d844e9fff09b40164ffd88ea3fee2d38ff98dfa1fbc7fbc86710ad3fd612682f69fe711d43364ff1908e203642d880c9fdf0c2c7f6c6fd0f1a20dc42f4feb88ea16b27f4c6451fb53f9e4228fe590ce21927f1c27104ea2a027f0c35b0d6d3f7e1f683d89fbb3e047b286351df13f6e126834305493f662df8fd78a36169a7e5c56d09e63f2a7eac5730b0a2e827e9c3c1079e2a3c2b78a8a9fa30f041e78a969f9f0d6c18546fb8dba1bea7e6c4f509f62ff27e5c44308d9) (q (ReplayFast.packedGroup 6 0x215c87483dea20f441c37d51f980da01ac8fa51f782560e72779c849104538ae11081d89c2338ac70883a51de5142e26e850b018947d6308866ea3e714642d650fb868a0f9487d47bf808e1efc3dd871b21a6003414351ef80da13443e550e58932439424e4df79bee07ec8f74df79bee37d41018e629bef08040fe82051bed46fe07691bea3e3071c73151ef83fe07f471851ed865a0ce46ba51eb841a03b486347bd808a151442a87bd028d47a601b8045019647940b191e78e8e1cba8f2c1d500f938ae7088e2aa3c7175c2d951e1841e04040e15129859644a2398c3a3027d089603e87310449477e08283830385473e07391cea3b7476c2d951dd8b9a16ca8edc15702be154c0d041c78b66071a8ecc30304821e4a8ebc0c30a2142860348047066a07f4850447980d60cc41eb8478a3ab136c22851d3841610128e8c8290fe6169a8e7c2cf00c1440688082e4a39b08fc86287750509472e2748450a25703bc89547998f320e628e4c21702ad471e1d2813ea38b1aac348514d865e090c035804721a61d043bc87852299470e1a086bd06f143360c190cca38303ac305850ea37f180411c51bd87ae07f40d551bb880a46e61c48406a04b086481251b781fe04ba8dac67b0d4946ce34a80c4a363039c85851af81f6057a3b5c22500fe1cc6398876a822f00f41cb8116a35b1f5c25451ab89d6461a8d4c419089d40961a69024a33f139c8cf51a780fa045c3a28732a34b0e9485991a38e9a0a2a8d0c4dd0bc5467e2ab84548edb1db4112519d89ce113a8cdc3a521654666253807ea32f00ac13d51958bde08928c9c4db0a1d464620c8551089d463e20c8436a31b00ac21c518b849609e28c4c545028d461e1a686a6a30b099c0165183849609da8c0c39f07fd45fe20c8456a2fb1cdc03e514d850a4534172517b8a7a18cc22b5179849609f28bbc0fb02ad45d63da86fc8f270c9c3c982e2a2e70d342025171a05a188a8b7d09b0e9a42ca8b6c627087545ae3f686daa2d30374030514d873e0f541ff513d883210e289cc0e3096a0242899c419087544c60bb8058a1db016485490b2a19f0d3420350c990ba42e640385f0a15f03b428750ab89ea429e25490a38fb2217284ec16921651ce60278738a06f07fc857400980da0022433c0672145218e023909c90c3011c85c485f83ea429a170c06b05c1216e19a913c90b301248764855899e43220b1c1f502c51d2e028874a90a701448a6484b83ea44ca421c1f5215520f60339138906f0cbc867482d88d640da02cc04300b1188e36f8622835701a40d54285808e0a12040c06701010b8e03582e2835b01a40d641af80d206ba03ec06700f911ee036847a888b01242224289808e0a22146c04705190a1e02382868517011c1454147808a051a0a0c0450281050e0228142828b01140a2413f808a04fa23ec06d08f901fe033807e8107019c041482b89ee12a21ccc6e3073114ae370852a8a5f1b84297452d8dc214b2294c6e10a510b9603582e488ff01b423f45278dc2149a312c6df0c49187e36f861e8c431b7c310405d809a0172414c84b1079206e425881a8fd7212c3f547c590961f12407c84b101d202642d88588fab216c3ea478b90b61e2a3afc85b0ebd1d1642187448f97214c898470f90a61c3a3dbc8530f951ed63db87b48f5b1edc3d6479d8f6e1e723c7c7b70f1d1d9e3db8766900f202440347f790121fda3f6c8090fd91f9640487e48fb320243ec47c990121f223b2c8090ec9209641b8824903b20dc40e47d7906e1f5a3e3c8370f8d204641b88108e2f219c38b481f90ce207a40bc867102d1ebe3d7882c8fff1ebc3ff47fd8ffa20aa3d0c7fd0f411dce3fe87728ff720a43fd477190aa1dc237ec8630df9217643086fc90b3216437e485790ae1bf2420c85f0df920fe42e86fc8db7210436d4839907e1b6a38bc8390db5005e38b80168e1f1c3c00b509b808e426a859c0f9008a42ca884c04f221141460399050a0a701cc829500180a24002805c0e92015406e076901a892b01d424a409580de0252048c06f01213fa60278fe8853b013c14e449780ea125a24dc07509350a9602782a48543013c150429f809e0a7a151c04f05450bfe03982fe85ef01cc17b42f980e60be217dc07305f53fd60398ff485fb01cc17e445180a211420abc04d02ad0576026815c82bf01340af408f80de023a049c06f0125056e026815a82b301340ac41c580e207120e1c0710385072603881c888a70144229445580a21152227c051089d40a620e9028a2cf03a480a4fdb809e3f6a8b2c0dd216142b6104804d030642b28b1c22f0e191e3641b878c80bf01340c480e500bd445e0fe8047074e445a8b0c6070a25457e2fe823688af014422b515d841a1792897c2b1225d456e2dc85e0a2b303b4288512f81a644ba8abc3a50ef938461d083a31c212b9e2e18ae68ea71cbc429875282c703d40b1813ea2ab01c410990d480c3012c0304ac395860f245755153830a157223cc47905c945461a386a88b4b16947fb514f81ca42c239fc04b229d029e39f80a6a29f164402f514d81de452e26d80c4a1ab03bc863c4dd0189428e86a808094570fd4515474b859e018239ec04d214501760c2805c8e73010c05380430e721cf442988430e4a1d2c02c90c7027d45262fe855ca18f0a9c1cf829c8397) (ReplayFast.packedGroup 6 0x10a491845238db2148c3115329812207aa993c48b097d4c963ec8812a4834904314532385d619da990c07b263f21043eb84aca63b121425e531b89821814299524f8d0618449278668a63317042d350a3a14620aa98bc6810c2a19a298ac08b063d4c4e2c98534a623203c419530f80de01cc190530d80de01cc985c27506414c26137831aa60f01d403784bca5e31b84978530589ea1aba981c60f0dbe3fda6a7c07500e216da6a5d3031a9e12846a553038946129471d4ef99c620e9477c493f8b8e170c49f530189ee432297fd2930be54bf67f28704a5f701d4039867aa5f31b641ce81070a594bde32a82a48db71b6c97ac7e50a4d4bce2de90e0a5e30fe496652ef8cfe1c12974c80925cf211c91c505b820e07b2789c58d0a693bae3fe87409d971bf43b381da9aeb0c1c1818d749acf359c1828eca9cab01d403785050979385e30886209b5b11d42d34d538a3214a26a8c6f7027a15ac086854920b614a2489c2df08ea3c4c70b83a71dd5242630882df08ea19ba47cc02f00b10196484806525ce23e405980b507fe244c48c4c8b91b6251a489c8a100ea01c448987ad07b6069c2dc8946922721c46458947034e244a645c07500e216ec2de9074922701c464586fc92130fcc47c490590821c7c35748ff904a1ea241ac8351081225642088110c3d2246903866a90e7437c38246b390821c7c35943f184de0c821f7c06f00e2044e6a9891280cb4b9c47c80210166055c0af80b5112216440c5890507fe01941e08071112a24240d382211c9d019648280210166055c448818b031a061c0af858f0b22154c97388f902c201d4037806500e24ba4977889510e623fc0d3822107de0fc46d68d511caa395c66b83cf0226133c0649096a5df0fe447c52db8a3217047fe490591b62412448c8db112224126a9d2db1b6e074c6ad48918166224429a92e711f202d403883ff0782225447f81a707e615fc73049139aa6393a448c0b3016a102444849118a2612f2448c8db11222444482c3c11209244697388f9078202dc05a807500e601c444a8909034e1c2c8da89130cf20fcc48886831ccd224601080b302ae041c46d92e711f2224409483c1112a23fc48281a70a3215ec29487dd0fde4bb62e085a8a3e3398474981d11b11236e03a80710b7122462f3807501664b9c47c80b700e216e497688cd11b622440d3915b07f217048f852ed80ea01c497385b911f216142f38075016e02cc03883bb112a24148ad81a70b8239ba975c06f00e208bc0f552e987da2422973c06f00e24b9485681eca5cb01bc03881eaa5c701bc03881eca5c320a443552df8e3e2102905d20b107d4b7691f85269b5f1b748834d539b5e07546a952db839e074469948f991f2248248dc5c1123523e61e088f8a5b30d0c126829ea5af42a409f52d5867a091c15e829ea5a71b5436c8546a5a30544299855b0aba139c2ef52cf8d16202443492b2a59b0b7c965c857259343a41ec52c79fb215bc2df92c58fe24b0e40185f2a58301ac1938740a57f091c160829e8f73133420b84450f7211fa95ec5fd0bc54aee26884170c6a111295cc0f92175397e74681d11cbd4ade19a820521a505c60b881449b0b12842538d849d434adc2f485ef1d414ade7cc85ed1d3d4ad610883e503854ace3768704a563083406252af89d21152776c6c909b61442679c33b0626092417b4cef99de33cc1598eec99df0abc15d8ceea55b219442252ab9f8e3c1431a8faca53b013494e52a98b1a41ca953c6110c454a9635892a38e3e2132950cd3d02e2349294fd1030b514a76028855ea53703b406f8d3aa5330c1403e873722214a5e32282a486cb00e41b25295a23201f2949c80710b94a46039834501894a3e33b903ca51b0f8c200528b81ea03e46935289820a100a85dc04521754a1e120830722214a1605880af0d494a0e044831ea1870c9c120830305c50d9625183090102430c1b252818162018293fc20f0202057a93ec55109ce11524b3c4e112cd42fe0fa90bf028949ee1f29052a4f31fdc43787f5104a1a0c33492778daa1c0a1bfc0e101210dde1bf80af06ed49d616f86831e3949ce04581eea4e33f94381526f89ee412a936d0910e09384e1d18e12a4d7183c31052698a2e159429452678c72499640b880aa4bb145c92e52638aca170c87e92618be6497e403886ea4bb159487e852924b71f84435525987ea41d292bc0fd0385495634187048ebf1d7c4015253891619d2928c6df1081259e20e845091cb23944b3524f8c3e203c411524d81160c8a925d23f0a5d492642092478e3e1ada922c0e30121490e2599241883610da91fc7e510b948f62b18534a47717042f952398dca1bea91bc48b23b948d6129839ca46716f42d952318f62203430f86d90a4d16be2e385aea407022c901522f8dba2022916c4350a7119b642b881f0cd948ae0a88560a45309cc1ce490f9082209433748e587920f044728381121d489e0dd9225891616e2911c4350c5d48862de85b4a43f1a0c336521d87e60f7290dc48b0b6548663b2885ca42f200c2f85215884214ca909c1510b1e156a908c1bb0b69483e2e085aaa41b1fcc905c7e10a5148261a28404a40f207c42b52058af614a429381070842480e0f784c1043a13bc2fb514386d2450a900c231045203128ffd0e90eb947f61788676a3f7))) (q (ReplayFast.packedGroup 6 0xf04583541b96120f045ba5419997227842b789d6a82f065c2cb54158afa331aa09c2e9037e031244cc8dd11323b2c49354118792290a832c68b20c9503e8868704a81b0d1495a821100360312a05cb351672502636f9402a80f209498b4de59b7e37942f68deaa80b26bc1e08998a807184448754019de648e29ffc3c914ad4ff61e48a5e9d971b8408a8eca9d430d1c3524de78ac6379c2f485ef1d4214946e04de79bce3e4c2f58e9ca7f7215c874881f27f219bc30883df16254fe690e8b16a7ef15ec2b28b4aa7eb23c41e088c8a7e70f3c53f539f96ea2dcc903d207243d379e2928de70bd636f29cbc20704711cd6268873480fb0cac03e42258196089223cc1fd08f11dae065876aa2af1bb49cf4d758566455a6b3cd751acd4ade02392b6a5a3163c96847bd84061ef2897c329225d4e2e277938aa72b4e549cb532f8d064cba9aac1ff26a94d261e89348a333033c8cc4eed81de3bb26a8c5171aa14af610692bca25303bc89451e5806e4792398c2010e6116be28d85ae85c30cc417048598666216242ac04910a9446e15f911aa77f084c9df407f806e01fa9a5c20926954a5e1a59296a7e3086486751bf841a46fa0b1c04502c51d2e073874a907b032441e4ff586863fd29f2d3e501214fbe24b93ed883614e29f5c4390a654fa636c85aca7cf06ec2db53e5815e02c417c802b092d4f8e2758347018946462739190a7c31bf43b381d8a7bf1b8c420430d9fda0c329eec6ef0e054f6e013827aa26303ec01482a18a6a10ea04bc247054100c61d2816f056603d40189131027e028404b877585161dd402c513180620acc3a790330e361cac14580992261424e15e9092a7b305748d781a08127038c04953d7847e0aac14253d589d64eae10c85e08f0f090c3c3499b87a20f244cd5393885a4a9a663cda519a6059c6634cb99b4a05cc0bcc17919714e2e23093aa905b4e2c68e882d1a414e2e9c9938a953f0f3c54f5295822a49726cacd951a1a00be0179294a7a7189498886b0a7a308fc19a8284a79f037404753cd81f6061409753cb85960c4c3138279849209e29e4c21324ad3f9e3728fe70e054f1e20c9000a78b15ec6d753c38c7e472a828c24d20a14a56064929500b1433610480df21994f060bd80d100b14efe27185b10bc14ef624486748d47091c15246a18d42030c351526785e20c72892c60f24d61a149334daba24a06ba2b8ccc702de36aa2b5c56b0ae215dc61153bb88b2346a9dcc5190a4d4ede423851927651dae01b876aa5a708fc9695293a52617da2eec5f90b3e177285dc1f501ae42ea87dc39f21f54ed629e884aa7671ec429353b1817a02ac25a850f0e1614429d7c203275b15140a053ab9f16119c7d3407f83aa032c03f4753a53a24ea01fc03f0ea51dae0ea876aa753336c66f845919b94e9e22c8cd0a74b4a8c357471d874e210a27fc71d09fd4e8e05581e10966023a9d0c2df1fbd4e7e3428636a73b1a141fa92b2a7371c8437d5385a70a11b29ccc0d305620ca43e590bb0e4a000c02c53979f1611a47d6539588ba118c7cd539388c611847de53918486218a86cc32f21b1473615691cca71f345422d8d0ca71b004c22252d385524d9a65bcd17094a32da75ad2d30c6d1db63b690c49d573ad42308eaaa7173e9c2358faca7131c5c422538788e24e163e4884ea707088444f53818c5e197a9bfc60f0c3d4df619a913ea6f734a40fa8d24a2db007c8b64e53801e11126abcd571ca6074c6af4d5783aa073c6ab53798e8e04fa95cc65126d1335e3728702997b022c2604cbb87e64212655c1fb257132a66548cbd194e074465d4ca9995232ac0e98cd6995307540e78ca8a6ef0974312536d817202ac0b0823b26d945ae307916aa5871ec49614cc3a0de14ba660ccc308b233029b6c04d00964db29bac5170a4d4dce0cf819d024a08f29b8c0bd01720144026855d0bc533260b98cc8a6db36949b6817526df05ac65c536d809a3694025936b9992059c65e4da582f605dc0b78da4a6830a343a681469df30fd477c4875a68221d2451c2750c5d21e643c83cd078e228a43cc87b078a21e29b4c051009e192a8b5c6f322d641fa9b3c32910c5455e0b79156a6cb041407f81e8a5330e2417f4753819e07fc0e985a323321d4c94c5363847e0cdc1435361a06211429afc643257d4d764c083c912ed4d6e05880af0d514d6625993578836125294cc0f703a606b23e9c24f05391cd623d86910ffa1f4a03ec3d7060a01f40d5800300224a6203ec75b0eb21e1439a82e1000a01f29aac5a3035d4a66193929881f307ec07c8146a6a701141018740a6a3080407a81670e614d3e05580a9269b106c016534b830605623c3c32f05190d86100814686bb120c8f1435780da1994121835710c60a1c41b877f06ba1ebc348435786ae0b8c3c390db0f5e1cec1b0869086af0d641ab8eeb9dd61a429a4c3cd078e2a0a4e1c3d113854d1e0f581ef01fa100a9a2c6d50b6a16cc0d1847307b623fc334534390822094334488587922d223fac8250fe921d643a8885022a21ea9a0d341111e043c44b5341821a042c469533f809a056401080c4a67b013c14f802301894cee21493398c22187a99bc151266b16cc4b38560a667109c30f533184164a42997c5c1265e1b6436b8669213e1c0a997c5c124f24c62996c5792657) (q (ReplayFast.packedGroup 6 0x2934a01941308e60b743719403093a00a40998db7147a305411085c11ac6395c0e98dc09b6f11cc16e86e3280601d4174849d003e0314a0c83fd0d8a36dca318a569b6f088408a8dc2949b50dc52683fd284a30669fe8221022a0f246e08a598b823182526c2ed05d24a6436286bf0c8e0a945268b9918323f746144a4d9b6e293451a8a591fbb17041fa8fdc948f1274a4e841b148e511c23982ed05d20b7494c94b8948f2ce45a98a2516ba2d945b98519044215ec26084ef0bee200c21493b2948b142426049f585da21d424e801f05d240f416e807508e60c8c03b8089018a1c2c4fa821d04124a642b094b50dc6291ca0194130dc6500c52292c7982a309c9639486948f50bca1b87618ec2291a4fac47310ea127400f802902660f9c191807505d20224062870b07c227d2a0ad45d14bd292e2e089f784424bfa4fac2ed05d20b7494c821b14961b8c4fb9403282a30746358bb107ea0f44a30814f13e95056a0c8a3d182a52a45ca49f7a82a30846378bb307ea0f44a2d814f13ed5056a0a8b99183252a451f4a4ba88e292ca5cd40327f5292e5a98a2516ba52a45834a458dc6500c3b08a4b14ae4b1c5224761822a07743b087e124d20f24a5bc3b51755291e5268a5f258e291aa5ad447296a52dca538a1ea96f52d4a538a1d14524b1c50d54b596a62d745b992c7168d52ce9ff8115044236ec6dc84591b7952c61e283c9157550666db93fea82b36dc9fe4a09879e2822633c3150d9613024ecc19718ce276461189db0b16331a4ecc1972832331c4bd89e113ae528c4ec4c67832e50546338cc7079227eaa0ac197282a36dc9ae54af8c5252b636284c0a9571fbc40054a98b8208841fa8e94a94f500c5a78b5916d2528c5a154a594322ccc59e8b2f294708849634977a82a25daa50c3cf14f1527e0cb82211bce505473b8ce11d0a0ac44c1549d8a0a4392a49c3c918b521d6a498874a9371b8ca018be6a93315ec297549380ea121c90885b50372524c04583230676525e12882fea92b4fcc5b953d9a7b2067aa49c24928dd524600e80bb05fd523e1e4948d876a24528bad1750825522e05f823aa9130f245f3487590ea16d2a26d44d0ce1521ea018c0aa90b1c2c61054838ae6423aa40c4430c6d51fe1e48bec8ce318543458670a8fb1a0c7f3547b87e62f9aa2ac7eb0a8d19b6a0194550cd91c4e2598712a8f310a48225477884213bc260547587e64b2aa39c7e5109e48e2a38c44f0c9d51be17f80bb005951b6341908ea8a31b8ca28546b8b8651a637790e2a8cf0ed45df5465876a2f12a30d41307925182a31c3c11465518652b9295188d517ea2d8c3107822e62a2dd4370792516aa2ec3c11469516e52f9295189551665a386e50ad21beaa2ac68316cd514e412886d0e094fee5b488ed87822c0a43ac2dd08e6068c43a870b11da4fec3719453240e068ca2a5457879230caa2ac2dd07921b8c8fd8beca8a70f2437182dd1139510e329837ca7f7511c23982dd27f650fc90382dd16ea510c4b7c3cf1fc523b647682ed03821c2c243807508e625bc0165451a806481ca27c3c918ed25be37182dd289e481c1e4896ea89f0f244b548ed8e160bb40e0848705ba01d4239802d11ce23c447686dd240d51364148822a88f1b743708b3ca8872dd458c83f30dca0f743d688710e0a1a2c5b6862b0ca62a061e78a80a87f2ce49fc87a710922dcc2bf9238a84f1a1495953fba8161b849fd540d840e031243ac1a3090601d443a943f23c2509ca14940d288e510aa25c3c9184551261a88322a88f0f241da83b3176d51163719206a8870b745888b330dc247eaa20c7ad07bd50fe24380751de62374a1ec3c9129d50de1e48c6ea82f505ca09c3c918d542fe1dd8bb0997331bc1dd8bb298cf32e42b389e494a329446338c43022a10a42b38dda9137011485f4875a826226c241942710ea50dc289543984424a4aa1bc4af26d9504e44d8483284e21d425784ef03460b7423985130d8a4e5ca09940b0dc650bca0183c9184d50be1e48c30a82711cc3708579286e504ca1793fca86f1b84a1c94031626288411083f30bee0f748748800913721d42578483090e01d444d8ef30156144c9b6c6c50c5121ee026804b26da065c43d4ef385da070401649299de6422244dc2ed0382121c16e807508e6226c494802c91370bb40e088750906121c03a94371136144c055802ca827500ca1793fe8ea7158c2bd85650ea5226e37084ef0346120c16e807508e61424a098579285e226aa1bc2ed0382121c16e807508e650dc016543b88524a9aa1cca2516ca08842148ea2a86f1b844704aa9878a2aa243ac875285b01d4243942c8e271c4c4968cf3286b1b1c315492d8646189c36647138d820d1c389832291a7211c37d489da3f62faa43ac48700ea07041f282ed10ea00b4026804f11a60ecc1da88fc90eb0bb40e0848700ea508c01680ab272e0134025857910ea065c2ce489b9136500c44e492991a624b449494178dc6500a6f2d41710eb0134025819910ea3792a19c22103ad2386470940311cd50be08a942ea8630f0450a542f844217dc3af81d6a85b094417f80bb285704140165429849a0d0c17f4db7822a08846dacdb5081636da6dfc115044236faa13c0af015a0bfc01381c2a84b30c41dd8b98a84703f4099542190921beaa0fcb73283b) (ReplayFast.packedGroup 6 0x49ca2bec5630afa159450294eb1895309663288e08f2f13642838796904f1464045807508e6208c41387e10fee47cc0d181ed020e14b42108cbd09b2127400f80291849480e37883f50e0928fe51f81ea9fc70f0457d4aff87822bfa612c1ed03d604c40768b55844e0312470c2ed05d20b7423988e115523094a23939f16aa539c9038fe2a1ff1b5437d4c25811601d42398b5311ce2ce428c86e10f524e7c6128cbd0a02141c30580c5036607aa612c4210afe51cc2934aa981161c2c58684311552303e05e849c961b022ca5747a996a61ea459c4aa980ea10c424e802d016203040db81ed03d6046411d4a5b908e213c3d888072409238604582dd08e6502c370871311c2500c3368b69148229563858b58934f0f444d34a418a3250943f987f10fc2200c90248e188e60b7437087130a322384174808b00ea20fc42b87e10fde47cca1281a316ba07b40f58107240214b426c8421197928fe1178a0d87a226aa3d4cb7316ba4ecc2bd9425298e10843f881071006480a3cbc1b301891c4e5a99403169d0f7e43a879716da50a481e82dd08e62c3437187130f5228341ef92070dc6290428c944d0c9e296a1efc6e3240e51fc0d383df0f4e1eac42487f723e616b4619851b247253346074a0d85ba11cca2283c918c51ea643a8797161a1ea49fe87130dc640f416e847321fe069c1ef87a70f5621243fb91f30b5a30bc36b851b181a53b4a6686fa8f5321d43cb8b0d05ba2f8437194748e271b8c5b69429207a0b742398713147e500ca498a0d17aa28f40d383df0f5220943388c250c9a19545544a0d8e2628fc23982dd0dc6500ca498b6d285240f428c93f9289a29543268655141a0f2c52b53f988e60b743719403288252225ebc2ab0c7128fe16e847318ca4fe45eb8a3f034e0f7c3d587f7241e52129fccc6505ba4ff4239944121fd4fa63f2881296db13941a39456961b1e5c43a82dd08e62db45868b3114322ce40d393e90da21b4c33787f50b594fa642b890f0fde4fa25b6c8750f2e4fe43899429207a0b7423986e129ca50fc5aa8b6d29e218bc12482ff068e193aa1fc6e129ca2c5c5a981a7287d53c628c86e1084253c4a798a28a9e3146437094f129e720fc3f0857f0a4d53c63708b1b034e27d67fc91f28e2753bc38980c3093a106c4fa471385fe00ac124849d0c5e140c3895401a8022d5aa77d45905fe030c24e94dd883618a2a00c65116a215fca00867096db1b849038b6d163219c40d388270fee47ca5aad20716a95166124862aa7f30b74239940b0dc24fe4a018b13169e2884a20c1a723e651043fc53f9962e2d4c5129459034e1fe43d693f8a8b32c5c5a98a25034e47caa2bc2ff005612723cbc79705ba11cca6e86e328b2515c1e494eda40e30c2a74c5910ab15166a6e879710ea51641e494e8a9d705442af54e98dc60ba4a6782ed05ba11cca74920729d54a661fa9298a9d70ed494cd29917895356a6a852ca9d31b8c81e847318fa318ca748c7b078a538455e54e98a32513630a86ed289953763cb82dd08e6511ca6e8b3929cf481c59d54e5944e481c51254dd88e60b743cb887528b2511c9cf94dd240e2d547f1c5190afe0f3c7f19239108e1ec4a6a8526a9c7108431454dd88e60b74a2394dd273d53863298646a9bf1a1484754dd87820e2458354db87ea2c1aa6cc3990a5a535e12994d5884218baa69c3c1160953061e08b0096130f0458454598f2e21d481e82dd08e65164a609445288e19b2a60d451288e5302a2cd459285e0f243718c7518c2297c28c8115107e1f84a68c4290a595166a23940b16e620243728847220e51642b185830782157c4d58151160d533e27286a4a99b158c2ac54cb8ab22d1aa64d4bd18c1531ea1285190af64832a62c6e328064ffaa61c1a328655306a018b66a97f08840ee54bd9ff25092a5dc821297320c435754b58dda1a1438154ada84a1fd4338544984a65122614cc29185d52a6077837ca90f08848364dc1822a08846e05463885240ba614c6851851354658089a51682287c5998b4d0b8e3542a2ec3351ae930ae341868b1855516e2e085c3180d4b1e2b0838902ad1e5e9638796a8970f1455b54258a324c62755cb4f16d22d8c2e0857b1d55417e28c93190af6417c91c54198a4e151c22c85f0a58f120405e92c6a7672d4c5ae8b730a3215ec830d31920c2149a963c2ed00ea4aae1c8802ca0cb512c1e48fc5985a41946084c6798ce0f247e24c418b8e31027e2cc57188a31b42b385c70d163f12633c579255617042e18c3918ce4a52955cf991f5611647dd5295949e4a5461f4fdd94f20f3c5b04eab8d163f9a72bcb53144a2d742e082211d56338a6dbd45b285d358e0a9856098cf1a2c8474c658792318252cd089148f10a491888468f2f21d4523879694a329646374a4d876a2e52523c49d0836319a3cbc875093a106c3cb862913eb18bc18b94ac8f2f21d424e83e70836007c81e807513ea094c18b8a47148a11cc16e949d043a52d4371849d005204cc20d82ed05d240f426084ef0b2a4a6436286bf0c8e0a9452694030f2e30746358c650afe4aaa3cbc6e328061e5c9634a4d8b2a50bc52887978af217dc401879707320f241da8115146d291652282e9018a08242b04a47862e527424e80290266106c00f82e9207a0b7403a8473148a03142608a470dc6)))) (q (q (ReplayFast.packedGroup 6 0x306472b86e3285e51445264e57a88e2cd4a288b3898331b8472b8c19282650da60ccc190dc25144a594eab8dca1bb46394e578dc2395c755945116b13aae37094511d55379611e83910389292e2e390e0924f1b8c1e48c1b18221704a344899a94a2cc244bc3c5141d21ee2e090e28ea728a45258b56847b072c03a8487090616d40e081bf112e1c2c44c823d284621eca1e8753079224d23a9c075090e120c2da81c1037e226438587531bc922668a1802d04d60c7244bc1cb0b6a06fc0e081a30906121c03a870b26861b8c44c8897124e308460e93eda2864f8618e825328a1225e37193ed112e526c110807727c14fb603a93ec9133072c2da870b034651bc11e9423293601dc25984b11132379c6f2549b803a0c7c190836f04f537962da942300a201342b08de528eb12c4365831e9bcb08f4026804b1bc951be03a81cb090616d40df81c1090e4fb2a09d41328a318449ffd02d0c414fb68a1802d04960c729a1c075090e16d40e0838f07124fd401652838c224d0a8b5d1432506031275dc0ad28e92db62578532947f15cc97445af8e1616ba44ec8470fe23f6243ac4d90a2516be2d7889d10ea310c2b182dd08e628fc5b683c92812526c9d98a5718d6069c9ff4b6da85a500c75d4a3f90ea310ca2885af113a2db4a14903d147e193432a94b0947f158c1e486e318de31d46258c6118f2170c28d916a913b21d462185af27f2303c2c7825127d919b61e4941e8b5f51bc43a8c43207a0b74239866d0b5e0f243718a3f113a2fac0d38a5e8b5f2c5c5128b53034e16baa37c87518864fe481e80750a6612bc20d84b3093a51bc058824906460dbc36380611059536681e8558a58f1b1c4164c4390ea303c81e82ed1886022ca4e9299197a14e498d84d9024e0484a6c8aa90b36144c05692c6a9b321d46218c0f05da022ca4e92990a72049c98d859b10ea310c60782ed0116527494c931b148a1c32a4ec0750a6614d420d81210059291604582ed00ea303c174903d293a4a6465e84d90a1203140d98a4503d54a6603a841b0a6200b40db81ec9887310c21a929926360c5c911548584a60e62a10c6dd121e20fc36a942098870b742398c4325321c2c336539f8b8e169a94cd2990e19310e1768875181e310c9cf85932909532e37794c78b8e438a9cfc075181e14cc29a939f0836127401680b10182047411a54ad893a136426053ed80ea00b409693eca93b01d4299855f083644c4016529987ce0bb443a9299293a166c1769299181e01d495582e9181e01d420d84810a7206440c38193295a0f8410d54a7878e280294ccc0f00ea4a642994ebba85a529c5104c4390ea0bb4174847328a2310c2b183c91d7552b6062914301121424078549d981e163ca42c3912909310e60780750a6614d4621841b046e524e08e802ca90b04b4a4254898182101aa42c0750a724a6620d92aa9d77297c6308c6f04424a642e085f3100620043f88fe526321b5c3834c43981e01d42998535083600b407d855b18860f2452f8c6118de08842e08eba9887310c637856d189551465b98b5d144a2d4c37285c10442161428ac5f30a2a1bea336d4510cd94e7e29984af0c1916bea16939f16a621743fb92e90b5e158ca65547f840e08e4a3ac1c50162519e014849ca7ff4ffc1e48c5b241e170411092c4a8af0f2463a54458ac64852336c66d28121b745b4542d8dba1b7c5b448758b6a21d4a164ef38792519a621c5850ae6310a43ac48700ea0f94779804f009a0ecc3cbd48f27e90f7e0608156839721d41ef87970396022c90f93f9080607b40f591630261502e370883f20ae1f84a6c540186760bfa9fcc02700520bfc061849ca43f02fc060945697c308442024a3fa8ea2f8247fc7f1242d1ea61e28abc8ce300a409841cb90ea1e5c1ef81cb0f520f245b686710dc60b74239944518611ea616e8473281653bc32b8b3d0e270f3c53941cb90ea0f7c3cb871307922db40e58671a9de022c58686c50d8e24b20e5c47305ba1c2c0e586e10e2619c4a01920518d519c616e84730f5253bc3288be318ba0fcc33888e191fe0f623d4c2dd27f11c4e045870b03960b7423988e10e2629043d48b5929de195ca5047138dc20b742398713280253ba470c70b03960b742398b570f522da4a77865116c252b45b747a98dc2500a0e5c1cb0792318416e847317d631bc1f9942520c60f620e5c08b08e61ea45b9949d147e030c06081ca8f2f0f7c43a88e1184a0f243cb52078c4e0c8a413c3c117791e5e47086e305ba11cc3cb94ed18651e5ea3f88e105da0ba460782dd08e61c343cb9207104e487c1e38a06a40f1b8c9038c62a7671b8c9d9547fa8fe0f244704797811601d411792730f2e0464302802d083632f23cbc07503d61e5c3064c0f803e303aa3fc8e118c230c4371808b08e6510463788570fde47cc0d181eb045e51361e38a04a8831b8ca5e543f8af210a42978527072e148a612c87507be238417682e905ba2aa4612943f07921b8c2399441288b500c613544188e6209c8fa8473240a1c2c63552058a321704a1287f30fe21f844018579240950fe1768aa905ba0f249fcc6e308e64ecea018c5a984b21d41ef88e1184a50bc81e870b011611cc9d98a41286d4ece28c847318de170498c87f30fee1fc43f0886f100649645e2857d240b17cc294821d020e) (q (ReplayFast.packedGroup 6 0x28441e48a1308e628eca838a5694231b8449384731422289450b9509a9da125c2728e572a02288a50bca2508e6285c5109507885a1b8442e883f28061f6440784ab060e4e4aa82d4ff15e1540e600950190823b2e41294fe8afb15f41fd83c92a021b8437e8767022a1c2c2da81a31d9601eca198bfcaa031b8437e8767022a530e38585b529862bb2a7ec25d073115f637083fb0afa1bf43b3870b165a2b342da8b6100f653ea2bec6e1124e53f437e885d0ece1f6437084730b6a068c385857d00f612ac0ed852525d115f6591857b078215f457c54fd8dc2249c37e885d0ece201ca7e4abf87822afaa7fc6150d1619a2a7ec5b503461c2c562857b044217cca1983c10b86043455f8ac124562622a7dc1a31c5553e64079332a9ef203c9c954f5a422297aa79c22f026153c67f6830ea9df01ec42e87d9095553b6015841b29d718bc314865704ed539e21b862ea9cb01342b054cd87922c72a63cfe31bcf379c59e4fe387923f8aa08d41114310fee1fd94b3079253161c48de6a9672cf41c48fe294970f246a844f9876a2eda1fdc70b07f6292c27c945f26873f742e2c3c91bc90fee1fd85e709f217149a18b73294b0ed4a3fc3891789171652592110bce13e42e2947ea94702bc1b4949f811e0c7aa3fd45f28fe526e44b8a28a8ff517c1e48a088b8b292c27c83fb0b89517e1b782710639171637082210b8a517c42b8fe5071e0e241c8875316162dbc34592028b8b0f242bd82210dc21714a37c4f3252517161e0838915f115f61108765100e50cc2f9810d0b8626749158b1e89f3292c1fd847309f215f463783c916b915f6370857d18d617145fe457d87921b845ac85c5164513e637083fb124e484423984f928d231d45b98c0314be0454216885d10ae1f643f28fe5095214bc2be85e924b22f12a34c57b0dc24ba227cc6e114960fec908847309f251a452b85c5147551a6370822128d2517e37e81150f6a1d9ca1981dd034601dc1f4831f07d6517aa34c6e116d22cb42e2c85d108210b43ec881109561714953546181c6023aa2fc351082513e61fd9211079213e2581c61f1fe248e2463c7e50a5d13e627c8389286117161298077064113e62bd86e106021aac239822107120f045818af91196231ca0492830dfa4bfc949833309960f3c3da85c50e0213e43c88412a8af023c190543da4624b9aa0ac3b51719504e1e08af8a81715842ac81510b394d0e1e4921116e60f3c53f82710cae0dbc961c2db279e0c8a94ac3c5154549a63708115121e1b64a05516b834616d23a9c6510c52106c3a950858ca218aa832c3cf14e1395e32886469b6f07042da4c67a8ae1b8c487885d0db21f942948115298930662e192c324d1292e1f385b493b308844bbc5c325fd249e20e84e1092d22665b4940916e51d4e818849687f74844046423d876a0f245ce408d8ea6072c11e903d08e651d4385897707d60fec05680c10712306410a849d0052106c0998a4b098218bc314808d04e2425432886b90b2a01844938db718ce41921fdc9770ea61c2c0e59475047a303c81e889907f62764a179065210a1b341b88e56a10b01d4272834d22d5419638586510d72165483249d9839608f43a9947512ee22641fd838913b1395e1b780611b83165441649d987d61c2c81e90cf080e030c1b4849d0d9a106c3288db70b2a319a1fdc70b13b246e4057836907f608e418e827102660f246e08de7876a2e726e0ca4d1b8237961e28ab49b8317046e08d51876a28da526c3b5175d276681e80291ac612740618406913325dc1f5870b047a40f423989d9166622645988b3d143208842e0908510de201ca6685f293b325dc3a9870b039651d411e8c0f207a01d4239838f07120e442038133005a02bc1b48349083608e418e831f04e245a451889d902be165449349d98ab2158c4ec9239108e1fc41e09425160128c654183bd1615276657f8b56811b1b1c046863092ef1d4c38581cb28ea08f4607903d00ea11cc1f4838f07120e440e2947f2846083c525802d017e106c31784c10c5209c40468651257e45a42ca89d9124f065c44c8d51293e25da3a9c70b039608f481e8473149a0e243a98a310dc650bc5258927182630746118c090c221b9428d8ff69497292c10a856094970fa41078560924f249c52583f5145e2e74a518b8e94970fd45c84a3196622bec5998b3d0ec317041fa90e08ea7072c526823d0182127420d9475098201dc1c4903d08e61b843a98761149628c41f582150ac2379428c94610c223fdc37286f1176d37961e48c569833081c10583e894970e24260807714620fac10a85610dc2217442b87f71fca509487e929507822e7a518c38907d2068c3708ecb10ba1fdc8f98a310782293a3b0c1cb071208f481e876107d608542b0945e8ec3030424e841b207a11cc1f4820f28ea1584260943700ee1d8411094148ea708f452680c1093a00a4099841b039640f42398c1907d6082c10a83fd28ea15843a98b61169a292c5a047539bce1b8442e87530fee509457f4c198dc2030424e841b207a11cc1f483890346083ca3a8561098201dc60c8b6116022d345a086e507ea531a60cc6e10dfa21743b387f723e638ac50e4a4d839608f481e8de507d20e3c1c4839128ea433c20380af01860da41a48239093a0c74366864f0836094c13d8133059a) (ReplayFast.packedGroup 6 0x16d40d1921117e253f41c484f91aa25466371885d100e1d9441f880f044250cc083810b0a6a14e42b184210be6170ca8b8397254d545e500858f188d5456a7f8a5caa2753fc63654fd87922fc2a7dc4d92993139436654a3820e14d25f8c927242211cca1694c911322da416e9283294619fc5f8838f25b55326908942d071223b449384732506502433f868b05ba528c1c7905f29a552f634594ff213e4acaa4ac2e926290fee2e09468811b1c2c046949507f652f2823d047247152f6371903d08e60f2460d8c230b82217442b87f71fca3f6492c8c1128162e72a59c07509024aaaa50c36f064524a649494fea92b0234a595469a9fe427c633544188524cec97ad2f51025505e28c94038a2e30fa9fed4131659227644e86faa5b70e2482fc6470c9e195414e408d8e160232632d4b1292902361fd808d08e6417c63294372882417e5a98b7320be2d72902c42d25b93f762bc84290a4d3e7e4348c66811b1c2c0464aa99426543452b49a387a2268a12fc41b087502361fd825f011a40f4a76849d09ca395c2398aa90dc23e7c7ee94411bc93f76a808c5c9f3f11cc1e48aa98dc22aa47cf94250b82417c3fb8b6f10de319a7cfd50116b5309620685f2955354045a8408d84be1b841fd903d08e62aa41e48c25011a12642728e571bcb215ca898c6c984b1b841fd903d08e6023424c849b09b2139420d8e57184a1464a1285c10fee21bc6338ffd1801319e34586ed0e05309662e8bfb0d1610942798f969553097c1fd903d08e6023424c849b09ca106c72b92410cae2aa45ab8b61165a2fc42e084251f3d2aa67ee857b20be48e45a894fb108d072e28c92dc811b02341fd8aa90396022c135832095ab0eec56a4a41885a48c212fc25f07f611cc5208c250a321b841e494170c224a0c42b87ef0b4e1bfc7fb4c2588e61b841e48aeb2a1a505a520ca410dc23094a5e8b60984b146437086e520be2d643088ff694831b845a68b570af64ba212fcc6707f6290412f83c9240a294c612931506de3792902c6e107f611cc04681cb262a0dbca5e91f5878a2ac212fc30107aa11cc1e491f518d6097c5fe51f586021b848fa94bd04be2fea8fac6e118b64b6c5ff4a4187f611cc8fa808d14822d5c9028b6094830fec239808d0396022c98a836f27262904a505393879e29da8fad03d08e64e4c5b48b2d16ae2d8428c91f50ac615649fb5393a8d22d645918b4d0a3215fc8fac42d0a4e1f8c40887d7104a4e4c25591f504a601dc16e832098cf319c1fd93fd0dc211cc1e494c90e1631ba934c1a307d12ec62bd8bb098cf0734633808d0dc20fec81e847324d2500ca76849d09ca395c38588570fde207ca7f8c6d284a3172a01d269039a319c046940307f61c2c23981150dc2505c41f885720ae1fbca7e8aeb284a2bb2a0bc6e118d652f462d52698792500a633c3fb093600a424c80c10186500c0e691b905ba319c239870b24d250243708bff18b64b6ca0b4c67839a126424d80290182030c8dc870b05ba11cc93482dd28120734633857b282d500e1fd93fb0dc211cc42b87ef0e162d84a128b56a3730714463517d964a53fc72b8b26918f46e41f4468f918e204a12fc42d0dc24a0c42094030d1e20443eb9393095612a412f9287019e45f2a17c5c30e052afe1e48a368afb1854345948087f715f41fd8abf00ea36dc24384732a2a1b8c1e48c31126a210441294ff185a42140168269285d545655f94b287f71c2c1fd542f878a2aaa1fdc3fb157e50baa87c3bb172550bea17951495bb161456e542fa85e545c37183c92a1d545e1e48ae4aa2b2ccc59e94472a23161497454fb904253fa8b5c22325252c1640387ed0fca1bbc8b54abf957e15f49088b05079236dc2438075113e50661c7802ca2d7145c2e19418960b1c2c55f8b0522d653d61da8389176d45ae08a82210dc245aa55fc57d160a2afc6db8b730dc2121c03a847310822094a7f88f129ea2dba582c3c9160a507e1c4941e960b2afc370847310822094a7f857d090e36dc03a83c10712232458294f5a0ee4212a18c0bf04694b7637092dc957f50c455f94f528622afc1fd94fb242228a4509825d2a21544e40f94feaa231b844208811287553ee9088a56a8630f2455f8389242250c2a08c84110224cea55fc3fb157e50441e4870b022a1b84a7d8c6ea2d71bf43b3916b03ad530e0a8855aa8230fec55f94112a221b8437e8767107e203c08a94c304ba50eaa88c1150dc21c2c63594fb8dfa1d9c8b59432a8230fec1e48abf957e4ff65b993fb8dc215fc9744abf87122afa5f8c68b16dd2afe3858abe96030dcc1b580c4957f1b8423993fb28064a0c37e885d0f6a1d9c40385b503462afc5858acd16c20fd45f84abf957e4ff41fa8b00a7fb15ec11087010be52afe55f8bf129814c96210933897e30884715830508252b8625593250c4515f6908857d282215f4570942f16712b862be892707f611cc9fe94ed092e139472b95110dc62b8437e88410ece2094a7f8bf100f61c2c2da94fb183d2b86a808ae0aa232cdca239500a7fb15f41fd93fd167a1b8c572950f984e543612e9450a7fb0f249fe54f987762e0a9fec6dd163a2cd450bc611142353e441f457da4220fec2be8a1127fa0fec908857d14221b844938473142e53b424b84e51cae0f24a85d50114b9285e1fd92110afa))) (q (q (ReplayFast.packedGroup 6 0x3f3a60cc565183136de12e902e9887110c8ab4c0f89e64c825b6c41b09352b862a387eb0fe52aa63738dae948b1d7c38649298712536a487c1570ac1223e7c98fa508ba346a3afc0cf283e033c1e494a48e6f1b1c19143fb84ba1cda067c70b019e1d7c24d802b093213940618929207a11cc1fd8b5716c21704a3492db16dd0fee06789290ebe126c20d802b09321394061903d011a11cc1fd888f0a722aa452282dd25b61b8ca04890f0c2a31ca522c0c1018629141b7827b0642078c4634ac7878e27ca554c0c10162049c11d86290c5e1b1c5548a458182030c8dd8a4495530c5c1f381ea948b0c7c0f183e8911f033c3af84990dc6126c01480c1018624a423991b905ba2914a0493b317fe31ac55485c1111d2916067875f0936106c046862f04a614e408387638dc61e621fdc0cf0ebe24a4046849b29da126406184e5207a11cc1fd802b25b61b8c4208825107e1844a82825d0b5d0fee01592db07f51d7e49480cf148a2d5c5b0808d181e40f423985c115c2310ca3a875f01164c5465e83210d821b1c563824728d219345b7475fa8ea2d5c2e08a290ec6088429985390982158c08380770be61d7c0ee4ae1925229140678b6116ae17046db942d101221a492c83891615291675d908d011602340678c0f272e02345709003148a2db29cbccbd071e2b1a846c08d1252033c846532587ea2eba846c6e3071236dc8468611101220fc4348a4d09f216bc12e8ad721e3170492c508d98b631ac5df85c10de245f26dbc38f1b6d0fee62d8c6b07f631ca75dc08d1252033c2398ebb18860e2437188570fde293427c85c12632483c36b81a31436438a75dc6e31012200c60783891d76106c24e838f29653aee03a8533149a13e484684c121e21d0c0578ebb2533101c82c508d8ac613bc8464e5781c21d0a496c5c70b8231123b1c4350ec524a61e480cf125a126c20d802b093213940618c0f207a02342398e572532527429c8563024e24a496d89a893330f444cc52998c22126c01484990182030c36e84731551395e1e480cf125a126c20d802b09321394607903d011a4a64a4e85390ac6049c4d386e508e6395c37d8847104253fc4d45299811a033c4968499093600a406080c32372126c20d82dd08e614cc2b1942093530f444d4492d871e24b2522c53928ea049c522859aa50f0f3c53a517d87ea438a765c5631c571b749744db7981e53b46db492d819e24b40464de587823f52496cc0f125a106c6dbd4b309392d6e27985f0961b3fc437d4ae1886a2c32563d29929392aa68dc8a2385ba243a50dc3eb07d124b636e89590a65223e36c8ffc8ec7106c259849d063e0c8406180c106de4f6c8dc4737907e16be82b880f0732223c31141db884214e20ecc3b91719033e04685b5034636dc9088473019e1cdc496870b143628a45b081db144616bc0ec876316dd288e5148b6104422cb4a768acd092e01ec058808f272e320250dc4730dc6286c2d7950b0b5e1b8c2398de52432076250dc6e3124e11cca76849709ca395ca81885d10ae1d9440f95132a0a545403d8e2a925b1cdc067808d0b6a068c9088473086a14e43a98107125a28a45b7870b16c250cc3b1cecb0ec524b60468737019e1b8c21a8753242211cca8584350a721c2c37181070b6a068c239892d14134864a19492d8dc61d4c6f248998cae18c2411c2690c551cde06787370792023421a87530a72041c2998563242216d436e81a30e1620fc42e88490eca208ca1990891445208e8448b5a8ea719443144737819e1d4c1e49211124e1b742399509242236dc3858a1f124e11cc2d78a2328d253fc2e188231436212439b85588ea70f240468db70b6a1c2c36e80cf0346076a39bc5632111076e493861b08e6217442b87650fb2207c39b94ed03b6125c71584e522fa395c03d94ff158d1cde23981d929fe2d6c2d7d08504d61d4a0ecce2b286601dc083853927de106c26c84e5206224b4135943482230f1c9ae40cf811a48442d785b514120764371889915c22aa423985b50e16127c0d183d529ea1b8c41f885d250650244078765066638aca198107022214d429c8563084250e495380cf04ba4a1c39b808095c3226404692110b5e16d450481d90dc62b8451d8a1304ba20fc4078427254d2b8604692110b6a1c2c44c86110b5e28240ec8473264a2bb45fe825d00f6109c57053258b6a068ca8c4d51876a2b5a44cc08d242216bc2da8a0903b21c2c9088a570dc616d40d18c6b10ba08843b29433020e042c29a95170ac625da0ecc1a308e62b343858a2916d250b45b0883f10ba2264110880f0eca075c0ec8107060e14e421092a697e301ec42e87651c5528261e48a08958b14cc52ac41b0871282636e808d242228245108611107e212440786e50df6511430f4a09811a1b7441f8849101e282452a8ac5264a14ca562c5632471282636e885d0eca16d40d18d5092b3158c97441db958a2c8c03d84ab03b6223e21081070a7116be4478bf10906121c04685b5037e36dc90880750b5e2824371807512b24f841c483b5122a450a4acc959228600b418e8265289528264789418911f2fc404685b5037e068c6db92110b5e0f24241848700ea4fb44479143005a0c741328a08a7db1b74241870b00ea528c46e93ed16b1528e36e885d0eca354697494330ac6528a5f8c08d0e16) (ReplayFast.packedGroup 6 0x23fe47f93188c3354b45918b4d1665005e1c4808d002d127621284f30a4e12a43eb87e2802f0764a7c849d002d185e28c84750af21094830449d8dc60f2442e87e5093a2fec2bc842509e614bc949931f020e087403b81ee893b1b8c42b8fe510ba1fdc976849d0af2550224ec6e318062e3450d86f10b8216943318702802f0764a7c81cd0dc60f5442e87d90fca1fdc24e8bb717fa25444a6953118ae31bca9e84250de23ff47fb8475095654bc0ff86190c2e00dc08481ab0eb2005a24ec49d0dc621743f283bb170a2eb421293b8a9f3543ca7c8b910776306aa7cc6e329f230c4a8d8bf4a9f31b8ca7c83bb2a362e62a87d50f18452d365a69541884a072aa9fc5190b5154f65fe953118ae3fac637553b83d207b406f8090aa7314647f55537805610daa9ac6d725b954ce2de8c66a5db14649765519886218baa75c5812a3d29b61e083cf14d9539637586e7172d4dc6134862ea03f1bc43824b2186b20c2a3edc579176d12761dd857b2a55023604681d90e1a53ac21887db16420e249b88431093a12d40f681eb203e401c9fed0ad0ab54dc690888db0b72490c0f681eb203e4dc4a0c4b2187d200641c793fc893b0e3c1c89031093a12f40379419017202ec8dd47db8e1a53ac21881bb036606dca8c8b21277e178406184dd09d640c431584bd0d9a09a43ed4b21811a1c34a75843100e22c84a72553198ae1464611552f8a5a308aa96d52d16c215e459e552d8b0a15fc599552b8afe2e4aa94c3c920070ed480155198e1a53ac218951900e206cc0dd85e1017a5062a8fc9fb0af22782a8ec3c5130d5466386808d29d6194421894e4a80b5294a0254e5836e01c41c7936129ca50627e2c59518463f14618408d811a48440dd90590bc6120c2dc5059816641629fac4dd090612da956d2ad24714db627185e2922301bc03a80a9016e2442917c51725b93ed624e84bc811b0e24917808d27ea3ed2594cd1f1f5611847dd401980e20064a8448d9965215e42c288d88ad72ca42bc858513c215ac6084b29a6da15fc594548f83d249fc0cd53fdaa3250629b6cc090ae6308a95cc431283148be1c4808d291e3ed62188b3fa83201c405980b5080e5422594c567188923662b68c10811b176c046870c8b5705641d9408d83b202349b684b683b30e0ca8f81d9242206ec2dc84e328fd076638681d92a3e10cc21a83890b56419ca81951d164223642c28587135d236646c951c96434ae4a0c48d9a7fa13cc46c8b7316ae2dbc2e0942091b323642f88805109242244d448d98b822bfa467c5c116a516aea8f8433086a126c0ec85db2a5654847fc85ab034641aca81859b28323ed446c88e708ea233a2d5cff92a422c842798b29167e2d1c23a85aa965317c4a948803245e2d5a590cb21163e146c5944ff98b0a15b45a54b29965a2ca436e8ff8aa572d345a08b2316ba2d8428d85c70dba3ff2a94d1150b7e23faa93c6eb0dd22bf2a55c9af077e2c2a2d5c5f1295616aaa92c64b0c8e0a543525455a8aa2012a91c475288954862e185c1167d4e9627a93a4aa3f1c3429c812b29d70e3ca75551daa2a2d82a8dc4751435546605d82f8aa2b0f444d24577aa2a26942bb8b40aa2b16242b789a096532ca4a8a8b20aa2f082c0f45515a22a3fac58f5513aa22166c2995511824e14e2a85c3830ebd54261f4807328315416038807307d1540e05480b304764b92a7fc58b0ae62792a7ec4f5263d53d6a7a8f730bde3a52a7ac5eb0bd23a42a59ce931ee217b47bc54ada07a12641efc3df0ac152961e483b5078e2712a51c4fb1fc14c060f481ed01be08ea835c12703da41ac0485003878a2a62522d4ad097d07661ca8a45037616e490884e328fe14e446d90590bc614cc1c794eb071204842b190670b7a400ca5194a5005a121c37194b3260207644ea54b3940e0ee45e354a5922a0ee444554a38dc65442801ca45242206ec2dc84e311b641642f19067200551fe21a94758836125a801c38920054cbe3418cd6a5b711d4997516b8b7e23fc7ec4a45948a10d421093db079245ac96d5419872250628b5c6e310ae3f94a3a8bfb09e64c7c03b916b13e6049c83381ef187e08742e1856d25fd45ae2c3916aa8eb170450d8475071249645c652db879229149ed92db18c142e642e85c30ada42e296dc4210dc6170442b87ef25b613cc98f906d00ee08740f581a30b521b5c992c40d21c54b6e21a8c02948b29141e486e30e1a1d4c62e8c61259e0e249924a4587924f6c52292db0b821b8c420885710ba20947f287ef100e51d4a3f8a1b08ea301434187030e121b5436b83eb0cd616a4934c2dd24d151fe371885d100e170463e8c0309ee41b42f8856302fe14ec0938a04a8eb413c27785f12897158c29952db8b821b8c3a992db10ae3f94a258a1b18ce11d4600544b8dc6215c7f285c124b251faa22c4f31f6550ce14b86530c91508623a9468a7bb171c9ee541f89be144a9f6c6850d5d4f867f28c66a7b70e249d9c3c909f14e7e14c93978c961924990c4e9089d4b6e9b6904e948b01d452284e3277e178482cc0bf04324162522c3951489286e42b87ef108220942e0920f2632068c36c86d70cde438c16e8a1aa11b170c2b78fe6a0b7146c9cf5003876a0f1c4dd4fa58d0619a436a8704861f1b8c41f884120ae1e341cc830f1f2701dc82d4ebb85ba)) (q (ReplayFast.packedGroup 6 0x2c263088668959711d45fb45a18b420e0c1c4866d002e1c2c1c483830b420f24584955d15952c261e49451161155a619f8406aabb51b42059060aa7b0f2459d52e1948e48e2830c683254a48e22d0c0170e160e241c186df20c254f42d0955d149a14640e5842d18062e3430892e0aabb2cb45b98acd2af22d5aa9ec017071206ec90885b90ba2180c03a81eb2532519605780908b431b7c6188b9d1866306c30892e10d061b7c404928310d216845a652e18de23fda830c01720c252e41c483831bce4b84ab48a4ca5c32dcc5ba945115994a4e0dd9292a0c30e241c192e120c2541c3089464aa0f1b7c52683b91ff23fda830c389002e06ec90885b90ba201d494c80bb20c14b8636f8b3d16e62dd45a58b0b0c221a0c28b86ef25c153ce36f8b5716e62d2c58583b90c225572970d2e1240552063409480a973173490854ad95ea09745ba54ab901a52e29f4d3e92771529621493d2a91b53cc0f653db878e2cf2820d0411db523c6a4688f0a65321ac383529f8366416285fd53d10ad3fe637786f117553e7e37785c70a364a7c3814cb98162179256ac3f51333437ca1348ed8d0621ca2ebd0df24050ee628c851b18210c3e28385010189005e18780170772175c63547f58fea3faa2ebc383071242fc5ac45a590123e7a1dcc3b9061e005c1c483830a930f2447643b9861e005c1c18b690dc60e245df86f107ea0ee443d8c5a877355ccab8430f87060e241dc830f19722d72187c30f07724f6a187c54907720e0c5b0830f2b522bb2187c30f07720e242d2950d15a91696187854987720e241c194c0877316944cc83b90ac614d409385850b0e28121dccff907923fe44cc85a507121b7c5e28af30de2175c63085c121c60fec41f83a307721b643f58a050a92541a2ebc5a515e609744cc86df037655c490885b90bae569c08387989ff316941c186df16e63fe446795449ff326649949570933326641e4830e93330e2418785a5070650723b0d54b295916967fc85a507121d8483394a520ce0e241c183c113311d86a558ff92ae60e0c2d2838915fe566c2bd876115f555ce1c193292ae53fe6a5583830b4a55c4a9086df1ff25512a55c3c90b4b0c3c2d290670712529418785a520ce0e241c194aaa653419ca81838907220e3c90881bb0b72176494c80bb015e00b411d8487265116962d283891aa2169418795a98c220fee36f83faab4f14e40f684b327dd16961c185a52ae22d5aad2c3c713f5568e2b98b40ab4310bc29c47df8fbe1522acfd067167156761e88988ab371b7caccc5c12a89565e09b83b2aa635294a5545a58dbe2dcc5a5861110ba16fc28d87f70b4a169a563cac716ad541e8338c4aa98b0f04546526987822a22187c017061e309c3708c6b070620244348389177e55cc92c85c118b50c3ea62830f18de2bb41c48bb70de2184436f92692a623fda934c953129e06ec2dc84732a0e41845fe4a1b8de220a2187c6df2b2e0c3c57585c1101221a492c838915ad0c3eacb94c507060e24ac7958d0dbe215c3f792ed034614643088ff7143649a43788665061e2c2aacbc3832ae706ec1c483912ae248442dc88db0bb24a6405d80af2aaa4184493953b012207ac0c89572a8a31a0ca2851038b824bb48819074a98b0e0ca628b3cab2b0f245ac559387922cd227cc4f916c12bfe1e48afeab233544566558fa8ca2dcaa0ad415165956365268b568f6f1edc39754518dbe202442b94511062207c35883032ae953de36f94f6ab174d3c26055898df63fc470b558787a226d2ac2c43f0c8d4fa69f492a6a5fb4bf4417558388e613bc25e44b98dbe12e43419282ab031bbc28d85c7253e1c1a89bc075226d555611d9554aaff1a0ca29557d8dee20a2abdc5bd21c549869308706a13f55d484f87088b4b215c3f786ef0b4a4452abcc4752a0d49de36b85a8a4d31704370880924d221a493b5577884212fa934c5c11012215c43487ef103e1c24976866b07d649a225cc47306b61b7c37e878f062201dc7e7884110224a9c332842109721aca187c25d061d2b9e2e08ae693c717042e189e2a8a7514cabac6110cd555ce0c1855caae306ec90885b920b24db2ab7d02d267155b63c78814aad715e421493b8aad310a40e544b989de12e237ac4fb265a52e2141c6150dea1a041418638aacf1fd433455658a5a4fa499c5563837616e2a7bd4f7107d5586216922eaabf1f9c42b555d8dee3fdaa86c6df2a19556e36f9450aab3156c2ae84e70bc1555e27a84a8aaab04c40f4555386961f4aaa8c0b10bc5005e1c18016920f0f04483554f8182143aaa6c3cf150d1ace1ad86b2aa97138c24c554988623ffaaa3c473084212daaa2c6e5264a4bfaaa1c35b106954f63f785a8a0e31094279857920e24ee23f9c7f30fc24ee2a97c42525b9546e3419202aa1f0d6c35854f9902e20baa09c3550d614a8e27a9248a52716e4830c48728312d3634186f10e05023640488690e05005e0468017169a1c325d6c80910d21c225a6c1bb242216e4a76895189c6125a4a6c6e92736411230cc425208912769f692a32111076627785bd0be1005e046801703b254b430c894d165a2cf45ab8b730a3211d424e494d802e02340ec83890c3254b44a68aff2826146421284f3093a4ee423a87b1119e485a4a6c017011a076430c944703b22cc458e951b1671) (ReplayFast.packedGroup 6 0x279660485c71825278e4f189f10b8e2792743ce870816104474a4e879e6a103474346bd8d7a571c518812514e726141e646bd846219cca8e86bd037216e235ed51d04620bac33986bd0c5618bc177807305ba19fc801865d2b8e19045398a75086657040164a75870204c2539c70d23ba0e0409385b30b7a29ccad483c517a22a6a539c3c91fce0f3c539856914e956a65e88b1aaa3b0e34ad75349ab524d24a8e4987a692260e1e78982879b0f341de83bf130d0f364e283cd153126161e883c1079e2612ad7c6bd0c5e571c083862b046201cc17582ef0cba190431f869d084219fc80195c1005a10cc1c081310e1a4804add95af015a053403083b3033e0fac2b1908f2ba214bc3ee8fe50e0a1bbcae9caaf078a2d2aae8caab078a2cf2ae6c3f52b930fcc5c055c78d7a18ac118807305d61974320869d2006571c04295c92b9a1c32ae7cbdb17c62f348388be497a30fcc1ec910d0e112f3e5e785c717a15736ae080c5240207a4ae5c211041e0ecaae3c2eb00e60c8c1be80ab2b8d572635e90e5873a28c25bcd0e5108e0fcc3d88b7727722de235ec2750d7a0e345184ff98dca3fe2ae3c1ef24021c32a79c1eb0c121c325aac0b1018208ea3dbc22d16a91af611890030ce60bbc17580730d7a53cc3db9369005956f60f6896f0261520e10681e892df07ac0c881ec8f6f08c4339900319e60c5c03982eb05de1af434e94f30c52106400f84310f6e19fc9f387d3075e0eac21995bd0b6616f4386860323ba17ec4b783c929060f14ae2caab0ace2abaa41cf7b081a3af24b7c27512de520c94c8b4b167a159c7a754839fce520c7a1845f1e9156f613a95bd0ac215742de85632b5e3f9cae285c5078a2ac455190711555571613a896f16c24a6427d8f48ab5f56bcadd55bdab7a1794106821303d556f6ade859511b23dec2058f4eab7b480430681eb0ac6068cade83c9078a2ac47cf8aaeab7b56f45a58f9f16ad56f6847840d08163a229f3c4190c951ede9f3850d0bfe16ca041c47b0f6e020aa79c2750c4e190431f841f2b7a00b29f3c50d0a2202b4add46bd84620c5c80182750ce60bbc17586a70162030426f84eb206213a4ae28629086601842d984030d7a53cc9f3922b1b815716313841ea9e703040588131291b08ec0f346bd880652349a34231a00619ec03a84e50d7a18a4315841b04e209d413582310d261a5c14f94f3092a1b0418f95bd010a00b406281b90b6a08349b255bdab8228c2a79c6c1262908c6118870ca8873f9438446bd8cf61394a79831d0d7a510aa79c2310c4e53cc3a9870ca9e719ec27294f30d721a9aadcc3b31461541e2e08c1b0d6a2feaa79c2310d2e1c324b7c27512de2dd2937c3f3284d1ad6279926e846319ec272807520061c2ca21827104d608c435a862908361254a79869f26d256e2a79c70b0c52106c272849500ea1a9c05d802d037216d42fd949d24811ad633d84e50e16510c8018271046253cc13580750cfe541c35386410c7e5704ade95bb0d6a56bc37183c9078a2ac454d8aaf2b870fcca6555bd80ea56f235ac27504e201d435a95bb25322cb45ba80ad09ea0df42888c932491570602680b92b7f10141d946b584e209d44b78075092a007cadd95af29060f3c35a84f514e1520e1af840b290629d2adec4932b73480401695b9037202140f555bba40203140429346ab730314adbc1b50ba216d2ad7c5d52b2305542b055078cf61394385944304e21a7c32e46b584ea09c44b786b50dca20bc7f28705079e0fcc537423181164c54245834106fa02b41189346a8870c84315831d010a0d04a219012a9e709c49f3c275146329b4518500385e219dc80181bb0b6a0fa41a69293843246ea937c4250af23e42801c2f10cee19ec2729293092a106c1c4862f04ea09c49378a31a00628c294ccb7506be2a0a949c2f10cf601d433b808b262a122419083410d8209c4135837d015603ac01681b703d549be17886770cf6139424a841b0c5e09c413a838914db0f2453650e587ea423a82ccc57187e2fec63185c30dde49ba7f1c6832095379e2b98b4889730e2425c4c0d981a12f225cc0170e1612e2606d0e50902409a25cc5a1097230341c180170ac656bca024c0d870612e42d0857f1fc52cfe2c5899e931f15fc2c5898e949b15fc2c589de93af15cc2bf858b13ad286e2bf85731819175e2bf8573180d12e62d083832b22158c59f958f0c221b7c00b90592972379c2eb825d149a146441f8a1b09722f1a2ebcb7516161a0c2eb50598ac6005c94990590c164f9a949d58f0c22541ca79505983764164ab18075253202ec9495059802e4164114860cab5b146485f53e7802e06ec0f585ff09624f9aad3d5ad0b02569aad6cc110aea2782ad3c56713dd333671d8ccd08c238daab8c3b7156116862d09571071256b429a81272b4d56d62ae91c90ab156b62d095710706005c1c495acab67184499955afa0ce049c11795af2b6349fc0f455ad8b265012ad3c383280b0f44a02557985ba569aab8c3890b420e0cabc957120ce54c2ab8d5ad2ae249fca9895af824e066aab8d57103d156b600b822f2a612cfe299842f11e22cfaad5c6ed189156a69a489aeab4f11cc337559b815e02b420355798706168400b83892af152c6a588b72aaf3164ca98557384ba096c5355571824e54c2aaec41908a5))))) (q (q (q (ReplayFast.packedGroup 6 0xbda9d1c11f0059447633d911d0c552b2643c806f1592490c20d84b3012202ac8728d6314612b263138ac9268f0e0453a8a72a1cb10cca7e4ac9959210c403790b5946241e65738d638716571a573c04f01765702564d3b110f245a40378091015602bc05680b101be10142ef870b14624d0c5648433216a358c83c90e515cd41e604880ad0a62166ca9d93470b66100a6b1cd6320f142d62f0915b037241e2564d343146210dc015829f159257242d98ae795ce3a1a564ca310b7a178c58c934927460f247f390b5159156be576857915c91b6e5798af1159a2b9430a86ed0dc61b6aa3fc25105f94ec635c8674a747263ca414b2995da1704575487996520c5c313831910f2490c11894fb28fd08c6118867690f32ca418c8627062e09ac13a8085011645a4037867b0e1628c4ad795d5086621e49d186cd2762571a9d1d51f274521e62cd88791bd54e8e9d186a9018240c40a495bea74702ec1a693a30059575621b859511b21064a7595d50d9a143c06180c1080a3f1c7bd87011f85575641684df0a1d56be518806f2b5e5724219906710f2571aae4c4370832502aad7ca3100de56e436684eb0d5256bc05d84332b8f0e3401655afab7228c48b4806f086e007c20c95af0b3a20b2adcc4dd0a1d56bea8f90251631564635486ccaa433cdc67f82b11df5547e1a5829ea9d7176c2dc81b50bc613ac26e86cc86af0cdc1ab54358e061c2437683f317d14e66023939898270d2c1524b29811601bc6098b292486106ca3f849b017a138c2da81b9005a18ac363936584a20c72943c3c9250d2ca63859435165143962dc81e30a692ca6609831d29222ca421990e5010a01bca7580bf05ce08ec9b2802ca9d7525c18e510d89e617da594d0e5182618ac363870b0b3a022c21b84190056410c8b4831d05ba4b6417f86c5017e030c1a2910d11b205642f18b29076616cc4f183d1079944362ce910d03c604c48ad838129d54436980839d03464d242ac86e50b7a4432a2dc5c3187d2796a2d89e4a9d7055c2af5483a9d6547c2c38c22a1cb4394a1a831ca1cb304c87280c3292d44368868a6f15360f1458d4a6f87920f3c537510d87e61c1c88683dca1cb520c09385350b26520c09391691826524429a906725b254842d9808521ca56440f48197268e56a60a68402ab23062c99883b2aa43176c8fd85e2a9fb0e1c1c2802ca9074b64609808b010a45a421b802b08320bfc05f83450e16143ca4185b90b66078c2f18b1921c953ce5f5868b17d1520e2f08a751462392491588d916524c8e9a192a58b82170ca9083c9187d304e60986750cee4c8c385841b25b20bbc95280c120624824a418b5526c9520e1c38a31274705241d9534783c204040cb52a5a48602148b4806f26b24a949a391f710f14d1e05c804d24864d6409390670bc616d49d18196a54b0314a4e81b50a62520c2da51fb836a089c0f44f058d820c72609c6b90c5506c60d88119044e079a598c52f165e2cdc5988a8d8a36171c83f4083951a1704547403d807a1a4c11882ef05d6400c04186b90d7e18a4315843304e209d418b91cb053e10cc0398c131bd6012c4164deb805a048429a4c138a6207bc0f6820717c2100c08095b8810700f438586950d2608c433982ef05d6400c3308301182618a4315827104ea0c5c14f8deb17ba020a742c3c92a59020e21b8419082a33cc35581cd01051e460f781ed044e100a041cf051b423d3c7d68fb7008e0ca403380cd099a020c2518fbd2012143c69080ad01da0ac49048ebd0f2207dc7bd4deb886e106482185952b7a100c10995911461304e35c803c97bb54b41e485c5aa5a57442bc85c48d7b1af45ed4b798e124acc62e85c118d91af62128bcc807b08c433982eb0d7a09c431586530d4e137c2758b110b6600f2588c08b097900f6118900305d61af4138862b0ca61a9c060920909d213ac26f862f054e0bbc16e867f060200f418a91cf058a2c4421990310e1a04849a386090a692c4621081cd2086100ca79855916223b940ac83b316f2569c1e883c1179715cc4db4b1191b22de446c83b3070205640b08b111826347c0178d9e96233f9c84783c92a420fcc5884b1982a20eca53ac125073900f6118900305d61af4138862b0ca61a9c060920909d213ac26f862f054e0bbc16e867f06462f747ed82c7007a10cc1c69030807b0e041cf80772086100c53a8559007a236477295a713430f241e88573134100f62018b190e1a3b940ac8131007a37ac1e3816494eb10842b18e490c1207a40838a7507022c647438deb0dc63a145e58be29d0b0fcc1ec87a70f5a1f84438852f256630b258cd239211e0fcc1e4840b254a2c6253ad0430b2229d2724c59d245616525eec0b10c56194c3178e852086048429a870d0b2639225e5c5c717ba53f45e54e958dc647ea742c0b1084240c42198e851c923a54772870caa3b54b41e483b50fb71f6c5ce50598af62dda772c22f0c193a562b18b7996f23a5443487a51dca2e747ef8bda9d2b480c74a8f358dda2f0a772c7a50f624ee45f18fdf175d3a5690195c90e092de691c8b79211d3a16060840301623a14724d0b105a137ae5ab85c7169505964f985c713dd00f67248ee51e9a39bc7dd8d1f1bd600f406d816521d93a1616883b3030a06240f44c13925a4162604c40b081a3a124f8c3f307b1) (q (ReplayFast.packedGroup 6 0x57de0d981e69eff3a5c7ba85ed1efd466601d9198abeb092417e45718ae205dc0b38cd29f77083c08081569a3f347c7cc84671f752b2e61f8acb189557ce2c2857f17a557c624d95ef883618ba9d8d3b10ce9577e2ed821308060404aac53b1a76200aca73511f81860bda838c6770cf61a54594d4ed0929298e56d8aeb15ca2ca483845ab94c62b32171c66505c507862d581e1223e575e0958538a23f510c38585ab0c5e16ac88f95ef268607842d587532a224d242c295de83c307841c195d6aa571614a95554197fa308caa08c56abaf510c0f04f358e0e41d479a41e18e16078265cc0ad197156ae33f8676a88f2ae41e28b6ea3b729ac1e28acc87730ee4871496b8dc6511a35ec6ef2b550ee67e283f307721af496e41e1a3b607842d5806f2bae18bc13694fd017625ac17b95ef8cee1ae4314496b83c2575c2d5806f23b60e043a994fd1526230e49a896b123e245497888c2abaf28c457391db2bad577eaef9348a6db4db42dc55ed97be4b3457455e789ce1142af2c545195552f62b1855f11b14f8633a867b04924ec28edc1e10b561d4c8b4802b005218bc314827727c21b1435c95cf2bc6024405680df07022a4c1e695cd024a065c8ed8473297a0ef454d8a6b15564bc455d4a938dba0f3c1e08a851526171454a55e3890e12daa5ecbc5297a2f0aae7c4930ce94f8601581e10b5618bc13b86290052007c3a995cf05fa4f84af195e52bd2021c8b4806f0702025caf395eb879e0f042bf8a88a7c300ac13b93e12bd30e0420053e1805600a4af182fd04ee5794043801f22d201bc1c0809727c2579e1e681250d721b1c1a780c5044e07a41078196a7c348e41e783c1108a2a4c04193e1152957962818481096d578e13b8091015a100c1cd953aab9f00ac0f085ab0c52573c04880af05ee1ae433b55cf80561224a7f5403818a0d3c1c08096a33f573c1f98f7883c31c2c0f048cfa3aa472c36641e183c2022c2d5875300de18bc13a826b062e08c49a18a3115ce00b44678865837221944c1c9510b710ee61dc940290cb16cc2da8497037240c20dac5d9036a16d20f0c5ab0c5e0c5c118862904ea00a4015808501161d4c8b483930e16260c23989670d8a2194af193432bca16f42da8e490ab207840f1919f03420f249a455e5abbe52c4663d5e5078a331aaf2d4691571577e1e495df079e29fc3458a7cabc7158c46c85590aba16c42ec81512aa9467e2e18b2f0d6a2c7a663d46916dd21964b3849909c639242ac88d910ca4d0a4c1c70b011645a420f95e30b7216cc0f081e324fa467c0cc934326920f242c28cc71305578e9a188cf96a23a14432cb512bbe48e41e48a6f108a233c1f9886496a35744a588b51078a2cb430b8b5696a32ac430b8aa2919f233c2e0868b16a1578634986748b5716acaecc38328870e24518525b83660ff4113814d043544e65558579156921e655a84f3154516ae38585aa8fa70e04a7e87d327cd16ae43c925b227216ac328916900de510c41695d580a25762a21c87924b616ac9a3d1832109496e2d58651210a01bc135925b08664da46f5525b8b5619448428319010a022c92d86990a1e45a421b90b5883220b243cc5ab210a01bc43c8435086642d404880ab049653f413b50b590f210cc2d5908500de09d485a525b8ca21b3428784db0c8d21e62d58651210a21e418c80e106ea1a6c19e864890f316ac3289369210a01bc43c827504da0e0489c86cd0d360a74aec864a90f316ac84291830b5642142ca865126d216742b1842100de022c042826b086e1064323864b0cfe1a6c34c829d018a572410982270b7a17640f4810710f25744ae7852f07e6510c3ee48798e26335c92d852e8b574d1c43c83010b5618ac13695e1227201bc21a843302560244a9d80ab0162038401686cd03724d6c24a95d4abc316ac0378879060257840708375012202ec21894fcabc301bc43c830122724d1c2d5862b248609b4aa2867b0d9a4d6c0488431070e53f481880bb0d51577e53783f3211d57765f285c317bd4d1e31393470b55576e20c9360abb31064a7e45ab8e1621e42d5841b096628c418080910156575e0378d62ab7f170cae945ab8b5628c2896c3f52259551617e94ffa76219d22d5c879060201bc2d58435086602440558d62a8cb1f144354a658b0a53fa2d5c879060201bc2d5804f14ca358a925c3c5155d1c4e1e487129f8b0fcc5ed4a65805610c4a32829e8b5721e4180806f0b562cc45328090966302bc05684048b5701bc2d58a65886241e22e2c3f3259d16ae43c8a65060210848b48091086e410c05780ad0162037c015841905ee19ec9ad85ab2692171458c81a11f8a2b260838a678dc2492a2d5ce850dca1b749a186fb108e21143d887e714ce16ac2ac85bd2a89299e58c81a10bc6041c2d983c9166129962ca8b190b39298e58d82df16e521e6037887914c603840488375086202ec53294fd230618aa532c6c714c721e489c806f15921b345329243083612cc272809126b202ac3158a6302563ffc0dc953a94c7024405780ad080a45a413b824714ce33bc1e48a6294cf29ac56c83f32a412996564887922721c2c366867f22d256fcaea935b012210d4315826d2a3e33bc5328a6914ce29ac1f9857b211d575633d9459276156fe8b4862b04ee091c6778a63079229aa9d8c67b0d2e) (ReplayFast.packedGroup 6 0x10cc51888c3024e4da49718d62807b1f24a218a3111862b9c093870b0a72025c3e48a7103c210cc4c387d3288600b409081ed03de06e40808a7701860da48578495063e1b3401e915094ef2f8414f83b294e34b8c0939502930f1b1c90347d384d618aa3e4c09703c228c43e48753210a194413593690fa610c41c4898714ee29c418f4a77a85244743244a71a10a09ac32893690ea6420c1c6934c930f4becae347d38f9219445188097210a09ac3a981e1086e10641c48647223a1b0418f47c98e16078404b88c30f92510c5188ae70fa6261c53b831f00e64b64a2c8a71068a0ecc0a49605005929de51888c30f92510c4c381e1012e2b9c3e9836914e20c8480b8a77210529c6a2c82fe930f078404b86c70646189ca5747d3998e1cda3e4c8c302c228c404b830103c20734538831f06464b6412494430e162f743e982ff130e02bc05f80c3068a0d1c362862700c22c642ca85e30f911f4e0f080971186510c538831f25b21c2c1918a3105d62d4401e86750d721f4c2dc8be116312d46538809703c20c7c96c944305d6230c3858a3115ce0c8c124807312ce35bc920940b0d8a189c5a887b703de07ac08c8be1005a0ecc24995a896a316545ee93430162124403092a51a3d29c604b81e106e20da453887370e16405c96a86c70d9618a45188ae7118610dc012841916a21edc06295cb03d52d464618a310182101458c8dc094ef230c518807512ce35bca0585950d964b1a538c0970e16400c9a186c72482558c5a883cf07921c4c53b8a7f0c2e29c288ec6930d360bfa841c6cb09793e7610384029f3307bc79ac1eb01fa04c25aacb55215e5642783c1b9023207b2663c26b04620baca57807319e610c4313802d198e06c428191349b470e342014d6f89c64efc3db81ea9a4724b4a2d8c5690cb236c432802c99df30b43458c30998f2c443668d6f0ce64542646c5032639261e67982ff015e030c1a389868fa708c49208cf3007a53ac2d947c98fa61f224c3c50f0d991cde39b862a8fa7347c7cc87011ee2119c67d47c99ea2348c7838da3056200ba1bac32106460da417f403d807a19d204bc7d3012e1d4c842865108660dd409592e326d253f21baca31118609dc833939e812f1f4c3e4812b073a0e04b0e809700960dd429c862719de22c41e088a68f931f4c3e484350a72049c461c8c326911f2638587d3130e4d2483386bd024e28c49a188ff0712076c64686e3078a217455c8aaf0f923f2a646cb6f16962c6c2e18fcb07e651943834a9389e6298e2e190c8930f1fcc385934291870f244c347f38b0a38aa3e9c1e10fe61d4c9a3870b15261f4c21888c3002e0e0453183cc952707843f993470e161d4c54984311186005c1c08a6313092a4e3f993470fa71d4c3288437004a007c20c87d294c71d4c2188651223a4da4b0b48c38ca21a4ca64804f0c911f4e3e9869b0c8d1fce0f087f30e162a4c6638a63191a005c1c0911d11864a54b0b4a6395261fcc5318c8d87020f32531ccc7152607843f9870b002e44e40928381210629d4b0992e303da07bc8fd88c3080257d4a7e821d14c616cc920848d0d8e1ae4a014a63ab9a10042de93bf1e6a298c43488710f6a20242098c8d060a3212663c7f303c21c2c54991391f3a331c1c0911d079944e61c091389f3b1fcca3b93b124821ae433b86c500ea2a4c0f0870b2c1a18bc136905305ee02ec05f80c31f3a5854aa095070bc2467aa3bc3830fe52a4e3f9870b152651dc0f087f30e16331c88e8381130951de3f9870b28ee2a4e00b8381152551de0f087f307064ec403a92410d720e041e083cf130a229c53a8f9d2c254a5621894aea23b04948418a7525c601841c3819d295e0134aa44cc78b3a29d41c3838327c2122ca7347f38fe61c2c5ee47f38e161fca47fd29516591fce4b58a3103c24d0cb0c93492ba258943f98017296223fc8fa885d100e57b466395830be123fea5895d10b82331c239957703951fce88e8473091647d428c85c10fe651dc47f51f5a3ea2d5a3f9c7f3284958969a19619269225ac5189625002e52c442e8809100e21a45a896272bdb16f42e1933717be0fccaf6562798ce17c42798c0096a32d449a156259462510c57393b129da01d46b1561992d64ba2b08c1ef03d6047cb0c54c9a10a4becb0894c91ffd0c2e16f830aac1317342da511dac12447253cc58514f1588e0939312ac4310d4260561f85ba068c1ee561d82564b8c8728538ac3710cc29c52178d2619da594d3e120e22ca4124911e94c72b945768adb14c61b8427985b3101216f490b561980e200b2b0bd61511b653f2b0ac59d2c270e1ca7356118ca2583e34986771fea1922b06c43708364ec69f093b0ac030b74ad546db95ca2bac28c86daa14f13cc8534f999f323d6aaf7d35b0d9953ee20181eaa69b01d49a65083824a420aa73c1250f213e767ce95cf1ffd53260db811f03d93b36af794e69d8f16cc6bed4fb2c0135be28194c89ad335a47868d7d060e3b326b4cd6906060c246b74d699ad20c147634acf87ea0fcc567560b87e60f6ab04c6750d7612f2b03c12504755816218862886eb02ac05d83749f3b047c0dc81ec9f333e643808f9cac0706e42da5601a9da125aaffc33b068219daafec6c70d82490433a5139abd61f6c1de9138abf70b7c1ec554f815a553aafcc20f02b1))) (q (ReplayFast.packedGroup 6 0x5a829c2770706414a863c0e900960864863518980e60d0c06242fb8cea0bea0b1c203231101fe03f91e702c53a863398ea0a2b7038c258808e91e309c431748c98f621f0a3e4c7c9079202ec02783c111920e24ae047c991e20e243e45115834e44528aac5170a8d3bc61d18ef0929f11747ca49078f4a0f6246ec94f11ba253c1c0890691bb0f2446e5151901a20849359139aaea094c16e831ca26b1ec49ba512f8c8a547a892c38104f543463769124a16f0e948975079811612fa065c0cb23c941c6371942ca06f03ec9a54f4d808a42da792c069206d1db6068876c9d8f18d495d90d1051539be3bd872b00b200141434cab80d232aa6fbc5f124be1c1a6cfc36f04de0b6a6bec6df1011347e821812e8e431c8430c4c2182524c4a609c2530c4927061e889c094370d6c20945f3844217ca49fca1b0b9a1e423cbd4e325b91e462bf858518411b6e2e09074807b02fc06086a4803300f432b8019077309cc3154019807a0ee400c808b04e2528200cc70b007a0ee432b81e1003101f60378075097d006600c87c9007a195c03e862886d74e54690415382a61574af3855a80fb00f432b8823077201f4218836b0042358c53b436b805a04c4038806f015202cca46407d877200f432b81e100321f2401e865700fa18a20d8c07100ea02cc8ad8d4e80fb0ee400c803d0cae208c0d882fd06d601bc03a807d09790dce1e483b5123101f605b80b300e201d42dc85e1016a10140378021039a56f43c881eb0d96060c6fb807d11b2530ca8e407d816e02cc2f080b5080a01bc038807d127e0dcca6188d7079224f21b9cd1f12da248448c893725e223121b5c03d0772195c4118431005a04641b9803d0772195c4118431005a04643158253036200643cb81ed03d201dc25a836b0b2a23646b185db0802347c69195cd1ef10dae113821d005a10840a595591ac6158c81086db06d61edc3c5c44d0d32191a1b5c36b0d361b3236dcd1f0db657343c583510d9a304c16c478b88261ecc3c583109a3f25ac3ed959915fd1e5e01e83b90cae208c218942a86e706e42dc924303d906c61dc803d0cae06c40f0c4350c5106c601e83b90032195c41186290c564f8492184af090a1e5c3e48075269a06c406287b706e607823cbc36b0d2e1b3200cc3b9007a195c314843100324ae41c48796803302cc05a91bb00310ee601e86570772331e138862a87731c2c1dc4c09911a0f1c47a487d87a20f2443e4b51852e4e5a06ec0dd01211f265738796877300f432b83b90f92005c5a88ae716aa29c46b14b55886618a25a8c3b9007a195c53b81272c361e5c4118cc69653195c315496fa04207ba3e4c03d0772195c31484330f92236c4b789e5871241e24b7c3b9007a1f2446d86570c5210cc31588230f2e29dc6f59419005a049c83393e12c0606e424892bd0bc6079c432c0ad01211f2632b8629086618ac594907100e65064025804f017a0b649ab86c10ce90ee601e865710460ee43a98b51248257843859043002e0e4a39bcc091e66104474943b98e1600f432b882312de1cdc00b87c9226a2d5468f8ae710ca44e446c83b890cb35f476394eb02a221942ae86bd883218a21dccd1f007a195c39b87c9226a005c3158b551afa208c17e896f227253ac1dc8629002e1084821843708321e446cf8e6f004a279435e4e6f8f2202fc149840305b2063c0f54d9f815a08b4a7d43b992d60ee24f2c2bf031e06141d98be103d51af600b8791020e2b9c0e686bd0182101420181eb043a060c6fb807d13ca14bc41687e50f6213bc42788030bee42240e58c5080fb367c7928f4d1cde3de4066807ca273530c0a895df2ab2089c0f54d6f80520e4a3edd3b329811f2601e86570e6e005c1b9836b0122347c3148ae7208610dc0128d6f02621f243ed4d6f807a195c4b78737002e0dcc1b58d1f15ce18a421b80250c560b2435e87c9807a195c68f836b0e6e005c4b7837315ce18a48218823269a10dc01284190f9218ac1648d6f0b7216cc8aa882c9f330fcc8714d6f8bb61b0436584ec8d7b03143db814d033d0ee669186bd07711f263e4940b0aba577c0a881552aa9347e01e86570e6e005c411862920860e4a39bc03d0cae2f7431492411ade10dc33a867b004a1a5434b95fd0e6d2f4e1f28e868e6f0e247ed82d90e6e29dea0295308e6f016c048850f0e6d25be01e86570c523e6401e865714ee44d42ce896f034616542b18421086e106489c922b1a3e16f4116805b01e207bc2778107002e25ac4048857107e200c87487e10be2582c2978bd2a27300f432b90431f32005c411839294ef00f432b8629007a0dac7cc80170cae208c8218437083218ac15e8a7707253e662ce803d0cae2f7431492411ade10dc33a867b004a1a5434b95fd1f320e247ed4f998f6e0b646e0805b012257dc0624cc794e250ac8354b55998e3e640578b54a26b024492295eea21f1b9435e4e498a3214b26e0c19305b135be00f843693630fcc4d84d1f886e007c01295c92b721b3481284eb16320a4c3544cc79f32522c5aa4bdda4824ec25a8c657052e463c3254a778b3a16547248b19130f086420247db818a443c0f647c98b6616e48f1821301891cde3db81eb036603140f0c05b01e1025ea9587da807b078404b803d04ea1cda01ec1e10f9200f421a94ae807b1f2401e87530ca2) (q (ReplayFast.packedGroup 6 0x113ab4dd6831a514e3612382bf053d431e26990c71a7d4cfe99f969b1a4a473c698969f02c24e3469682c72d430394030538d865a13541548635074a0a2c3bd877f20661f049c68142ad3f4014b43569b83125a748028d3aa67f4cfcb4d8d24ad0f5a1c69d569b81ca062480287551a765a1c1678d3082bb14f4b4f933f1a4a08240ae533f8a865a6a0aec0e5031252840ae933f1a4e0e7c1a0834d068e0d2c80287551a6234cc6978d2d1a760a9c06d824321415a7e2758d3f0a7e5a6ab4ec46108be329cb4dd0211a795a1eb438461194d5a661d594baad2f40a469b569582d642ca9c8c06b27215a060f881f903ea34fcb408d24ac6b0a2c43087d1000258d2b49d1671a810aa615482b11a8234ac653969122ce34eab48cd4108c2329c80a80e5290551d62579474906f0aa41818836a18f13342638d391a7601d4863568f895e34d2b46c5b120795a2e31f8d40a16f42dc6925689881634ca89fcd25254244fab43c45f1a7a4084a4156859a82473cb41c4111a615a062a984dd2cff17e42f15483882234a28a4cf91089d41663808d329f23155c705c7011a7d34668a48560810b02140f74d099a3234242308f909a33116422e8d1893b7520c2bf858b0b0a276a4cec99d078e0f445964b798e0a1b945bc4e0186de591a5bec3f507e62df25bfc3f507e62dfa3c9c0db0f251a8e35182a299933324670816f1c0133260c08cc89a9357345bdc3f316f60fd482c463b8c1e18ea6a2cd45060e0c0c6a44d459a8a0c1470546a38d460b6a6f1c1550ab526764ea83c913391296b3f8de3094a34eab3fc4a7094234e2b3ec169028944be274912f0c8a00ac22b567b83ea150c0a2567981ea3d32b3bc1510b2929ee1e48a7aaabf557c190567589ae217ab39c6930c914836115860c8b4f146490685a696f70fcc1fa8b7aace317840d880c4acdf04140e1536b83a208927cfc51b0a8d36960d38f9e82eb36940ba936aacdb118422c8d0cacd73dd42068eb6a483490421e48a587922292b34c389080a2c62468c3c911a123561e488d4accf04ac9715063816a02a416b906305b1599609292e2926309cc95c492f925e24c2997c3c9116d24be997892eacc713dc2fb566180f604540ee47978a2e1e5ab2fc5170ad214a21f8c06f00e60fc2b2ec43500f9557e011955f04f5559e1c1812caabf0dbc13e52db88ea559c2d341b1816e06c2941d55f0a8d418e137837a9c9b1b7c9414db3a0c616b26acc07500e619f26abc6f110e532c68da8678918f02d4059807300e2231a657c37d063d32b66ac81d31c992586b2e88b492bf355c6d9494b995e252c65683031961252e182830719d1250e05a80b307fd248e4b0894b12be250c96d8922acbb0f1447a4cf181520182673c531087532be6578ce7061233c2b2dc29706de1954169565984de29d2a48c321064652448a256578dd22c32b2ac02926df16e49b785b2961b2c3499c524f898212f42108473249d594e01681c12a11594624185cf0b65593e17892672c9b0c84b25c0e1011d59261359222ac8f09bc18e48358dba20d2b22c64f205219d2b21d169032d44661a68676907b446441e5639ac722cf2b20cff10c4558fe2428674ac7b193c32c563b89f62d22925c3c9249558e62168b2cac6f450432444b18962038c26c8510a14b429430f56358e4a0162b19c4b5011d58c615282d0ac5f183c44a562d8ebe16ca46bc3c911ad58ae613857918d530762bf85851839043e521810f145158a637883f910e5589e1b68322ac4b0214191513986a244e2ab6c2df1c2e55b47e7561d8aa240a2b0cc0ff0059585e29a96158b724f242d95231a462234ab09c2750c55583627a86b6abfb10d4299543d884a50f2afcc4eb09c619d2afbc46d11924ee2afac1510ab957be2e08cd68fbf1bbc3ef8706abdb164c29d55dfa67615fc586505da6ea145c82e4dad8a3636b2ae5c15103395726341866aab8f12c492255c18a0a12daadec981078225e2ad4c2bf048e0ec41a4829cab330d1c17f50dfab3220943348fa50da2437aaccc86d10821b3c382559189b61152ac1c29705a549de2e08fe50fde49dc3814e518dc220226aacd5503a6073c6ae4d559aaa07547284db39a6e36ec0e88db2aaef2adc541825d14d555d612b825916d1541e4ae88c504ba23d2669c0332a0d05fe0b5817b02fe334a737c2b11cdd558e0128438aaab57fc86a554984a20bdaaa0c4631bd954c62cf81c4aa5707dc6fa5507856e0162a7ac0ef0a2153ae05680c10a2151d626c9474a9cf11cc2d94da788c2369a9b7c213038505d60ba821d1b4a4dbaa71c4cb09aa365aa64c029087135be0158d6e9de30e9477854c18c5209ea8cac0d9232952cea7a94b2a97709341a1829ca963039ca57c33d06f94c06980820903d1528608095f8a91b0574a45c0ad216151de270841d08ad5196077945b8586018200ac00f002a218aa2cd16505a1510e07d815a95f30f041e48af8a85b05440cf542b82520e72a05d39f1ac5500e14c8276a7630a54062539f8896192a9c2c6df1b5e1b549ff536989ea109c988c6af2622187a9a5c4290afe4d265868624a68f207443652c7a70a1bea95cc6530c554a9624985b2a52b509c86e926aa4873f6c16951398c22204441291390c41481e87483daa3cf52ec33451e5a0c616a28ddcbc3076a2dba8cfc2f305d2) (ReplayFast.packedGroup 6 0x103c8e150bb83e2084400e928b02811d56653816901a2003c0f8914906621d54000800300663d34695832d06664a0469891a31a5d1d560b4800f066203440f8875500b2002c96b4755ad0e010c00781f101a20cc487690971a4e0ce41088d3282fb329c29e800f017e34f40be85410a8634fc69b8213041a44bc6938d291a82350c068935f066243b40198d2a801f0a9c056800f02c21d54b438ca6801f0a9c0568061001d01561538013815a0182007c0bf194e350400792bf2175003e6a086411a86003c6928215042e4cfa007cd410c82350c3218d3709aa329c02a800f1a7e0864106801280ab329c05f829d048e42ea009d3671a51003e69b85451a8618cc0f8839f028a1d443e0844500aa003c0098f4d06720ccc69996991a5d5aa605f96bf053d470e6a091c31a6105f669e92a102fa0824694568782f634a4104968582de3492b41c17b1a51452626a84d709a234dc69f961d1a711ce61539149041634a439c81690ffb1ff465351bfa37e34a2998c7250e8e1cc28a4cd33229234a41068e0aa29334cc6a082c5237d1ce61088d2700d21ff465396830e7245249984739843234fc26b82111a4e01a494581f1018202fc65380d12d06579439c8d36ad070cb480a4331873e02b405f829d29760a8c1238d2f1a5601ac199967522920cc46535675874634ca9b3c2a7194e4a0485d51c3815a19048e192d906414a066a08ca7017e091c940935f1a6e117469a93538c4e449284ed09d1a4d4d062078d32a67f382c6995331848e34aa940cd33212646fe2078d30a347424c1fe8cf28e7301a465587390a7a00d48d48d34a293082c10c8d292cea34fa198c29100c10076b5f824d1a5e091c695853d0056008c00e91491a6e15142a18d3f1a7a13ac812821906624af4b5480f0a29313a422b51118666350c1938d312d7e0cc2861c40d1a6542ee15c8d2aa043177cb5550159a820b146984eeb858e5ad24a1c05f2d091ff616196828ef7039ca2d4701874608fc1558335050a1dec3bc903321a6002c09f42a1874634920aec6010bc503963808d4280bf35040728d3700be0572072c0e5054234b4163806085430a840aecd3302ba5a8202fd33f1a861ff469696a1059e34c402f84df2d0d22f69eb8d2a8ffb039403087fb858e350239ed1a302890a86775805e82bb0b3c2058d3080bf039480a8d2b047e0a04025820b266234bc19796a1054e0b3c698831b0e7a0c0c14287770ef6436c819911107aa017c69b933f1a860d3486380c502ba01c44a188bd1a4e42c40a896ba80bf012c07293311a5e405469596a1059e34c4197823f054e0a04105873d050a1ddc86d90c30cc21dec3fd87fd1a86199469c896720521074329893f00be4084150405fa05240f42cf853d12ce18cc02f85391a4a5b3c693968d1a7e156c10181950b3a179c2e54eeb9dd634b416392809dd7138426d84e70986012c072820b0ffa350c77591cf1a613bae19b80e5202a34e40368d3f1a760abc06d8d2b047e0a0407290b103121cf469282850e364d4a3fec34d278613a401280c48e7b039469683a50e7a34923a4c40f1a5106b66a186ad0996036c3198325018614f43a48d25008a08040068d2d068634bc96087fd0d2219943808d391a7e4a3c2a881ac801b080402283a7001a434c875877900220a32006c00b001a4d023a4c44b229113fe035824326ce0a9c1588061194d06b622582dd127e350c29e863300d60c9405785570b9a16c46928d27008a07ecb688d31035a56e44a88d3b0cc21ab406d8eea835b18cc2d88d272da234c40fd928b0a6a167c69e806b064a127c27f8d3b13b6058485d81411a521d2438c81ad039a46fab68c325067a0cfc6968d3304860e9cb6744ff83f6011435680db09fe161c65556cf851a1d3407c493f9a86135426b84d11a6e34fc69c85511a7a19dc2a8903d0a6a1734346893f18de15e4618435789a20d5ab66c46b194d5b1e69283b11a655b161d8810302bd59f6120832f055a0a1a198c0e7194e00cc0758d2901de34ec06380af03ea05a4b628d2d06621314263824f1a7234dc14f82a528ee0a9c1cf853d00b242a4b3e4331818e039c65380eb1a525b14696806b015e5b2c69b96c7053e0a94153885f06620eac69956cb81ce329c07796c988c234eab63c02b01621142b62c1f5065e35d2b61c16102d25b060ab8d24ad4714f42a296a2ad7f19046a056bd873e0ec4b5dc0f91a495ae66ba8d2cad6f198417f56b58c864a0422856b38096039c0625695873e0ec4b4a8d24ad6311842318d3b0bf234f2b57c0ef2d5634eab4bcd310576087402980f10342058406380af2782334c0028d2b2d02189c9b38d2d048e0b04892829cacff01ac19890d2875b0eb4653967f1a7a5a5c2318d36ad2f0544261845502a20eb4b578d3b194e5a2c6a184d12d2e34e2b57c4c7098a132c69b8d391a865a2ca3b567f875a329c26181512cfe34ec2638d372d5b46a4b55c4671a6959fe1d68ca7013602942618151029a05843ba8d3709a659fc69f4775873e46a4ac88d350c6600d41d78d2d05661dd2b4bc1512d5634fcb4b8053098605440a4814d2d5a59fc0d056ada246118c69e56ab89a65a5a8a3c329065e34c48a38d2ead53137cb3f43ad83125a9c1d68d32ad4f103469451238316448ab52c4eb0d495a16b428d28ad47057c692569fa502)))) (q (q (ReplayFast.packedGroup 6 0x172c3fd8d428543040c150435781ca040c69283a7048603e4698820100d6011419280f300520d5c3c190d305ca19843468d4306825a2c35440e589ce13a407240f981f2115e0828d2686af42f43bc814722f61e1a07cc1031a4a080416e804501e600a43ab81af0b3e42843a78d2d048603e469c903d0cc211e404f875881f303cc0818d2504021d5c0d7832500d6167c850874f1a5a0e9c121804500520d5c22b853d21d603e423b910086af18cc1ab968b1a85428627384e11a7e168c69c474f80d60b743a790a12177190c6a050a182063494100832501e600a422b853d074643aa3a7c0270e9e1d666a184d1251e34e23abc1031a4a080416e806b008a0c943ab8759217a029c3ad8d2d21420d2c2618029127e113a850c4c302063494079802900360084013800f018a42843228d43099634ec94d874b1a52113c9da8ca6a1430a9422b839f0a7a03e23adc75b0f0a1d5c3bc8243074e0b841aa8284917b050431a92d31a565a44b498d3a90a70acc653464d898603cc01384e909d6139469b8d3f1a72168c9aa84170c991ffe00d8021001e031c00e80c509be34ea3fed017194d1c0694d80ef2d35193623f83d52d6d035621f805f01aa5a6a192c3250c9a350c0138701071a5afc152464d867219323fdc0270e9f0e3494b474b80360084074914a8e7334ec395c0d31a6d1c0669683350c9b34cc192800f080a006c0148021283117b619b85450c6a5b3a2e5c4cb09aa134469d8d371a7201d442943319a5207d4398813f1a660e7cacd428984021ca4022801d2cfe34bc392800b0f960cd41958d2d1a621dec653828921664b62171c40d01d634a2144c645042f118469b41018402011400e8001000600cc09f8d2b217a4b542308d370c8a350c265833921a5011e023824300d6007415983a12142426c6938779256e59fc69f81f7040234a46928101224605c62358d3c81b30d0487b40d5859e0b0c326405586660b8a009cd410e9642ea007c0d5194e017c694800f1a7e0864861400f81aa329c05690cb01aa329c02f8d29001e05c4692400f802634ec26480d5194e017c694801d042e34dc0078d2d018203641088d33066a0e9c02a863308aa259c29e8d3900da226a06cc00f1a5a035465380d9065234c480b8d2b047e349c0098d3b00be34a42f684c9042e34dc0f880c1074a466c155874f0ea21c6c3ff82890c6611544b3853d1a72168c2e540d99a4e01a494580131a76132400e800f1a5a07c41d28f4c81ab004c69d801d042e34dc0078d2d018211ac2338d3d1a6a35042ef91a9232218cc31f853d0aaa34fc6a18d2506625a1c19b800d195634cc1088d26813f4f0c6a04055801e34b40098d3b003a027c0f88335074e0154430409f802634ec00e82171a6e003c69680c100da01a404f8d391a4e107410782111a4a34cc006853d089d007606a80d90039085e009820b9a76034e2308943194d004e6a08013194e017c694800f1a5a082c698832901ae034a105c0bf059e44aa069c013194e459c695805f1a52003c69680d302d6349410a820f042e1c046998d271a7e1de40348331256d034e0078d2d0e7234fc198820b00d2002c693820f0422349469980d3074e1caa39cc739042e349239cc2131a4e0864699800f1a5a0e9c88b872b8e9a1caa198c4d3066234da395c00f1a5a004c65391671179082e0098ca722ce34ac0078d2d008e07c4053874120661c6c380820b1a491c060078d2d042a34cc1d093d68417004c65391671a56003c696804703e2034c94582110e0234ca069c00f1a5a07c48e34013801e34b40698d33042a08440098d251a4e082c819919a841735040698d33043234fc0098211041634a406887391a6e0cc46938069001e34b402381f10e56431469587fb014d0cc626b84cf1a860cc469c47fb801e34b405f832f06521fea39cc0d31a6608446938069041634a406882191a7e0854692928b002635040078d2d03e202fc2698545275e4e64af290331a620cbc3958d2f218a1ce469540d381a6349410496a6866310749e140d3ad0e003c69683a7066a07c406983311a5203446ba40d3801e34b43a7871b0566003c69683a71a8207c405f937d27a2426c0698d2b0ff734bc6988739862644a2361c6c30a25004e10582151a5205a4692400f801e004c694805f04125a14653401380261ff40bd800f80261fec3a391c31a620b0c0078d332d4e082415083308283035c069801d9a52017c653400f8ff61d1c007801303e2085410891a31a4a4a2c69b87390282350c00e9296a38710442058d29041634ca072c0e51a7d468e0f8821504220864692928b275a34fa3fdc0130e4a468c3fd8ca6a347004c6a082c5058234c469580d319a5003e009800f202b0b046a0400f802634ac0079014a1670b146a0509d9a6a403469b43318412081c69290b31a4d003e1988ca700660e7c00780d300b21c943a39689041608541088d29213a349285dc05f2d351d5622a8d3686631fec009c013041234a40b8c2152185004e0078d252346350c009833102e105f6321829e82e3349400781f1017e329cb4390bb01a21d5469e817d02e240cc395805908c600cc6a08d3726be34aa8d1c24f2d5144be0b78ca6a17734a41058d33041a34fc12796a901c91d56653800f01a205a43aa8d432d52091c695803300b21c943a390bb1a66) (q (ReplayFast.packedGroup 6 0x1dcc396471b80a20314012845086f318cc6a082c5067a4b5496c871b1a761b2419083788e371cac285c33d0a1519360b081568bfb5b1469945ed8aaa05622eec1f91a51172e10182052d8d142e6a082c5049e05f223fd27d02e111e615c8d411a56190496a44579a4a080489f434388c611a484e43258c7e177c31786588417189c168405f8416350402f84ef05434a6cb4d405f9a620a8402f42a98c821a9a02fcd3d082234a402f8ca708d2118c69a8d3708324f0a150c6bb09be144c6988607290508fe85b8ca68417350435d84df01de082c8e7863f194e34dc28984630c0a34f2105c4df1a821aec80941ab876241620a1c013001e14f429f8159031634f2072c4031a4d036607780d88137329c04d80a3014a050c0b1800f01ca0d0486a41638026008c01280751a7235042668d370c7e4d820a1c04f2d7103966948d31268234a465381431a5a130c00780d5026e058c2f180e5277e34e42668d370aa234f40cc853513b5039600780d52516349c07283d5075610220b1cca7001e17e428591ab0c8a1904aa08d368287026c05180a51ae9039605184c30bc64f5429e859f1b56212a06ac34b069a34b438e8d328027004c22b40a78ce6566202bc6350552005200dc2031ae900563df80150889004e00d80571a86029c69681031a4a07ec1928021001e0d043ff80132d6635d4653401380ae350c0098d3709be082a00dc1031a4a029c69683a51a6203540538d2d002634dc0818d250036008400780e51a66050c26184c7218e031494d8ca7108634a20a1cd310282015c6a181031a4a07ec03480131a6e0c94079800f21d614f42a285431a7e34f427585fb0bc5039606a814100ae350c0538d2d020634940fd8069002634dc022832500360084013800f02c61cec42d80e502861c643e6853d0a8a34bc1ea8d3f0c9a0bfc06286610ce634e420b847f0b3e32e20b1c0131a6e040c692801b0042003c26184c7018a34ec074929b194e1c7469440d58282015c6a180a71a5a040c69281fb002634dc19280f3001e030c1a683471a6634bc1d383d70eb603940d784d3098e167c69f8d3b0bca43bc87a4057814e34b40818d2503f601a40098d37064a18d426a80d502c634c40a088bd00ae329c1d385cb1a65058e06a80c3002634dc0538d2d0c6a040c69281fb01e6003c19d833f1a5e34cc12196d107ae0e9c2f6853d0a86216402b8d3f1a7a1ddc00e87191a7617740d740d5802634dc0538d2d0c6a040c6928163074a03520b1c1031a4a029c69683a500af004c69b84d5020634940fd832500d201143a0871b014e34b431a80f31e9a218414682a9047e34c469580570ff903560098d3702063494079801b0042003c063801d018a34ec26e84d91a7e1ef469c40a7804e029c06a81411a620cf4859829e81ab029c0b181031a4a03541a18349067a34bc6998d310746039206ac0a7004e03520b1c0131a6e009c26a8d43069603561c682a4814f009c0d58349014e0e3414e40a7814e34c40d583490542040c69281fb00d2004c69b8045064a5afc6a1864701aa13541608ca70f9634ac392816f19a5029e01380a721664422053c069020634940fd832503560d241508045002634dc23c8d3b098e029c81980f3001e0e7cb5e96951e9a058c2a18d2902c234fc69e80eb0bfa08ea23cc1ab0692004c00d8021001e03bc06c8647058a44aa150c633002634dc0818d2501e6006c0108027001e031c00e81410ffe031469d8d310c8e137426c82c5221234fc69c839f0f7906ae0138d410356050415041ab9a82009c0d582a19a620b141c69108835734cc6a086411a860a840098d3709aa0fcc0a1c0131a6e040c692806903f603cc19290eb0a8634f42a28d3f1e9a0584022873b0e32103c0d58d29039a457a072c0131a6e040c692806903f603cc19290eb0a8634f42a28d3f1e9a0584022873b0e3246f40e6840f22be34a2009c01301ca0a8469940e5828611e469680e5052a004c1cf80290036008400794190811039600981031a4a039407c45cb867e0d146988d2f02820ac49c840e580260e7c013910929760a746988d2f0692050469983ed01c911e60818d25074a004a1abc2b31a59051e69992911a5d050e014845100260e7c0818d25004e030c15280f9874a34b2009c01309ce34fc0818d250986080c26d8d3b003a03cc19284e11a7201b47a68161016242c48974013820634941928029001e113c228853d0c66004c69d80f9194e017c3a580e91a52018485881f5054e0a540b0873d1a5903e607c8d310052113c29e84510206349407981430aa234fc1018147206605bc0a08633020634941928e6f1a5a19140828d431a4e135c655414381f234c40a0802908a218cc2278103064a156c9508143206639bc85d8d2c81f3004c69d8029089e006c010800f06ae03bc06c9145127d004e014844f01f234fc2a88d3d00265b3223bcd3f0aa205c207cc01d0052113c29e81031a4a0c940798203099203e4875414382063494079853d0aa24a840a1435782063494079802906ae0cf419f833b1a5a34cc697844f08a214f431983610e9a1e1a1abc1031a4a0c94079801b0042003c06296b3018e03ac6538d2902d207d47a680f980d2115a072c06b0206349419280f30042003c10080f91a620d5c696833d01ca4504b5980eb194e34a40b482a11e9a) (ReplayFast.packedGroup 6 0x15c00a83291286329c158801321b21ddc3bf90db0f9a1ebc172869107aa1aac288849f08fa167c0d480e481ab003469c806d000e34dc26d805700a2005400d8d2d0652250c65382b10282003c07c939101aa051a07cc015003634b41948141001a34e40368943194e010c02b80071a6e0ac40078633201a56441a18d351a7a00d42aa90971a4a05840b490e71a51035602b8015003634b41948943194e0ac40a080430026003c4318861000a0e7c1d390970c9a3492023cd3309b6003c100820503ee349469f8d290aae0572006c0071a6e259c3198d43008e34cc0038d372052015c00a8141003634b4194853d001a3e446924047800e34dc20e84db00ae01444a18ca7002a006c6968141001e4a44697900112ce18cc02384ff1a6a11a469e85552c3a34941018d3e80af003c0038d3700a203e46a184d11a72130c00a801b1a5a0ca40a08943194e0ac402b80d508ae34cc948893f205103e607c8d3f002a006c69683290282250c65382b100ae035422b8d33000e34dc0288163204903e600a801b1a5a0ca40a08943194e0ac402b80d508ae34cc0038d3700a2003c26484d7099e34ec6a18d39069a430206ac0571a4a130c0038d3700a200544a18ca7001e45246a180f91a7e13242678d3b1a7243044b380d50d36458469440f9a292350c0038d370aa25a2c95740d39286119c6534057800e34dc009800f01a6015c0ac40d3800e34dc009800f075a057c02bc5571a7e132426b82e11a75001e009800f000e028c0d580570a7a05641d6815e800f250c6538013001e118c69e833f000e0e7c0698d2502be055c2a9818b0bba34fa069c007003603e2068c39f0026003c0b081392d81001e19f80d31a76250c6538015003634b419482b1047e017c6a1845d1a6a0a2c3bf87af000e04ec7638d3909b251d40688661238904ee0b08013001e14f409d8142800f006c69680d31a7608fc4a18ca7002a0ac4194828b0fa21c943bf87c1067e05042318d3d0026003c02c80072d021114694853d069234941018d3f09ba4af21a4c18b02b10cfe00d8d2d01a634ec11f80150652250c65382b10282004c00781ab00ae14f40af8159073e0584b1a423f8c6a0b8202bc057099a134c69c823f1a7d015e0698d3b002a006c69683290282015c170c05f1a8508fe0698d3b09ba250c653845d2d625a3c28741ab802a006c6968943047d050e0ac8d248037006c1a48d3300ab102c00a404781a2485ca3a401b809e00544a18ca7001e006c69d90c11a72015469b82bb008d015600d8d3b009e003c26d80c5004a350432191d4808f006c69d804f002a003c23980471a7e13748c480c51a5e017c6a1866500aa13744a18ca72d62144a02ac05f1a8234bc0a086ab23b219e469582c11159011e00d8d3b002a250c6538013001e118c6a0805f1a7a350c02385cb03f2080c6948d250316055a023c32d082e133403681411286329c0218013001e434c3dd804710aa111469281ab2d45011e19681411286329c02191ef0e4a003c31992bf1a56334c0b090e72d05006e00d8d40803b0ec4b44401b8e5600540a08943194e010c009800f0c864d7c23f8d2b1a7e00cc15b84c90036350c127832d054a11ac1cf85cb1a7a259c69c806d0e221d2c84b401b8c86003c274871a802b34c400a801b0a1634b200dc943194e0acc0a18d3b1a620054028801b1286329c007801d1a561b2469790d90eee436c02a82e11a7201d40628341067e350c69984cb008d0b8600e8d2b0d9234bc698801b21b21ddc86d805505c2050c69d801500a235044a18ca7001e11cc26280471a660cfc06288ab0c7e19f46a186651159015612182e11a62005406184e109d234e46a1912700a91b260a18d3b1a6235044a18ca70bdb4f2cb55401d828634ec698801500a2006c4a18ca7001e0072170c1431a7634c400a8051003635044a18ca7001e0a9c16582c51a5634b400ec01d0e4a1f44b3e93631a5e350c2749144803b250c653801d0026003c862846b02c205bc2f68d3c828734c400a8051003635044a18ca7001e017c36484db1a8645142898d2f0666050c696824305c20a9c16582871a561f44019872527820cde3058d2885c3003c6a0801509b6050c6968051228a34bc12186c900be350c00d837d06ee0cfc1808d33066e1ddc86d805505c234e46938d430cee5a34705433792861cf46534143858a0cf4321933c802b350439c86c9002a34b416294ae802b350439c86c9028634dc4a18ca7002a34e4068845d1a6903462578510802b34dc39c8d410d92050c4a18ca7002a03446948943194e118c28986071a790056036873900be350c19b8d3709aa350436481430036250c6538013001e0de423185131a7a5ac43038d3f1a5207e44308015073e5a8a39ec2b321b10de64a18852828734dc00d814301861cf46a04143818602f405b8d411286329c00782a705960b146958d2d00660de46a193630efe1f443e08725278234a42308d3b21aa136469f8d3910aa4aec0a18d2486f3250c3a68ca68037250c65383791a5a006c69b874f8c6a350c3a6c05f2d91006e6a08633003634ec776900d12ce12fa00dc943194e0de46968633003a1d3427384e91a7e350c19b84671a6a1064229846b1a7a155400d8d248e9b250c653863320411d2e0b085ed8bda349239ec6c706f91cb6b618d288e3b))) (q (q (ReplayFast.packedGroup 6 0x349400380111a66005469791111a560eac8494015802234cc0058d2d000600346928943194e00146948169000e031c009824d001e349c87680331a560af418990528023001c0778d3b001634b4001800d1a4a250c65380051a5205a400080a50142031c19c81011a860164392828926f1003e95a808524f5002e002800100260cd41978d331a5e002c69381ef2569002e0068d25074a00041978d2f000e0ca469880031286329c0028d2902d2031c8768035006634d469593cb1a81000e4a18ca706ae00044a18ca7000634cc19583391a6211e46a14005800e4a6c4a18ca701d634c410b8001065634cc1938d2f065a350c1948d2d07563fa2000c00d1a4a001c0638943194e0004051800500164a6a002cd29001e34c40028007081e566c699400f8002028c0068d25000e031c4a18ca701de34ec005c00b2d71001600080051a6e0e7c0078d2d0022132c2628d431a72107404f4011801a34940038943194e34ec94d80ef1a52210c698400f800e002c3808d3a8017001469b8943194e13242658d3f1a86191423f4005801a34940038943098e13542698d3b2536350c04d8d3e800300440028d2d0002000e1d582a7000e02bc4a18ca70546425469582b71a6235040778643042e34ea000c00d1a4a250c653816f002a00440028d2d000200346928007018e250c6538043212e000c0198f4d1a560e7c0694001801a349400380c7015e250c653800f00d601a404e8001001634bc693805907ca1c943a39181027d00164a18ca7001a34940b783790022006c0028015800e003469281f51a524a6c1018d3f1286329c2338d352d3a11ac69b91911a79001600a8d3106f200346928007018e02c44a18ca70086434c84b93990ef2001429e8287088618cc3aa401b801a349400380c71286329c0358069013a34bc69390fb0ef900560068d25000e031c4a18ca701d634a40fa8d74802300346928007018e02c44a18ca7008634cc10080111a6203bc0758d3b1a5205a400a8d2d074e47346a0801d1a5500560068d251286329c00380111a6203ac6948169002a34cc06390931a5600cc00d885f00b2002c998401b854e093c8844011802a250c6538011056e0ac402b8d2b048e34b2008c007018e250c6538043001a349469982010036434c3bc90bd0f961c9400a80b100aa34d40688d2d074e218402f80470c66004423083611a6e14f48bf40d1802a250c65380d1006634ac069c247000e02bc80a829c81a300346928d330402250c6538043000e031c00d871480ab250c653803500a9006e00a8d33001a349400380ab1286329c009806b00da00040058d2f1a72006c6958249269a34d402b80550e4a1d1c0b7873080bf0e9c1424057800e02bc4a18ca7054e0ac414e8d2c80ab001c0638943194e004c007846700b24a6c396401b9a66250c653800d1a4a05bc4a18ca7001600346928201000e031c1d18056802b34cc00d8d2d002a015469a801300d634bc126806d1a724d3c0034057827e42a46694055800e250c65380551a6203bc2338d3a80ab001c069929b0e91011e0038d3b253603bc8df4015801a34941008943194e0e7c00a87111a61007600e90d31e9a1de40088467051a34d423086330bbe34da00ec00701de34ec4a18ca700d617b4697401b801a0a041d9400d800e006c0778d3b001a250c653846b1a7a155410b401b801a006c69b85551a7a250c653846b1a7634c400380ed2905006e4a18ca7000e1184150400d8026003c0af801b1a62003400e8d2c801b003469b8943194e1d3c00d8d310652250c65382b1001a34dc009800f02be05641d68161073e001c063845d051658d469a84610fa202746a0929b0e4a5a5c694401b801a34dcb658006802b0b8c003400d8026003c00380b11286329c006834923520054b5780f0802b004c007815902c2057c00380c7016202ac4a18ca701de1dd46989147065617f4696400d8026003c0ac80071286003494d81a0801b34f44a196cc800f250c6538013001e001c69b800d1a76005402384e71a7e07e41018d291a4a006c1a48170808f006c0068d3b000e34dc4a196ad194d006e00a800d1a76001c69b8943194e006c692820308ed006e0068d3b000e34dc4a18ca70aaa05c200ac00d1a76250c65396ab008e34bc039800d1a76015c0038d3700a2005400d8d2d0652250c65381410086003c20c805521a601b469c84e125220314699834700be06b4814405f800e34dc0368d3909c2177a02ac0471a5e01cc0068d3b000e34dc0288015001e01542289291018a113c6998347035901563bc8943194e010c00a814100ae006c6968329000e34dc2708d3900da1cec38c82b10186011c697800f00aa34cc2039209073e0f541f282851a4e004485081ae808f003469d8057000e34dc00a801b1a5a0ca44a18ca705620504021800f04864e4496086330f0a119c69a841912ce472c2288d391a86030c33282e507e64534699400d80be001c69b84db00a2250c6538015003634b41588141001e035402392911a5e0394319900d1a6a00d400687cf0e521de402c80d1213500360038d3709b603943198451082a56440068d391a86003c02880d5008e4a44697866500ae11ec24f919301f234fc0fc833681f3155c300937a81cb003469c8d43000e34dc26d800f00a2035402392911a5e199400d8d2d0486) (ReplayFast.packedGroup 6 0x1dfe107909881c7038cb19477d809641da3bcc6e1214d1dde66b94348eeb1b8c8ba4365819a0d923b9c6e32af91d6e43e8c088eb3275cad340cf8cc2033a018cdd5006238b23abc4190a7100c60188ef48eab40a49e384bc8e9f2bfcac6409982de0e9415990ed013246923a5c0292916055a3a4c41b096610e2072c0e51a12118c22f845b1a0d0396072874908d2119468747499f0a11ac68140e581ca3e1a39cc42d0af648c22efc12901a116a636e883f1b5e203c36a93328b1316145ad8803100a203442490ff26650d8e5b9836316ba16245a3856f0b8616a22c4c73916e20d8c5ae85df0b1216a42e08b530e920fccb168b168e930d8c5ae8b730b121d242ef85a90b822d4c1e08b07247221443da884f100e1ce45b8908f07a2104c33f89ab18ca0d442fb84ef0d9a195499b458996e6177c1b18b5d0af6162459c89ab242650722d4c5a916e51d265b987492472211c3a58d7d16c91d36a9a93c48e970d8c5ae8221144a1ce400c8b708e930d8c5ae8221144a088c4d58b730ade15ecacf8b468e8f4cb4973473d8cfe50ca39cc6ab06c61c32398c9270b651cb627786b68e5710fc2ac47298b8637da392c6df24911c6692f85f28e2b481c42b47118b861a461fc90e28c9b17046fb45fd8d0a0eb22efc5bd16e60d8c5ae85850b531934956454d8dc2482a26ec22f03d10d8e5b98a0d0dca1a442de870b16e20d8c59c85a90ac617f42c88845168e3f9428b92ad18ca1534a5a83eb29b604dc26e45a986c62ce43858b710d2216f447388eb0bbe2d1c1e08b0704862dac34285a88bbf0d8c59c85cb8ad238aa2a6c3c1160e1a442de85cb0fbd0d8e2ef8b4706c6164c2a690370a69177e1e08b070b261a4447388eb0ba6090c2ef95f48a9b0f045838c650d2216f43858b710ae64ab47f383eb0d0a13761d9829716d50d8e2c984dd033e04dc1e08b07285a2d1c63286e50d2216f41b1857324724ab4422840d0fce3384230854c89bb1374a0e8711262606142c986910b7a239c47587150ae62d1c2ae82430bbf177c2994715a55a0fac206873707660b1475e47118dba1a442e98a3f168d1c0609381a08d93069c85f46c3a05212da348cb730d220f042058b070e162dc4348835f14fe2dcc36186e50dba239c47588091b5e21a41e885630e0a26ac12186ad06c62d1a361c6dd16e226645b5469196e60f0458385cb16e61b943858b710dba20fc42485fd10121ecc209821d0c1a19c6277924886c71c2c5b88b730ae612745b582a707820d8c14b8b0686c72dcc1e086e50e162dc447485730df6213438f86b70d5e0d4c1b1841108161a1c95685c910c219c430586051ced19c673a86091e0119ae20586b08c9b0fcc4948b1682871b840a145fd8ac61bea2e5c3f30b9517b636f860f142117762298fac8b970e2458b45a98afe3f9a2b8c4350ea5155e30786368a1715fca1e44ff8ae636ba072c0e51f4513e61ad8685212252d20ebc11503ad13761e493f289af506c1da83c9178d134e2698c7b0d1631f2269c6830d0a31e2268c487086212fa267c4df0d85132630a868b0c7111fe03d8fed062111f632b8cc688f3183ca5a934722ad11de34194ab2671115e33d867507630d1c35343ada5fa1aba06ac68501a90e9e29882e280d701ac3c042e185c235146a343a39e2616342e6960923ba51d42ad860d215a0e248f043798aba03ecada4361834e087c1f6908723fe0f6a1abc5bd29850d268458d6286871b549778676867f10a4533433787e643f213fd12104fd0cd6214842717e50cc68488708865f15b42df90c880370074317932704920c5c00d43138de61f9c40b8eb4860721a43d283da8387070c0e482130b650be668384a31a090b966a58e3885c719c421d42e180ee351470483091c290af6013812e856f02bca1842b180560a8e315843a85432d34146d0dd26710a2e05480b304710a262e9860d09b6157a143c1290a690a16470866a838b03f40e2424d81be023a121c1510aba112c6b1423f8fb613e210bc5c1258a16a2102c4fb09e62fe2101d63b168107e633d832109ca4d620fbc3ed1fbe1e8c20941af98024e745c641ad80560bdc17e8347277906ae1788320835313dc357417f8d2647f20bcc697236505c6216861e82d31b5c90541638896191a0aec58d0a65051e27a8904828704349054141805204b209fc07509c64ac2002c0051afe35ac1818d70827704ec6d4817719a104ee0b3816f198904e661c85c318a104061c48da281f303e4701816f19c503e60bd816b19a903b6221863c81cb34242338d1081ab183c98840d382fe3322068c58f0a69028e03d94f0813f1a04357409d884211cc83c409b8ad20162034c4211825017e08c927280b3145c216852680af56c40cb40558432178a023c2f10cf5010e993842f006b00b417a801d891619ea00dc743015e038c82682f8802b56840164013896e12fc008c0e30e85003e37095ac801b09c495c400b8ae205cc0c08178800f0fd44d84005800a3c3c1838ece800b0c241828ec880071a8435384e50cf500060068d25002259d4008839f001634b4001800d1a4a250c65380051a5205a40008007018e004c00a90931a5600cc88880591a5e1c941268747001e4a2c1984015928600140008015000d00464a180050002001c00880159a6203c419682e08023002c6968001001a)) (q (ReplayFast.packedGroup 6 0x3a42656cf8d094e366a548c675152132ae5e88bde994f069cac04aad81660e0c20245e98d06437a2a0c6ad1d6d0f2e2a085e9168231141e58aac98df0d541af8af498bf1b7c3708c268a8b317c2a285411ec5317e7b285431ef12a2e54583c1077a2aba545ca8b079e2eaa62cc3cf15113156a49853698a710342088e1a952350a418f4a0b94162efc1e78a9094170f041de8ab681ef03dc1de83cf146d03de50583c1141d0336066803701ed0b966a582e51a9a129c7224c51a3d23732627c5690af62ab261fc45f1e8930f63418f7c987738b42a18f6098732af41ad8a6a986f38848f48d7a986b0ae49e04c138886159c7b14c099252115a5fcc04709ca47f2078c05b046603c24f6c58b0ae627b25f9cba30fb70f243ed4ba3940e0f1c5ba4ba19fb60b425cfc2ef0ced07ee5cf81fb03ea08047274b9f973e07cc0fe8df8973f54ac6f84b7382de059c65f4b7185e20c7a5b5c26f07392d9620683eb081632b46da4b5d858e3bac321802b00c202bc14f4b5380e64f8a5a3c21107c659ba0ecd04d03b2486a59ccfa11e3e19947c74b258096016c9d8429d80c202bc14e4b17874a38ca583c04b2c312c160de85d90b692b8612e929495970e0caf44abf892619f253fd419080129162e785b681ef03dc0e991a6947f59bc1db80b90f4653f2515c24704f60e04a5d4a25951e2a642bd8a88942f10b4347817094234f2429a453f8a7e150471448c98e8612f2400c08b148917c62b39045119211b2189c313100217c2506c60f2665275e33f925293631bb42e087068f571b7cab745eb8f4e1eac3f087650fee354c0eb85eb2a7d26b627b86b6935703442c787852926269e20c8532933716f42f9499989ca12523fcc7f90f5a582a42dc5d51bc50fbe1f788a08ebb069c843885b0eb9250e1758678927f00a409948639336218a494c69f0ce923e60d3851911d747941ed48e9816a358a473cabf142922f6ae688e1034e22f2470c3f3145522f61fa83c915ed22b6132802c9157410c099487d816a1012064c0c911f1043e803855a821721f4087810d02162cf243ec9e1130204544d7486396360f1c4e54861ab4a2d8242fc85710b743a4b0548599ca2200c370842509e615e453385f703aa4c7a42ac7a916e9214e1e48b2482234d7408883d11451214655b884b878a2da2421c3c920c920e62f9925f18cd1ffe6368c6718dd1ff65ac822114411c6638c92588fd317343f447fba0ea1ef487c47f195f250523f4c5b523c2156a3efc57917c91f6e1e889ac8f9f513c5b345538aa647842da46918d221efe1e489a68f7b068c910469194020f1c5b4466784a250a4acc8648876f04140e441db9d96076a156c51b0b8e151a102c3f920e9076e028858f205240049908453089e02dc05884e703b60e14128838b049e4e5c2d9824b0cfa08142b18593055a0edc838958f264240a433e844f09ce400421f80510d223fe43334691816e1a421dbd0710cfa16cc5d78c6118b62d5c1db8ab10caa318c27d87bd0f7e3ecc7e086651e451ef650b8bfa855b16cc82790850ca601841568baf2ae22d5a156c2ad17ee301459684fb0dc60cba156c4f3055a16fc56587bd155d0ab627995231dc2346c78182ad157508162c7859318ae31bc6228b61176e146c37186f7040a31ac82790850ca62ff46388ab500c211d47e687bd9dfe3b741568d16840b164c30888391022187c999842117fa1ef429c41db8b1e40a4990867503b601442c7844f016e524c2c982048d2316cc62287db1a46413c62394191ac61b7c5ef8bab1ff21a42102d029089e139c2d980c3016e4c84800843f00a208148278539084250646b194fd05fe41c43e78d231ff2573487147cf8cda158c3e787df1ff22c323efc3c117451f3e83885630dd208fc333c51b0b7e151c3f487f110763f6433186671e550816814844f09ce16cc8008563087e1f3c76587db0a3616fc1028c0316b61bbca2a47db95962fdc6919444840b16fc28d86ef040a151c3f6886f0e0e49641f98b8d07122f323e7d029089e139c2d98563087e1f3c6378c451a462ff437782048f9f1f3c1e48b4107020f045d047cf8ac610fc374851b0b8e151c3f6884f0df5081628d8ae11b59076e3e780510b1e113c05b94932052139c2d980c308a64c842c98563040a30d462b86750b66314c0ed87db28fa31523edcc530ca21f6c7f341db989e076cb2b47db9f7219943ef8f288813516c36642058b1e40a422784e700a2158c99080b729261f3c22982052bc210246b185b329fa2bfa204c5b30fb6318406180b72832358c20482ff17c62ebc1fc8f6d0cca3c623edc0b72832358c2048be3175e0fe47c04205a052113c27385b32642400433a820518c2318c27d86831f810816814844f09ce16cc06180b72642400421f80510dca0814827853908421f6c62f8c3d2cae31623edc4fb258d08162d982051f663f043ed86651e461f7ea0c82fe8fb7412462f47cf8b1e113c81484e70b66164c2b18e2b1a45102606080c3016e50646b184088f7f16cc2c785930ac6413c33a87bd0a7210846b18c3b0f7e170c5cf8c3f186e1bc458647bf989e348c61a965718a51ef629884b689931bb426447bb8ace2c120b6c16d2cf51ebe377942e8f47121cb2a463b8dce18ea267c0ef099d1e1e16194b08f0b163cafa478389ca3a823c0c1e50499) (ReplayFast.packedGroup 6 0xc0403080c7015a02bcb509169014a38146b2803701ea020439990bd26a2101474b40f5893e128c9208eb0814b09dc180901722d20e7c05291e9082235fa052c4111c45019e15f901700c202bc9c6803b0c82018cb508067032602866e184111ba1019e12382bf053a0184057938d0076190403396a11d7a10341d58f7a80ff16443864067a02e0afc03080e9007602bc9c686410cfe091c14e80a92d4245a40258563070209dc13d94c1075e15740338d6307120eac5aa841b0b6616f418f82dd00fe02842b99286814332ac2b38fc5187501fe22f8ead08223d0a033c04b048e0afc14e80610152158c03180af271a00ec05886412d420e041d7855d04f609dc05685630712358c1c6819b16aa04ccadd88d8808b32e4306403b848e0afc14e8061015e4e3403180e92d42191c05083330076335c022845f00ce116c74e40678c6605841cf80c700ce150c0b687510f8201fc26a8e53113501fe22d8f9680cf116c71d4045857e018407480452d423a9c80b8f3f028a103c7b04045857e0184057938d048e0a74323803b22d20ccc02284651b21011615f8061015e4e34123829d0c8e00ec66b8333008a119471b404580760afc123829d00c202bc9c6864706665a8402284651d35011601d9017008a104461f4045857e45a403080c7048e0a741cf806302c20284057938d0c8e0ccc03f803b03ea011403384cb1e9a1f2c0798769232a073405284651bb1029601d8563057e091c14e8061015e4e343238333014a14cc09940a5857e091c1c0829c80770afc03190172d420cac01d81931e821044754403b87960cac19382bf22d2091c14e8063202e0184057938d0c8e0ccc0508161073e03a406396a1224a1d4c01d8d5f1b3635e400081f529c61ab407a8f4d12e20f3c457403b87960cac19380a1057e01840318247053a05841cf80c72d42019c01d8dbb1d5e03d42658f4d04020eac747403b87960cac1938045057e45a4123829d00c60184057938d0c8e0ccc0508161073e031c0fa807f1bc2376426584a700760294433407f83ea019c07a807f1e9a132c65643cb86560c9c15f806100c6091c14e839f01d25a848b48d971f463a9c0c98ddf23d2029618080a486570afc03080af271a091c14e864722d25a8480b80e906660cac1e58d7b082235821e5c2bf00c202bc9c68063048e0a7432396a1202e031c074839f01420ccc193832b0796058403384151b7a3ae407a84d51e9a0eac65f441580ce0afc0318161048e0a741cf806101d2031c80b81f508223d2c6e784d52cf10f2e0c98f4708223aca199c24726a50cae22c8333048e0afc8b4829d00c65a8480b8061018e0284193832b08223572199c247057e45a414e80632d42405c03080c701420c9c19584c702c20e7c03384590666064c2088db901ea3d3410083ab1d190cce2088e9e86570cac0c984591e790cae0b0839f065611646bb432b898e019c22c8e7f1b9607d4b3c4327857e0184057938d048e0a7432380e9202e0cac19383331c42449431384591c390cce15f8061064e03a4b508333082237fa199c32b057e0184057938d048e0a7432391250c4e0c9cb50814508b237ec2068e268657405c15f80630656387c0c68f4086570afcb508327082237f2193c2bf00c6405cb5095a9031a1cda050c2bf00c6091c14e839f202e5a848b480a1014a0c0419383cb066656a40c68f6306563d021e5c3cb065a366c7d78eaf23d2064c6f043cb9e823a046bc819318a10c9e80b80a119920afc030804b0152091c14e80a501d202c405696a122d2158c19381370aba105413a838928522a440a28d630926179430683cb06720cb479743cb9f520f2c7d84415848e4492199ce43065a387a193c0a1057e091c14e8145075e390c19c8e28828b091c15f83ab0539029612382bf014a0a72050c247057e0a7405080a58702446a050c04b057e0184057938d00c602a4123829d0c8e18cc1cf80e9202e5a848b4830106660c9c2f780a1014a1044892862708b23a92052cfbf1d7236740c991e91bd1028605280a102c20e7c2a181450ea21f0422d844508be3e5c20a862729fa09ea2f7cf4b08be340a193c2bf00c202bc9c68647064e03a480b832d0bde117c22d8f3b0c4e28aa2f7c333057e018c123829d06020e7c80b96a122d20eac196833923da39f479991e903263722199c2bf00c6405c1998339065a17bc66895a9031a3cca668c2bf048e0a7480b83ab1c3517be199832d057e018418080e9202e17bc22f8e208bdf0cb419c80a1057e018c0b0806101d2405cb5091692b5206148f68f311cfa37242f7803703aa0892199c2bf202e5a841998e251d1656a42068f3886670afc03196a10656334419995a908223a62199c333057e0184074845f1c8d33460c684111c0d0cce72595a91ef90c9e18082bf00c6091c14e839f202e5a848b48cd1064e334c671818d1d7e10447a84327864e0ccc1968e791ada3c348f481931b890c9e68183271e4e35cc73d819323d2371a681cf511b023a2c0c991e91ba5338e80b8cd319c5334615f8061015e4e34123829d0c66018c0b080a9202e012c6688cd319ae338e70c83271c49335e15f8247075e0a72669d01706720ccc1968e152b523c22668c0a501420e7c2a181450ea21f0422284151ac533266648f4506663c2a664c327065a3c8265fc1f50402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6027804d0096007c4b286550ca6339c0cb82a300610cce027804d0666389a028c7c900a20e0c5734051809a012c04c8051033d026604c83c107a221fa04cc915077e222a028c21d075e1f24026804b033a08bc083812900a24a742e683830132227c4a2875d123d02661e0889312061d7447b4051820e1f2405d80b900a2013c026804b0706477c1cd83ff0776245449d8935123e159c1f68e611daa304c67d8ef71c5e00cc04c43bb878207fc48088fd0ae64e6cb2f43af8f920134025838126e602e4055804d009608ec069888b078221fa1b2c051009e01341964333874a3bba196cef11c510cae027804d009633b41d28cca864f0e24573430b855e33a215fc16b19b50a8e05e80ab22c10a76027804d162e3bea141c56926e909de2a28e2e84030bc41f483890432433c8fe41ff8dd21bac48041f58dee1c420edc2f70ced035e06b8d1d129e3e9a0eac5c30a29073e72e83a51be906262698f828297192caa98646828b0b04b1e41178cea19ec1a3954881eb0d14a4b40f3884e4d2206bd38b2cda3452050c5030a1259c203fc47328d1018e14194f90d6100267c18f6f0cca3c6a002cb5d006e002405080e900c60184a328297052200145834063801201fc06b81950312156c05080e9089a018c10686012b7201f4592806081af2d7403f844d006e035c1618297000a2c94079814f0aa2066a002c06f000903ce03f844d01ae0a4414b804b164a00b40a792ab020a100410d40d780124024050c64516ba1dec36640818b22483203fc44f016219140048b5d2002102201fc84311fd0026040844f09ce130c322807f058640a4800804b052200fc037802d00c62d74583810501ae02840e68009032a07a2004c02d01e6315446c8f9b1e9e39c47de8fc71f863edc06d832d0b4607fc2508008814340a480080630141035e26e80a1896e4f3a040c04b00fe0a4401f806f005a0a54161805b0c8a018c226814b018a020405092ab01ae144c11585910335035e01b8675096e50a418e80dc819750a418e40a180de2c1a040c03f009601fc148806f005a016c14a844d018a2c14a7e814b052e018c23980810b7a154409f85d503363154083951d0e9e169ca63408180fe0a4432282c3089a00fc037804b00b60a5406280cb005a2c149478ff5092a022c16e84b129fa052c5ae8297006e018c316843f0ab6158c0c981950e7e076c082814b02c2086c1f580810142035c07a839714422d3c5b38b59162613ec0d38e6c81eb0e5c07a40d79ce6396c0e78ee91d9e39cc7078ee31dce396c06b832d09963c9207ac1171432287451380f5143d045e066842915f61bac6d740cd9d4639ac0e78ddc8103020408b80cd167a2c6c5ab8429034e39aa08bca531486293c53080f589f610a4afb40cd819a2f6c60d81a71d29033608a84291bb9020652b8b69184e31ac5f38c5b022a0f640d385ea807f01fc1488295052e0b0c02d864516ba00dc025803f089e001401680c50102032c07a8b05251d032e02592aa810300dc5ae864500fe0b0c14b80050522012c0408675255650a2040c07f006e2d7432282c3052e00fc22780050522016c14a806301960a9c025802d029603cc583816103361cfc8058080800b01cc18d800511720f0446240cb8c5a012c0c49035032a14dc065807300ea356418d8005118222fc45d84291671032e062820d0ab50296038940c807f01fc1488295052e0b0c0318b5d006e012c05b903101e602940ca8c55020a065481a84e709c2136c0b0803f206a136c27084bb089a030402588d9045e2914203839d2a12032ca638525094a1fc2065ce6b1bba032c6c188bd0e9d032e0e988e11eb900fe01f8e6920823cf46ed8d931db60e5c066403f9b4239c47de8ded03a646643998745007e045c76f403f807e3f0a052c07f05860a4405b8b5d006e2c1c148903101e6136c2708645054e058433a832320a202060508005010202947448ec11ce63adc7588541065a0d92052c1d501961ccc3a2811708223b3a040cd7f0822359203fd69f2d42020414c8151014a01fc0cd40a599e22c1a040c24f0539019e3c7830a80c7106402580670102029414b829900c2018c05481490059029601b8b5d0832019c15180a5291a06140c68534814b1dec033808108322d7401b804b089a15540a280a5216205b6056917681031064aae8451018602c48588151049e0a92033c41916ba00dc033877b010205b4aae8451119e030c15282b10b1e03440c782890e1905b604080670ef610645ae803700960a8c0a280b701620184148949303b614d20a2c4190546113c2c780a502520474127802d00e601bc18d8005116e23141dd88b881031dec20c8b5d006e012c03190052162459405480b108a20a4458380a523220202052c5350545020620c8451005a191405280810cee4aac07ac3231fe9029608285b4810310647da862b0871019e0338061051e106414b838d26c1019e20c804b0152358a01bc04b048e0afc030829d015200dc5ae80670832358a033c381298100de12382bf053a0e0401b403b9f363eb422c8fbc806f012c12382bf053a018405480af271a00ec13d86412982019c1c4803680cf10cc6b14037848e0afc8b4901700c203a4057938d007609dc32094c1053a0ebcb508067006e0c041cf8081082230da040ce8308160eac748403784ee) (q (ReplayFast.packedGroup 6 0x243e01e96a5121d077e0ef860c985f0fe492a4bd982523c4a571cc2f15c64e845ec437f8b9a06d218cc31906fd351ea2185348d93146c2e386c89a8b15ec2b48b40976b2ed42b78ba89a871ba43758ba89a83137c35242118422433a69dc401046e086a16ac1bf0b71032e06582d48d471a8c16c4b898dae1bac37394e5171248145dc4c418dce34ea09cc1390b82310269fc6dd1a6a19b457f8b2515f1249e2da85b323c2249c2af41b5836a580c4874219870e56d210ac219042a157a69ece0104de0dbc9214d3b8dd21bac5d24d3987822e2269bc42514cd34d61e494d2915b16f44564d339e2634c60a093ea93870f044e14d2f84e629d2696c433070a286261fc319187d34ae2c783331a531f2c06845e38426178a693c5b30b7217662ec966e9a4b3c4c9f5844b06f1241e48388689a370f0404b4d1787922bf2082c1050b71302e2b9857f181534561918d11a2ca0b6a687c3830cce3802684c57f172927fe1e889bc87872ef41e189fe93bb162c2bf89dc8297052c683c44b0c01091e123829e9a0b10cc3224d0381ba07ba678c0b106f533b61a082d899d30db402d82da989f4b646274ce38e6607ba66dc64b08324e5a66bc43313c91af614b864b0d7a2d42669c6bd0e39334620c855c8e3b09a401642638e3a098a664c5bd29cd313e14f833d06392a966278aa4997f4a14a0f499f8792267a65cc7cb262532de2c6885a996b05e4366499f87a2267a659d2d92a3e19da656c541063d0ff60a683fd076532ae8e983b298ab0884886495192a21d7a628d54f210130fe07186cc987758140164c3796ba18a2609c19d2d42066a5b3c58f2bf92d8e284850301892d7621889e496a72d544f24b3987922cda592c4752a012c5e08a854c96270dbc93349a9879226a2583c3c916892c0e03b831e8cf352841d944e38b6a138cb0a42fb85f619e2580d009033d2bee056955095cf44d44344aa5954a15bc5534ac98a6a14cc21787ca9523178c10985b894ff09ec18e4a458d9a401416a4a2b8ed60c42380c22f0e01289e07e81c88a9f10fc09b854e943f0f245af4a1d8b9a156250cc123005926ae1a0864892e3048429c496587922d0a4a7c3c914412516083839892770f245b349358b86498248fc3c916c51416282825f9622097c65e46db88961562181c3f90db6069c18149158b9a156a486c36f0639242e04581ea92131a0c16f9452920716f49944901a46e0e8a47fc1a711ed23f6a5d864891f70b741a144098d06102247bc85721d243e2474c22f03d21dfc0cd48dd8b8e4ab2469c69d0d3e03120ccc22f03de07a48b4877f0331225636f88948feb069c28d87f51211233e23985b8918302bc8eb48bf86ce22f61b680c49177568430044a7815e4062250c0b1018208d20ffc2e502de07fc65b84a1094e32d21b2c36503d922de1be831a916335bc21c48af8eae192a456cac50b65229e16b91b105a5015e1668056913f3eec98048938422545a00fc01f16a5222e00f89aa90ff007c83b4867803e22b23e5c01f29251f2600f88e88f83007c53f4349803e0d223dbc01f160104fe00f813e8487007c1214769803e502a0bcc01f02f11d7600f90c081b3007c06c4015803e00523a8c01f2ce11d1600f92aa8e73007caaa4733803e1eda388c01f26991bde00f96108c8b007c6f5462d803e4392187c01f061d180600f94fc8bdf007cadd45eb803e46122dbc01f2831169e00f95088b07007ca4e4545803e45122a1c01f2521150600f91428a4b007c9004515803e47aa26dc01f21a9135600f8ffe818b007c062402d803e00b2265d0290c9d131e49385ba838f071c2db44c3824a07a2252c6d51b5d11362089662888b10b439c86d50dae4bd430f44159482234a0a1c5830285019e0338e16881f022c19044098e3e44e435843ff87d62c62033c06710290f2e00f848b0cf60bd41e580a10862594a01ac42f00690f961c493f10ced028600f9225037e486c24595c1209a1424050817905e619e21e5d22509160f9433d4043803e010a1ddc43b20990ebe00f92a5005900d600f8439244a070401a437587920d8a1b8c23927b10d967ce81ee866710bc299432b803e4e8a052c01f01160c84926836906e249cc0f680a50a062c4424284e309060c9ca858374864f009c1768f9c85f303ac19d837c85474e9437d429d81de45020acc10302b107fe17c8cb2817b1854a4040bb8a2e153205cc275064502ae3078b0281333fc49bf40518d16514a027c6812a1d01362cf849480971a041b140318a8a38c200fc01f00620f0419387c900a2158c04c83cf114e013c4858421085202ec47e401f864e00c41e087c900a2158c04c83cf114e013c485801f017623f405e85a911f62b2405c80ab009a012c0cb8b6b04721d0c30384c0817b01340258125032e08bc3a688dc81770c9c04c80510f9202e4055804d0096164c2c78129032e544c11c401f80620f0419387c900a2158c04c83cf114e013c48580b901560134025801f19ce10ec0cb85930b1e08e40ff8a7504a64d22027c0bb0156013c025827305ae0b44329865706f624344518b6b21121084a158107108e23f43d8852e80630c9c04c80510f9202f405d80b90156007c48a83bd11620e0c1ff891f07da0d94195845d08c20a741998031088624ec2c78591087645b446e865714ea4e0c28982391d21) (ReplayFast.packedGroup 6 0x377c54380cb1a71377e6d783cf084a2a261e08a889bbb0f046d7874d15132a2406594e49bb708fc57c94c7084a1d326ecc98f176204a491e8e2a98831ba454580cb18812ec63f9823e97130f045058bb1019642245dc4169878236bc5c4816901962a225d8cbb1172937561e48afd2a4e15cc37d4dd3825248b2424c8490d9d32be039806f015202d46574dd18c3e1b642964dcf8ad210526e6c51714b5372e13a9519261a1802480c90102b9021611680849b93163c2994dc794620034138836f28be195c9214dc58b2247742e695c71dc9370e039806f2abe0c7a6dec275261a164469781250e1618ac1c181992702575450e49278b9a0e0c4934db5847e15eca634dab849a06826d4d30f0a8258940624da380321c326cec1291ad9366e1c383850c5e10c40164d97acce364e09488ba965f15fc2b98b2e9b2315cc58f4d81a2d2473c1914d459a8a2cbc2b78b329aff02a405a837a9af31a0c9824d778cae208c6bacb55197135ce30890a49ae309cc5944d6da61a586c3004bcb886218024dfc41b0b6526ee38e92b8936708bc0938593291d260e4c185b4931f263c71583c107a226cc2bf89b493670f041e88e2b0ac61b746b88bcb2bfa26cc6b6940514e6032c4df8585137605741d18b25137135c61e083d11c56158c4de92150f552f2e1e083d1179638aa6b6c56320e650126b5d30d0c5a228a4e7c573139d359621895e29a2312946884d6385ba3f7a034c06923ed18c69c086309ac31674ada42f9a49a0be42074d5f89e62caa6a1c32128020c8a692d0270ebd346e65e8711162134468c591f69a1300341388d089a1f13ec04f4ba98b1a34925d2c36f1a112b4e5d48ba5009e2b4a19ec33d0549342618e83231fb65162621c60f188526ae19e89aa8e03164c38044458af6111261ac58d0ab50ab637782ac894b1294aeb40818baa0202019c0331869317e36e8c5e81eb0f8407a474d8af61d320fcc1f90ced1b3e36f883e82d31b3c0b4432589d20c923bcc4250ef1010e46d804298d315ccb2b4c2f9a6a46ea56ecadd2b5d1ce697d873897df54142db40bd8de602f25ecc65303c12f26207957920f12b762bf8adc9737094c3729588925f577c3c8c6d7288114a650c8534894b599c31640cb819612945b5879107e2180413789cd125e041c1c1942b2cb20e045cd844b0a521644a74855d0baa174c9e680c5176b0a541b382d08f2312943c8892f8caa343a3c8c4a5001a032c137942b173610f41c0838316d6041c36e880910d214a42c887910c0201942ad85bd1c5615fc497479188962ed420f45299a361e442944bb5a9d21734aa54b9b894a0e0437280cb04de50ac5c7cdaf15c70f042bf8aad8ae62e3a065c38301952736044962689c710a42138b83139a04f45f740cb894a138c0658aac932326443004aad84de2dac1c28a45236d293619189dd06412916207924d13bb0d9c17f40cb894a138c06589dd07e21954300842f02ba1c324eec4a5070e0e040ad84e3019619541c0840107e209bc8fb8601147e10bc3d1870d263614cc04486050c1217ec25b821b090244dc14a83671489138e252800d09c61b7441f880f13ba38aa271c4a504de47dc06584e3148a0db41b3808f292e0c82522c26f05a245948589309138702bca4b44e3a8520b14b234497ac2a125c060925709c5209e1b382d28f0f14940f440cb81961294137878716d6199c20791b68f0f12940068381019610f44e18e2a8197129413780cb104e0fc43338601114e0c7421787870a6629142cd844b02c6133c06b4a458b1a181425b902901ad032e1b780cb22ca0c8a413c4a504de2934252826f001a46344138e0106de50a488e8a44904f1294006918d2ac609bc1c38b6b114e353429886670832209ca9286470f0e137c4164a4dabae199c413836d28ad209e1378d11261112964988381094a1c2c41389ff9a3638aa413c8270bbe1b946f28dae93bb29344ee857f0b16184499989cc93d710a45c149e78852109c5e449c3880227742bf858b000e27342138f5c904f209c38584a4921316f47f348279c560f042c58585137512961c084a480d301a4aeb44a59212209c25289c31842350c6d783c1139315fc5cd49c39a8636bc1e08bb4894b242436e8383094a1b9442b8daf21d215fc4e144a59212209c2c781290a6e2f641ce842104a640bc252858518d1209e1c0882693872b8c5cd48279212270a294c6dd107e36bc3f086d70dd614a45cd44a5894a1b749ff8826938302d45564909870224224c8c44b0c9d242648489910dca36bc2b9857f1abe37924c8c909070627042b9858b139226dc4c889e713d60fe416f8683138f184414249c1938e263e1e089c092131c344c789091c55271ea36906106b62b3a484cbd9070615fc37283c11a122ddc5688b9907e624224c7c70d0dba30bc1c1898f2472211c40683c113fe270499d9586931f15fc2c5898f13ba29344da89c705be1bac1fc957e985f4aa42c68f130a660de41d183832baa02a40598065046a42c406988771102220c47f88868f231b7440488691c5657cc04b87910dca30ba6afc3c11abb30845c74d4d943217ac1ce4a3388960862516cd4d1b5d050e36e883f101e202442386fb0daa1b5c37581432b0e05c490589b3021a28b20a1c6eb0dae2e544de81431465353637486eb07a226da6a5c67f2b09))) (q (ReplayFast.packedGroup 6 0x7fe5338c111486306c3648bda827b0b940ff813d17ed37564c0816513e6278447c89ca9b73002c4e245fd8dda17f257ac68b05091d366118bfd18d61d346364995a6da16d24c9cc5d1aa630b24c6cc5d140636e4636498b95ea31f45f68bc725e230ca4bac98b12ea26344ca8303132536f61a086a12d4a1b6a3b0c761154136ee6b0844b0cb136e62e080f8970b42b468c42bf970a0afa69fc58d02ba10649f5410d98be34fc96689cb17b628e40868be69b6b122433d40df8a12037c25d4db1a59e31ca5cbca5718b62f9c47f8bbe8fbf1f7c5ed4a5194a22e5a6d3c39b1aab0b6c32182d098b331645e24d1da2ee1582689cd1d0ac1035e06b8d131059347e21e80d69a3b061c2ac4d17870e055a3b0d0b508751cc62a8873089371d84014849a9a2714c468f4d0d9ee2119c7ad4adf905a463c550436b95be0daa4afc95f1953344c22e84671ec1257e7ac8cf508c23d52000c95f195211746aa80011a1a07446d84cc5a6ae115a660ccc1198934366dc845d1b752ace3788aa89543345c550846908ca3472550cd0d08d63e5254eca9d09e613ec5504a9d956613d454e4d77acce2a526b8c33d05b535b6839843c9a7f270c5794d179f363ef42338d209a2733dc22c8cf89a1740bc50049f980ea106c30049d38c820b424e8c9d313f213d44e849eba05227aa667d029255e19d2666c4bb171a07fc4e24c5998ea297c5f58c5918c10b961728a3b179a2b6c5fd82df034e37ca584cccd1612333a15fd3a9057e05ac667d3a7199d316636f88fe93a713cc27d89d28aeb29942ba4c41859e0b0c3254bc180ea26e62448600868f10f421d841b277a19ec1a3838305ed26de4db85c713712eee388867a970f144426f875d0cf927ae957867c8d6b3f346028c330d6a31c23c1c783091259324bdcd0b2776344a4bcc9eb170d1bae1a382f6874b25f44c0897912f61bac9a54003800619da1d0cbbb074a0e847174bbb9c263bda5d9d2af083d27f661884251805277e50289df13fa2e9e372934a973355743144b9794be30c45f588f918c12e3e8db922893872b943478aee85770e0c6e580b9063a270c04742b385760ae41598ec2970b05bc5848ccc857f0afc6664b0988ce117471f417782ee05bc6d34adfa72a4e3a569cfc91e5219947dc4ad1989a171c6314aa98d060eb254ac42f0c0115d62ba85870ada27ba2bac9fb0aea3112086c10d0d1d28d65ea82df15bd1a3e214868f2675285e60886830dde49b24e4c2df15c9263e2798c049307339c014812e925f228c2988d6c924f46dc1ce48b98dc2210440884290c3e1b6496e474d8c1e285a1d1c59102a224520efcf1302ba4774b0485cd074651d40ef466d901a208499c95471611175e4c1841b0b7107561c487a313c905a60dc802c819715fc554404f809e0f040b480cb0bae263a065c3c1009e153451a8bb30442263c0b481d5173215ec1e78a9501962aa45e041d59766177c4978ba70dd207522a6c3c1009e15344c781690baf30849fd8b988a9b0f04027898f0a9a19b41e78d2f152915361e0804f1766263c2eb854d174d175e1e0804f1a722eca2a6d067173215ec5dd8199909248e20b4c66d009f05a436e8ad30332372c027419995a61b740cc804f901220c471588b90a9a0f0402780cb0afe3162027c9c90afe2b440278b9683330f040cc8ad30e9a263c2eb85910a9a05a436e82751146249c1c1839d0842041c42b90e9145e15fc533419995a61d344c785d70b2205a41178dbd024a34bc0f78dc507060662569c54d155b4feca634a87884253ba45cc70b0e99175e543854d07821b7462085d7117220246d7883115a62ab245cc169150e31046b888b88baf2a1c6208b850a9a05a41e086dd04ea372c451839d07061084a9b9043020e1c449b7885d1b5e1f942eb8e4915592e1654381690e9a263c11781251a5e07a40f7927f2c852a262b48dae950f1534a6385cb8782172c68b49b38dd236ba2a6c74d131e30842a648b99b5e15cc545454d931e0f040b4874d0a9a1b744d98b6702ba10841d18809106228c447387f115fe35e469f847509ae0034a7788b91aed26ce1e08d170e2f1ba427f46f9a80e21022a6d067136505a654483c10dba05a450580cb17724b3c1c18b7c82d31d344c78b8515122a1c1e081692ab6094c1c18a750f56108436e885721d2184403e8a3f2c1228bc38b854c82d30f0454386dd079e2a244c7955b04a629d43a68b850b22249c1c1885721d21eac308839d020e05a437c8ff70a4228be5178b7717222e260d3960a95a715a454580cb15a52e165448c41150e2e3a544ca87298e152437295de950f1d344c78c210a920f043a686dd0f562024210884702ba3752497c5df1fa91d3654383c1131e1d344978dd3012e38aa497c74d0dba24bc404883f108e203c5c4933b0e9a24bc1e086dd1012211c1e78a89012e1bea38bc5210df21c5a2a6d55b1b5e094c36b839d020e1532497c74d0782263c36e85df18823f54883474d970a24bc11f8db5298e28c46d7874d0dce108469a8dd98ca618a2497cb85298e36d44978548970b2a1c1e0898f170a2d9c11f8d171a731ba42b78dae970b08fc2c285490782263c3d58daf08421ba46e48d16950f0f046ec80971bb20f0436e8ddb10ba36bc3f286d7150e2e4c5c28ddf0a4d2a1e1e08dd91bb636bc37383cf1bba) (q (ReplayFast.packedGroup 6 0x35e07c853501f201442998a951a5a10e40ed918d0832106c09182b7215a0bdc06b867b009e10043fa95cd02e705cc717816f19f5043e0b9873081af42b40ed8ba9021e035c385865882e705cc0c08cca8e633dc467d84611ec5048e02880f90a662a546968439083610648c681db0246351c069870b000e100439881770cf624a417b4177809e1fd2091c12301f20144200815d152a34fc5d4817701a6001c38587318cb233fc7b384631ef505de8bb91c90c1a1c2ca7540f980a2158c2c680f9073a14e4129826704e60e1c30084210e222a5420c809502b6070c3988607080228b4ae68d0b02772dcc09d817719951cc62008175000e044c4c0897d1ff24d2207cc0510c12014438580f885c31c2c02840f98a6203e409ec2730c5d03e61cd80510b1a510c2988123070a18046b880f9027a585420e8605057d04f6a3f81c90c0a013c62c9443057e10746aa8e57097a333409e87f481f30e14300858d288614c42b1840113a227ac04a80f90bf217ac05780ef05ee0b840b2ca2d02ca3a1a170c40119b22b3c4a5816f05c117aea75851101860bdc5c340f99bc60afa028c05101520e0c4e090b111b6019405b80b3046e17842f58cd901f20fcc48d891c8bd72204444888310ee0c0c443449b80ca01bc0388175000e044c43b4361800e34320edcac52c2901466cf838300a2076c1b08401046e126c85880e713b61cda24dc401009e276c24d8401046e573467d817b1d25126e00389db132e272c5028c9925990d862ce80518706014429a81230e1a01440ed823706c2401439882730bd60ccc24d89128e6340146fc449baa9e055c069436180a2076c20083610c0242c407380ad1bd2048c0ab82192ab21074b0a43618246041c200804f046e37cc48995cd01a63eec8e485b529662f9462b8bb706c2294a028c70d03b608dc02882730c0200a424d95a1012a244c398954f02ae40140ba47318b3609cc39890b1202e0b3401b86cd273e4d6a398c2370e6205d2489c04f000e265c4e58a01140a1b7c96647318b36094c20082371f7615546f6842116ca40bc5be449b87360146200870d03b6013c11b839d070e041c29883850c022264a3f859b093642c48b280e901ce02bc05684c102ae477cae68dfb054a1cc44cb8a01140a280c6b386ed00a11cc6027898d077e10743988d8514be28e45278a371426244c51d4d859bfa36146ff4dfd979a2e341b08bfa877f0efc6fe84591bff397c6c14dfd9d1e05ac7144dfb8c0219544c8844b0cfe15842de8de5132e272c6b38bd0931b38b40b58e9089370e742988899070a37e424d8e570e860b6c16880af25ed126e2cd8401009e08dc26095cd093633644af89d51402112c93e87310bda26326fcc6c50d960b6a6fac6590d4537ce69685329323264416381628937154c2aa849b083d37c605782a483b7076c6cfc26f1bb6367c3864deb9bd6001a686cd0d19f537ae1e895cc99b333640bd816b199533666fc816f19b125e621389789b3f09bc5d286551b3d376e858916501ce0c8a6ddc379083a111c225845683b7076c4e8c38312ff18040d68dde8e4b1b7c9ff42bf8802257c15f800688a311448e5896701860bea0edc1db04ce1c942ce89db13a2376c6f5897f0c012b2e32a960e92ff08dc014812f07062b2ca7f8dbb092625fa6f5c1db0e4a16744e882670c020e0ca7f841d0431376e08183830c02056c6f1821893a308dc0ed82730e4a099c1a3850d13a246dc69dc9db0b3a0e0c5658dbb000e34ea6ddc175202e1cda4e8c59d020618040ad8dbb0e962a82392c1db04e6094c300872513a242c480b82cd01d202b4acd83831bb5378636f88569bb71b34349867f0052055c4f58ddb1bc226f46be886916f126f650083c11379378611b8de49bb72dfc5be8d278dbe40b493549d187061804014823713d6349c0ad89d09a4f1c940ed82670c0200a411b89eb039253fc4fc848f0912107404a839b1bda553c6f549e3883e257c247850e91c31c44a7f472583b61804470838304e608dc2008725202e15d42cd87368e4b27ac014815b046e278cad08175012a1c924f5c0291bb5278e014815b046e37844e8c4010aea166c069897f800e278a470c1db04ce09cc1c188e092eb02fc056837a91c3180401482370736568404a88e112ea1c940ba90b1015e02b405882f70bc227aa4bac4931a4d1c960038401046e07244ba811312fe25f44e8835b0e49238630095a1012a00a40ab8fbb017e02b41bd8401046e23845b2c1132b7a0efe1e883bf146d23865b288e09bdb100400088e112bd076e1ce81db236d278e2ed89e31ef134ee286859d13b627447b847b786f658c2154c0bf01820bdc1bd867705b60aa416841db873a03fc1c18385143237840e4870d022e123c24481db2886176c69d87b70802166c6f441db8706045c80889f908020e7407f82371bd602b4aa790b103b6001c4af4deb82ae17842b041db870a0e0c08b89f9073a03fc858850f057e035c0ab86b9017e076a6f4c2370aea1cda629cde902d6314a6f4ce7d1d321ab47484de59c6605ac74b49eb8ac2107422586a70cf9115622a911f13d5378e20e81169ae319646b888a68feb28144c089ef13e6272c50089d50fea265a6f0c4932c29377e6da86009bbb1e8c0d8802c9bb7124c9b748f9938a059477c42e59866298463188f917d9) (ReplayFast.packedGroup 6 0x2b72184c50f0d961b14057805b0d450af64fe82e1066a28d215bc67b0dd619d2019c033070a01441ce811b020e059420082b71652317c4ff95cd06120bf410482bd1bba294411a833f0dfa2b7404b85790f5a4e845f242bd887a025419a8ed11b063d6c15e8f10866b10942148bfe8613573462f811b080253fc0e9826320221c445cb82e11eaa3d6c23188d922a633d2170c42708522fd215fcd491c550ade019838500a20e7408d8165080227fcae682b703b6262c17e82bf1bba24c4a8c8a5109a61a843008f1d118a0b7c49042b7ab9a100462f82b713160bf4104883f101e0afc6ee8a5126762e5a15fc50d012a3f347698f711b0e3c5415ec30715b90ade62f95cd0802074c131843d0a1a02545cb86b510123b4c7b88d871eb220c456e83090d6e0cd2154d2f118e9098e9b7807501f3124c30040338ac60e14028839d0236041c0b280331652317c76595cd01f237740e98a5104120cfc11acbe7259a2bba104c2a915c903e60288165073a0e142ca803316523b2cae68c5f0326041c200843d0dfa1eb407c820904c6068c11a8551098d098e1ed8be5141228e211acdf912bd08261c2805108020e740c981650b2a00cc5948ecb2b9a10f407c82fd18be20fc3f0880910d2158c0838a511bf2257c80882090caa3554360800884132de4345899281f353fc56592fb12ce180468989e3092640e2019c1650b2a01441ce819103260e1408d8401072a0a9c76595cd0412186c0ed898b05fa00cc6ee89312a3203e49b08d128067143404a8fcd1d223b4c6c38f1519f200cc01c830704c508260288165073a041c08d83851d9657342b1840118be08246ee81d318b22e5c4e19411055108262ca839d0322064c2b18107087a14344af85510412112c6aa8d7f0c01082628686591efe1d320edc62f0e22045a0e9cbc1022d05962008051025250ac133838702ca57340bb8d4d2b42060404a83b701a2348c2ed8c9b1cc6375c6c581d31492532c5274181ab4227ac9b7848d27dd05de14583ee82cb0144094942b04ce013c38694ff13f214e2097cff910e5043650289cb140e49d44cb4103806e192a07cc0f90bc240e406187b681f302fc05687b681af3c6c79b83051b19033611089fa80a303348589165229e02b4acd80e900a2249c133826f04e60b341c1892723be094c0978383020603e46f2858b2b99014602880cd229e42c407480d70c1a02c405680a9021a0e6c29a410d873a0e0c1c38df30c0214cc19995d503b656d42f240d781ae249c13780cd216202b406b8927059a09cc13380e92b3645948a7838323be249c129810d025f001c1d28e971b1a0744732410d8706158c07cc10301f213041a3804f2b9a379207cc0f91bc9040e081815681af0e0c06690b122ca039c06b826f0645035e028870b019a42c4057959b2a9202a4300838700a21634a468563229e04341ce85390eae22ecb0d82cd006e27e4325936f000605dc06b8de4821b033485880e922ca02a430080ad23be01442c6948d01ce453c057959b2a9204342c685630bf616d40b2410d816214c498d81072b3602bc086841d2c2a46d433d804f2b9a26346298d8514c10436298858d0ac6566c06b83bf1319035e51695cc819b0e0c06680b3015208d403280d701a622041e0888c81af033401280b70042100405980a9046a126c09780510b1a113c298806500ea01bc17082bf097e1442066c0d7030208241ce8601070e09cc133810d01ae0144066843d068e44cc38587a3009e56d415e95cd00163752066c209073a180408680d700a21c2c139838704a6100415b82bd0016001c1d280cd0eb23d6c7bd89bd058210a41d089b4819b28cc48a855b0cb20edc80d80cd19fe11a47bd42bd870e055c0ad80bf12ea28cc6fa42b788022a8407286590896056c3ac800b06c10aa661892cd17b5082606b91b6821b035c0868181a36e2daa0b3cdeb12bd043602886090219050e200895f1612001c0b781671981044e1048d16821b04341c3839d04ce00b413980d700a21664089855502ae050c05f80c1068e1c2c01e8975028a54943514113880205d40038181076e044c4e889128227025408995bc830317348ee841d0ac1050e7dd855502ae02b43a186051bd9048e307861f141a10a44f383ed1705043e4089250821b035c5c780d71306035c2cc8051021e04340288605057e130425b8e571b4e259a086c2bd020e158c8bb855307361c2c05682a9009e57340868c58821f035c80e8563020e100407c8cd90286278469b89d481f3050cae640d78802014406b826f16d61c2c1c28a1901f237cc29983332baa076c1bc8d471ae20604250824d22ba0c8c1a891c1105a0b14327867f021e001c09188f8821f10040878b7d2b9a1b942c586fb0742213438f85a90d622e2a0c0c05101ae1c2c07c8b6b0a6657541bc8d4701a609bc6f9838514320ccc0ed83870e2210840c0804f140a1eac5004181800e10040fc867505ba19fc0c0860d0b7a048c5e889ca82471b94091418181c653ac06c832282471cc44f689cf09ea0eb207cc0d7070a0144385826f125e35c4304870b16d61634a21892f070a286420080f9009e573466c8a05140226044e589ef140e1b7c30886830d924da44f987a313a903e61378bb516d61634a218531070a28641c3840113d6072430285fb057e086c6aa84491179)))) (q (q (ReplayFast.packedGroup 6 0x4137942b18be01b401c870b261e18043d181ff009e2e5cae68a3f139a2dac0838387070a100408d812f045626440c78c590482098411286831865098674c84111e710906167877b0c9108ae3858bb505fe0c74190835104560904187860b033e053c62c8261044b10a41124261942e30ca120c761096e0b14899864e845740f4388915b12bd04be62f804f2b9a19fcacc831d1b7a04ba112d4172ac9046e98784010b2218142fd819302362ed40628481089213b433f804f2b9a317c09741ff80a20004137806d00724c3c300870b070a2dac5e093bd03fe196422b812309d614040c9818f0c1907fe028800104de50ac5b5810700da00e49878601046a4ef433f8a3f139a317c20088d3045607fc112818504361754097422593a60b6a0ffc26f261e18049de82350cfe36d45e08c5f062a12fc25e91330bfe53a4097411b845617ec0c3821a807301b4385803880832fa40fb8bc2807300045b5810700a209bca158401087a08d4020804f02ca00e432c84d30d423e8201cc38504de05841ca8633044a3b4418082a706ce592c17f8d831e2200e412082610ede1dc43e8872721b20324777877b19e90106028800104de50ac5b58107046a10f403685e7070a10041f8860103fe289c0208225144e046c0838235087a10041b682670cea10742478c410a22257a133c36d06a2036c0838235087a317c33f87830d3a234c20f8511064a3fa416b8193241a16f413340418602058432c8ce902463b5c7328f5d011e063c0c280411b1a3a5c0fd936a8237041c11a843d0802046c112c323279e51846aa895e8237046c33a841d0c9e0b14323411bac960db406d8107046a10f42f38301080205843c1869d11a6107c28881f1045602041928fe905ae064c5718f5b1b123b548f88e930082089206dd64d063901b60008b6b020e0144137942b070a100408d82bd144e1c341b78e01046a01b4027942905fe0a1c16880bf03260614aac406d9c020b74137836f07e218044e6942b070a2dac200816117824ef417595e10cfe05e41528d3d05a21b140c9818f030a086c2de85db0a7a01b45e895f30fbd01b67998f711ed63a4c77b83a11c5e036c194806d098a226a0c4c65903110a1e2ca88d90bb6348c7bc426790120b9441886b0846b2df4ae68263021e10a40bbd4730a5d05961708335184d046e000826f0e1a0dbc70092c3064619549e78ba081af115c06084eb23be16ea000c0010e16035a019c04f2b9a00ca06bc40101ae074c027811b04e624c4a8c84d32b9a1a843008c9d12da248496688c48237014406b81d3009e00046108c5f2b9a00cc6108c5f107e1f84407804f2b9a046c129955b18b230c40b29479189505962c887e88237317c1ce8107041210a46e840d780a2100404a80d704e60e7408d838503b6013c17e95cd25721a842698c9d1b1e3c7476c8857060e3f949598af081af059402880d716fa00046108c5f10ae3f940bb8be718ee49bc639417787822ee4a138bbc82cb035c5be80510002308462f8165009e00ca0b2c05101ae0004610816503fe25749fd892a82cb317c5be817702ca38ac5cb417797aa28f460a88ff172905962b3857f188e0afc5df40d782ee035c02786df09a6573442b8fe5256605920ffc9eb0c01035e02880011842035c1298308821f57342bf826281af05dc32c80510002308421e80d708020e741c28123046a016c0c7810f0bd63d74232966a82ef01440008c2103fe1b7c027883f0fc2203cae682e102ee094c81741778dbe0e740838dd10411035e02880011842158c2c88177009e0b843d580d684c70fcc1fa8b7683ff01440bb828704ce098c0ff433da5f61802184d02f067a25e2131c38704c507fe1298051000207fca318308867b40bc1e082e084cf05dc0288001050e1b7c1ce81070236098c41f87e1046a099c184857f085214b428c9417057e2eba184c2670dbe1bf43d68a2f0dfa1eb437890e3057e2f3c1e090f91836069c52142bf8de2438c43985bd0cfe53a46ac8d0684cf1b7c37e87ad2b9a15fc1e08a2e846b10f42008e2b2b9a0b847ad417780a200042c9856302ee094c0ffce2b05c240ba0bbc0510002164c2c885630dbe0e74083811b04c638ac17081fe82470b6c19e82d6821f2df45bf810f0245059602784d324062f0a06bcc31180655846254033846a31d2000c03304e6099c1298165057e573406b800102ee0af66ee87a3004218020bbcc5f14a220fc5cb880f2876308c5ce8c1b17b60c0c52140018066099c06b82fd057e57340b28273080210f40bb82bd0002236215ecf5b057a3c5a0bbc1650b2a00060b2803304a609cc15f95cd01ae317c41f880f061210040008601073605da184cc5f061236c463a430985c249ac9538c7880030afc0b2803304e6317c41f880f012a10f406b95cd0e1a094c2008655273e112c01b895f07363144aa791df0412000419a8a57254e297a06bc70d0066099c19f82bf2b9a059438680330802014406b82bf02ca00cc1398c5f107e203c04a843d0e1a2b2cae6826704a6100402894ff25f6259c30080290926123c0e48b9706120b84935895f1b0629740ca8e5e857f1c340198267009e0afc19fcbc129fd0afe386804f006605942008051057e3b2c06bc09504e610f4565826729fe4bec4b38601091e0c244af9017059a1b34339803b01ae) (q (ReplayFast.packedGroup 6 0x1004012841f09ca126434f85250c0a17ec2b08fbb03d645940b340518706014208fc1bb092616e2087c0c32911021e05890b10431002603a8073080225b4ae6800880d301cc200896d118a24844b995cd24e901460008287010e1c340288001021e01a470086671a7901a6000870d00320144043810f0a9a57340128401023e108420c864700d2317c154833f1f0501a60958a952a76068c0348f8283cf03744b7411f80560bf42a684012bae403cae682a9065a047c0b182bd19dd047e46c85951eb60ca478b410f823e19d469e841d0c8d021e38680510802000432a8657021e079c08f854d05c2098c2108d770836106462f82a90d8a12f4043833506320cfea798cef2c5e2bc463c92f117850cd61668a752161098e38682e1000200ac0f38051023e0bf42a6810f0cae195420095d705520cb467784290d8a12dc20e8f5512be098c31a82c71ddd0cb67af8f1d065310a415f42e180021c340f38051023e153408786570caa10041708419087a04ac8fb86c52a760b340d1831900d301a4639868b18e901a6a798069240e202a18ccf691eee118468042e18a9a575c62f82a905c20c26b1782638f5631e208fc02900564ef4a7f86770926047a0f3c65503cd047e17b80af017e024408f410f8cae1954ae68b7f16fa013c33a841b2bae043c52c8262860b183c31b92650c410afe61889c917b50ade6158c28854b09bc522413d83de03740488319015e1a8a08fc40306ca581c0f540518002047c1528051027a180420c82bf056e1afc25b42b7883232fc25b405180020144143c601027b5994a8140518002047c152802b0832575c028828700565664700854d2b9a00acacc841909d2100400c81651eae3c4409e844b26b61aa48c9809106823d646c18f2d09460c1456d4287abc253fc0f3c26f2cb22e92028c001023e1064aeb82a5080201442a686a12b9a112c09ec1e7050d014608f8419027a00040289659023e0a9408b4051856e000408f84192bae00ac94b84e90b3a229c028874b229e0e6c69d42b7823e18fc32c42a580ea1074300411f8cfe1004000811f054a1c3435c86bf097a2c4425b806f084235dc30082b72c0a153462f95cd06123dec6ab8096861319fc2a6856306110aa65f38bbf15de0aa461343259d2e104479b43159082299c96e88110a450c26ae68c5f0066082418485270dae21ca184c6df247d0ade0158029056e09bc68d84cf24990afe03e907912fd06b60d68db4854b000403a86010056029c08f870d1c0212242a6841b2bae1004ae682a51a5e317c10480330d720af62148f5c854b000408f80750c0212242a6841b2bae573438684010b3a276c7ad8f6308b21ae435f8f7483cf16cc2dc84eb0bc502c605780b10d4d047e0f384010002047c697965914ea0e1438694ff0a9a57341528d6d057a0afa152c001023e59640f383850e1a53fc2a695cd080259641c294ff0a9a049469786b9057e10f4ab1906720d61b0493f823b05b2065c1a582a50d321cca15fd5d702ca3d72115cd6d045508ee06e819503dd07fe20f833c823f047c13783850e1a380488e8ba4823f000411d8401023e07fc8398019087a0dac802803a83ff41cc35d865713b610f407290b1016207fa08fc11f057d0b961a0837a857f000411d90730a1a00ec1dc843c823f000411d907303ce276c28682bf059a42c41ce80a9015e4a1408f83850c020bdc5dd841e857f10040728731087a410ca9b95cd04e6076c027423b8002540c300823b04de47dc2ce42bb94ce2e7211dc2bb0e1a00a401580010b3a166c09595d7057e2384a9d856126b6084c048823b03dd0aee38681e70cfe578434c82ba857f044c0ab886503dd0aee000854d2b9a1954200859d0b36006409591f70c96227c01b85610b7a0afc09d8a05132e272c50082df213d086610c834b19d908663538cf10d45079e000821914ea049403a8601083613940f3822b0a1e42bc02d81a083cf000403a86010836575c2ca85630002086453a8253024a596469780750c02106caeb84e508020aec0f3895f057f491485781ee83cf03740ca818d03ce4efc2b042bd8d760b344af42bb96fa5734131826788521b949a441038206347a115c0e5059a00ea10cc00100ea180411582190836575c27284010ad607fe0ff850d0a1e1aec074836a84c319cc17e41ff81ca00ec8a781fe8457000403a86010836575c2cb800100ea180420d95d7005235820e7cc1d2c5506be02d8233033d03be2b38c2680a32b7ca7a82d8807700ec0288f9508be3e2a06bc35b08fd00061c1800080a3119422d8fa6808303bc1bd40398926107a000c051000209bc5b5942b020e00e4663847d001a4c344518dcb01b61804210841b08320b747ed822b0cea115c06b867f09be02c406084eb144e023c6898323235e0d44167826102ee06bc2b193d9043a10040c7853f039e1b842bf8ad100822b545d541af82ee10040c781cf0a5e1f8c3ee87e50e3e3f94427923915a24c140d741cf84ce073c1968e110b46305c2218c0684cf35742e38b9084c316541b8422b84de372c06d838513ba0aea06bc0d70ce905deae68263021e05da112c8690e0d07fe1678736831f33f47b284611ee504be06d82ff015e02fc061808f292101b66808f5f08ce3dda01cc40100da1c2c0ff804f2b9a00e408dc4d30d4219647c1403980a2) (ReplayFast.packedGroup 6 0x69c47542a1879e49a214ac2ef03f10a1e6378c3884e701cc03780a9016a22da137c0012315098e2c785368483283c551807b14d508d61de8bc28457000468842239a4200bc6d0421f84ea18bc25980b88433146c981420995d201ec5fb41ff98d6088452b41e7954a2ad455785651555079618784bc83c7215c7f2877683b72f848e981ea83a71b7c8b84009801231d201cc039005906d601b82c31ad1063e17780da83132bcc3d58aee82f74bec30081758836045a0b9c6b9277905be1f5908e82db05e433b416b804a10ec03e416797c2261c2da415b8cee01ccae7802c82af055c6d74001870200020abc6e70dd20f444f441458c1e18e20a1c4570162137c464413d89d6115a09dc487002504de342950e82471abc089c4ef0cd9040e0818fde821b19fc9de410385ba0072069cac52c2d033610f822314a5021e633868b22a221a2036c6df2c5d01a689e853280af38f466a845d1c81014606689808067259c228800b805653fa004cbe705be2bba003c875097d0006028870b07060004028800b0c024bac05480090a9a001c85880650d421004ae684d3111a38d40b78d00801700ac00380090d4200042a6840100a2179cae684d3031212941398d2f073a002c02b84010a9a573401582fd021a327410480330b0216647be405784e63b641ce8d2f039a34246ed8a4d058a34040f181e51dfa399c74c81f302f61db2019c54d2b9a100464e802b05fa082408685811efa00cc74c8b85206a181c20c806c806705ac0bd8e351a0245947dd811303d500260038051000201a40049659024a29d4117805703a604f2004c001000e4bec30080870066124c13789d1073609cc034838508aa19640ff80091ada2afc0f38cf31fea0b62053cf111da20c1c6c14087873a041c00091f7070e01a400392fb0c020e1420080870c5e076c3ac8599199e108420d867508ae376c26f81770e61021e00383850016001c32c406980024bec0288137006629d41ce800100a204dc00392fb0c020e1c1c2800b0cb218bca8c8419198a36ec2fd83de80670e6c137838706ca2744a9d8091015a100a005c123114e37c48584009810e001e1c1840100a200cc0008069000e59640928a75045e07bc0f4927f032e0b2406e81d30a9a5734192400780d20004003860125f602dc05a854d0d4a0022003c3870066056c03480a7073a034c3ab87590b32001c00582c9229e050a069c0a7073a09cc5b5806900a200cc00086470c960d2c01b80d3007a5a94a6785b30275034e1ce864b006e040c32340a7804a0e1c019815b00d20e14028800102560e6c05384490eb216644538007252e0a5429281430482034a053c93100d2191c325834b014e00046a09285070a0e6c858812b250a0b6c17282a51a3d029e03486470c960d2c1cd8001025600941c38033070a014434e8525014d050e2008736814f056c3ac8599000e034c6ed90b101d23fd45dd803a800f10040038f7a80d300cc00080510ca6015c0538601015202d405b966711b642c422785990876039428892fb10021534352806880af049453a822f00ad029e1c38401006600040ad80a70832190c31f95d70eb216641d0964508021534ae68bc5187a2f1a053c3870066056c01286530802014400080a716d60e7416682c1028a040c2a69285028622ec3ac8599074236e20a1c09103de1824305822a827700042a695cd073a094c5b5838702b600942008051080607a4a9d860b117632a409d875913be278450093e913e5040e33f838702b6009434e869f13a214943c381ef02ea49140488007028602b420d8d6d080616cc2b185bd255a265c503835b0661029e1c3803302b6194c200800102561d642cc80a70c9e0b1c081854d2b9a3d8c67d817308c2117450289bd08ee281a081d3bd087a059c20f84b109b253ac8ac849329f5029e0198001025616643ac838702b6100432083a1014e153494295cd138a42c40b940a78c820e6c000812b004a194c1c38385006618cc028869d0d3e149405395b70926031420f8bbb087a273417b40a78cc210041c3815b025616643ac83a10736041c0128385014e27442448b111bb617fc0698007136e3de2053c4010b321d6462f843d083e08d40538ef71e2e3d8c7ad8e2f1daa11640b284e3106e49241e1403387060144000813704320004028813700660e14081860104c602a48589063252e35642a6800882070004028813700660e1c0b1844b14664e7c1a5890f02ae0ee40814157804a274424486051621040e519844b2552181468f81030bf61cfc6ed81e702da158209bc8db23ba1734300841d29d206d2019c051000208640ab80510ca6000495480330c024b8c6ac81070a9a25b449b888d12ba1604347403382ae0144329800125520e1c1c28401004a112c519864f132205142b18281073a041c5c28287277a29142a695cd0066158466c85bd0bf227145028a07140232a41504033a77a1534ae68401026e3eec8e481eb0552107c21084b50632063c37f95cd18be00cc10482bb26561e7c1d442a98836571c4af4287887a059c2fc94eb1a39059e200816682af194c02880010c7e098c0ab837f0b9a53a20abc157043304942c888e882af00941c392a92b6a08640ab85fb0ac1055e1c38fbb0226055c0f580bf007a022caa48dde84c70e14300806f00ca346437b4219887a))) (q (q (ReplayFast.packedGroup 6 0x15a61648001130a308442495eb24710b265d883c11c560b242b98554859319042b48aad0e16135c36f83c9280a013c46682c91a5619fc17a867685931b94164456980222bfc36f86fd0f5a0f2450a8b8915ed010e0d383da806b069c97640118c82186c2b4804f0d4e172c46d8643244a00d40e0801100851a9e1c18a6c8b971b9400094c70b964f1411f45cb8002531c02786e50c8248dc5448554855f0abc86845698c82013c24585692c2e16cc2b185bd13ae3f9a2b4c04f0dca19042e58001054236bc2b48a8b246e2dec979921a8b97013c3728641298e4f1411f92370b951a961e78a248d47275c84745f985e217e434746998dbe09747f745f99b6a0e4443341038206494c3d6867f0bf11a3e17881ab1b6a01bc2db467385e236d426283e886bb122c0d8835d0b72486c1098673097a02243a88179128519ce35f894316c500d601a904c8c87122c023415b82f2056a320c6430c820004336c3c12a990aee21482ba8c871904000832d04a626149c2902f0ac6108421682a1025214ea320caf9065a094c86b4635a31a09f21e1c6e5084e16149a4432d84e60cb41e1863500022a7a31ac273065a214c1e1c63507020f0a31ac3c300020cb41398a0a878709cc19683c30c430f2438b8b428b2f0b7433d43c387860cb400082730b2d17e6438920287870f24196827307861b745108b5909e61614a1c43c387860cb413985490bf21efa303c67f01190f0e196827307920f0c59a45978702282a258c5c7096113b63748dce865b13b4196458b8712034a196c58b065a165a2c5c32d0b16181c4ce858f11a2090c9684607865a0f249fd8b1c8b2f0f2438b8b1e865b162c1c0832c8aa32364715432d865a15441928e2a8aa31544196858b079e0f241ef8785242610fc2de8e2b14f21b74870880907d60fcc40c8b1907120a0414b863b162915462c58381065a154424d432d865a13b61c0858a89bf10b4296432d865a1b7441f880f2b660dd21ffce2b0ac60c640a881af0ab6216cafa85bd0ba60ffc38d432d8b160e24276858b0dba2024434832d118629bc65d85bd2426181a196c58b1c560f24276827309be165c14b85f9065a0fcc293833e8b2f13b426f858b07924b442f685971689181e2cb92868bf334fc3c244df9c56158c13984de89db162c30383c90bf213b2303c50b0e2517e6715856307724bec0a8885b2bea530c0d784e70b7a03141ffd0e105260ffa1cec593073917ae1f988fa8b170f3c2c545e58b3e40422c5c58b14da0e0c896804f0dba0cfc42b867f21d20f0454286770bc70b744f8458b8002162c11f85510fe1162e385858a8b2f15cc2d4458b8002135c3f886dd1012217441887d9009e15ae21383ee8aab0f241e08afc8aa74fb422c91568aa316142d4454d8c1e203c40d8bd724d505b605f834502d9149e33f96448a47234c33b450f88520b82276ce2b0afe2cfa271c0e90a21137e698853487974bec1e541df8b1a077a0a9c02902a5133e9718ce284df09bc8bc43e587c20f921d7cd4f075d131e3778728898b01c42db44a389462caa258c51b25b5128e5af844516750e96593842d166d0dae3429304865316145ad42e18afe2532139c329210a0dac00682730c5e0b8466b82e106520dac0bb800d1086230c31784210c561c4c2bf83a524720544423884f1b021ec4403852f020e06740cb8591043a44349a1445d843a0dc2022c24d011e038c022436b82ee0b84194836b01ce123422e44a199ae0572234ccd70a6510f646d89e486d70ca4170817706d6039c46143c38afe109421e436b85c205dc71584690c5d039e842865306d60a5ca1982d701ce0b92194c2e102ee0f0c194875b08b90ca619483c32c46368a24dc3c92a2911a618c84691d09126638885b288d316440a88cd1086d0fbe982817b2aad0ca619484691c5605dc2c5858507dd11a60bb832905c20f0c22a89a107e10ca624c870d09320f0c170817708aa11a41f686dd1b5e210438f83c906c6379c1948d9088d30f0c23482e089330f0c170817706fe1c2c247c3f1064b0f24192448d879e2292234d2fb08bb335c317445b8a6614e43e5859a86ff163c1bf4455a5a20d2a228c3ed089f0c646d744498afe267a21ec6dd1012211ca9a86fa87e30fb46d743c3878605dc9fd899e87df0f244d243ed8dd21b9c58343df9d0a38aa15bc57f056d0f0e317817705c254dc82183b91d960d1a1dfc1510b2206721dcc3191c550ea6385865c874b1c4c4a69286874355745b684ec873b585c29a85330836125a1bfd2130f0a579c1bdc4330a650de632e862a86e30684b3b819686d7194cac143618b1e0544aac434b9e2616340a08153025908ee0c9823a868f576cafa433f8dba1b94439433588423f2a196c573161d0ca62b984f5013e2d12192c5852b45071e2459253008e115c27580c1038d07e617881f8819320f4064431987922cba170c62b02ee0b843298a3085c318ac170865702ee29b2170c6e505c10bde3ea882a85c305dc36e8d3509ae1a14164c873081620d20a1c48b0286494a162c6850cd64aca0bdc473058905de0bd930d070218bc31682c9179605da164c0012bd505de1c0817b261a18bc316804f08420e0c1ce81071d9a19d433f8177211d0b1633f8674857b458c0f7417b870618bc1c0817b009d0aee2bf93b885534bec02742a587f2) (ReplayFast.packedGroup 6 0x21147f28847101a1cfc386836f07da00f412982650e861f2c29c84210c46183c09c8f5308161c1a063c3c9164d015e285803e807b00f402b861b2075015e1c0803d118600f40b9848d0c36015c0be80c70cb64d0c3898e8508521b9491c8b0d108e319440687b10d26494c15d8fdd29321b643118397272505f63c2865b0896279202bc03d00ae4a1c2878712818f00f4055405782c200f424686df05ee11149439343064a141437486fb0b863f9c42392ad0cfe20841f58339089a31943088c6923f21a3421085390a66061c0c8819307660e2c4f2829b02fa20ec20f851d09022f241c4839f03aa0edc2ed81fb00ae086c7a680c70189141630d84cba32e2792222c03f250e4d0c2e1858885ef186c01e865a82e700f430d865e815700fc9a184450e2500f6055870b0c361964055803d000204343ed817305ee13264cf83c38afe4b8217bc75b0b1a0ccc4f24173800204343ad861b133a13d42138173065a142c23b899f06ea32dc2c6815d00d20e248c694c90e22156450e89290ba617ba0b9c001133a109c27a861b04a609943128811101a213441886af0cfe48e42858d790ac6267c1ba8d330b0619d2086c2970b222c641c4885b10fa090a055c00105ee3a14055849b0e8e267a055c3890e1a0434055836f05820c74000861b1b8650a40b989e48517307caf78c16821b00f4055870d0c3600046e1836f05ee3a14145810d06390a2e1c5838d07120a2c3628d1a821b2c641f589e501ea0434847428b80020b041668b19071a0a2a17bc0ab007a000417b875b09361614386865506de26a491c860f0dce213440e83c3064645941688281099218e41ba867f089b4ef44f243c380021d6c1d3c2532b120dd43a189e485ef3724968842f0caa24444f240ab8156048e00083de82433a1422640ab824200f40009067093626742c284270156000401e853d0c3619643ed8633084e162427985850dca48e42e08477258e211c3dc82f6824300f4000832d04ca0b04166812307122c641c68121051704cc3a5837082470cb4129849b07862672090c1510b1e067c145888a807b154426585a90c360484282803d024200044d08551099616a43ed812306a248e4830884d06ea1c7c3968228824700044cf924d04a62e9a090c5510e16000401e89a10b5215442659239109a1c7c423875b0116186c32c87db052e048c1ba96450cfe1a7c34e86af0a4a13bc1d381208aa300f453285a9099600043ad849b0aa2267c21486f50caa0dbc1f689a9249a1bec30782532c811bd6000861b0cb21f6c14b86f5265a19fc42396450df61e441ba45518b360ccc386836f249a099432244cb807a00044ce8001007a109c4d084cb0157195405589a88997000401e84271342186c32c87db052e13d437284770546149c1ba403d8aa216a430d88751102141430d85510b5221d40b580010632220443b808b0cb20a5c91c83fd108e1fa44068887249a2ed401e84cb03c9221e00082531107385c1ba488190ea1c34362825e90ef0b3c166924c87fb02fc1fe814d03b60eca43ac08b2c46049c53892732b42089c15e836f014a4c5416088670b6e052490483b28aa316a4421855090cb10a421394cc90870004b1183b88aa3154441ec6550e1920de14b8389106a29c40938535031a06541d9906913ca41f4a8889bf020120d6093814d11260eca042c1270109154630d86590e1615442d4861b0cb21c2c09387b70feb000419283ed06ea2c3421095108f6f1ae433a8a550a711dc697d88d32c8916a600087b713421dc432a82970fb616a491c8847109a211438f8fe5024619ae335837482471a0c091466b8dca591433f866b0e0916a64d085a913391ede00087b703330c640cc47e9ac8a1a7c34e830f018a22fc04480f08fa3000419682530fa11f7e1fe814d0766474c0cf47d5927e27923e8c31927091ede3b88655052e1e0c386859306661e1c0398075016a02dc8da94708f0f164c19987868f3f030c1a694708f0f0e2c65c478380021cfc2c9832d04a61dee2998777884240ba3b8c61b0cb21c2c000848e8edf14cc0c985388edb0e340168761885e4ef42448bb28e9b0e34016474b894e474a3a1cdb5085e122418b84be8e7f0c94251c32d089b094c9c2433f87922d7c5a48dcd16750b2659d8b370d0a0cfa04dc3ed0e4e1bec4278807109a1c7c42387b10dbe026c1648415163e2c9c28b860f27110b262518b1d089a0b22394c8db2ca2031219fc83508160cfa1d2c001065a094c392902f0c1e0f241d247278792351213fcb11091201d4045924d0c0209fa375c42f091212da114d2fb00022c4424286ff04521baa37fc08b1e6a49ca090c33325ca49cc090864510ce1bde177840e8dd7149445f86bb85d64c521d3c4c1074e07ba08fc11f035904f609e86748d6b022c17c840f249a49cc0f582eb05de52a407e837d2b1612f2354c97110cd1a9e0c9819524e5172e32085ca85230a4413e46a5ac060eba31bc3330c89044e34192551552044c4344459a472213438f881d108e2034372860f26fe4fb434284590c6d19060db811903d11786a338402807b00f406c94cf1621172e9de867705ea00b22b4c5e121ea58fa164c4a3135a2c7204dcb411666026c59140838916585a008c3c100220b241c18001130a1b942b480830bbe3f4c6d740838d4a0f3c041912d2559)) (q (ReplayFast.packedGroup 6 0x4634835812708721d5c1c492890c9e1264172834109d603842674193807a186c8bc4187847640aa01ec381007905aea14864a82470184a1640c98572032206ac2812b2d026e8b4806101d2130202bc1510ab657d4af384470e3500f601e805711861d6c04d81570246026c02b89a90e161f6c06a899f0afe296206ac6e702ba1084342845926fe0354405845f102e155a091c09b00ae1d6c461803d0246055e14b87688247015c24d8585135242244238123265a267a091c0571352126c2c29089108e2034506899d109a1c7c373860f0eb6230c0ab808b02d61f6c1b7924d04a65624091862282d713ec93594490d6d055e02b89a90936230c01e811102ae1f6c1b78d1500ae1d6c4d4849b0b0a4224423880d141a267437383a682af1614844884f100e13ec11085f6818f0a3c13282d28137015c01e88c301360a5c06388a682470dd421087430d51031e02b803d1342230c04d829702461f6c12992390dca213442295890e3e3f94335409b81361c2c02b89a11352183c3ed9089108e2134406881d0e3e154c9bf409b80ae230c01e809b018e0a5c386812391860dbcb3982d317360dd2063c05702ae026e1e4857680af00f430d8057013612340638151024616440ad87130afe10a47cd843b089615720adc7690532222a091c09b2686031c2c281230e8e1c4a091d343091a484c2de838b0b1234ac01f40c7818e1c2c04d848d00ae00f494386e9268615bc2e186fb1fce211c33f880d02461c4c222844d18ca4ce421095110712191c33381d52052176c56941238dd21bec42287e72b0a4552063c09b250e1ba42468057007a1c342b986fb108e1ec406381c30b2603ce199939705322b22063c5730dd200fc27680f30e26094cb11832c8137015c01e861b052e026c0638dc30ed1031e01e8057052e026c1b782d304a659cc38583252472211c40688828137015c14b803d01364e7c58c83890c920d344f280b30809026e38688430e1a015c0cc809b007a164c1998b5081371e0c3e84099852e0e34538812700fa20dc16b407d915e219a02bc09b0e16186c03e8099091a132c063906702b6015c38940c7813601f42c881530132186c24684cb007a1154389857f08523e6c15883468133026c385809b00fa05442c881af007a186c04c9067045e4bac14494c30baa031414981730aba2c64129843f12ce44cc8c385430cfa41e406386e7060a0adc0c340c7818e142c59c4099813601f422a83fe80fb026c38583ed013601f4091928701be588c2b987130df610a404c4123813601f4975822f039a058401e8301054e588c18c816b011649cc0f581192472211c426880d103a1c7c0918253249a05cc0c981fb0d4e365415887111a3607942808457036629320fdc2a725d607340b08f9b04460ac4161871107fa07920b5c09b00fa588c18c83ed10ca48e4423880d26fe031c20a8b3881570a4c1b382d880fb0fb404d803d00fa4a1c2b986fb108e1ec405580df088605ac0e1c71308520a0a0b5c5930666177206fc3c9079e29f2055c32d04a6061a03ec3ed0136058401e83010c360a9c055849f01be01bc03a816b00fa12f42c9842109de235c2b98da10df603249c340df81560fb406f844e832718742148b390aa654f2091c12308521892091d26b167103c6283808906da03c206fc787013502ae1d2832d04a6026c2c9877a8137026c06f906702464d0c0558713011615ec0c99239108e296c40687b10db210a4311949904a6041c052419381be026c83381230156123430d84cb02b71ad420780f502b505be98a814505260d1458c414587120dbc9268265262a0bfc1c6844d0d7e346a091c09b01be419c09140df8136037c9a1814525a21c4c2bd84290dca48e4aef884718ca20343d882bb1fba14bc36c862304a60e5c0ad83eb0d464e4a0adcb190716313a0a2c48d0c36132c19640df8136037c0118021004a4d843c283de824312ec46840df871200f404d8121028a1c341b7815101be33a416d82d3063a50a4226867f02f2056c1d581d5076e242410d415b841a0654a6140df82421c34129955b06ea037c34b93bd0f91037e04d815125a2048438681450faa113433f80df032e00dc0b78b1881bf026c226867f0c36474c58c89e503aa0a042448db5062e064c11c856902b6037a0c9c61b041a48ac0ad843f097613bc91c884d108a1f1c40e8fe508da18ec214828a82e70a4c413415ba26648aa0a2c09b25a23a12090c09b25a204841964139a4261e14273858f06c24eac1068b19006e50b204dc61b07da04e40118073004201bc0a28a711b861c9c04d86fb1a364c54426833f09de0d449234145828a04e430d8dc2828b04e41928911094504e609c9343250e15bc1f8409b8792026a09cc45102e61fd40b9870d06de0214093803d027249cc98a822705d62d8c65a413982e61c3404281270c3604e429c91fb231a53240ad41398c3604e41c4819282730fb419286fb108a3f94426881d06de00f430d82d305020a3c29c94c90e2219d433f814502721c0a0c9c2650a7253243888365062e19ea0c3c6fb108e203493580f3018d05ce01e83250e1a0dbc91c8847101a05cc1ba8e172672094c210876f05b505ce39f870d06de00f40b992250916486c32181c3037a2bec8d08cb482e71cfc386836f007a05cc169828f0ed905ce2ed83252472) (ReplayFast.packedGroup 6 0x1da20e1c00115ca070c15fc2970caa086c1c4864918622f6c7e282bf0cfe271a168c2d308520b4216bc3891f890b4e02282d1000200f4169421b852e086a169c8d90dbe064c42e8b610f762d2a168c045007a308c60888d90dbe078a164d07909122792161cc43103a206c436883305890aee3428904829b053468742b78aca078a158c5171fed0a662148c328527170c61290fc851f40a43aa84be850315b40f1413da98657d44b3813c822f122c08b41e38dde170c9928976839307241f9838917d9072663d86ed13621c1c63185bd266d064e36f8a67072e0c520c4c84110ae1c7c7f282c482eb027c0a6d4f9017904be2bc85170b8641fa042cb6127ee2cf203ec0b105c9011603e870b00fa1e1c01e807d010a01142c986df0a66108442e88092c5e1eac3ec8831180231ec1f78c78818f00ac4f240458b26186c0869623018e162c2998421008a40bc1298322818f186c2c98297021a1b7c1a8836706da2104299806910221c7c210864b0c9e473c33f93390fbe1ac43b88c7c810b00f403e80010b2602142998421031102162c9838913ca05d4299407d839201f406392d1010a000401e81d50712348c36f814c818f4b443b089e480fb072403e80c7010a00f40f192d1007a0e2436f800110ae3f9441f9057020e02640c9849700560e64129812e84873f344c78c70842f094406d41e393ca4b441c489eb03250726063807d032a0a5c386836f0caa2d443258dc1134d05360e485a506c650dc52f8c4b18c205345f5407d851e01f20e4ca5d18da31245f48c5d029b08842b6851b034e085a03ec0c70e1a01f401e814d0a721b7c2108308829b031c386807d0486021401e814d0a71064e36f81c90dbe215c3f785ed0501053630d94c9231a00b438880470cea27ac33f8d230dbe078a03ec36f052e19541c6807d05a5031e0638085000200f40a692d10532064c08383890dbe215c7f2883f20ae0a4c1cc809885371d843e542938dbe215c1498fe504ba026214cc0c7010a0752141c25d254e202c87482df13e1084e90d9253003a489457d8213003d0536055870d0caa0534ad08b5085032fdc5fe8bcd147644545fd419587161e1422587ca83131eac30d82810311031e042803d00021c340c9814d031a031c141414d8002186c14b80ab0caa2d44325802b071240a413e96150299064e386803d0002064c0ca42438716163c1318153068d031e36f88411022063493580c7084e2b6a0e4c29b18d9065629c84210319053669185db00021b7c42b8fe5052e0e340b082a7073e0b5c169805b06a226ac324864b09d20e2406281c9052602640a6825d0d323834762916f1cb1064e14b86550002186c8bc82d30d8219220c6c6df038658bc57840c784ba18749998b2c8157163c121409996c22d2c19b8b1a810b064c042812724e6089c04595a110ea1c341b79315018e16dc32286a70156133c17f8b6326390216042812704a61ddc29c40858326049c833803d0c3602142ed8d2301321c341b7831d031a05cc16d902b032a07a414c836f17a50a665f08e86831b0dbc18e812720ce1edc0c6925b05d21b1429c86b9074236a20c6c1270a6a50a441a82d12412063204cd067107a0262042c193010a049c833861b0a6a14e48fd94c9231a0e2415882b702e6059c14c870d06de0c7424c87112852007c33a42b78a724634a64865906de0c743db849920f60bfa158d65b0e190a6e62e8c01189213cc1974299831a0b5a149cae915d6570c56c4193824e064c147d5a113c906360c683b28517486c245813c83871b7c6db962f16dd064e01e86df0386064c09390670a6a158c5768ae915262b6a0e1c0010c36049c31a8538832700f40c981c28507109c60041938002049c36f8539084258bc6db819316dd070e00081270dbe14e42108db716ea0d6c7e69248830f3f347f0403d8702061c01e88c2830f00f40c380010eb500f60c3803d0702123201ec61b007a061c011800104fa0a0c14588d50afe2354997861b004609f4037807325d60cb472a92fb1afe35a42c888d70dd210a40e1428b85160434968428b80de164c000932f00e64bac1968e551afe35a42b988d6850700041ef8187051e02cc46d8d7d108e0a2c2b78282851f0f2446f428b91b602cc37d86e905070d8446b42819b6e0d8a111c25d044509be24282fa84471b7c3cc41878702061c264803d0792061c1e889890446230c36f826f02ba10843d5962f06ea26a44f2829707122b2c225864f0fb619fcaa1426f830e2684715423b8e161f6a111c1870fe6126a101c11f13c9061e1c0803d0406061c30d81fb27f61c4a101c61b007a061c0fd8203021a1c2c71583c90afe0b22101c1870c3600f41ef81fb83f60e2c69541fba0ce09bc19641878702061a0ccc67f0d0659141b14187830e06620e1c6fb108e2034586937706c5061e0c392870ae6061c94386e90385061e101870b03f6080c0c386df0caa25640794203830e1e1c192803d0dbe21046d7871f0dd222141e482031fc22b020c3c381030d086e32a9672830f0ee41c08187007a186c0d7832d0b2618d429941af845e049c6818700830f0e040c381af03f70fb419281c390921bea0d7c03d0c3645e401e832d088a064e0938655052e0b5c11d8534830f00f430d848f064a1cfc0c9818713664a1a0c3c297071a20d40c382d12a22))))) (q (q (q (ReplayFast.packedGroup 6 0xd448ba4067808a1c3401e82d715062b3412c83550dbe028c03380170e4a3fbc30782dd242e2dba033c25906aa1b7c58d83f300ce0d8c6be87251fde21a447d42d78712011401e82d7061654346324315866e2a6a185c03d008a55cc17fc6df1afa1bf439288690f5a0bfa16bc3c514d5028e5668b610dbe28a4aad885d0e4a0d8c3fb86d90c1e2dbcaf092170d2611cc16e931901460b5a184ca5f022a30c2182cc2d022a297217fc3c515360bee2f589f085ef2b9408a8a1285cb011446142d7965a494c5ab409d88ee02748f342d1a4ba103460c42b9885a044a157c6ed0d0a153441986b1056a0aba159d2dd0db22252155c38b111503561f580d4800f001c286406b80d60acc1858ce480d70ad415582b919d5011600080450eb601aa14cc38910c508360d38b5683bb08341cc825306460c7403b82dd03ba47fc1ec420d8f2a1e6c874876507b2077416e8b0282ab0554106856084070504ad04159906221a4162406b807a0004022806b0406021c0ac870b053200f4000804503e21b7ca084299807a00040228ba30dbe10a414c8ac70396044c2c089ae8533477491b84732156267210cc6ef0b8e0232101c06b0e1601ac0ac815d08420114000858d007a2e8c101812d0c1e4dfc4058fe5102e52d48ab85bd0e55080e01e8001008a2e8c0ac806b0b1a1b7c14b89e50666112c327899d0cfe051a0acc389007a011403581590002095410180010431080e0008255025a1bcc1018ac70b8e1c2c36f8ba30d0a0232101c0010e1604b436f8ba304060aec27a899c82b3011401e800104aa01ac0ac821983e21c2c37786df17461a0c726808d08e616f42e385b3158d056601e8001008a0954377829700d61b7c0ac8ac7107e171c28d94cb0fd602341f5867f0766153c3274203a43616f4221847882cf122483c4159852e056405f85d102ce19e42da4159852e05641d98b31080a48244698abf0f3d01ae01e804500d6080c000812d0002064c0434203871200f4000804500d604b437688610dbe080c0f8868b053202347268cc9158d080e3868045000200f4035812d0bda267410c886104062b1c14cc5c10dda1b7c404962f21c6200c210944b051b103491d4203a436489410185d8843300f4000804500d604b42cd821884ab2d2c1e389ee84331b7c90a962e84070d74101412d94060f1c5b7406b80d60b4c386406b871201ac01e8001008a04b20f8d44d06c504b636f883f10ae203c3f08fe501320f1c4fd943f13c101ae022806b0b3619541c582970a660e349f3802c823f265c1e38acc810f4f6c4f0406b8002011401e857500d6021c45c8b3c810f0f1c45c89e080d70004022803d1746166c1c582970dbe14cc29a838d025a18dc3228243083244144824045808a00f40358087023e395449285ed12d1047e0358045007a021c01280210046047c0b9c59126c257d208fc969127a0b0c4b94087821a24f41c489210dbe236c97589470d922282035c045007a01ac4b48087004a008401193610f0a095449b4087927a322c379821880d70a5c05a80b300d659a432a8297004a4e5a035c297016a02ccb34893d12e6254c36f84fb065e322a022c3890089015e117808b16223b942d881ea808b021c385811f00d6011401e800108521b7cb17811316dd0116043861b0cb2011401e8c2d18662f6c1f986ed0d0a0b0c94a83ad1822094c277859102e633a4040805680d7021c385803d008a021c08f806b021a00040f88b4b0ace22e20f8c03d008a021c08f806b038710a4089c6df205e20fc1cb880f0fc23742035c297021a1b7c30d8c3317b630447e286ef00d6059408981c310e501ae60886ef00d630c40ccc28d24a901ae60886ef12660c0433096450cfe0eb438284f509fa13c4434886d17ea20343d2871f0fd2187c4f886b103e2184c1a9806a823f021c3858087000200f408f8b75159a2c6c1f9819916de1a1437682be83330004086829716961bbc0cc82be823f00f40228001023e0a64214818c853330b46198ae517b60fcc570411f807a021c022810d052e0b4414c811f17be2ba41ad825d2ada52942938c4a823f00f40228087021a0a6414b82d10bce0584172811f0a2e10a42b39205162e0b5c50942e58a2e2b64214856706b609749e99205039619fc3418bcd17c6494c5f5411f807a011404385170dde179c0b080010dbe186c21485671ae648140e582d715862bcc56d848b023e24a41dd95b7061d0b5e377851704ba4ddc4058813102a3f943f287b50f1e14ac1f9835b0e0e104c18885c90ed50a6614b82d100021b7c14c8c4d295a159c18a42d1986630445728bdb1f8a1bbc12e956d1862149c15fd2fd2a1d095621486df2c5e22e42bc8c6c8387149c618414595ce1eba043c087032605120b7c36f02dd064e214806c828b021c214803d0e1a0b44169800118da2dbc2bc8192810f011401e870d18460b4430d82d70386059412a836f05a630b417286ed010e1c1c618886f028a201c52185f3044211942fa425585ae000459e8ae5057e097461682e524d61bb439141c3807a011438682d105ae308c0008b3d0d560a9c0e1830105a630b430786ed0f5617b46188bf5028a290c11082e50e0e21a4438886f101a1e943da88070c46104c2fa825304aa1e4c58989f117b50b962de85c1266e306a0a2c36f0d760512169c2970caa) (q (ReplayFast.packedGroup 6 0x25aca96946f07122cb458d811707e64b3463241b5800a2da400c8a29054e2d2c2b685c302922dbc01985f318ca20143f5907f04261b4c014803e82931d4c32890852806336a019c6ef006504e65b184bc8067319c9a3857c80370024153801b006600640558b571452170409c896b2a5a27da09cc1490272230a0a4cb57169615b404c8b6f0277335c3a940ab878a002203fc153007704cc6094033800a212c004401b82da00241538854801305b400280ab00122da45418b75003228a41648b3d10b2075459640098dc602ac0b6800500122af455b8019141e006c555857910b22a8c1c48a6b0dc62a6c08b8abb05be215c58b8e95103e1b640d188cf0cdd006e0028ab702da2af4055801b08d2163c461401b800a2adc00c8aaf0b8600a455184350ea62ae400d801300fe3192014c56d152500260558009006600ec09d801902920b4c005c00b0dc6215c41f8fe520ae00a20a4c9db0b3a08da014c0290032195c4118b29005a094c3148419073248ac18295330611002e32b8823071a18a44f287110712002a09dc00900761b8c0b68ba3055e215c7f281c8807700240b6813b0cae00ec3a9803d852e336a01dc00902da04ec00c803d0b2a236411b86e30712195c5cc882300320a6c17e82b3036a0524159859511b2298c277803b0e224dba159cc4917be171462541b58b2a23642e18a6309de3f0c416907d21e606d41d9429b8cae084c5ee403d85ee00f2130c2612a8904ee3718c4d056e30ca019c009006611a42c782c902da2e8a019c00902da00cc2b682c9189900ce055800902761b8c0b680330cae00645aa882308b6108414d85c315d22fdc6078a488537006414d819589e64322019c6e30066313209dd5fd086a166c9b895110276116a019c24314c5002600280090ac615b42c381cf0a6a311c500819525a10026002816d18ee1b8c1598c27294e0b0c62382d318e600cc1c4800880670e2400282d31d5651ec019957b24550b0e37182b68013002463a86150d162242159c0050dc6529c155800503c6311a055c16d01562a0c5ba8b57000a2da415982c92a590ace0028b69003228a4110923b10060acc4b58808856700141648b68846f021c11b8111026a36fa158c65316a102ae0b6800501562af455b8ab10032283c46182b10442170437185f328de200c55187b105662aac08a8d52856710d45b38753155e026455c42b18af215b45558aaf027304e4842837e81571b8c0b682b101560acc2b185790ada0b0c32b8823059223641578153068e18a2164c65710462d543a642c398663134157837e85670acc38642b58dda4982159c65700321b8c40488030566293c62a8c3717f50ace37188091006195c00c85c116b630dc14dc9f71475034e5ec829a8157001462d80d30ada073c62380ab07123aaca3d887a81a700140b680d318ed026654687ed0131034e002880903c6200c62380d305a63aaa158c6e302da00145d18ac70b82529c00c81110562158c2c389db2bfa275411084f320d90ac600294a70032044456385c10dc627da14dcb67086a4dc414d8538855f194c0ab428d8dc6062212dc3c9134507ee00287bf03f6564a122c6532c0a2d420e1cb6914ae309c1e390671401067632986bc81cf194c07382970c960e34669416d8d561c32097d2df2825042637685c30f7604bc43787eb0e0e201461240d3851a21ea051c5670a2e2c5c377835b25ba210415880bb0856108c3c68109072e3f3c18882450e1e1cbc8cc9248813321bc3f58805052500a601489e480cf1b8c36440458dc21b8c59a40058702001201ecaed15d20b445724005808a00f44b08099007a0114172806701a62a0c36f861b0cbe2dd494c82af16de4a8c59680a3167a394421482b3107e225441885630ace1f8436c86b1169614b433f8151020e191c3248163000a0672069c0670e1600f4022861b0f52197c06981c32ba1034e1e2806705ca011436f80d3007e13d4213885d108211dc3ec871f01e70fbc63240d3808a00f405192d115720b0c92540a38b26056c07940998e16019e1c480d3008a028c03382e5007a1b7c04c906702da3194308955b0f56215c129842104b658e20b6c045007a028c06982e50132419c59e80670e1a05b4b1c952d0565026601e80a3013207766be886881a70e2406941db90e243f2069c045268600f40518a2904422a0c36f8b1b07e6034c632817daab60ad48ba40d3807a01149a180a303b62c6c51480670e1a034c59e803516ae0d7442c803e806b00d40d387f881a700f402293430146076c58d83f31452019c38682e50c36484c3c2858f02fa284427381dd06ba034a0eecb572756069c73241db96360fcc36f946b1695044e2e190e28147019c17280a303b60e240228c650c2200f436f81dd2496419cae881130572556c42b8421007e094c12dc81f1791077601e804526861b7c37785c3078a3e6454d41db8712028c02280670e1a0b9401e81dd20ce05b401f82b92ba105b6045825b166205b40ed425b96320e2c1c682c919661c44af041dd814601149a1870d05ca00f436f924b0dde0f1454d831507e621a43d283db13e2068c16e92171572183c41d85170a362aac558812723f62652051c389008a4d0c01e889700ce1b7c0ee8c650146556a0eec03d008a019c17f9343112e1b7c051c25b072e2a6c11083f303ba) (ReplayFast.packedGroup 6 0x145c06b809324721c844294093aa5e2ffa01ec0930016015c0028593010e03bc2b9803c81df0014043907125d200f6377800520e200f4a658c5b115a438a06ad593184d024e00287cf010e024c01d40998ada026202bc0ef00160024386822f24e60464045828f000a021cb1180d70f9e03c40b082a701aa1bbc14b83fd0c9e1dc433f80570df6213438f86af071613bc68d4057800a1bbc117927302321f3c8388c75007a2aa410c84ef18b6346c02b8cbd0056339a077c005010e044406b8e2b16d2295c61381150175035e60580ee81ab00143e7810b010e0e24002839f01ae564c28b80d481af309c5f3851701ad044600587870e19042e48f8c7281af110c34286ef24de0fcc434886b0f4a1fac40d960b07b2152c8b780ec812713ec2b686ef0b86131c824803c810f2594623403bab2a31aa005c009007609c4006800b04e6021c0408bf3133a0954887868509ea1abc82588330b7a171c40d8ac70afa580c0f8838b075d021e004803b04e2002c139800d01022fcc4ce825509ea021c5f9899d09ea05d40f8408797e60024138800d0102593c43183f30bf9002e386803b00120034138808117e6021c005924d06a21a1491187590b32024c3508faf088609548308374812708a430586fe810f00ec00480870eb20034049810b2472267c7288846812700340408bf30d0a09c447881c7084207e4049923904b64edc4cf4093822209544318da5158d021e0048271244502064d4812c807700143484009800a0024043809301ae16440a8808101560d24139828b2bfa054c1bc801900750206004870b0012035c04981510b220e8c0e481fb045e50b414480dd09c6020408041fb8392002404980d70b22021c196838b04fa043411b41c98012035c049810d0b22054c0ac80d7010e00140fd80cb123d06761e4939281af021c06b8717250d035e06b80870012024c0e48245063206741f84245856606ba0e4c0d70126021c00481c9065a09a41dc823b8b260dec65c41c981ae024c04380090772051e2c995fc81ab1ba42b986fb108a1f9c426881d0886537c342854b01aa18f206bc0050c42021a049c087000a1efc0498019010e1f6c04388c3000a1efc06b82af1352051c4ce86850dca0024151857f0942267a0a3c087028e48e44228fe5109a1c7c16240d78126021c00287bf0032021c06b899d134248e4426871f0fb600143df88c306d64c1439e89a881af024c04380050f7e006404387db000a1efc4d09239108a3f94426871f1186091416289a88127021c004823b010e024c0e4899d02221b74196825301ad07260a38e2b010d051e04380050f7e158cafe844881270f24ace40878126051c04380090392230c2c883a302a20d24117906723ea066c4b595d10a32041c42e87e529a90726049808700120724ae982bf035e00fc4b595d110ba1f9430c42bf810e00240e481470126006415f828710aa0acc4b58670857f00240e480872ba6051c04982b32ba2159c4b582bf23ea35944f242bf8a2e171c0e595471ff50ace09384352bd9072604388c28127051c04391db293607241a4908506ee0a1c42a8093051742145ae8630812700fc03d84f50516024c159428b812a35ea0e4c009010e051c46181c90b2205441bf807e8393021c00481472936476c3858377050e21540e484ef0516025401f807b0567320c92441c9850e0ddc0e4828baba619740f095d10ace1e5a0e4c03f10aa197427a8f48828f021c073c00510a1021e0a38087055e0724073423782a608da073c009028e021c073838b0b220e8c0a98159046e08bca1680dd29861754080c10103d508de44581510b2204cc1df802d0aba106431782cd0c5105661c5888b0b220564ae5942d045e04ca0acc02d2c0a10c4166862e81cf00240a38087174604b4073899d023f13d4250896b0575039e5d1812d023e028c4b586852a85028e2c695fc810f07240a380e7010e08dc59e8b7516de39440ac4087810e08dc004896b01460acc1178c4d1866159c28b8c7b08861bbc15f828b2a5e3012145c00b05161a842698eaf082210347a28f6912ea0e2488942bf989a30cc28b8ad125050ace6268c330ace145c58b8a60814725ac1468af1189230b4472896301450a6e2069660810f08dc12a811f1746021c09686850a2e16643ac8443053654bc4ce429b80163ebc03e835b1e81002ea3b9591001508de004870b028e06740048147046e0a662c98468846f09545d1811f025a1bbc34282bf07e60a620a3c009000a051c8388b690e160014a53810d18e6062463b403d800a00f20a3c0090e16051a0e4c70b0011051e0028147008a2da44ad895715de311c63b80a3184d051e002800920e22da45778c7706b6529c3c392a317fd04d63428146821716640858759026a0722109c9070e09072626986a11bdd00f61c4947a801300f400481c909360aac1ef41c98012001401e959502da287c00d848e836b0f2454041578cae208c61d414989164dba08bd239109e201c1e487fd24762d3a055c3cf14f500f63f980088017557425b4009801205b4638803d268602ac5b0800518d62184155800a815700146358651210a055c8c1403d801205b46389343188a001463586570592308c46c879680371d4c328803d0291002600d8009015605b45ba81b5159a00145b4801914520a9c46182ab0442))) (q (ReplayFast.packedGroup 6 0x16004800500be014c0598045052e50cc1c49173163101160048021004a008c9b08151001202dc05a80b301521d442b0403f8012014c002805f004a0ac401c80450012236c9758009071200fc1f684ff11ad0116004804500a60024039800500be517c00d800911b60024002805f00320e24247803e808b00240228053891a2582022c009004a014c02b829700ce00240028939129224ac02282b680af014c00492fb016e02a403a806f0a26015c46b88d505c21084212812080a70024012800500a60a5c02f80678ca64e5a02fc8e307922572029c00900a64becb2e805e80af015c4b4405f8012236c491848f00af25b449e8973029a254a029c00911b6001449c8949128202644aa403f924223d449e88a100ce251a01cc3810eb60022019c65d2c09002eae28aa31556015c5574009870200cc06a800b00a608bc0048591074650b40919169015a0402004c03301aa002c0048053000a020401c807f0222159c28b805f2a5e00fa02fc389045e022c0f5805f16ba021c65e802d0c0a2c04268877e80a7024c029800500660354005808101460394328800b01aa00cc04980050102028c01f80df01e103960a8859102b6045c31440df89ea035400582ab12d6044442e8905101210943ec8683106203ca051c1510b22028c3ea8c1281270354005803900fe044428b8567000a0204a97803f01be024c1c68133034245a403080e916ba1302049c00b006600e403f81110ace145ca97803f01ce026c07285c70c0a17ec25b90290125039e002800b010200e403f81110ace145ca978b5d007d03960ea810a81bf035401982330016001404080610c12182c5ae86c301c901fe002803301aa002c14c808080a700cc06a800b00a616440a8845500fd014e029870b0065014e00580e70222037c01c8005010203c432e86290842159c02940e7800a00cc06a800b01020024385865d0fa635d2063c69d0ced014e342851708861bcc9ba905d0be21f8c3ee85c909fa1f1c40e8fe50fce11bc076942728ba152a019c0531b46002c00480530e1a230c0198151018e42143a9865104d61e2c4458769006e039c4559241086e065caf0844b071209340aa816b1959039e06380530e1a2d743a940c78016014c461803302a2002415580c7010e18bc1c683890266304c077837100c200dc5988b18818f002c029803311860aac00480c702a22d741c481171156039c1b8916900c2442c0578b310646091c58c40338016014c3868039268603d4019811102121d4c32884210b861bbc0a28d4b20b90426005803901ea00cc06f811102124d0a019c0530e1a04ec005805301be03d49a18009006609acb24812c80734a1cae9403380a62d4c029800b0e1a4d0c07a80df0012047c0968627007e13cc1c6803918ca123cadf8032807300b407a9343199e00e420f810b264611cc823916b2ba504b601f82732ba6170c5ad88050f8a0cd4317411f81ea230c91184350a7204743e5874318ca00cc2de93232c5a3772019c68b00663f9cae941179156304a088c7132ba1042e0ce91f481eb4d0c192856d2ba5037e06f944681e306d442a40ef8712039e253818b053e32aa049c093111d035e29984330f95035600588c281971f4c01640ab8282586a049c97b08c2119c7c4408784d618ba040c0ab10a1014e00580050156002c073403d8496085a005c03d0e1600f40438019010e020401e800b00120014348959520ce0b4c0b7858501aa247c429908909e61094423884d109e1ec43e388070a5e11c4886810700a61172043c009007a11f4002803d0102002c34882d3123e56542c29089109e201c0a8894f022e266c99a4081807a020400c8081039a00f40058009000a31ac8388691038605bc2bc8bff09e6021c63a86170ef243246648c5a810f00f4002800b0d220e2c004816f17fe13cc0e681c30af20b4c1c4947b1d5637dc32685bd0d4a316a040c009007a11f40028c6b14ae2da4348800b01022ffc15580d5039e059408a8cc318a90206002803d0012002c34882d318e631ac1108b6925a203540e781150076316c1ae933718ea16f441c403b807648ea01ec009007a0204138808704e5020607a803d80121c34065800b012600f40408bf2807b00342c8822f007a331a040c0090e1a002c06b899d0126003408f808081971c34004800b01de042c138800d04e603c405189a90196267a085c0ef01eb002c38680050f7e24ec2c8810d0716247c44580d50d0a15fc1ab8fe681df002c38680090126003407880ef17e503c62c8838b046d03be06b800901260034005870d133a02041a5896b0269035e0048093001a002c38680a301de035c5f940ef8b22054c0ac40d792d60624040409380161c3400290710f9e1a44086818918e5021e5ae88f0807b50b416782cd058e0c7458c813d01e900ee8378d528017002c3858009001611f401e8005010e34e401d403d80161c2c004800b08fa00146239071000a0a04635400b801200f4138800d001609cc91184508017002c004870d007a024c14c88f1084231346198567245d017e117805e8127002401e800d01262d2c1468c488127002401e809312d6003406b81890ace30b206bc009007a23c4210809312d6003441f885710821f847f2871f26ea0b14616409380161c3414c803c80af1094917403d807a015c002808701aa) (q (ReplayFast.packedGroup 6 0x28dc0978b9d02520e0cae6835522ea40bc11084212bda2eda097c00500ae518a040c00500ae0c0453a955b0e4a2f14307808102a5039e1ac80570dbe039c097416182c202620c1c05f175d05a646991fc82cf1b7c817885d112a094c3f292f8814343cc16c829105b502660508098827f001426b41318dbe3fea07ec6150d1603f2084c00517260ed41de8b3300022a9a031c68106be018a07ec2df0211039605783412c6d036654885da810b3514042405d81f6061402e800102610276308808b249e13bc04e40cb885a0182038c1bb031100ce00294c700020a82011d227002d00861f980e4800f00640109315081e09c40118007121601c401f927301fa09ac68d829d01ea10c483c808b09a20364947864f006500860039273121603f401080710116032c07a843109a241e41f3921f2511032e00c800724e6242c07e802100e24934911862b027e18bc21891cf005a0bb4065413fa49a0cec003890b24e603f401081bb292d032e201877f015a030401f921f00022c440da86ff0c0a067a010c02125f603d437b802c804310c40b340079b46001c97d808b0c1608c498e82eb0a49001e04581c3044e08b46e58007197a12f49838431019607b409f826b04e203d40db81b902d24fe406193150032008209fc08b03da12f4207924d014a151417c8483064e29340db8d1a819700640e18183032208b40458dcb000e12f465e8431260e046407a840f1a360b9c09f8227249a1514270855f090611cc21a822f297a001426b823f0e9e050c27d916a800f073c0658005000d032e0e1822f0032244404580cb02320af2003c1c3045e006448881cf09de08b4113821d01160754207924d24460cec26d875d000e108411f94c72a3a17dc40187b1277216cc3a741d58116189c07a8f071001073e21881c98c5e071e13880ee8387006404c800104ea0be20b4c5e109a205a20dac51316210676aff949e83170ccc2d34189840248420bac2ed05ea12e20b9c4750bd105be36b887a82a70014617815300022ae20b5c2e9063d059637885c11fc5056e28d877282b31bc41fc887a82ab1704a12817b01190406378810082a7001411a40818102485a0a8c005141504ce371880880731cc4099803881430004050414d800a531a0a4ca37022a2e72018c03104ed05160028548828700140a0c555296e2d2a09ec475194104eea438a28826b04d409d8cdf08be338209dc46108c63aca09acea719ba11ac754413388d6118c7b0412d8b3e176a091d577024655d4ab98acc82472adcaba8aee82431b8415b411f8a36171c8e84117a32e1252088d00305e218bc0fc801d2c9d043613a817682170014200410987f20a12080d3a107f2503a07cc07509261f2c29c40f584d600b2079c00514d903c613a80ef800a28c2076c6e306c62c2c58d8b6f0b560fd457a40eb87e62a6a050c00514e502660028a768107001402740818032092413e800104f1019e2b7889c80bf24642458067178e57845e1808115ae017c1e58bbf0c1e015c0e984210141017e0408067178e017c24592530cf6098401381488103019c5e3805f146e02645db848b2bc22f0c321835d2b9a2eac11085c3056a498c2b180831739017e9138b81039a122c0338bc72bc22f0c00c86ed177e183cae6805f15ae020402b8b0b01d62e742d985af120503ae04c8bb70916019c5e395e1178600645df860f0dda015c6be930303a6200c210852103b1026604c806781d628dc913806681d7122c0e692250cf60b741f39225034624645c087a31d2a180458540e9838e050a073d6011fdd018636f8d7d03a61bf443487ad0bc60d0a02fca370116039c03090830d821c2c239848b176e2ebc02f85c117563f5c3fb886f066e47f45c040619532022c5b8931504fe52ec28486c508025734030952081cf28dc045836f16e24c545c082dd2b9a0f64385805f0f5a2edc5d58871066d017e0458bb706ba2ebc2e080e700020dbc585924d16e24c541298b812b9a0b74175805f0f4e014c5e890570cfe0e64b1f8107099d039e48c8a9901ce2c4413f84890d822e7c074840f0c0209ea074cb9f091224641788cf3014a0cac1e28b0a81cf2a6404586cb0d8a14245b8931500c2573420094bb2a41039637186830bd2202442b886921d21c242d1960a80cf2e040338b0b0dc6573407285bd1012215c43490e90e120f6433f868305ba19dc5e240e580ce2c2c37180870b69019e033808115ad014e02983cc81bf145c2b3952e815302a45ce812b0a72108491a80d58c22074a054c42d0f55028e1c18b8081331c2c5e340938dc22102033c00115321aac1c1835f01262efc0338b8d094a2e7437092a281270e0c5c0800115320d7cae6891901262f1404c86b10cfe03e433a40998dbe4b7a049c35f0d061ac4198882f0b7a3f949a29254810300041808a73045604945ce86e101020b7416f8bc5003a54ec043c1a310bd02060008a7314ea094c1f98a99010e2c840408bc700322efa043d2c90f11020636f92ca80ff0bc46da85b680cf022c13a83850d6a350a02fc3db07b2069c16e9315146d015e12e82591616000454c4053800229da022c1272bd900fe05f803e806314fc018403f815a0df201cccf708be33e2011c0c322750086075837c800b0e0400240098b2a1cda002c039007e00140048053021a0094010802302e5) (ReplayFast.packedGroup 6 0x1d405a80b7196100e612c858d02ba3c4c03095fd086600e407f806fa5f603d40c7802c807316347898005007201bc9fe860c80df00e4002858d00c257f40ae870b1e2653ac61a80fb22ee156421995fd04b20014806800d007a32bc2db817c80730184002858d2bfa05740ef870b08663c4c12c85bd0baa17fc0e280392bce003401e80ff195e00b201cc04f007208542d395cd016601bc64c40b39012438c43486f10e1208145e2406f992e117c64a4039809e01bc9e787c10b4e573401c40618e160964050890102ba16340308749095e02cc60694d88167018403a858d01420ccc12c89011e260574002825b01fe1d14300839280c30284030806f011202cc2e985d5018a30240028259014224047898061016617540e2858d066601bc3e0818b0ba60224062804f2b9a046c78980ff0c02098445f903b01c902ce050815d096a1634789860d219a156a030c0a1097a17fc0508259120205742c68005186a44c40308073016602d48dc806480c30284030824b02cd02860688099025241c401b827d0312082442e87d909e6109c254847301a20264094800504b200dc13e8189041200442799071107e415c0778107026a028446d961505aa478c2dc85b3117e16f41f3813b290a0c6a050c0d1013204a413e818903e2170400282590b1e0284023827e8143062401b84f320e2013c050885d03fe1f6421384a884ff0014458853284fb034404c8129006e41c4002815d084229548ee870b027e21743ec95570142011c4584215821e566c10a85432ad20c7a13cca3b04422ff2068c0d1013108260a2820916d104d612c93cf0132163c6d5800504b24f3c3c0808f28c2026413b84390832566c2c78039081a04d213bcdc901310986002839304964d9212dc24b05290966833809883ff31ac0ff906c841b083458d42058d062fb41028bc684ab00ac1778677133219ea066ca0f04422ad2028c0cd00a10676000822881630d6c53440038cee000c058819c842336d45f782110ced09262e08bac848f0fe480f402f805e12b211fc005152e0f0455e4239800a239a11bc0051fa5008e1e2802281c303844a840678dd2019a11ac0050cd908ce00282a0845b001469a4229800a2a2a07bc00501ed089e0028af8842f00149d94209800a3bca101c0ff20450806002898480a7001402941fb800a54a20fcc69d2c7d07c6002874e83b3512c4ed41d5800a3f420e7cebb0ced070e3d285e2836f2dc416581aa836b011c1c8871083631c7c3eb856a833f49e46d64191834e36cc90e418d9f9e5804a874189800a08fa0b5c36902d5061e09f83950002008c55e418186be58320bec393025218b429b416784a20c820a5c2091491039e11780988097012c5ba405780ae2b5a070c0091a49032e332836281531a0c1b140a1809e1d3c3f884752b1d02060a48b0a806f00143f84023877a00d2004c70b006e00240118081002500de38581b1006e027621785b6810f177c04c4037810e1c2c0d895d900120e440ab800112d6108401b8655087600ac24c85bd013a0e24027409d831a054c2d28c74806f0204aec800100121c2c01183910362055c01b84bd1192038436680a126b500de040870b03625764004839102ae00044b580230a061afc21d83890056013c24c80d90b7a058c01b4087803a0f9c91240818e1606c424385b680af015c5df4061866600b201bc8571fca054c3ff8c6714be30c42bc89f68013018416a870b036216e40e0809d0012150418e803701ea58143628d64806f0e0c04e80610e1606c4043808905aa020400487510712150418e85b901b200dc34d824b0b6e29fc0548162806f0e0c04e80610e1606c4043808905aa020400487510712150418e808b0b7203640e086432bb2099443380a90196508c0458541063a022438587510712013c0a982390b7a039c1f5814b187e0d3c20f803724fa068404c414b8dda41c430340e7809e054c376907121c5032e695820281531ae4160928d069d00261c1800901470dbc0774009810201848f193f501861c2c0d8808701160b540448239000a101c5f7842f11b2002204ec06107ce16e2030c06106de5762030c391090e01d443f80610639020604085b2810f0b5425e908302d62d8a040c6432a150186176802c80bf1a0c04e4035800a05844e28b0b006a2efc1c180051702017c56b89192b9a10040308dd3173a1b8430081ad259a2f12030c0051532017c56b8355171a01845ce822b285628dc129809500f6321423f4061800a017c56b89190dc2024c96688570e3e2f147f290e913e20b7433b867f10e64acc3848ff902a616f40a586510c7e53a40c38bc680bf00146ce8dcb04ea2e741c18a750dc2036c5c095cd05ba4b2a01ac00516162a640b089c501022b5c05180050dbe246401a8bc706be017c5c68d93173a059c42092490842102427784b713722f1202fc35f0dbe4a8a01ac00500c228dc1ea86df123200d45c6885721d2017c5ce8129070e1804b058181034e2eba02fc42d02cd00d61ea80052b9a018451b89191b262e7401a870b176d00d636f8005044200d45d7805f02fa2f12030c6df000a04941c18b8100c2022c04381ec80c300141c18b8114ea094c5c680a9178a57340658061173a1084aeb4081800a2a640408bc728a2039c5e2412fa31629d2040c00500ae1b7c54c89c50102)))) (q (q (ReplayFast.packedGroup 6 0x588c0a6401f872a007c385813f01060c0404c81610046073428f80a70ac616440a1842901ba00dc02c84f514821f8c3e187d7005e11c206ec60504bd029e00f80a703f60264975822f01ba242c03f808b036606ec06f8501061e22fca4a40df981a3b9206ec39501060ae401b40a7872a0264b11814d000a573400f809901060ed45c0822f072a1b7c42b883f108243a43f087d707b6068c26e81eb1216041c03b8037085a392425588cf032d01760028d50803f01741ca80990106007c2b185930b2216840a681430852037c0e58037244e065a00fc39503f60014053801e80b71c2c09f401f845e4bac0f781e9033606840d9927f00b6037425c82110b9605d493d801f0321029e093814d014e065ca5c81430ace037c2d09227006d029e093814d020e1b7c078405d872a0264975822f000a020c36f870b2b9a100409f80f32c46053407c81070232029c02e819701e320fc3f080c988523922053c395000a0264385813f2c460534ae681431ff203c202ec14d010617348ee860d08e6571c277805d006e024c21691ac80bb47742e681610106127c2438507095e156c016842900ba09441258d8319ea029c0648ed081f308bc15e88e903d247ec0cd81b91b8a057a078c517000a0e540418567085254bc07840f3800a57341ca85630b2616440a681431ff2037c21480f1806e06640e583b5030502c6371885681070544000820880cf04ac1028534809f06740a14033884a555a012c02b004a08ea008c08300221c2c0784011809e02c4041801125f603cc07c8273028a04fc03380330dca109427a857f258e1274151843f045a19fca70414584d208ec04c40f981e6004407c810d828e026207cce2b0afe00ca079c08301e338ac2c28188816303cc041c6e5010600cc2bf8dae810700041008023002205dc13682a9021a0e0c6e9823b080244b4041837703aa08cc3f980b0810700041008129070605dc1368083021a03c49f0862701f214dc13181970ac623741144011802205141e1803280cf00dc00082348023051403381030021087e2c9838f159105160a2800102a1081612c859a837b17440de85b483e34bec2db40b78f9a02da0cbc023000a065c0f880012989065e0028baf076a0ef45ab800115610646385822f0b2218342808bef277a36d436d83b08207588c04c409b95320fd404d823715320fd411f8ab315761bc41d6867f0cee19d416e81030322215c10290e905e23f7c54d419195320fd437086e315562a0c0c88275070e12940cb806e83230ddc1438c93191e1364acd851082072a6412683f5047e2acc55d86f1075a19fc33a80ef24920d4410f828681372a641fa86f1047e026c55b865f0dbe0904439409b847e13d45518a9904b619fc34182410d5a2aec33b867524a60b742398ab1013647f40038a9b141e064436988fe813708fc27a8aa314d60ddc08182530c4e3fbc04d8c9108ce31fa12dc3f50de221cc126c6e10dc62aac5418dd30131090633f8683157623f433b42378de208fc55b86df1bc22acc1d6924921d22aec33f828723fa19dc6b18a9a84672a742868f30844f2fb43418bea824703cc091421585d657fc18f4205850e4922065c3f30b821bf47fd82490f5a11cc33f83d90cea032a09dc50d0dc604ec651400380c2400c001413b827606220ffc3690d7507de09384ce81e3000407841db85da09ac06d41b5836a18a20e7c0b92c26038a0e2c5d72a25060e0c18bc48207488c081896b2a861a140a992b901dd040e3178431067903f6077870b02a6000454c83f5038a006405c80cd14d6073c558838308022a6c07e8abb020621e412080951b0e31446ad41cf8002283c55a830307062a6a0e2c001039e000400c8a0f0e162ad445a862b04da18040e296051556216455141cf800a03c400c870b0ac618ac01188b515322ad450787190b7a17042e18ab1155e16d42d994dd09aa2c148ef40f1804603c20e2cb550a5103c6002804f055203c433f867529ba1802078c70b07822a3c2c2908f070644b2071c0051b8d02e632b80f101724c3c6cd865701dd02e6002827301c6195c385802301de07ec01a801901724c2c1c180cd06a20b740fb8a9a81c7071413986570e16008c077887900320e0cae6840101c609340668e90838b195c45180ee832f10cc317418f8002053205bc0b70e75062e05b874080a7065c029417d8cae0782088c4f70d662104088867f0f1a094c0e740d781ae14d20b3cbb70ada2eaa0aec6830cee0d8a09dc4fb1abd015608780548187030c1ec4023854e0f3c01141358852053208dca610d06297a088c4f70c5e1084851817b120903fe37086fc81eb2cb4514807b159902de00280b681cb09c408840b781ca02dc1e483cf1196000445440e5878202da070d4ed01c1000e178807f0005034636f86fc818b1c2c0c440b7816e0ed44798001004622ca061c7ad03b502de0028916816b000409f4067816a1b94033814d031215ec52386fa816b019c00082330afe0014008809914ea094c033800104ce08ca033c0050dca004404c906700ce00048fb95d7046e094c210934880cf0014008809920ce013c3308189028615bc2e1908d247219fc42788070652089c033925303e1019e2b79239109e201c2e18329108a1f9c84692ad06721b941568067151a412422087348167030c137406180e6) (q (ReplayFast.packedGroup 6 0x54c019801d0d56000c00f86a100fe0544031829c80ff054c00f86150d0a093403f82630962065c042886d296a16f42d9847309ea479a042c81d017901fe138801f02a61a14355824d00fe021405c818923ba11cc37c40b989ee0aea042c96b03be04ea03fc1972be204f4592403380fe00cc4b5885721d220244348235000a08cc1fc87fa80ff01fc08180330072098c377823507e60074126870b027e0a2427a8085013208ec5cf867f075902161ce8098806708d40cb803301c604fc0428189003a093401c83f304c605cc37785c7194e007c383815f10d2070c1184033832e08d44b5822f0a3200cc38580cb031100ce09f822f12d600741268197046a024c42e87d7104a1fdc05c81050cfe19d42398032820b25ac40480df90d20aba05cc13f003e02a40b980df07ae3fca00ec01d003e038c03f813f017225ac40488692a360aaa05cc28901135924116809880ff038c386401d800e057c00e870b0172062415081e1053225ac4fb401d800e0a2409f807f011206240428197091600740828ddc8113001c144807f046a057c0448197041a0fcc3fc8ca704c600e44b5822f10ae47cc87484730b2e0f72150c5632bfa54b2074c0190105022624580e90f4624a404442998b7a170412ad21b032d040600f823502020aaa00dc70b072a1b8c00d82a10532443c04641a985e256ac6be8de110d21fbc02384730b5a068c1f4838907d6407c11940858556059400f85e70b3e0a2437881a92006001c11a824d04aa0fe427b864d0ac60aa40428d050a650aa637881a9000e093427b8165003e400c11a83f90c9a179c12c952c8353057c0d48303046906a60d4801f02cb13ec0028165046506a62e0828905e20014ad582330de21c0c436871f00fe06a412640cf90d20aa2062c01f01c641c44048869071208cc37883f524b216f406780b510f60312157c235055b091c155c00504650aa61f99203054708d414ec389046506be0d7809884f31b8c07a8c8684cb0e540a64239800a097a093c127049908b62c98ac883b7000407b41278002049a0ecc15f038b0ed411c4089803a022401641b9804606720dac3b504bd04d63d5801e825f0dcc144411780ba05da087c02302a10296126825d04b501561c1805080130154004870b01470e0c027405580120f840518055014202e43e981b480ab001438583e10012028c087959b00aa02940478071008e1254acd841b011e544404c40a5821e0f840518b7103560e0c1b783e30cf616d40e781168147485c0a9868f04a6073c693808280eb0e3c03a874480130f841c1800901460c72004c38307c20fac004896b242e054c37688730cfe47f2004c0090706094c00f80e3010600dca7b814c80130e0c1f080090106517c07740098012065c1f0870b014a007c90b81530c1e04d40a6868f04a6188c40987e52ad60622052c70b0cc20292093c02303350296004819701c60144838883f0fc20624041956b0299027601180f8809f06240719071002a014405080a5009e15b404e40a58b7a58b414e409d90ba201c97f8b5b04f101460718dc3002a41c442e8807014a00240cb809d1b9201440ec923b0311029607190710012370c14e85db0ebe027425b84ef0a66158c8648188802b038c12c8dc3025e005400485db0ebe027483c4015825e022c0718dc304b241c40028ff9052a02640778189024e0294132887b03da00540dc819682830ed40ea412f81c6020c8388005028209640a1812f076a075410081dd066d050601b8259000a3fe400f80e30106184483881c50282007c0cb829d0a3611d48e841c583760712097c189046a1bbc2e18f9881af164cafe81db01ad007e002822d00460ed4097800106c50046008801e80bb004402e409b8022026a113c011044d060e008818281fb004407e40f5802203d2150c0112bb9014e008805281030044040411b8022046a0b3c01102cd033600880cc84f3004413c420d8022083202bc01100ad052e008814a809700440254051802201420c3c011030d00d60088034829300440a441538022054a075c01101d503b600880ec80170044005429f802216aa121c01104850a760088d2285330044a79428780220a1a14bc01109a50a5600895cc85230044a83428d802224b2145c01112490a2600888f4850b004447742818022246213fc011114109f6008893c84e700444b9426f80220f4a136c011189909ae0088baa84d300445ef426780223112131c011169509860088bf484bf00445c6425b80222b6a126c0111659092e0088bf684830044602423f80222ff211bc01114a508d60088b1a84670044585422f80222cf2116c011178908460088b9c8417004455a420980222312102c01118e108060088bb683df00445e641e580222fb20eac0111701073600889208397004456b41bd80222f1a0d0c011147106760088a9a83370044551419980222ba20c8c011155d05de0088acc82eb0044535415f802228a20a8c011150505160088a98825f004455d412b8022292208cc011146d03e60088aaa81e7004461940a9815204fa078c20b05b102fe97d80af017e0bcc29140df8d0611d47f586d90cd10046002801081bb114c81495e0814b022c05282bc803b0bbc00e4089891606f40f280890e5102d62d98196814f16d40cb4059800204ba017c0b5047d007e1ca8099003e) (ReplayFast.packedGroup 6 0x2446be88690c1e0e241fd818921e208ca073c055003a005c08893bd01cd044600e811101be1c3402a801701061a4c0c98152822300743868055118e005c09386bf0221049e9de85b681cf231c2db40bf8046051203fc3830511007607383830106015425c88c70e16047c36f810301be01fc42b8d7d1fca20c409c80bf03f21494155808300aa12e490180990cfe0072073c12702da039c1f3867a81cf024404186df070605ac06f851910ba1f9401b84df020e039c0f4416d80aa0244041847302da0e0c0bd81af01bd05ee36f851910ba1f643f28037085a137c7c984aa82db11cc04880830dbe068c0b589f501bd05ae02a81ae82b700b417a86770cf613940264139827e04de09b8152824f024409c8011024d04e600f8083023e11d436f885d107e50243ec880f1c2e0c1c21384aa823f015408f8001022d047e02a802302e9044637585b680ff147c30d81fb002201fa06fc18f013902bea12817b049101fe0008189000225ac0a68055002e1c3403f80918196231c08f809102220e3c053860302b502460b2811f01be0154053929f0c0607ac09c81b30b6e02bc070809082734f9482a80e10a86169a06fc0df014d047e02a801702d604e408f816482d7467c88c83e88273015400b8111071e04e40adc1bb005904e63998098822303b40b24109839606f4100811104bd040630886df107e502423a80f384be056c12540c58202480c12f40c19ff220a428d826d2a3609aa02ac05502720e0c008800280ab04e404180c1003e184402a80cb0dbe1c34004816508e606fa060c05501960bc41f480090e19015609c80830dbe01540b680c105e20fa41f5800923fa081433f8248818305ac02a81390106007c060800907060e2400180c508ea06d2062c6110dbe06fa060c01f02d605b410280c1071206f2060c5c10272020c30886df0de2030202ac0550e190306120847523a2031428c826d04b203ca02ac1a300aa042411f823907ea440cac080c08213042400f838323fa0e24001867f276649dc058410982121fbc05881c18706000a084c475241e416ca9c826704b204220dfca2307d105ae02a870c8273400c1c181cf003e000c09c816a8377190404c41b3a5260fa20b5c38301960e441c781650e22072209cc00703f604fc01b800d08ea054c98b881f01610306125825904c101561c180090ce60e3c4638055011605ac060875f07224efc68d851512150306463808b02d6001c09c9079018206cc0f6890b0e660b8a02ac0090ce601520d2c2f9081e587c485419f8cea007a05dc5670175062e12992b900ad05c60e5807b04bd05a60b4808c8087046402181d480c7098c031822e82bb10a40414155827e13d412641018d060902054c601207d0216371815f01ea0884640407f90ae1fbc0aa94250dda11ccaf0815280b7000c0bb805b01ea067c09f835b10ae0c347f282dd000a08cc09f92030cfe057202dc17100b6000c0bb835b0d5602140d1815f050a1bf442b87b51fca04040d281bb01521a1c34495ab05ba0c340e880791436062c1fa81610f4201fa0ddd2030555040642b8fe50d5605dc0d8816903760a740804085833e021442b8fe5055606ee90181698cfe02a409d8674810b1bf43d6808502d208d2042c17101320a24042821f045d0216001817702e2067c09f8085043a026442b87ef001e47cc2e3847304c6164430684ef0d6619fc33a80a8810b000c40487b302ee021450d41a987ea08ca0cfc70b02e3057c0c4822102e208d40cf81bb1012215c50488030fde041c01181a9005e06fc91d92ed0ac614d411741bf816a04ec3af41a9800606a40bb41bb82be0624001817717e209320d8c13b0279067e0d180a7033e06220d4c189101220c4a51419f901221a42e08197a4b20aaa0b8c00307aa202437e88690f5a00141198fdf24060b74ad5829e82df35bc0264169a1f20aaa0b2c5b9032d04f62dd81968277122c0cb411f8922065a082c1bf032d03b6249819681c3121c0cb40df8b9e065a069c5cd032d033e0e08196819706ec0cb40c58dde047a055d2fb01a5009601280aa817b038c07040b9a5f605a203fc02304dd01c636880ec80c71b8410c401da5f6172a001c01d027e018c33f800323fa0312001c0b9000641c411a8071031201fc1f980831012210442b90e310d2204487482990b860bec1268263014205c411740b9846a007c05c8197000641c442b90e9101221a40418611017a01fc00190711fed02f61f986d70e0e1ef41ed40b9800641c41f98071031205bc065408587ea0fcc1514071803a016a031c07f000641c40418d7d01090076355801d0152000c041801f1c9a11cc838880910d2018c002823324662d3200ec00320e22104031808300e206c4126801d0c861e8c11a9629087a08ca038c06300e208d4001907110ae43a405c95ab05ba02f205cc06300e208d40019071101221a41564063800641c442b90e90172007c03195ab05ba0bc411a80bd9fbe0aaa031c0b900c6007a05cc00320e2020c2048840810b033c439406380c606240cb800320e2021401c821904c502160cb800320e2020c1178519101206a406f4063832e000c83881650b82007c031867f011a01fe37882aa80c7000c83891fd046a0564155401d8d5619fc92980a88007073c09f801d000500ce23a85c7033d0076006810e8007))) (q (q (ReplayFast.packedGroup 6 0x94c07783b51652015a023c02d0e16002c023803b029a085c0908142805b0024023800b00b225ac42b90e9101221a44f882dd01de038c486808304a6074c17d802c80eb0974141862305f6007a039c00505290166005814d00b210a40744059801603bc02c870b084201cc005896b00ea10a4041889904a620fc82b8399022a002c0e2407582be016c11085bd0af24bfa039c00b03110166005814c80ab16f4053400b80020e54011803501f21bc41fa86e100aa05d402c80ff0f5a21cc33f8073033a00ec0054073a7423f7c00f806185ba19da02cc0550132018400c805880c30004011805502ea03e43708395006a0fd437880f721c6202437e85bd100621a43d68061033a00ec385822903ce0a4c105406191ee57ec47f81a30362007a02ac001004603e43708395006a0fd437880990012073c0ce808300a6015407b90e30e2a23fc2de81a3014d0156045812503da068c38a405380021b84378819b01fe10b43d688731fbe19fc16e8677005a094c53a80da80a300140ea404d846a011e002814080130e0c03e8047007e0024385800f03120154001804d076a0e2408c404d81061b7c42e88070dfa1d9c001804d0be608842de814d0ebe075c027c1a3027901362bc814c801f00fc38580470145002600283830012068c01f8003009a1c2c9d985c1001e0532026c047007e1c2c0274009808e007c01f800900fa020c1c1838907d2000c16e804d00561c2c0288100809b015403e808307060e2400186df107e1f8403980c90299011e01f80092a0a01f402a838305e2011c8fe83e90d2a0e4403a808700c202b4103820f020a01346da877d00a50136a4f804d06de465a030d1fd2a0a01840bc408785e23c1203ac03f02fe054c00486ed072247f433f80550706000c023950500ea1a3cb274075820e094c101887f073200ac38580ed0f2a0a34938403f800a015403e803f010d0186178839107d2025c023403f85e201841c8867b007e0fa40478075012f02b4a9880ed0b6d023e178867717f20e3c1c1806103562dc410a90932026025c1be85f9011d025e1b6827a811f08545b882f10cf602e41be808f020900fe178867717f219ec030959b168e0f948c380b9014e01d40d58b71212600fc2fc808f836e17943254075811e122403a4087800a007c0c38683010e00ac03e80830c221b7c7fc8857107e39340468fe508e616f406080b4810f00140c3807d0106007c30886df00aa210441f86fd104a1f843b386832b920b741c18003149608f408a807f07d60fa40d1840d03ad01fe36f88730dae534203ec1c1072a038c1ca838900fa000c08880550dc62024434801f047a00ac7fc870d027249541f5950501ae026203ec05500061b8c52581151012206441880ef027e039400688f1003e054c210861522ae027c22f8a6680e70ed4040403b803a00ea038c005018901b61178001013900ee036870b0075019603d82368077001403283950dc600ac038803b2432047a01dc02b00ca0e54002806d00e2020408c8201044203bc03982110502055c04b803b0306033c33080bd02c901ce37180570f3101c61da806480db01b409c806480db0014032805d005601941ca86e3107e415c1da808100e201b4111808280e3056c1cc406d872a020437188410e3e20fc82b948501cd01961c1806480d716f409e4065805625ac02d85bd045e00e67288869032d00b606a801e80570264032802d0056163c05085350bbe3724217811d0072370c43380ee80cb00b4015808722f100b6035802c807b062427d813e805b00ac0168005007a0264833803901061b7c817889500ae1b541da816a807300e4386403d884209da016c0990b1e48540358099007a00b4015902f010500f604c802b010602849878dc91a5610840328134805b00ac041858f024600f405284270f5601b400f81530caa1a4c0b1802c807b3724217842100560a442db803c80d750ac04c406585de0c84259867a807b00ac04187ab003e40bc03681231596054a016d3eb005700ac2c78098805714d404c8dc908660474094802b000a00b4097871c805b04a4077402b805602642c781291b92156c2ae80ef08664ae4af3402b80560074015802d1b9210cc0f8802b005a372421984c5003e00ac016922301f60e3c6e484331a521c44039828b04fe059423a803d01b6082201ec07f0dc62a1a016c0fb2acd00ae002806501f609dc219802d049e02a48bb81850056421431586c7165201ac07e402b84ee10d4002806501f610cc01680a922ee419c01e85311be6061412782510e1a0a54011862b0056054c1d486ed01e201f433b8071052e21ca054c14f04b202a20b5c1a92af6016a0adc1cb04ae051209cc395027d032e0d180cb21f208d208fc119040202040b894be82230394077409b831216fc0a1402f800206e200ec005003a02fc00e83bd076a0e0c0a8401d81220a9c017801d01be1b84420871f0f1a005c04d811f01ce094c0c640e7a57204da04dc01d01be0244002801f0dc2047c04d86832a85026e0de83bd005d024600c8016805726ec04d401d802e015400c870d035e005c00c870d0566026200bc055003a005c08880e70122231c01583890b6e1c3490b95e10d26467c20e905e824f45f4135411182a6020c1c180910222037c28c86ed260500ae013802b02b5044600e8083023e) (ReplayFast.packedGroup 6 0xda008c0070022003c00b802d000a00c4024403b80f6045a018c083002a06d421386cf101e0ed49bb81ca805b0e0c008c01100aa0142010c03b00a1004600a8007004200140d78011009100860018011802a001c04c80110062164c0344015805a013c0168015000e00ac01080830dbe0ed4002818902ce078a021d25902cd00560108015000e020c36f802b0312057c131856d13b100b600a805080430054003802b00420024016804d072a010c05a902900610136010801500a2000a021c015004200240418de121d200141da8295008500b60108009021600540108009000e00ac016919d0e1600c401a800100e6197c7b3403180620132016c0070bf60cca010c01500a2020c08b8099002a0014024825d00a6001a00ac0150206001a00ac017000e005402b80210456001c0158263046a062414f833710d21e944f84021802a015c00b8007005a008202bc0070006365c033402d800e00ac146812d0e1a005c0398035035a03740858f64802b005c00880150059008612a802109d602ca016c395000e00ac0028143009a045c0c482950059005600a8011000e00d4015808b051e1c340ff8c8d004207dc096828d0b3615d47d5401580220e540038083003e015c00a805f030d015e0418017072a0134003802b2a261084141805c805b020c377802d0185011e37787070b7a171c053403b8456001a01ac03b002e020c36f8007000a026402380552c4600d202ac0070132008c002801701061b7c01580012c4608a40ce814503ea082a023c0070076005c00282950056020c1ca8011028606240ee90fc805b1b7c16f887b005a007a01dc007000a0144041843f0062013400781170092011c12e802b0286026436f883f20ae014c0c485c307f60e643078611020e054c00f85350076158c0ca803680a71b7c41f9057128a4c4a024c00700563fe404186df02d5011e003802b00a2050c2e3851b087e00c4026800f022e00147fc8083038a097402486df217e438c4208131011a07f420583f70f1a105c266869908fe0c44332847b00f202da018c007005601440a1800507aa0a540188047194e0712018c00507aa100414a8007005601440a18ff90132020c029859300aa16f405391e1006101560038005052a00ac7fc82251afa020a029c0070056050c36f811303110146003802b000a3fe404c802300020e0c094822901d614d46108563019a24d4105404f800e00ac0a140478a3608d40af82330b8e0a9201fc02b016a57e406c403b83f2008201cc007005642e40a5931e806b001c0158263031208d40fa8232805f001c015824b217208fa010c02b0276036412a400d88863e7a005c153052e4aca003c00b030e003400380210dc600141da81490f3100360108253001a094c3718395101220c400283b501de045c0738056801b00841ca8007038a0084371800910ba1f9440488690dfa1eb40068035072a04541da800501de0a540ea83d9284e0b740a995ab257200ba01ac265004301b401080010dc2003401c86fd0f5a008c01a819d2c5258047ef403987060086370800700b616f401c400d81be001c005800d004200ec0ed815e8077037c006801f0dc21a0c40488692406014437e87ad101221a41f985e90e1211cc2de960b0346069c09e40218dc2007c37e87ad101221a401086830dc220244348073022a0e54370885d0fca21cca1386d702a614b421080ef1bb200be03f80828043007c0d0811b07e6582c01085e90e12068c239806a801b001c017800103b2037c370801f00162024434800d00e200bc00080df008e001c370800b007e2024434803b2406013c02d826300c616f43778168809f002c01f803b022a02ec002826a808f1a0c00f402f803e1a0c00580df0dc200fc4048831050e1ac2006c0df003e1b84341800d005e2024434920300a100be00586e1003e00fc01d880910d200bc92a80051ff100be1c180070dc220244348047001600fc00380ff0ece017414d81c4801b1b8407f80930f5a209400f880910d21a0c1f98fa502e61c2423985bd009e582a003c005003a001c1ca814d0016001c1ca813f000e00bc14a800d0dc60ed40e5835b078a4b340a2801f107e202442b884102c21dd482b88690fde43a43c6926f2c16054c0f98053093e060c0c580af14560e62029c02f0016001c1ca8295001a0ed437181cb259a215c874960b034627c416e880910d249bc0a988410fae007c0298ff900aa19ec063816e80ab097c053816501a611cc100810902ba20aa029c6e301fe21cc3d6867f00c20f62006c00b005e001c1da81390dc6215c0118fe5028a49bc0a9800d00221c32017c141000f001c00e802f046900b609d86750cf619fc16e8212800f00b400080bf005a001c1ea8401052a002c02a80010046026453a80f904ea014c041405580020152003c3d5005a100414a800b0002001c02ac28706ee323c38a91750346026410e84c2800f002c00080070116020c62f80d10e2a1eb40d181a5073607b2016c003046625ac42b90e91fbe0b74404886907aa0a7cad582468017002c4b5870b005a0624404885710d243a40238091046a0014119815924b2032c02a404792d6016c2de8196805b0014016800b12d61bf43ce807d076a02041cc402d801625ac023885721d24f7c408813310d200b402c811700ea03a203ec02d0016)) (q (ReplayFast.packedGroup 5 0x260038001000a00340078088800700040068007021a003400280030dc6002438588091062002c0f281ef044e4c12005c005001a000c371885721d22024434883100021c2c003802b07e6071cb05800b03464ae4023824b04da06040c8400f800a000c3718009001a1c2c003802b25f609f40e68273003e1bbc1f988ec801b001400081cf0e190016010800f0e16003400284f5030d00160028036801b001401b800d00760042006c00d03b1004608b800f0e1600441ad818680230014007870b001a02540088c8719062304020401180024c7ca6b847e801f00140068007012a00ac0078263049a062407a84f3005202146288c86801f1b8c00280070056050c01b80290311003600080190e1a001c0d78005800e00040158435000a544c0228098800b00040038005245a597421a809901de488c08e871d01c2004a002c00d0022001c015800502a61bb400780150dc602c442087ef0e3e04dc136905b0b8e0234239867f0cea0a5a00ac0070056098c09f85c709f1003e003802b0286003c00e800d0022001401b800700561c2c146812d02a60054a10801e802b1c2c0a980070056333c04a8443193e36640148064800b0034008800f000e00ac0028263049a171c00a813f06b600cc00f801d02aa03d404a92491906322413c89750e710056003802b04c6171c000870b0ca200640968ca500b5001600680070056050c2e3851b0dc602c43f78fe5107e3fec9ee8473000e00ac33f8675003e36b4331800501e50046003802b033205dc12d851b0dc6171c377808d1ff63ff433f8473033d0036007800d0022045a006c01d0002001c21a802b0e1615c40be828d02a618bc3768253021e1d8c37180b1020e20243f3853b1006158c00682670be604aa008c015030e000400384350022094c317401590821b8c003802b04c60004011815101322f64afe80ab028e054c2b18189013600f4221804b062500461ad8001000e1e3438f83111fc201dc2779620801f0004003802b001e09a411a86ef0a36171c371808d1ff6438c33f8473052a19d400d8226801f001c015814307e600043778ca72b861b8c0af8019001e04fc2b684fb0c99003e0008007013209140c44001800e00ac0088001051a00d404186df000a3fe441f8857024e1fac7f2851b0086151a000c011002a001c000800f002e0e0c01b81890106109c00a86df09e600e2000c001005a0144077402d80aa03bc000c001002a020c017802d0062054c2f68036806300d4003802b0436578432a8295080240a47b3402f8022005404186df000e090c42e802f0fb2109c3d584a9003e11cc01f402d802a020c00f87ab084e) (ReplayFast.packedGroup 1 0x38001000a35ac0068007020600240038001000a000c006800f004a026411d802700dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44367 : (runProg 6 (evenMask 217) (s44367,get4 s44367 0) p44367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h52 h54 h63 h64 h66 h89 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s44367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R Z4892 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5745 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2489,Z7198,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3992,Z270,Z270⟩,⟨Z917,Z5085,Z917,Z917⟩,⟨Z1898,Z6041,Z1898,Z1898⟩,⟨Z2826,Z7437,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨Z2058,Z6855,Z2058,Z2058⟩,⟨(R u63 Z3231 63),Z7623,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4749 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z5429 u124 124),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u36 Z2257 36),Z6991,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3519,Z7795,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z774 32),Z4946,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1712,Z5770,Z1712,Z1712⟩,⟨(R (R Z2582 u52 52) u54 54),Z7243,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4116 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z967,Z5145,Z967,Z967⟩,⟨Z1925,Z6669,Z1925,Z1925⟩,⟨(R Z2872 u127 127),Z7465,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z473,(R Z4416 u124 124),Z473,Z473⟩,⟨(R (R Z1127 u94 94) u118 118),Z5365,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2138,(R Z6879 u52 52),Z2138,Z2138⟩,⟨Z3337,Z7672,Z3337,Z3337⟩⟩,⟨⟨(R Z598 u92 92),Z4790,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1346 28),Z5474,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2306,(R Z7032 u52 52),Z2306,Z2306⟩,⟨Z3586,(R Z7817 u52 52),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z5018,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1767 36),Z5797,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2646,Z7275,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),Z4240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1000,Z5199,Z1000,Z1000⟩,⟨(R (R Z1976 u110 110) u118 118),Z6740,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u128 Z2913 128),(R Z7488 u52 52),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z515,Z4628,Z515,Z515⟩,⟨(R u71 Z1165 71),Z5383,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R Z6899 u52 52),Z2196,Z2196⟩,⟨Z3388,Z7714,Z3388,Z3388⟩⟩,⟨⟨Z644,Z4809,Z644,Z644⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5499,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u63 Z2404 63),Z7079,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,Z7847,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3878,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z885,(R Z5054 u124 124),Z885,Z885⟩,⟨(R u36 Z1825 36),(R Z5833 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2719,Z7366,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),Z4290,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1044,Z5272,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6789,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7558,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z546,Z4700,Z546,Z546⟩,⟨Z1201,(R Z5401 u124 124),Z1201,Z1201⟩,⟨(R (R Z2241 u105 105) u123 123),Z6941,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3454,Z7777,Z3454,Z3454⟩⟩,⟨⟨Z680,(R Z4866 u124 124),Z680,Z680⟩,⟨(R u89 Z1484 89),Z5562,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨(R Z2451 u127 127),Z7157,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z736 71),Z4905,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1605 u127 127),Z5754,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u128 Z2499 128),Z7203,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z289,Z4024,Z289,Z289⟩,⟨Z941,Z5092,Z941,Z941⟩,⟨Z1903,Z6089,Z1903,Z1903⟩,⟨(R u63 Z2834 63),(R Z7442 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z450,Z4344,Z450,Z450⟩,⟨Z1088,Z5324,Z1088,Z1088⟩,⟨Z2072,Z6859,Z2072,Z2072⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7634,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z577,Z4768,Z577,Z577⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5459,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2261,Z7005,Z2261,Z2261⟩,⟨Z3527,Z7800,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,(R Z4950 u124 124),Z788,Z788⟩,⟨(R u36 Z1726 36),Z5779,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7258,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z4131,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z971,Z5151,Z971,Z971⟩,⟨(R (R Z1945 u46 46) u54 54),Z6715,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),Z7470,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z482,Z4566,Z482,Z482⟩,⟨(R u7 Z1135 7),Z5369,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u46 46),Z6886,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3353,(R Z7685 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨(R Z1367 u25 25),Z5478,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7048,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3594,Z7826,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),(R Z5027 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R Z5809 u124 124),Z1803,Z1803⟩,⟨(R (R Z2661 u113 113) u123 123),Z7287,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4254,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1008,Z5204,Z1008,Z1008⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2923,(R Z7510 u52 52),Z2923,Z2923⟩⟩,⟨⟨Z522,Z4652,Z522,Z522⟩,⟨(R u71 Z1172 71),Z5387,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z6906,Z2212,Z2212⟩,⟨Z3424,(R Z7725 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z650,Z4817,Z650,Z650⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5532,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 Z2420 63),Z7119,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3658,(R Z7852 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z894,Z5066,Z894,Z894⟩,⟨(R u36 Z1833 36),Z5840,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7373,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4299,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1051,(R Z5283 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z6795,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z7566 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,(R Z4704 u124 124),Z551,Z551⟩,⟨Z1212,(R Z5406 u124 124),Z1212,Z1212⟩,⟨Z2245,Z6955,Z2245,Z2245⟩,⟨Z3469,Z7781,Z3469,Z3469⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4871,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5579 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,Z7166,Z2459,Z2459⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5759 u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u57 Z2512 57),Z7221,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z947,Z5096,Z947,Z947⟩,⟨Z1911,Z6501,Z1911,Z1911⟩,⟨Z2848,Z7456,Z2848,Z2848⟩⟩,⟨⟨Z457,Z4356,Z457,Z457⟩,⟨(R (R Z1102 u30 30) u54 54),Z5333,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z6865,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3318,Z7652,Z3318,Z3318⟩⟩,⟨⟨Z585,Z4775,Z585,Z585⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5465,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2275,Z7009,Z2275,Z2275⟩,⟨Z3545,Z7808,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z799,Z4958,Z799,Z799⟩,⟨Z1744,(R Z5784 u124 124),Z1744,Z1744⟩,⟨(R (R Z2612 u118 118) u122 122),Z7262,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,(R Z5170 u124 124),Z976,Z976⟩,⟨Z1954,Z6720,Z1954,Z1954⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7477 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u66 66),Z4580,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6890,Z2177,Z2177⟩,⟨Z3373,Z7700,Z3373,Z3373⟩⟩,⟨⟨Z626,Z4799,Z626,Z626⟩,⟨Z1384,Z5488,Z1384,Z1384⟩,⟨Z2336,Z7060,Z2336,Z2336⟩,⟨Z3614,Z7831,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5038,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨(R Z1814 u100 100),Z5818,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2693,Z7299,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z339 7),Z4272,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1017 u92 92),Z5212,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),Z6759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),Z7531,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z529,(R Z4667 u124 124),Z529,Z529⟩,⟨Z1182,Z5392,Z1182,Z1182⟩,⟨Z2220,Z6917,Z2220,Z2220⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩,⟨⟨Z654,Z4852,Z654,Z654⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5543,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2431,(R Z7126 u52 52),Z2431,Z2431⟩,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z903,Z5077,Z903,Z903⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5850 u124 124),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R Z2745 u61 61),(R Z7393 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z386,(R Z4306 u124 124),Z386,Z386⟩,⟨Z1058,(R Z5305 u124 124),Z1058,Z1058⟩,⟨(R u36 Z2036 36),Z6818,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7598,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z555,(R Z4723 u124 124),Z555,Z555⟩,⟨Z1224,Z5412,Z1224,Z1224⟩,⟨Z2249,(R Z6980 u52 52),Z2249,Z2249⟩,⟨Z3489,Z7787,Z3489,Z3489⟩⟩,⟨⟨Z705,Z4876,Z705,Z705⟩,⟨(R u32 Z1556 32),Z5712,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7173,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),Z4942,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5764,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2525 57),Z7237,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4094,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z958,(R Z5100 u124 124),Z958,Z958⟩,⟨Z1921,Z6585,Z1921,Z1921⟩,⟨Z2857,Z7460,Z2857,Z2857⟩⟩,⟨⟨Z467,(R Z4364 u124 124),Z467,Z467⟩,⟨Z1114,Z5337,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3324,Z7657,Z3324,Z3324⟩⟩,⟨⟨Z594,Z4784,Z594,Z594⟩,⟨(R (R Z1313 u25 25) u30 30),Z5469,(R (R Z1313 u25 25) u30 30),(R (R Z1313 u25 25) u30 30)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7019,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3566,Z7812,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z808 u96 96),(R Z4977 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5791,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2635 u52 52),Z7266,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4196,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z984 28),(R Z5185 u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1972 u110 110),Z6731,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u128 Z2909 128),Z7482,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z499,Z4600,Z499,Z499⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z6895,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3382,Z7704,Z3382,Z3382⟩⟩,⟨⟨Z632,Z4805,Z632,Z632⟩,⟨(R u28 Z1397 28),Z5494,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7074,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3644,(R Z7840 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨Z877,Z5047,Z877,Z877⟩,⟨(R u36 Z1819 36),Z5825,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2713 u100 100) u124 124),Z7317,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),Z4282,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1021 u92 92),(R Z5233 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2007 71),Z6784,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z7538,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z541,(R Z4686 u124 124),Z541,Z541⟩,⟨Z1195,Z5397,Z1195,Z1195⟩,⟨(R (R Z2236 u105 105) u123 123),Z6935,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3446,Z7771,Z3446,Z3446⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4860,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5548,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2440,Z7145,Z2440,Z2440⟩,Z3677⟩⟩,⟨⟨⟨Z261,Z3978,Z261,Z261⟩,⟨(R Z913 u66 66),Z5081,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1893,(R Z5864 u124 124),Z1893,Z1893⟩,⟨(R (R Z2769 u118 118) u125 125),Z7423,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4316,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1072,Z5316,Z1072,Z1072⟩,⟨Z2045,Z6851,Z2045,Z2045⟩,⟨(R u28 Z3081 28),Z7602,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u28 Z562 28),Z4736,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1231,Z5423,Z1231,Z1231⟩,⟨(R u36 Z2253 36),Z6985,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z4886,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1566 63),Z5729,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2485,Z7193,Z2485,Z2485⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z4896 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5748 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u128 Z2490 128),Z7199,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z271,Z3996,Z271,Z271⟩,⟨Z926,(R Z5086 u124 124),Z926,Z926⟩,⟨Z1899,Z6057,Z1899,Z1899⟩,⟨(R u63 Z2827 63),Z7439,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4338,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨Z2059,Z6856,Z2059,Z2059⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7624,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4752,Z573,Z573⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5454,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2258,Z7001,Z2258,Z2258⟩,⟨Z3521,(R Z7796 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z777 32),Z4947,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u36 Z1714 36),(R Z5772 u124 124),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2585 u54 54),(R Z7246 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z4126,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z968,(R Z5146 u124 124),Z968,Z968⟩,⟨Z1928,Z6685,Z1928,Z1928⟩,⟨(R Z2873 u127 127),(R Z7466 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z476,Z4536,Z476,Z476⟩,⟨(R (R Z1128 u94 94) u118 118),Z5366,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,Z6880,Z2145,Z2145⟩,⟨Z3341,Z7679,Z3341,Z3341⟩⟩,⟨⟨Z599,Z4791,Z599,Z599⟩,⟨(R u28 Z1347 28),Z5475,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z7033,Z2310,Z2310⟩,⟨Z3589,Z7823,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),(R Z5019 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1773 36),Z5798,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2649,Z7277,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z332 71),(R Z4246 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1002,Z5200,Z1002,Z1002⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨Z2914,Z7490,Z2914,Z2914⟩⟩,⟨⟨Z517,Z4632,Z517,Z517⟩,⟨(R u71 Z1167 71),Z5384,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6900,Z2198,Z2198⟩,⟨Z3390,(R Z7716 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z646,Z4810,Z646,Z646⟩,⟨(R u28 Z1404 28),(R Z5501 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2407 63),(R Z7080 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3653,(R Z7849 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3879,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z890,Z5057,Z890,Z890⟩,⟨(R u36 Z1827 36),(R Z5835 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2731,Z7367,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z364 71),Z4292,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1046,Z5274,Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6790,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7559 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z547,(R Z4701 u124 124),Z547,Z547⟩,⟨(R u32 Z1202 32),Z5403,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2242,Z6943,Z2242,Z2242⟩,⟨Z3455,Z7778,Z3455,Z3455⟩⟩,⟨⟨Z683,Z4868,Z683,Z683⟩,⟨(R u89 Z1485 89),(R Z5564 u124 124),(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨(R Z2452 u127 127),Z7158,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z4906,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5755,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u128 Z2500 128),Z7204,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z293,(R Z4042 u124 124),Z293,Z293⟩,⟨Z942,Z5093,Z942,Z942⟩,⟨Z1905,Z6257,Z1905,Z1905⟩,⟨(R u63 Z2836 63),Z7443,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z452,Z4346,Z452,Z452⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5325 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2076,Z6860,Z2076,Z2076⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7636,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z579,Z4769,Z579,Z579⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5461,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R u36 Z2262 36),Z7006,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3528,(R Z7801 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,Z4952,Z791,Z791⟩,⟨(R u36 Z1727 36),Z5780,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7259,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4172,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z972 28),(R Z5155 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6716,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z7471,Z2878,Z2878⟩⟩,⟨⟨Z485,Z4568,Z485,Z485⟩,⟨(R u7 Z1137 7),Z5370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,Z6887,Z2160,Z2160⟩,⟨Z3355,Z7686,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4795,Z620,Z620⟩,⟨(R u89 Z1378 89),(R Z5479 u124 124),(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7049,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,Z7827,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5030,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨Z1805,(R Z5812 u124 124),Z1805,Z1805⟩,⟨(R (R Z2663 u113 113) u123 123),Z7289,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z336 7),Z4255,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1009,Z5205,Z1009,Z1009⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u128 Z2924 128),Z7513,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z523,Z4656,Z523,Z523⟩,⟨(R u71 Z1174 71),(R Z5388 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,Z6909,Z2213,Z2213⟩,⟨Z3425,Z7726,Z3425,Z3425⟩⟩,⟨⟨Z651,(R Z4824 u124 124),Z651,Z651⟩,⟨(R u28 Z1409 28),Z5533,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2423,Z7120,Z2423,Z2423⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,(R Z5071 u124 124),Z897,Z897⟩,⟨(R u36 Z1836 36),(R Z5841 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7375 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4300,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1053,(R Z5290 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z6807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7572,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4714 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1215,Z5408,Z1215,Z1215⟩,⟨Z2246,(R Z6957 u52 52),Z2246,Z2246⟩,⟨Z3470,Z7783,Z3470,Z3470⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4872,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1553,(R Z5582 u124 124),Z1553,Z1553⟩,⟨Z2461,Z7167,Z2461,Z2461⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z4935 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5761,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u57 Z2516 57),Z7223,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z297,Z4062,Z297,Z297⟩,⟨Z948,Z5097,Z948,Z948⟩,⟨Z1914,Z6513,Z1914,Z1914⟩,⟨Z2852,Z7457,Z2852,Z2852⟩⟩,⟨⟨Z458,Z4360,Z458,Z458⟩,⟨Z1103,Z5334,Z1103,Z1103⟩,⟨(R Z2081 u100 100),Z6866,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3320,Z7654,Z3320,Z3320⟩⟩,⟨⟨Z587,Z4776,Z587,Z587⟩,⟨(R u89 Z1282 89),Z5466,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2281,Z7012,Z2281,Z2281⟩,⟨Z3546,Z7809,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,Z4960,Z802,Z802⟩,⟨Z1746,(R Z5786 u124 124),Z1746,Z1746⟩,⟨Z2613,(R Z7263 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),(R Z4183 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z978 28),Z5175,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,⟨(R (R Z2902 u54 54) u64 64),Z7479,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4581 u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z6892,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩,⟨⟨Z628,Z4802,Z628,Z628⟩,⟨(R (R Z1392 u92 92) u123 123),Z5490,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7061,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z864,(R Z5040 u124 124),Z864,Z864⟩,⟨(R Z1815 u100 100),Z5819,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2696,Z7300,Z2696,Z2696⟩⟩,⟨⟨(R u7 Z340 7),Z4274,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1018 u92 92),Z5213,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z6760,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z7534,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z535,(R Z4668 u124 124),Z535,Z535⟩,⟨(R u32 Z1191 32),Z5393,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2222,Z6923,Z2222,Z2222⟩,⟨Z3441,(R Z7730 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨(R u28 Z1418 28),Z5544,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2432,Z7127,Z2432,Z2432⟩,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3914,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z905,Z5078,Z905,Z905⟩,⟨Z1871,(R Z5855 u124 124),Z1871,Z1871⟩,⟨Z2761,(R Z7409 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z387,(R Z4307 u124 124),Z387,Z387⟩,⟨Z1064,(R Z5308 u124 124),Z1064,Z1064⟩,⟨(R u36 Z2041 36),(R Z6837 u52 52),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z7599,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4724 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1227,(R Z5413 u124 124),Z1227,Z1227⟩,⟨(R u36 Z2250 36),Z6981,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3495,Z7788,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R Z4881 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5714,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7176,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z754,Z4943,Z754,Z754⟩,⟨(R u65 Z1692 65),(R Z5766 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z7239,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z4098,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z961,(R Z5113 u124 124),Z961,Z961⟩,⟨Z1922,Z6589,Z1922,Z1922⟩,⟨Z2858,Z7461,Z2858,Z2858⟩⟩,⟨⟨Z469,Z4392,Z469,Z469⟩,⟨(R Z1123 u94 94),(R Z5338 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,(R Z7658 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R Z595 u92 92),Z4785,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u89 Z1322 89),Z5470,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7021,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3569,(R Z7813 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u96 96),(R Z5010 u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1762 u66 66) u100 100),Z5792,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2637 u52 52),Z7267,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4216,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z987 28),(R Z5188 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1973 u118 118),Z6732,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2910,Z7483,Z2910,Z2910⟩⟩,⟨⟨Z500,(R Z4614 u124 124),Z500,Z500⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6896,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3384,Z7707,Z3384,Z3384⟩⟩,⟨⟨Z635,Z4806,Z635,Z635⟩,⟨(R u28 Z1398 28),Z5495,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7075,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3645,Z7843,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z879,Z5048,Z879,Z879⟩,⟨(R u36 Z1820 36),(R Z5826 u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7318 u52 52),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z4284,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1022 u92 92),(R Z5266 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2010 71),Z6785,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u61 61),Z7542,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩⟩,⟨⟨Z543,(R Z4687 u124 124),Z543,Z543⟩,⟨(R u32 Z1197 32),Z5398,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6937,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3447,Z7772,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4861,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5549 u124 124),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7148,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3696⟩⟩,⟨⟨⟨Z267,Z3986,Z267,Z267⟩,⟨(R Z914 u66 66),Z5082,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1894,(R Z5866 u124 124),Z1894,Z1894⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7433,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1073,Z5317,Z1073,Z1073⟩,⟨(R u36 Z2047 36),Z6852,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7603 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u28 Z563 28),Z4741,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1232 u96 96),Z5424,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2254,Z6987,Z2254,Z2254⟩,⟨Z3503,(R Z7792 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z4887 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R Z5730 u124 124),Z1590,Z1590⟩,⟨(R u128 Z2486 128),Z7194,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),(R Z4899 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5750 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u128 Z2497 128),(R Z7200 u52 52),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z287,Z4010,Z287,Z287⟩,⟨Z938,Z5088,Z938,Z938⟩,⟨Z1900,Z6065,Z1900,Z1900⟩,⟨(R u63 Z2830 63),Z7440,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4340,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨Z2070,Z6857,Z2070,Z2070⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7628 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4753,Z574,Z574⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5457,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u36 Z2259 36),Z7003,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z780,Z4948,Z780,Z780⟩,⟨(R u36 Z1723 36),Z5774,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7247,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4128,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z969,Z5148,Z969,Z969⟩,⟨Z1931,(R Z6701 u52 52),Z1931,Z1931⟩,⟨(R Z2875 u127 127),Z7467,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z478,(R Z4548 u124 124),Z478,Z478⟩,⟨Z1129,Z5367,Z1129,Z1129⟩,⟨Z2151,Z6884,Z2151,Z2151⟩,⟨Z3351,Z7682,Z3351,Z3351⟩⟩,⟨⟨Z603,Z4792,Z603,Z603⟩,⟨(R u28 Z1349 28),Z5476,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z7038,Z2313,Z2313⟩,⟨Z3591,Z7824,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z830 1),Z5023,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1791,(R Z5800 u124 124),Z1791,Z1791⟩,⟨Z2658,Z7278,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),(R Z4248 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1003,Z5201,Z1003,Z1003⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z2921 128),Z7498,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨Z518,(R Z4642 u124 124),Z518,Z518⟩,⟨(R u71 Z1169 71),Z5385,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6903,Z2207,Z2207⟩,⟨Z3415,Z7717,Z3415,Z3415⟩⟩,⟨⟨Z647,(R Z4811 u124 124),Z647,Z647⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5504 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u63 Z2411 63),Z7107,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3654,Z7850,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z891,Z5059,Z891,Z891⟩,⟨(R u36 Z1829 36),Z5838,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2735,(R Z7368 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),Z4295,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1049,(R Z5275 u124 124),Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z6793,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7561,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z548,(R Z4702 u124 124),Z548,Z548⟩,⟨Z1205,Z5404,Z1205,Z1205⟩,⟨Z2243,(R Z6944 u52 52),Z2243,Z2243⟩,⟨Z3456,Z7779,Z3456,Z3456⟩⟩,⟨⟨Z689,Z4869,Z689,Z689⟩,⟨Z1487,(R Z5570 u124 124),Z1487,Z1487⟩,⟨(R Z2453 u127 127),Z7163,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),Z4915,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5757,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2502 u110 110),Z7212,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4044 u124 124),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z943,Z5094,Z943,Z943⟩,⟨Z1908,Z6457,Z1908,Z1908⟩,⟨(R u63 Z2839 63),Z7453,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z453,Z4350,Z453,Z453⟩,⟨(R (R Z1100 u30 30) u54 54),Z5330,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u100 100),(R Z6861 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z7639,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩⟩,⟨⟨Z581,Z4770,Z581,Z581⟩,⟨(R u121 (R u89 Z1277 89) 121),(R Z5462 u124 124),(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2269,(R Z7007 u52 52),Z2269,Z2269⟩,⟨Z3531,Z7802,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3825,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z795,Z4955,Z795,Z795⟩,⟨Z1729,(R Z5781 u124 124),Z1729,Z1729⟩,⟨(R (R Z2610 u113 113) u122 122),Z7260,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z4176,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z973,Z5158,Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z6717,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2888,(R Z7472 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R Z487 u66 66),Z4574,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1139 7),(R Z5371 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z6888,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3357,Z7697,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4796,Z621,Z621⟩,⟨(R u89 Z1379 89),Z5481,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7053,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,(R Z7828 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z5032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5814 u124 124),Z1808,Z1808⟩,⟨(R Z2664 u123 123),Z7296,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u7 Z337 7),Z4256,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1012,(R Z5206 u124 124),Z1012,Z1012⟩,⟨(R u7 Z1990 7),Z6756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2927 u118 118),Z7518,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z525,(R Z4665 u124 124),Z525,Z525⟩,⟨(R u71 Z1175 71),Z5390,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,Z6911,Z2214,Z2214⟩,⟨Z3427,Z7727,Z3427,Z3427⟩⟩,⟨⟨Z652,Z4849,Z652,Z652⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5540 u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2428,Z7121,Z2428,Z2428⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,Z5073,Z899,Z899⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5845 u124 124),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7390 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4302,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1054,(R Z5296 u124 124),Z1054,Z1054⟩,⟨Z2024,Z6809,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7586 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z553,(R Z4716 u124 124),Z553,Z553⟩,⟨Z1220,Z5409,Z1220,Z1220⟩,⟨(R u36 Z2247 36),Z6971,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3471,Z7784,Z3471,Z3471⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4873,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5584 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2463,(R Z7168 u52 52),Z2463,Z2463⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4937,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z7227,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z298 u66 66),Z4064,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z950,Z5098,Z950,Z950⟩,⟨Z1919,Z6573,Z1919,Z1919⟩,⟨Z2854,Z7458,Z2854,Z2854⟩⟩,⟨⟨Z459,(R Z4362 u124 124),Z459,Z459⟩,⟨Z1105,Z5335,Z1105,Z1105⟩,⟨(R Z2082 u100 100),(R Z6867 u52 52),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3322,Z7655,Z3322,Z3322⟩⟩,⟨⟨Z590,Z4777,Z590,Z590⟩,⟨Z1288,Z5467,Z1288,Z1288⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7014 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3563,(R Z7810 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z805 u96 96),Z4962,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨Z2632,Z7264,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z981 28),(R Z5176 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1963,Z6725,Z1963,Z1963⟩,⟨(R (R Z2903 u52 52) u64 64),Z7480,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R Z492 u66 66),(R Z4582 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z6893,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3376,Z7702,Z3376,Z3376⟩⟩,⟨⟨Z629,Z4803,Z629,Z629⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5491,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7071,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3619,Z7837,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3868,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z873,Z5042,Z873,Z873⟩,⟨(R Z1816 u100 100),Z5820,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2699,Z7301,Z2699,Z2699⟩⟩,⟨⟨(R u7 Z341 7),Z4276,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1019,Z5215,Z1019,Z1019⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7535,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z538,Z4676,Z538,Z538⟩,⟨(R u32 Z1193 32),Z5394,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2224,Z6924,Z2224,Z2224⟩,⟨Z3443,Z7769,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4857 u124 124),Z663,Z663⟩,⟨Z1447,Z5545,Z1447,Z1447⟩,⟨Z2434,Z7140,Z2434,Z2434⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3974,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z908,Z5079,Z908,Z908⟩,⟨Z1879,(R Z5858 u124 124),Z1879,Z1879⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z7418,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,(R Z5310 u124 124),Z1067,Z1067⟩,⟨(R u36 Z2042 36),Z6848,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),Z7600,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4734,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1229 u96 96),(R Z5415 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u36 Z2251 36),Z6983,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3498,(R Z7789 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z4883,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5715 u124 124),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7179,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z758,Z4944,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z7240,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z308 7),Z4106,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z964,Z5141,Z964,Z964⟩,⟨Z1923,Z6597,Z1923,Z1923⟩,⟨Z2863,Z7463,Z2863,Z2863⟩⟩,⟨⟨Z470,Z4396,Z470,Z470⟩,⟨(R (R Z1124 u94 94) u118 118),Z5363,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R Z6876 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7659,Z3328,Z3328⟩⟩,⟨⟨(R Z596 u92 92),Z4788,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5471 u124 124),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7030,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3570,Z7814,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z810 u96 96),Z5015,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5793,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R Z2638 u52 52),Z7269,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z4220,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z997,(R Z5190 u124 124),Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),Z6733,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2911,(R Z7484 u52 52),Z2911,Z2911⟩⟩,⟨⟨Z503,(R Z4616 u124 124),Z503,Z503⟩,⟨(R u71 Z1161 71),(R Z5380 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6897,Z2189,Z2189⟩,⟨Z3385,Z7708,Z3385,Z3385⟩⟩,⟨⟨Z638,Z4807,Z638,Z638⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5496,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,⟨Z3647,(R Z7844 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3876,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z882,(R Z5049 u124 124),Z882,Z882⟩,⟨(R u36 Z1822 36),(R Z5830 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2717 u100 100) u124 124),Z7323,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),Z4286,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,Z5270,Z1023,Z1023⟩,⟨(R u71 Z2012 71),Z6786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7552,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z544,(R Z4688 u124 124),Z544,Z544⟩,⟨Z1198,Z5399,Z1198,Z1198⟩,⟨(R (R Z2239 u105 105) u123 123),Z6938,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3451,(R Z7774 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4862,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5556,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2449,(R Z7150 u52 52),Z2449,Z2449⟩,Z3707⟩⟩,⟨⟨⟨Z268,Z3988,Z268,Z268⟩,⟨(R Z915 u66 66),Z5083,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1895,(R Z5869 u124 124),Z1895,Z1895⟩,⟨(R (R Z2771 u113 113) u125 125),Z7435,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1074,Z5318,Z1074,Z1074⟩,⟨(R u36 Z2049 36),Z6853,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7604,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z564,Z4745,Z564,Z564⟩,⟨(R Z1233 u96 96),Z5425,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2255,Z6988,Z2255,Z2255⟩,⟨Z3505,Z7793,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4890,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z5736 u124 124),Z1591,Z1591⟩,⟨Z2487,Z7195,Z2487,Z2487⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),(R Z4901 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5753,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2498,Z7201,Z2498,Z2498⟩⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,⟨Z940,Z5091,Z940,Z940⟩,⟨Z1902,Z6081,Z1902,Z1902⟩,⟨(R u63 Z2833 63),Z7441,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z440,Z4342,Z440,Z440⟩,⟨Z1082,Z5323,Z1082,Z1082⟩,⟨Z2071,Z6858,Z2071,Z2071⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7629,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z576,(R Z4766 u124 124),Z576,Z576⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5458,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u36 Z2260 36),Z7004,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3525,Z7799,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z4949,Z785,Z785⟩,⟨(R u36 Z1724 36),(R Z5777 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2602,Z7257,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z4130,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z970,Z5150,Z970,Z970⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨(R Z2876 u127 127),Z7469,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z479,Z4562,Z479,Z479⟩,⟨(R u7 Z1132 7),Z5368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u46 46),Z6885,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3352,Z7684,Z3352,Z3352⟩⟩,⟨⟨Z609,Z4793,Z609,Z609⟩,⟨Z1358,Z5477,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z7046,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3593,(R Z7825 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z5025,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R Z5805 u124 124),Z1802,Z1802⟩,⟨(R (R Z2660 u113 113) u123 123),Z7286,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨Z334,Z4253,Z334,Z334⟩,⟨Z1006,Z5203,Z1006,Z1006⟩,⟨(R u7 Z1984 7),Z6744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z2922 128),Z7508,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨Z519,(R Z4644 u124 124),Z519,Z519⟩,⟨(R u71 Z1171 71),Z5386,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6905,Z2210,Z2210⟩,⟨Z3422,Z7723,Z3422,Z3422⟩⟩,⟨⟨Z649,Z4816,Z649,Z649⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5506 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 Z2413 63),Z7117,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3656,(R Z7851 u52 52),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z892,Z5063,Z892,Z892⟩,⟨(R u36 Z1831 36),Z5839,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2738,Z7369,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z366 71),Z4298,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1050,Z5277,Z1050,Z1050⟩,⟨(R u71 Z2021 71),Z6794,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7564 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4703 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1209,Z5405,Z1209,Z1209⟩,⟨(R u36 Z2244 36),Z6950,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3458,(R Z7780 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R Z699 u94 94),Z4870,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u89 Z1490 89),(R Z5575 u124 124),(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨Z2454,Z7164,Z2454,Z2454⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z4919 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1614 32),Z5758,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 Z2509 57),(R Z7213 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z295 u66 66),Z4058,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z945,Z5095,Z945,Z945⟩,⟨Z1909,Z6497,Z1909,Z1909⟩,⟨(R u63 Z2840 63),Z7454,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z456,Z4351,Z456,Z456⟩,⟨(R (R Z1101 u30 30) u54 54),Z5331,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z6864,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3317,(R Z7641 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z583,Z4774,Z583,Z583⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5464,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2272,Z7008,Z2272,Z2272⟩,⟨Z3534,(R Z7806 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z797,Z4956,Z797,Z797⟩,⟨Z1743,Z5783,Z1743,Z1743⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7261,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4179,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),(R Z5163 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,Z6719,Z1951,Z1951⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7473,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u66 66),Z4576,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1141 7),Z5373,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z6889,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3372,Z7698,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4797 u124 124),Z625,Z625⟩,⟨(R u89 Z1381 89),(R Z5486 u124 124),(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R Z2321 u61 61),Z7059,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3613,Z7829,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u89 (R u65 Z851 65) 89),(R Z5034 u124 124),(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨(R Z1813 u100 100),Z5817,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7298,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u7 Z338 7),Z4270,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1015,Z5208,Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),(R Z7520 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z526,(R Z4666 u124 124),Z526,Z526⟩,⟨Z1177,Z5391,Z1177,Z1177⟩,⟨Z2215,Z6912,Z2215,Z2215⟩,⟨Z3428,(R Z7728 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z653,Z4850,Z653,Z653⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5542,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2429,Z7123,Z2429,Z2429⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z901,Z5074,Z901,Z901⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5848 u124 124),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7392,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4305 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1056,(R Z5301 u124 124),Z1056,Z1056⟩,⟨Z2030,(R Z6816 u52 52),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7597,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4722 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1221,(R Z5410 u124 124),Z1221,Z1221⟩,⟨Z2248,Z6978,Z2248,Z2248⟩,⟨Z3488,(R Z7785 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4874 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u32 Z1555 32),Z5708,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2472,Z7169,Z2472,Z2472⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4941,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5763,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z7232,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z952,Z5099,Z952,Z952⟩,⟨Z1920,Z6581,Z1920,Z1920⟩,⟨Z2855,(R Z7459 u52 52),Z2855,Z2855⟩⟩,⟨⟨Z461,(R Z4363 u124 124),Z461,Z461⟩,⟨Z1108,Z5336,Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6869,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z7656,Z3323,Z3323⟩⟩,⟨⟨(R Z593 u92 92),(R Z4782 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1302 28),Z5468,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2291 u124 124),Z7017,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3564,Z7811,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u96 96),(R Z4964 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5790,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2634 u52 52),Z7265,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4192,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z982,(R Z5181 u124 124),Z982,Z982⟩,⟨(R (R Z1971 u110 110) u118 118),Z6726,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7481 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z493,(R Z4584 u124 124),Z493,Z493⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6894,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3378,(R Z7703 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z631,Z4804,Z631,Z631⟩,⟨(R u28 Z1396 28),(R Z5492 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7073,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3620,(R Z7838 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3873,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z875,(R Z5045 u124 124),Z875,Z875⟩,⟨Z1817,(R Z5821 u124 124),Z1817,Z1817⟩,⟨Z2705,Z7304,Z2705,Z2705⟩⟩,⟨⟨(R u7 Z342 7),Z4280,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1020 u92 92),(R Z5220 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1997 7),Z6764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),(R Z7537 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z540,(R Z4685 u124 124),Z540,Z540⟩,⟨Z1194,(R Z5395 u124 124),Z1194,Z1194⟩,⟨Z2233,Z6925,Z2233,Z2233⟩,⟨Z3445,Z7770,Z3445,Z3445⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4859,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,Z5547,Z1461,Z1461⟩,⟨Z2438,Z7142,Z2438,Z2438⟩,Z3675⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,⟨(R Z911 u66 66),Z5080,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1885,(R Z5860 u124 124),Z1885,Z1885⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z7419,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1070,Z5313,Z1070,Z1070⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7601,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4735,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1230 u96 96),Z5421,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2252,Z6984,Z2252,Z2252⟩,⟨Z3500,Z7790,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4885,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 (R u32 Z1562 32) 63),(R Z5723 u124 124),(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7185,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z770 32),Z4945,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5769,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7241,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4114 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z966,Z5142,Z966,Z966⟩,⟨Z1924,Z6641,Z1924,Z1924⟩,⟨Z2864,Z7464,Z2864,Z2864⟩⟩,⟨⟨Z472,(R Z4414 u124 124),Z472,Z472⟩,⟨(R (R Z1126 u94 94) u118 118),Z5364,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2136,Z6878,Z2136,Z2136⟩,⟨Z3335,(R Z7665 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z597 u92 92),Z4789,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1341,Z5473,Z1341,Z1341⟩,⟨Z2295,Z7031,Z2295,Z2295⟩,⟨Z3574,Z7816,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5794 u124 124),Z1765,Z1765⟩,⟨Z2645,Z7273,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z999,Z5193,Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),Z6739,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u128 Z2912 128),Z7485,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z514,Z4624,Z514,Z514⟩,⟨(R u71 Z1163 71),Z5382,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6898,Z2194,Z2194⟩,⟨Z3386,Z7713,Z3386,Z3386⟩⟩,⟨⟨Z641,Z4808,Z641,Z641⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5497 u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2402,Z7078,Z2402,Z2402⟩,⟨Z3649,Z7845,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3877,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z884,(R Z5052 u124 124),Z884,Z884⟩,⟨(R u36 Z1823 36),Z5832,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2718 u100 100) u124 124),Z7362,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),Z4288,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,Z5271,Z1032,Z1032⟩,⟨(R u71 Z2013 71),Z6788,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7553,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z545,Z4696,Z545,Z545⟩,⟨(R u32 Z1200 32),Z5400,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2240 u123 123),Z6939,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3452,Z7775,Z3452,Z3452⟩⟩,⟨⟨Z679,Z4864,Z679,Z679⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5557 u124 124),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R Z2450 u127 127),Z7153,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3708⟩⟩,⟨⟨⟨Z269,Z3990,Z269,Z269⟩,⟨(R Z916 u66 66),Z5084,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1897,Z5985,Z1897,Z1897⟩,⟨Z2825,Z7436,Z2825,Z2825⟩⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4332,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1075,Z5319,Z1075,Z1075⟩,⟨Z2054,(R Z6854 u52 52),Z2054,Z2054⟩,⟨(R u63 Z3228 63),Z7618,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u28 Z565 28),Z4748,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1234 u96 96),Z5426,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u36 Z2256 36),(R Z6990 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3506,(R Z7794 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z4891,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u96 96),(R Z5741 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u128 Z2488 128),Z7197,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44367 ok44367)
