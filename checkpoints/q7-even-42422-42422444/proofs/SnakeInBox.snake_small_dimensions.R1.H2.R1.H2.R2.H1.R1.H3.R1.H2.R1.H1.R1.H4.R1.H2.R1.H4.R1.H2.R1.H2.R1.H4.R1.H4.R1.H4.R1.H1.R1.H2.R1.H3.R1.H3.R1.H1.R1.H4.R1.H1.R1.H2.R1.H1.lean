import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 1035930175722176564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4161142816) (lf 7969687071156861091852) (lf 4161142816) (lf 4161142816)) (lf 53332690034775)) (node (node (lf 221195) (lf 125351036878859) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 8412634131997808754742) (lf 3288670247) (lf 3288670247)) (node (lf 118761216065732) (lf 7453340374375221149722) (lf 118761216065732) (lf 118761216065732)) (lf 15772475619)) (node (node (lf 1543675923) (lf 8412634117704157593628) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 8265105231896812109908) (lf 3288719399) (lf 3288719399)) (lf 62128917192721) (lf 17114734823)) (node (node (lf 87421711769747) (lf 9371972902526925963304) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 9372026979807314968678) (lf 105015642841239) (lf 105015642841239)) (lf 122610110882003) (lf 8121147481))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1008922871206674484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 7674701295563557027852) (lf 46734412128323) (lf 46734412128323)) (lf 140202833862875)) (node (node (lf 918820095555379332) (lf 963886877550231636) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121824421) (lf 9150593966940080570422) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410282221763) (lf 747687705076613156) (lf 120410282221763) (lf 120410282221763)) (lf 125909249589412)) (node (node (lf 46731190509573) (lf 9150593952646429409308) (lf 46731190509573) (lf 46731190509573)) (node (lf 7583703087) (lf 9371972926716181774420) (lf 7583703087) (lf 7583703087)) (lf 16175079633) (lf 1144046262184165550)) (node (node (lf 15944730714125) (lf 1080958476085526572) (lf 15944730714125) (lf 15944730714125)) (node (lf 991287) (lf 7969660047360073564168) (lf 991287) (lf 991287)) (lf 8191327264458147414166) (lf 140204243140798))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 1026940568519524404) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369674949) (lf 7674755343157132083220) (lf 15369674949) (lf 15369674949)) (lf 9371954918371161129118)) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 8634031091878768312378) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336164282380) (lf 7969903260431649685546) (lf 42336164282380) (lf 42336164282380)) (lf 15503777959)) (node (node (lf 84023517546408279781031942) (lf 837761893560385576) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855234388183685070992) (lf 9150611998930776129622) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14430134467) (lf 64877763379250)) (node (node (lf 4228128799) (lf 8265105209906579554348) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 7453340364479616499720) (lf 105015911276699) (lf 105015911276699)) (lf 136904298930391) (lf 3195149))) (node (node (node (lf 1630343) (lf 1035913683047514123) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 1144039658134208564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 7969849206241004863510) (lf 15503777987) (lf 15503777987)) (lf 123709958062288)) (node (node (lf 5435957257) (lf 837755296490618908) (lf 5435957257) (lf 5435957257)) (node (lf 26391299309580) (lf 9372062984415078187066) (lf 26391299309580) (lf 26391299309580)) (lf 6375989323) (lf 13282196226605860028456)) (node (node (lf 14563942549) (lf 9150422822457658785832) (lf 14563942549) (lf 14563942549)) (node (lf 12550824083) (lf 8634103170363527299168) (lf 12550824083) (lf 12550824083)) (lf 118761551708356) (lf 7986798679)) (node (node (lf 14966579351) (lf 918834384642424884) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309471) (lf 7010429357724455305228) (lf 105015911309471) (lf 105015911309471)) (lf 52232909840411) (lf 3195163)))) (node (node (node (node (lf 155659) (lf 3211569) (lf 155659) (lf 155659)) (node (lf 3422855203) (lf 954875276826345524) (lf 3422855203) (lf 3422855203)) (node (lf 5033746499) (lf 7453205258689818394636) (lf 5033746499) (lf 5033746499)) (lf 69825498701911)) (node (node (lf 42334217805837) (lf 131948911951879) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 8265096208204882935862) (lf 7046766631) (lf 7046766631)) (node (lf 118761216065672) (lf 7969903251635556663322) (lf 118761216065672) (lf 118761216065672)) (lf 15772442787)) (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 9150548947436481200212) (lf 4228243495) (lf 4228243495)) (lf 12396716473473078755344) (lf 17114734767)) (node (node (lf 102815008776339) (lf 9150666016837537234984) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802505322647) (lf 9372063014101892137072) (lf 135802505322647) (lf 135802505322647)) (lf 135804653084887) (lf 2040054))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 1080980466318344244) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868503918561476612) (lf 972854492306014220) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025162911)) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 9371972910223507357750) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 981897982156300482) (lf 792723701350400036) (lf 981897982156300482) (lf 981897982156300482)) (lf 65427989127239)) (node (node (lf 10537312403) (lf 9150611967044938924060) (lf 10537312403) (lf 10537312403)) (node (lf 7583703081) (lf 9150639019429028773972) (lf 7583703081) (lf 7583703081)) (lf 8855446076609906966672) (lf 7584153680)) (node (node (lf 15944663597068) (lf 8264961094718503436332) (lf 15944663597068) (lf 15944663597068)) (node (lf 991273) (lf 6493947543058389352456) (lf 991273) (lf 991273)) (lf 9076798001593970114710) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284316102818) (lf 1117012562409111604) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747289221) (lf 8191048005539336503318) (lf 117111747289221) (lf 117111747289221)) (lf 53332690018385)) (node (node (lf 1695879) (lf 1144050653854679160) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 8412679170193105797178) (lf 129204361715875) (lf 129204361715875)) (node (lf 112713566560397) (lf 7969903263730184568880) (lf 112713566560397) (lf 112713566560397)) (lf 66527500755045)) (node (node (lf 14429708439) (lf 981877083783725096) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 9150639020528540401750) (lf 1466419) (lf 1466419)) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 6375596059) (lf 9150566939844758159404) (lf 6375596059) (lf 6375596059)) (node (lf 1532061) (lf 8191246156226359771144) (lf 1532061) (lf 1532061)) (lf 16711885015) (lf 3244303))) (node (node (node (lf 9740061023700435124228) (lf 100059182432263) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 1144040757645852724) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044291) (lf 7674728322658879438870) (lf 127008023044291) (lf 127008023044291)) (lf 1013431976446263456)) (node (node (lf 9731940489) (lf 981870486713958428) (lf 9731940489) (lf 9731940489)) (node (lf 11879686315) (lf 9150566957436944203852) (lf 11879686315) (lf 11879686315)) (lf 14966989007) (lf 7181451306)) (node (node (lf 118757994446996) (lf 9150539916047970631720) (lf 118757994446996) (lf 118757994446996)) (node (lf 3557072917) (lf 9150639026026098540640) (lf 3557072917) (lf 3557072917)) (lf 118761551593620) (lf 16712130791)) (node (node (lf 6509830175) (lf 1008906378532012084) (lf 6509830175) (lf 6509830175)) (node (lf 140200551833775) (lf 7674512144379207122956) (lf 140200551833775) (lf 140200551833775)) (lf 51683154018330) (lf 3326235)))) (node (node (node (node (lf 548883) (lf 3277107) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1026932871938015284) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 7969732107153134878732) (lf 15235326147) (lf 15235326147)) (lf 52232909938719)) (node (node (lf 112709673787525) (lf 136347495333899) (lf 112709673787525) (lf 112709673787525)) (node (lf 57727649128485) (lf 8265105215404137693238) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979639883) (lf 7969732118148251156512) (lf 58829979639883) (lf 58829979639883)) (lf 57181383442500)) (node (node (lf 10403111059) (lf 8265105201110486532124) (lf 10403111059) (lf 10403111059)) (node (lf 1450159) (lf 8412724220483030745172) (lf 1450159) (lf 1450159)) (lf 15101206735) (lf 17114685647)) (node (node (lf 837756402579759250) (lf 837764092583641132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220161174) (lf 6124949611188743929864) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122609976631495) (lf 2089087))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 1008923970718318644) (lf 55528357404677) (lf 55528357404677)) (node (lf 14295802051) (lf 7231862348601457147924) (lf 14295802051) (lf 14295802051)) (lf 140202699612375)) (node (node (lf 385035) (lf 1117010364392734806) (lf 385035) (lf 385035)) (node (lf 96768366002312) (lf 9150666024534118629430) (lf 96768366002312) (lf 96768366002312)) (node (lf 1053962173398212802) (lf 972867686445547556) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 531481937547378758)) (node (node (lf 14295474325) (lf 9150638988642703196188) (lf 14295474325) (lf 14295474325)) (node (lf 132503030849709) (lf 9371927891819419615318) (lf 132503030849709) (lf 132503030849709)) (lf 6107619411) (lf 16174948529)) (node (node (lf 86322065875085) (lf 8633995055385167888428) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 6125057697579801018376) (lf 34638576050203) (lf 34638576050203)) (lf 66526963769431) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1053965465221333044) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7010501420816051503126) (lf 1630279) (lf 1630279)) (lf 53332622901328)) (node (node (lf 927837191354318982) (lf 9150341751067296202780) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 9150566947541339553850) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114362968260748) (lf 8191246185913173721150) (lf 114362968260748) (lf 114362968260748)) (lf 66527500754985)) (node (node (lf 118209782210711) (lf 1053934678895394856) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187603) (lf 8634103167064992415834) (lf 3557187603) (lf 3557187603)) (lf 46734814781461) (lf 2023543)) (node (node (lf 10805829787) (lf 8486529189186280128556) (lf 10805829787) (lf 10805829787)) (node (lf 4228341815) (lf 972852293282758664) (lf 4228341815) (lf 4228341815)) (lf 16711885013) (lf 3277077))) (node (node (node (lf 11342520453) (lf 116557292929076) (lf 11342520453) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 1117024657037197364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277897) (lf 6051252716781923729434) (lf 13356277897) (lf 13356277897)) (lf 7181475939)) (node (node (lf 10805715081) (lf 1053928081825628188) (lf 10805715081) (lf 10805715081)) (node (lf 11611234445) (lf 8634103159368411021388) (lf 11611234445) (lf 11611234445)) (lf 1695947) (lf 15772442795)) (node (node (lf 1269787) (lf 9150548923247225389096) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 9150621013826612281444) (lf 4228309031) (lf 4228309031)) (lf 65427317923927) (lf 17114783959)) (node (node (lf 10625756950164884652048) (lf 1080963973643681844) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1144019321196298398) (lf 7010438364923710062604) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 122610245001371) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1117004865827602484) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 765688909446594572) (lf 14161633475) (lf 14161633475)) (lf 105785658228184424664121374)) (node (node (lf 112710479093893) (lf 1144014369970962486) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670217) (lf 9150566945342316298294) (lf 3288670217) (lf 3288670217)) (node (lf 99740291233317385788735498) (lf 7969876233336327274528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 125909316706469)) (node (node (lf 14161240211) (lf 8634058096983858167836) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 9371954912317672259668) (lf 12819226791) (lf 12819226791)) (lf 14027432081) (lf 1144046262452797646)) (node (node (lf 981886983952621714) (lf 1008900880973856812) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 450613) (lf 7674476113383164837896) (lf 450613) (lf 450613)) (lf 122609976533143) (lf 8523595838))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552483) (lf 1080981565829988404) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377182403) (lf 8191093040436098662420) (lf 125908377182403) (lf 125908377182403)) (lf 140202699579551)) (node (node (lf 647215) (lf 1035951066443415563) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 9150503897146556252218) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 7969786166841337839658) (lf 42336231399437) (lf 42336231399437)) (lf 15504007335)) (node (node (lf 10256632915856606773254) (lf 774711498374479912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132503030833297) (lf 9150593984532266614870) (lf 132503030833297) (lf 132503030833297)) (lf 14698586323) (lf 974899)) (node (node (lf 720662262378037388) (lf 8265096202707324796972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32438948806682) (lf 6494001586253917896712) (lf 32438948806682) (lf 32438948806682)) (lf 14564384981) (lf 3260681))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1035953265466703924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 7969786155846221561878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 123710025179345)) (node (node (lf 3288473613) (lf 8412490002516081475612) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 972888577166475338) (lf 5436465227) (lf 5436465227)) (lf 66528037642281)) (node (node (lf 10805764233) (lf 7896026211044618059816) (lf 10805764233) (lf 10805764233)) (node (lf 12550856883) (lf 9150639022727563657306) (lf 12550856883) (lf 12550856883)) (lf 46734747664404) (lf 8121147447)) (node (node (lf 10671579287) (lf 9150638997438796218412) (lf 10671579287) (lf 10671579287)) (node (lf 8523341871) (lf 6051198665889813790732) (lf 8523341871) (lf 8523341871)) (lf 1843417) (lf 3277079))) (node (node (node (lf 1187977) (lf 123154362794036) (lf 1187977) (lf 1187977)) (node (lf 8486322024707295297670) (lf 8264979114614571089974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335813) (lf 7969714100451206758426) (lf 14564335813) (lf 14564335813)) (lf 15504023779)) (node (node (lf 14027071633) (lf 8412535038512355262492) (lf 14027071633) (lf 14027071633)) (node (lf 11611185293) (lf 9150639015030982262860) (lf 11611185293) (lf 11611185293)) (lf 1712209) (lf 16175161575)) (node (node (lf 50031738740763) (lf 9150593959243499175976) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680295) (lf 9372026978707803340900) (lf 34638307680295) (lf 34638307680295)) (lf 65427317907527) (lf 16577650871)) (node (node (lf 10805813393) (lf 954865381221548084) (lf 10805813393) (lf 10805813393)) (node (lf 516145) (lf 7969669056758351577100) (lf 516145) (lf 516145)) (lf 122060489179290) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1053944574500094004) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 6051252709085342334988) (lf 1597507) (lf 1597507)) (lf 53332690034767)) (node (node (lf 352267) (lf 126452897726516) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 8633995060882726027318) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882010476680) (lf 7969849208440028119066) (lf 972891882010476680) (lf 972891882010476680)) (lf 15504007363)) (node (node (lf 1812111379) (lf 8633995046589074866204) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 8412679184486756958292) (lf 4228259887) (lf 4228259887)) (lf 12396644407632502292496) (lf 16175128783)) (node (node (lf 120407194837147) (lf 8855473075661373751336) (lf 120407194837147) (lf 120407194837147)) (node (lf 100617327796375) (lf 9372063008604333998182) (lf 100617327796375) (lf 100617327796375)) (lf 119311441748167) (lf 8121032793))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1026937269984591924) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 7969849200743446724620) (lf 55531042021443) (lf 55531042021443)) (lf 123710025195679)) (node (node (lf 918828891648401540) (lf 1008922873824018516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92919941079177) (lf 8486529194683838267446) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314784459) (lf 7969759141945038684196) (lf 129207314784459) (lf 129207314784459)) (lf 15369535652)) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 8855473099850629562452) (lf 3288703017) (lf 3288703017)) (lf 15101206673) (lf 1144042963649282222)) (node (node (lf 18143888187405) (lf 1116987273641361452) (lf 18143888187405) (lf 18143888187405)) (node (lf 434217) (lf 7969669054559328321544) (lf 434217) (lf 434217)) (lf 9076798002144061571222) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3342681) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 1035947767908483124) (lf 125905424130181) (lf 125905424130181)) (node (lf 14295801989) (lf 6493947550754970746902) (lf 14295801989) (lf 14295801989)) (lf 9371954918370892693662)) (node (node (lf 1695889) (lf 1117018059967332363) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 8855392020763685584954) (lf 129204227498147) (lf 129204227498147)) (node (lf 43985633050636) (lf 8191327239711350259754) (lf 43985633050636) (lf 43985633050636)) (lf 135805189808295)) (node (node (lf 12282159251) (lf 918826688061014056) (lf 12282159251) (lf 12282159251)) (node (lf 1080961229026328720) (lf 9371972927815693402198) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14430134419) (lf 2023651)) (node (node (lf 6375612447) (lf 8634040091381441675308) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 7969849198544423469064) (lf 105015911211163) (lf 105015911211163)) (lf 15101272279) (lf 3244301))) (node (node (node (lf 1122313) (lf 1116978477548142599) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 1053968763756265524) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430101703) (lf 8191210135125922136086) (lf 14430101703) (lf 14430101703)) (lf 1013431976446263456)) (node (node (lf 3288604689) (lf 918820090991247388) (lf 3288604689) (lf 3288604689)) (node (lf 24741830492172) (lf 8634031101774372962380) (lf 24741830492172) (lf 24741830492172)) (lf 6375989319) (lf 1925227)) (node (node (lf 14563942537) (lf 9150503887250951602216) (lf 14563942537) (lf 14563942537)) (node (lf 837769598262853778) (lf 9150612004428334268512) (lf 837769598262853778) (lf 837769598262853778)) (lf 118761551708308) (lf 7986798647)) (node (node (lf 14966841503) (lf 954863182198259764) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866551) (lf 7231790286609372577804) (lf 140200551866551) (lf 140200551866551)) (lf 50033349713947) (lf 3244315)))) (node (node (node (node (lf 286731) (lf 3244337) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 963882476215304244) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 7674566187574735667212) (lf 13356277955) (lf 13356277955)) (lf 53332690001951)) (node (node (lf 80999653353768227677749252) (lf 131948911951883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 8412670160794827784246) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216049288) (lf 7969930273233320935450) (lf 118761216049288) (lf 118761216049288)) (lf 8634112179769926238370)) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9371909876321398472788) (lf 11879702699) (lf 11879702699)) (lf 14027448525) (lf 17114685671)) (node (node (lf 120407194820755) (lf 9372026945722454507560) (lf 120407194820755) (lf 120407194820755)) (node (lf 135801968320663) (lf 5460866824533992112136) (lf 135801968320663) (lf 135801968320663)) (lf 122610110881943) (lf 16712122584))) (node (node (node (lf 873787397950718084) (lf 3260743) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 1117009263874179124) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512599404548) (lf 6051225691885624573972) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140202833862863)) (node (node (lf 385041) (lf 1117009263874179083) (lf 385041) (lf 385041)) (node (lf 96768366002340) (lf 9150620988537844842550) (lf 96768366002340) (lf 96768366002340)) (node (lf 1053955576194228418) (lf 7231979450987862016036) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 57731273252903)) (node (node (lf 14295408787) (lf 9371972895929856196636) (lf 14295408787) (lf 14295408787)) (node (lf 7583703057) (lf 9150666041026793046100) (lf 7583703057) (lf 7583703057)) (lf 1728595) (lf 7584153648)) (node (node (lf 17594132365324) (lf 8412535047308448284716) (lf 17594132365324) (lf 17594132365324)) (node (lf 1405189058061565992) (lf 7969687068957837836296) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 1777753) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 1026913085091496068) (lf 1144034160575987764) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840311429) (lf 7453205264187376533526) (lf 125907840311429) (lf 125907840311429)) (lf 53332690018337)) (node (node (lf 1433759) (lf 756690502795198492) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 8486466146488078221370) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724033677) (lf 8191327243009885143088) (lf 114912724033677) (lf 114912724033677)) (lf 57731273498665)) (node (node (lf 14429905047) (lf 1008898681950601256) (lf 14429905047) (lf 14429905047)) (node (lf 3691421747) (lf 9150666042126304673878) (lf 3691421747) (lf 3691421747)) (lf 1744981) (lf 1859763)) (node (node (lf 4228112407) (lf 8634085127377715462188) (lf 4228112407) (lf 4228112407)) (node (lf 1417373) (lf 7674755336560062316552) (lf 1417373) (lf 1417373)) (lf 15101272277) (lf 3260687))) (node (node (node (lf 1188972292462395396) (lf 100064618266676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127005875314855) (lf 1080992560946430004) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 7674755344256643710998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 123709555343520)) (node (node (lf 10805715085) (lf 1008892084880834588) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 8634085144969901506636) (lf 97318390292621) (lf 97318390292621)) (lf 1712335) (lf 7181254698)) (node (node (lf 118757323341960) (lf 8265105207707556298792) (lf 118757323341960) (lf 118757323341960)) (node (lf 29140413874196) (lf 9150666047623862812768) (lf 29140413874196) (lf 29140413874196)) (lf 1761367) (lf 16712130775)) (node (node (lf 2214830097) (lf 1026920777309929524) (lf 2214830097) (lf 2214830097)) (node (lf 140200551833759) (lf 7969660049559096819724) (lf 140200551833759) (lf 140200551833759)) (lf 50033282596890) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3178809) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1035940071326974004) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 738667311682322444) (lf 13624729795) (lf 13624729795)) (lf 69825364451407)) (node (node (lf 95118293082253) (lf 139647037456436) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751766537) (lf 8486466144289054965814) (lf 2751766537) (lf 2751766537)) (node (lf 58829979607107) (lf 7969759139746015428640) (lf 58829979607107) (lf 58829979607107)) (lf 57181383442468)) (node (node (lf 12013723795) (lf 8634040082585348653084) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8486511196778003169364) (lf 11745452199) (lf 11745452199)) (lf 16174948559) (lf 17114685615)) (node (node (lf 981871590655615122) (lf 918828887084269612) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1107986125593821334) (lf 7010393326728413020168) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122609976631447) (lf 8523792478))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 1026938369496236084) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 7305649324896429572116) (lf 15369543875) (lf 15369543875)) (lf 122610245099679)) (node (node (lf 385031) (lf 1117010363385823243) (lf 385031) (lf 385031)) (node (lf 96768365985928) (lf 9372062982216054931510) (lf 96768365985928) (lf 96768365985928)) (node (lf 1679437) (lf 792724800862027814) (lf 1679437) (lf 1679437)) (lf 531481937547378726)) (node (node (lf 14295408773) (lf 9371999917527620468764) (lf 14295408773) (lf 14295408773)) (node (lf 132503030849705) (lf 8412724221582542372950) (lf 132503030849705) (lf 132503030849705)) (lf 5839151171) (lf 16174940336)) (node (node (lf 88521223348365) (lf 9150503889449974857772) (lf 88521223348365) (lf 88521223348365)) (node (lf 32439015923739) (lf 7010501413119470108680) (lf 32439015923739) (lf 32439015923739)) (lf 66526963769429) (lf 3178761))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 1080987063388209204) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630687883331) (lf 7969732112650693017622) (lf 56630687883331) (lf 56630687883331)) (lf 53332622901280)) (node (node (lf 1187857) (lf 774704901304713244) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 8486511182484352008250) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 7969903271426765963326) (lf 112713499443340) (lf 112713499443340)) (lf 66528037642341)) (node (node (lf 7896026205551422750854) (lf 1080956277062271016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 9150612001129799385178) (lf 3959873587) (lf 3959873587)) (lf 48933972254741) (lf 8523817079)) (node (node (lf 10805829783) (lf 8634103141776224976940) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 5534689831825006821388) (lf 4228341791) (lf 4228341791)) (lf 1777877) (lf 3162391))) (node (node (node (lf 1122437) (lf 117656804573236) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1144046255204073524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335815) (lf 6493974574551758274586) (lf 14564335815) (lf 14564335815)) (lf 7181492323)) (node (node (lf 11879456905) (lf 1116978477548339228) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 9150611993433217990732) (lf 11879686309) (lf 11879686309)) (lf 14966972615) (lf 15772246187)) (node (node (lf 32437539397651) (lf 9150566937645734903848) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228309015) (lf 9371981942711529554020) (lf 4228309015) (lf 4228309015)) (lf 52232775720983) (lf 17114783927)) (node (node (lf 10805829789) (lf 1116992771199516724) (lf 10805829789) (lf 10805829789)) (node (lf 1144019321196232862) (lf 7231799293808627335180) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 120410684874907) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1144026463994478644) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 7969786150348663422988) (lf 15235375299) (lf 15235375299)) (lf 105785658228184424395685918)) (node (node (lf 112711552835717) (lf 1035930175722176523) (lf 112711552835717) (lf 112711552835717)) (node (lf 7046832169) (lf 9371927874227233570870) (lf 7046832169) (lf 7046832169)) (node (lf 113813212455107) (lf 7969885240535582031904) (lf 113813212455107) (lf 113813212455107)) (lf 15369781444)) (node (node (lf 7748434236364146507923) (lf 9150566931048665137180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433767) (lf 8486529211176512684116) (lf 1433767) (lf 1433767)) (lf 132506252353741) (lf 1144046262452797614)) (node (node (lf 1286173) (lf 1026915279751774252) (lf 1286173) (lf 1286173)) (node (lf 3691421737) (lf 7969624018563054534664) (lf 3691421737) (lf 3691421737)) (lf 135804653068439) (lf 17114783967))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130211) (lf 1117010363385823284) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295867589) (lf 7969759133148945661972) (lf 14295867589) (lf 14295867589)) (lf 9371954918371161194702)) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 7896161328929044070458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 792726999885283370) (lf 44535388872717) (lf 44535388872717)) (lf 127008828350631)) (node (node (lf 10256777031044682629126) (lf 8412490009113151242280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132503030800529) (lf 9371954913417183887446) (lf 132503030800529) (lf 132503030800529)) (lf 14295916739) (lf 811091)) (node (node (lf 1302559) (lf 8634031084182186917932) (lf 1302559) (lf 1302559)) (node (lf 12819325107) (lf 747672311913824264) (lf 12819325107) (lf 12819325107)) (lf 136903762043093) (lf 3293449))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 1053967664244621364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504854511622) (lf 792716004769005590) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 123710025179297)) (node (node (lf 5435957261) (lf 8633850931400998748188) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 9371972912422530613306) (lf 24741897609229) (lf 24741897609229)) (lf 5436465223) (lf 13282160193960349040680)) (node (node (lf 14563942551) (lf 8855256902879259574312) (lf 14563942551) (lf 14563942551)) (node (lf 12282388643) (lf 9150666044325327929434) (lf 12282388643) (lf 12282388643)) (lf 48384216432660) (lf 8523800679)) (node (node (lf 12819095707) (lf 9150666019036560490540) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 6124985642184786214924) (lf 69823216705591) (lf 69823216705591)) (lf 16711950553) (lf 3293463))) (node (node (node (lf 11342585993) (lf 123151745187851) (lf 11342585993) (lf 11342585993)) (node (lf 1384489) (lf 8412553067204515938358) (lf 1384489) (lf 1384489)) (node (lf 14027366537) (lf 7969732114849716273178) (lf 14027366537) (lf 14027366537)) (lf 15772459235)) (node (node (lf 14027202705) (lf 8633895967397272535068) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 9150666036628746534988) (lf 792728653582860428) (lf 792728653582860428)) (lf 62128917192783) (lf 17114734827)) (node (node (lf 50031738707987) (lf 8486529186987256873000) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 9372063007504822370404) (lf 34638307581975) (lf 34638307581975)) (lf 52232641372183) (lf 9372063017957162926262)) (node (node (lf 15100813469) (lf 981886979388424244) (lf 15100813469) (lf 15100813469)) (node (lf 516129) (lf 6051225687487578062860) (lf 516129) (lf 516129)) (lf 120410617757850) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 1080966172666970164) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 6493974566855176880140) (lf 4765294659) (lf 4765294659)) (lf 69825498701915)) (node (node (lf 614411) (lf 126450682724363) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 9150503894947532996662) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362498449544) (lf 8191210137324945391642) (lf 114362498449544) (lf 114362498449544)) (lf 15504007331)) (node (node (lf 3422724115) (lf 9150503880653881835548) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 8486466160781729382484) (lf 3154468903) (lf 3154468903)) (lf 12396716465226540220432) (lf 16175128751)) (node (node (lf 120407060603027) (lf 9150620980841263448104) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 9150666053121420951658) (lf 105015642742935) (lf 105015642742935)) (lf 119311441748119) (lf 66528373178456))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 55528357404707) (lf 1035944469373550644) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 909804097522712588) (lf 55531042086981) (lf 55531042086981)) (lf 123710025162959)) (node (node (lf 918828892453732493) (lf 1053958868151468043) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 8634103147273783115830) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314800843) (lf 765702103586127908) (lf 129207314800843) (lf 129207314800843)) (lf 1892455)) (node (node (lf 46732801122309) (lf 8634103132980131954716) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695672361) (lf 9150621005030519259220) (lf 62125695672361) (lf 62125695672361)) (lf 16174948497) (lf 1974385)) (node (node (lf 17594132414484) (lf 1144008871808237612) (lf 17594132414484) (lf 17594132414484)) (node (lf 991285) (lf 8191029983444245594120) (lf 991285) (lf 991285)) (lf 9076770979996205891734) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 1053962166686400564) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 7010456384819777716246) (lf 15369543813) (lf 15369543813)) (lf 9371950412022486253726)) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 9150539925943575281722) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 972870984980430890) (lf 114912724082885) (lf 114912724082885)) (lf 1108012517094375590)) (node (node (lf 14429642899) (lf 954855485616848936) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026295952) (lf 9150621006130030886998) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14698569923) (lf 2023635)) (node (node (lf 2080595991) (lf 9150548925446248644652) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 7453367386077380771848) (lf 855786745484361882) (lf 855786745484361882)) (lf 16711885015) (lf 3162383))) (node (node (node (lf 9740061023700435124228) (lf 1116978478555529244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 1080990361923141684) (lf 127004935774371) (lf 127004935774371)) (node (lf 15503843527) (lf 855766399552307222) (lf 15503843527) (lf 15503843527)) (lf 123709958062240)) (node (node (lf 5436088337) (lf 954848888547082268) (lf 5436088337) (lf 5436088337)) (node (lf 26391299260428) (lf 9150539935839179931724) (lf 26391299260428) (lf 26391299260428)) (lf 14027448523) (lf 58830516477995)) (node (node (lf 87970997764232) (lf 7896161319033439420456) (lf 87970997764232) (lf 87970997764232)) (node (lf 3557187621) (lf 9371972933313251541088) (lf 3557187621) (lf 3557187621)) (lf 972894631594852500) (lf 7986667575)) (node (node (lf 8191210140627843104918) (lf 963870381587218484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866543) (lf 7305577262904345001996) (lf 140200551866543) (lf 140200551866543)) (lf 51683154083914) (lf 3277083)))) (node (node (node (node (lf 548875) (lf 3309873) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 981896874993221684) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 7969714092754625363980) (lf 13624713411) (lf 13624713411)) (lf 52232909938767)) (node (node (lf 81000833945388945089052676) (lf 136347495333895) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670245) (lf 8634031089679745056822) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 8191327230915257237530) (lf 1663051) (lf 1663051)) (lf 1876069)) (node (node (lf 12013707411) (lf 8634031075386093895708) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 8265123246295321624660) (lf 11879702695) (lf 11879702695)) (lf 123709085573325) (lf 15772475599)) (node (node (lf 120409073901723) (lf 9372062974519473537064) (lf 120409073901723) (lf 120409073901723)) (node (lf 855784546461073558) (lf 5682227753418909384712) (lf 855784546461073558) (lf 855784546461073558)) (lf 135804250415303) (lf 16712122584))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 1144030862041055284) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565911115702276) (lf 6051252713483388846100) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 140202833862815)) (node (node (lf 647185) (lf 1008923973335646294) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 9150639002936354357302) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398221003) (lf 7969903257133114802212) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 56631493189671)) (node (node (lf 117108525670547) (lf 8634112140179386712092) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 9372062998708729348180) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5839167571) (lf 7583957040)) (node (node (lf 88521223397525) (lf 8633895976193365557292) (lf 88521223397525) (lf 88521223397525)) (node (lf 1531963) (lf 7453205256490795139080) (lf 1531963) (lf 1531963)) (lf 53332287348821) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 1026943867054456884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 7969714098252183502870) (lf 125908377182341) (lf 125908377182341)) (lf 53332689952801)) (node (node (lf 1695903) (lf 6862945485923151052828) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 9150548933142830039098) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114362968260804) (lf 8191237178713918963774) (lf 114362968260804) (lf 114362968260804)) (lf 66528037642343)) (node (node (lf 100615985488019) (lf 1026913080728518696) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 9372062999808240975958) (lf 3959857203) (lf 3959857203)) (lf 48933972369477) (lf 1728691)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 12483657884) (lf 909801898499457032) (lf 12483657884) (lf 12483657884)) (lf 136904298930389) (lf 3293455))) (node (node (node (lf 1188972292932182022) (lf 100059182432267) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 127005875298467) (lf 1117021358502264884) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027382981) (lf 7969903249436533407766) (lf 14027382981) (lf 14027382981)) (lf 1859683)) (node (node (lf 11879456909) (lf 1026906483658752028) (lf 11879456909) (lf 11879456909)) (node (lf 11611234469) (lf 9150593979034708475980) (lf 11611234469) (lf 11611234469)) (lf 13893198023) (lf 58830449360938)) (node (node (lf 118757994446984) (lf 8412679160297501147176) (lf 118757994446984) (lf 118757994446984)) (node (lf 1499191) (lf 9372063005305799114848) (lf 1499191) (lf 1499191)) (lf 52232775721043) (lf 16712130743)) (node (node (lf 6509830173) (lf 1035927976698888244) (lf 6509830173) (lf 6509830173)) (node (lf 860289795624386718) (lf 8191020978444014092300) (lf 860289795624386718) (lf 860289795624386718)) (lf 122610245066955) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1053954470104891444) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 6494019602851450667020) (lf 14161600707) (lf 14161600707)) (lf 69825364418591)) (node (node (lf 112710479126669) (lf 963870384875814966) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046766629) (lf 8634040096878999814198) (lf 7046766629) (lf 7046766629)) (node (lf 99739700883462732043010058) (lf 7969786161343779700768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 55531914428452)) (node (node (lf 14161207443) (lf 9150548916650155622428) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8855446078252865290324) (lf 12819226795) (lf 12819226795)) (lf 15101206733) (lf 17114652879)) (node (node (lf 981886983952629915) (lf 954857684640104492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1107989974220062870) (lf 7231754255613330292744) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 118211661586583) (lf 8523792446))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 1035945568885194804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289283) (lf 7674584206371291693076) (lf 117111747289283) (lf 117111747289283)) (lf 140202699612319)) (node (node (lf 385055) (lf 1053962166686400523) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 8633995063081749282874) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 855775195645329446) (lf 44535388921925) (lf 44535388921925)) (lf 531481387455791142)) (node (node (lf 954848892909928580) (lf 9150666010240467468316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318390276241) (lf 8486511197877514797142) (lf 97318390276241) (lf 97318390276241)) (lf 5839151123) (lf 974947)) (node (node (lf 10805813389) (lf 9371864818334892130348) (lf 10805813389) (lf 10805813389)) (node (lf 34088820293674) (lf 738665112659066888) (lf 34088820293674) (lf 34088820293674)) (lf 1549304248956297302) (lf 3211529))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 1117015860944044084) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512300269574) (lf 747680008495218710) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 53332622835744)) (node (node (lf 1140957193) (lf 7527046286976412385308) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 9150593969139103825978) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 8191327250706466537534) (lf 114362968211596) (lf 114362968211596)) (lf 62129454227497)) (node (node (lf 10805764245) (lf 1116985074618105896) (lf 10805764245) (lf 10805764245)) (node (lf 3959840803) (lf 9371972930014716657754) (lf 3959840803) (lf 3959840803)) (lf 48384216547396) (lf 8121147495)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 8523341883) (lf 5682263784414951669772) (lf 8523341883) (lf 8523341883)) (lf 16711885013) (lf 3211543))) (node (node (node (lf 11342520453) (lf 119855827861556) (lf 11342520453) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 1144050653250650164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382921) (lf 7305631313796454940698) (lf 14027382921) (lf 14027382921)) (lf 6913024067)) (node (node (lf 14026940553) (lf 1144000075715215388) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 8855473095452583051340) (lf 97318390243469) (lf 97318390243469)) (lf 1695943) (lf 129207851638955)) (node (node (lf 50029725442067) (lf 8412724196293774934056) (lf 50029725442067) (lf 50029725442067)) (node (lf 7986470967) (lf 9150639028225121796196) (lf 7986470967) (lf 7986470967)) (lf 48934106488855) (lf 16577781975)) (node (node (lf 123705863954589) (lf 1144014369366392884) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019320927797406) (lf 7453160222693544607756) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 122060489244874) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 963886874261880884) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 792710507210866700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 105785658223678075989245982)) (node (node (lf 112711552966797) (lf 1116994971229945914) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128457) (lf 8412724203990356328502) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 7969903254934091546656) (lf 120410416455883) (lf 120410416455883)) (lf 15369781412)) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 8634103163766457532500) (lf 1564847) (lf 1564847)) (lf 123709085556881) (lf 1080992568866095278)) (node (node (lf 18143888236565) (lf 1035922479140732972) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623157) (lf 5682263782215928414216) (lf 8120623157) (lf 8120623157)) (lf 135804116066455) (lf 17114783935))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 1144031961552699444) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 7969786154746709934100) (lf 15369609413) (lf 15369609413)) (lf 8265145767599913156766)) (node (node (lf 1187975) (lf 1117015860944044043) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099844) (lf 7969849217236121141290) (lf 43985633099844) (lf 43985633099844)) (lf 16577781959)) (node (node (lf 10256777044238822162438) (lf 9150359772062875484200) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 797232803100295312) (lf 8486529212276024311894) (lf 797232803100295312) (lf 797232803100295312)) (lf 14295916691) (lf 811059)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 7969786148149640167432) (lf 12819325099) (lf 12819325099)) (lf 14564384981) (lf 3326217))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 1080989262411497524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 7305766419586253045782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 123710025113761)) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 9150620990736868098106) (lf 26941055082509) (lf 26941055082509)) (lf 6376005711) (lf 13282196222757368004648)) (node (node (lf 14563860617) (lf 9150404808059149271080) (lf 14563860617) (lf 14563860617)) (node (lf 12282388627) (lf 9372063002007264231514) (lf 12282388627) (lf 12282388627)) (lf 119311307530437) (lf 8523800663)) (node (node (lf 14966579355) (lf 9372062976718496792620) (lf 14966579355) (lf 14966579355)) (node (lf 96114251522628260181950494) (lf 6272559594774731063308) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2040025) (lf 3326231))) (node (node (node (lf 1384585) (lf 125351036878855) (lf 1384585) (lf 1384585)) (node (lf 2751782949) (lf 8486340043499488362550) (lf 2751782949) (lf 2751782949)) (node (lf 14564237449) (lf 7969759136447480545306) (lf 14564237449) (lf 14564237449)) (lf 15369789635)) (node (node (lf 7674638256168252833928) (lf 9150404801462079504412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 9372062994310682837068) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 16175161551)) (node (node (lf 85231410240267290920763402) (lf 8855464068462118993960) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161703) (lf 9150639029324633423974) (lf 65425170161703) (lf 65425170161703)) (lf 4353854988144777773126) (lf 2039929)) (node (node (lf 123705863938193) (lf 1008908577555300404) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228259873) (lf 6493947545257412608012) (lf 4228259873) (lf 4228259873)) (lf 999919527894007962) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 1116994970222805044) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7231844329804901122060) (lf 5033730115) (lf 5033730115)) (lf 53332690034719)) (node (node (lf 1155085) (lf 128651921014836) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 7896161326730020814902) (lf 2751782921) (lf 2751782921)) (node (lf 118760544960648) (lf 855768598575562778) (lf 118760544960648) (lf 118760544960648)) (lf 15772442819)) (node (node (lf 1812127763) (lf 7896161312436369653788) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 8855401042256591503444) (lf 4228243499) (lf 4228243499)) (lf 12396716473473078771728) (lf 17114734799)) (node (node (lf 120409073885339) (lf 9150638995239772962856) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322663) (lf 9372063010803357253738) (lf 135802505322663) (lf 135802505322663)) (lf 122610110881991) (lf 16712122584))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 1053958868151468084) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 8191327223218675843084) (lf 55531042021381) (lf 55531042021381)) (lf 140202833862871)) (node (node (lf 918828892453707908) (lf 1117009263874179079) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 9150611981338590085174) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314768067) (lf 7969786163542802956324) (lf 129207314768067) (lf 129207314768067)) (lf 57731273482311)) (node (node (lf 10182836931262867980292) (lf 8855464061865049227292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7583703085) (lf 9371981933915436531796) (lf 7583703085) (lf 7583703085)) (lf 132506252353681) (lf 62129454063665)) (node (node (lf 17594132414476) (lf 7896026213243641315372) (lf 17594132414476) (lf 17594132414476)) (node (lf 8120606761) (lf 5903651732698609958920) (lf 8120606761) (lf 8120606761)) (lf 9076798002144061472918) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 774711505958748292) (lf 1080983764853276724) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377247941) (lf 7969687076654419230742) (lf 125908377247941) (lf 125908377247941)) (lf 1843297)) (node (node (lf 1433735) (lf 1117019159478976523) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 8265105217603160948794) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 7969849220534656024624) (lf 114912724082829) (lf 114912724082829)) (lf 62129454243941)) (node (node (lf 12282224791) (lf 963862685005807656) (lf 12282224791) (lf 12282224791)) (node (lf 1080961228892078224) (lf 9371981935014948159574) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14698569875) (lf 2023603)) (node (node (lf 4228112411) (lf 8634058105779951190060) (lf 4228112411) (lf 4228112411)) (node (lf 1532077) (lf 7674728314962298044424) (lf 1532077) (lf 1532077)) (lf 1777879) (lf 3211535))) (node (node (node (lf 1188959098322862084) (lf 1116978477548142603) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 100617059377319) (lf 1117019159478976564) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 7453367393773962166294) (lf 15503909063) (lf 15503909063)) (lf 123709957996704)) (node (node (lf 5436219409) (lf 963856087936040988) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292645) (lf 9150548943038434689100) (lf 97318390292645) (lf 97318390292645)) (lf 14027448519) (lf 7181451338)) (node (node (lf 972865490509791368) (lf 8265096200508301541416) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3557187605) (lf 9150621011627589025888) (lf 3557187605) (lf 3557187605)) (lf 117112082825364) (lf 17114800375)) (node (node (lf 1318945) (lf 981884780365135924) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 7453151215494289850380) (lf 140200551866527) (lf 140200551866527)) (lf 51683154083866) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3326257) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1008918473160097844) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 720652913172807692) (lf 14161584323) (lf 14161584323)) (lf 69825364451415)) (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979623499) (lf 6493992592248802672672) (lf 58829979623499) (lf 58829979623499)) (lf 57731139018789)) (node (node (lf 14161191059) (lf 9150539909450900865052) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 9150566961834990714964) (lf 12819243183) (lf 12819243183)) (lf 132505178595533) (lf 15772475567)) (node (node (lf 120409073868947) (lf 819749693805723692) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 5903588682303826657288) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 119311441649815) (lf 2040024))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 981902372551442484) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 7969714097152671875092) (lf 13758931139) (lf 13758931139)) (lf 122610245099727)) (node (node (lf 253963) (lf 1117010363385823239) (lf 253963) (lf 253963)) (node (lf 92919873962120) (lf 9371999931821271629878) (lf 92919873962120) (lf 92919873962120)) (node (lf 1053962173263995074) (lf 8191327236412815376420) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 65427854647335)) (node (node (lf 10537312389) (lf 9150620974244193681436) (lf 10537312389) (lf 10537312389)) (node (lf 97318524526761) (lf 9150566962934502342742) (lf 97318524526761) (lf 97318524526761)) (lf 6107603027) (lf 62129386946608)) (node (node (lf 10805813403) (lf 9150404810258172526636) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115755) (lf 7969714090555602108424) (lf 34638576115755) (lf 34638576115755)) (lf 66526426882133) (lf 3318163))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284316102788) (lf 1035951066443415604) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172895966150788) (lf 6125057705276382412822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 53332287299617)) (node (node (lf 1695919) (lf 8412471988117571960860) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 8634058113476532584506) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 936861435992506508) (lf 7969885257028256448574) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129454243881)) (node (node (lf 118209782145171) (lf 1035920280117477416) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187619) (lf 9150593986731289870426) (lf 3557187619) (lf 3557187619)) (lf 48933972369429) (lf 135255098540210)) (node (node (lf 6375858207) (lf 9371954890327439704108) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 8191327221019652587528) (lf 1564735) (lf 1564735)) (lf 15101272277) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 102263641554996) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005875364007) (lf 1144042956669141044) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253893) (lf 8191327228716233981974) (lf 14564253893) (lf 14564253893)) (lf 6913040483)) (node (node (lf 14026940557) (lf 1035913683047710748) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 8486529206778466173004) (lf 95119232770189) (lf 95119232770189)) (lf 14966972619) (lf 15772442827)) (node (node (lf 118757994430600) (lf 8855401018067335692328) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228309043) (lf 8855473108646722584676) (lf 4228309043) (lf 4228309043)) (lf 52232775721031) (lf 17114783975)) (node (node (lf 6509830161) (lf 1053942375476805684) (lf 6509830161) (lf 6509830161)) (node (lf 1144019321196298414) (lf 666609717644263436) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 122610245066907) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3326265) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1080976068271767604) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 7969759128750899150860) (lf 15235342531) (lf 15235342531)) (lf 105784551419033653416149022)) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112224777) (lf 9150548930943806783542) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 7969849211738563002400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57181383196708)) (node (node (lf 12013756563) (lf 8412697168098940895260) (lf 12013756563) (lf 12013756563)) (node (lf 1433771) (lf 9150593983432754987092) (lf 1433771) (lf 1433771)) (lf 16174948557) (lf 17114652847)) (node (node (lf 981886983818403986) (lf 963864884029063212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653868811560468630) (lf 7453115184498247565320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 135804653068487) (lf 69826907979838))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1053959967663112244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 7969732111551181389844) (lf 125907840311491) (lf 125907840311491)) (lf 140202699579599)) (node (node (lf 647199) (lf 1117012563415990362) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 8855355991966666555450) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 8191327237512327004198) (lf 44535388921869) (lf 44535388921869)) (lf 15504007367)) (node (node (lf 1237015) (lf 9372062967922403770396) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 8855446079352376918102) (lf 132503030833321) (lf 132503030833321)) (lf 14430150867) (lf 974931)) (node (node (lf 10537312397) (lf 7896161321232462676012) (lf 10537312397) (lf 10537312397)) (node (lf 34088820293658) (lf 6272640657369000624136) (lf 34088820293658) (lf 34088820293658)) (lf 123709622509781) (lf 3227913))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 1144037459110920244) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 7969759134248457289750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 53332220182560)) (node (node (lf 2214731789) (lf 7822194192156302082076) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 8634103149472806371386) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 936859780147445834) (lf 1695823) (lf 1695823)) (lf 66527500738601)) (node (node (lf 10134659209) (lf 1144006672784982056) (lf 10134659209) (lf 10134659209)) (node (lf 92484965266054652776169490) (lf 9150621008329054142554) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 48384216547348) (lf 8121147479)) (node (node (lf 14966595743) (lf 9150620983040286703660) (lf 14966595743) (lf 14966595743)) (node (lf 8523341879) (lf 5903624713299868942348) (lf 8523341879) (lf 8523341879)) (lf 16711950553) (lf 3227927))) (node (node (node (lf 11342585993) (lf 123151745187847) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447494) (lf 7822257256844736544822) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564253833) (lf 7453205266386399789082) (lf 14564253833) (lf 14564253833)) (lf 6913024035)) (node (node (lf 11879587985) (lf 6863008536317934354460) (lf 11879587985) (lf 11879587985)) (node (lf 11879686285) (lf 9150621000632472748108) (lf 11879686285) (lf 11879686285)) (lf 1827023) (lf 129207784521898)) (node (node (lf 50031738724379) (lf 8855446054063609479208) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 9150666049822886068324) (lf 3691307031) (lf 3691307031)) (lf 52232641470535) (lf 16577781943)) (node (node (lf 15100813471) (lf 918836583665713204) (lf 15100813471) (lf 15100813471)) (node (lf 9371806279240076607646) (lf 7674521151578461880332) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122060489244826) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 981901273039798324) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 7231979437793722482700) (lf 1613893) (lf 1613893)) (lf 123710025195735)) (node (node (lf 774704907479523460) (lf 1035940071326973963) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7046766601) (lf 8634085132875273601078) (lf 7046766601) (lf 7046766601)) (node (lf 129206509478091) (lf 7010510435711887654948) (lf 129206509478091) (lf 129206509478091)) (lf 125909249589412)) (node (node (lf 46732801122323) (lf 8634085118581622439964) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 9150611997831264501844) (lf 1450033) (lf 1450033)) (lf 132505178579089) (lf 1144046262452601006)) (node (node (lf 18143888236557) (lf 1053936877918650412) (lf 18143888236557) (lf 18143888236557)) (node (lf 450601) (lf 5903624711100845686792) (lf 450601) (lf 450601)) (lf 9076798002144061571270) (lf 17114587327))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 1008926169741606964) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758931077) (lf 7969849205141493235732) (lf 13758931077) (lf 13758931077)) (lf 9371954918371161194654)) (node (node (lf 1302673) (lf 1117018059967332359) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8486457139288823463994) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633099788) (lf 7969876238833885413418) (lf 43985633099788) (lf 43985633099788)) (lf 16577781927)) (node (node (lf 10256777044239291965446) (lf 819747494782468136) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1080961229026328744) (lf 8634103164865969160278) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14698602707) (lf 679987)) (node (node (lf 2214846487) (lf 9371900847131911159852) (lf 2214846487) (lf 2214846487)) (node (lf 12550758555) (lf 792708308187611144) (lf 12550758555) (lf 12550758555)) (lf 15101272279) (lf 3178765))) (node (node (node (lf 1368199) (lf 85770967089180) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1117018059967332404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 7453340372176197894166) (lf 14430036163) (lf 14430036163)) (lf 123709622460577)) (node (node (lf 3288473609) (lf 819740897712701468) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309604) (lf 9150666026733141884986) (lf 26391299309604) (lf 26391299309604)) (lf 5302214727) (lf 13282196226605860044840)) (node (node (lf 10805747849) (lf 8412553059507934543912) (lf 10805747849) (lf 10805747849)) (node (lf 12550824099) (lf 8486529217773582450784) (lf 12550824099) (lf 12550824099)) (lf 117112149942421) (lf 8523800631)) (node (node (lf 12819095703) (lf 837769590141796404) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309487) (lf 6493920523659648335884) (lf 105015911309487) (lf 105015911309487)) (lf 1794139) (lf 3162395))) (node (node (node (lf 106507) (lf 125353386082356) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 9150422830154240180278) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335753) (lf 7969786158045244817434) (lf 14564335753) (lf 14564335753)) (lf 15369789603)) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 8043744303011894837332) (lf 3288719403) (lf 3288719403)) (lf 62127843418129) (lf 16175161519)) (node (node (lf 85232590957989897410068490) (lf 9150611973642008690728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 9150666050922397696102) (lf 105015642841255) (lf 105015642841255)) (lf 4353854988144777773078) (lf 8121147497)) (node (node (lf 15100813457) (lf 1026922976333217844) (lf 15100813457) (lf 15100813457)) (node (lf 401441) (lf 7010456379322219577356) (lf 401441) (lf 401441)) (lf 1826911) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p36186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x212640e884c90872074421483f903a20fa420c84b10a50d5e42b83569043215c424481190ae21023d3c85d0f4d1fbe42e88208f5b21743f7435790220d5a00ac7ad00291ea63d480148f4f1e9c00a47a38f4600526f6c0571bd9359608380551ac936b602f8dac8b771dac2dd4ce780be339a138c05f04e109e602f827884eb017c13a427380be09ca13bc05f04ed054e02e815299bf017c66f4e19863a366270bc687005538562e287e58ed61e1a0bec083038e0ec43f2817c9b6f071c02b837b1b6d11ae030846a9aa70a0c6a947e58fca0afa6e0c6410c86200e29f85fa8fcb200c3f24d5381be356a3fccdc10ff120661bb8d5a8feb0c240e383b11aa60f743fa8859103120de40e88369c27145c26647df90b61f7a708c10b0055383e1a687409c1b074c0684e0b8052113a704c4670b49381e18683448fff1ffc15f47cb862e1c8a2f1c5e30e8102ee3e580ba9c0b17643354e0381f6139c0684e0181f637fe27480d08f7f1efc0474dfb89ea03423ebc5210cd51f4607980d08f93215c3e847c580a602ec02987c50f92216c42c87b30fae01946fd81389bfb14843994dfb84f60db41384df9810636426fbc8250f6537d63f088269be717643304df181de02926f7c0ef013d37b61828d52861703ec185483390ba20ca185c30b01a101a602980bb0f8a216c3d98069000a093a19cc33901a137ae02580a09aeb02ec6ba813a9bd30e141fb4de780be0c340684de58a361cca6edc1c70102376a6f1c6470a05378602480a69bbf191c2834ddd86f6356a6edc10706f636426ecc51901a11eae06f84df0f55361e26c80531b0d375e02984569bab0c5c169406780a6001c03347cf8f9e02ea6e9c04b013d3746029813a9b9f193467b47ab853a014c3d547af8af6138c3d7845a9b9b1f1405d406d80a601b2127c24f04b535466a8806c9b97037414183011ab5372602980669b8f014c01980669aff19342834d5b80a635fc42587f904b2003c0028d5a9aff014c3dd87db1afd206e42b881a9b8b35dc3f14d5f802a02ec6af87a6900b212c4024dc386221c8a411c859104520be40e882e9b83212c3f347bf8f7e02ea6dfc211048d1f1e3e380ba99ef02ec2838cf70f8936f6026820f048d36e602980d51b7136ee05f833c9b73022c03387c38f6e1f0a6dbc10702710aee1d882ba9b6b14c430085e69a97017c6a54db381060aea6d8c30d0679200e42b88029b1f03b417a8d8e9b5f085c18982d29b5b0c341384d4b861a352a6d5cd7710011f363e680ba9b53099c1c74da784d60e3a6d2c75d1b4718243cb4da183b60fda6cfc31d07e536761a983db076d35be0758d6e9b37132c0514d9989d603426cbc4f70c811ec607487b08fff02ec6af87fe8ffb216c3fe4d958cb216926c9c8590fe91ede42c87b69b23015405d8d75028120263ff880906591f0642e87c0900f201c1964d8f8092027a6c4c239055535c642e87fe8fe3015c6c447bf8f8a216c3df47b1807e027a3d7c82f01761ec43e747a58fe21fe43d287af0f6620b46b848298f9202ea3d5c0bb0f8a1f243d287ab0f6620a46b8cd7100d1363642c88289b171fe4425882c9b13082c12d4d878812115a6c2c4090af611726c1c02f01aa35aa6c0c05501be0a6405d87c50f921e943d587b30fae35fe03280030271202642e88089afb07541f94d7b89ca03426bccd75017535ce6b980ba9aef21643eb4d758fae21643e44d738f96345409c480d8f5e20326b8c00708ad35be0d98d4e8fa7216c3e94d6d80aa00c406e8d6b80ca354605d8d510f6535a642b87e49acf0c541f94235846a1fc26b2c1c50271358e42d87f08fc321743f04d49817e3522412c85b1049358605d87e11abf21743e34d5d861e0fca3ecc7d910ae1fda6adc13900ca35663e9823590b61eca01cc369007208d26abc7af0ff1355618c8392849f1fe405d87af0f990926124801b049d354e1058258900f02ec4038d5190b61f126a7c047013d353602f83191a97083c1384d4981820fca6a3c7530f29351600e8029048d350e27c84cc9a8313cc32243f189e619821f7c3f101960fba3c5c43b0ac116ee2dd878a9a7f086410d874e9a7b17443c34d3b80fa0ac269cc14b072534de0bb81a49a6b1d4c3cb4d338a4a0342698c3a5133534be688802a9a5b1d7c3cb4d2b8a6e16f4694c1310ac5349e3b487889a4b03dc19e4d23843e348618b82ce9a3f0c541664d1d86260b3a214c429002a207c42d87a29a37128c26642ed84220bb416645a78826169a68cc4ed082612c257acaf50d8e1b4c57b4af595f61b2457a4d179056345642b87d89a2703240154d11842608543a74d0f89de12c2686c7330622342e27b80d09a13043c2a44d078e861d242d1478d8ed21e32682c9c5078e2b32422c85b1089340e05e80c5040134062eb878e99ff1d9c3c54cfd8196080267dc0f7068533e64128cf790b620e22d3c4ed095116862d387450b4133d623685a08c7f103467a463b8c7e033431d4cf5898a33ce27284a899e3164c2c0816899df123c2f242d1862e0b42676c21705991bae24786ea99d71d343a2826b072533a624785ea99cf1b0466f4b378a22148c0684b158232064a583cb07162a16bc59b4b078b6216cc5834ce58a7614f40154ce3864e1cba670c35307a20ed266fc217062609e266ec6010a62179266dc32705bd) (ReplayFast.packedGroup 6 0xadc1da4f4f843a087c3a74f0b9e160f2c0504f4d8c8602fc2944f4b8cb6190a7a4c0fb0a513d1e0838d749e8b21842584f438612073c41444158b2a10542354f418c92186a79fc1db0786064279ec75b0f293cee07b8f3983aa034279bc0f703ae0342659c21105992efe79b8bbf050e32ca79bc29b05020a645dd4f3588be00aa796c05d1e593b3629f8ecc9e6719c434a4f31896e12d45f14f2f8cde19cc5524e939d261152796c0610b413cae07c80eb17d13a7626d8e9d08b51f0e360827881171f0c0454f2981c213646ba4f27862a0342080c101020e2f526bac0551ae93c96028802a9e471a0c790c7770e9d3c7e06180c10f3e1c7a15ec2ff040e0b5c15e4f1d83b204440a94d79837e35e409f4f1b83b60f0c78cc31507d93c5e1e18d1e868f03b4051433f868e030419f4eab9d563c5c4aa86d514bd3c5e36c86d312993aae53889530dae2972463c52d117316b42ab489f8cde1a4a44dc3d71a5922163b6878890c314fc2fb45db821606421dcc3b910c20204042807f034e079c2ed889b117219ac27c8515097e227a2edc3b910c2176c75588b88bb722142ed88c69e2b10ec2b44f138a721e2a788c5390ac13c3e07785289e1b1d143c34f0b81de028a784c6050ca53c1e29c85629e0b128c7414f03884a1302780c6091b4a3bfe1fd86529dfb172c2b14efb8a72159a2d4c7790b513be63bc83909def107c2aa4ef58a6e1592779c4410ad13bc62ff87929ddf01f40b74eed8a6e158a775c5151a353ba625185fa8cc707ec3314ee78b961582772c4470d413b8e3bc8eb182960e421dcc3b91d613b862ff85f69dbf16ac3304edd894617d276dc5171db3171c76bc07d09153b5633e869a9da71de40a58ed18b8e168a767c779029616f42d14ecd830e17da765c4410d353b2633f802a9d8f10f426a4ec58cfe19f40154885874a2212761c5390be90ce63a285f486630cc419c4ec183fe03420fec70901a107d60fe81f501a13afe19382e09d7b0c7438e4ebb824606a275cc4f91be53ade2e586609d5311b42b0489b87723aa444d4eb58cf61a721dcc08101060ee41a688849d670d341dc4eb18792226a757c211059d3ab627e84be9d57020403f8ea69d53020403f83c910c23a9e0f681a69d4b19c437645eb8a5e17aa6d0c31507863682751c057105a36346ab88290016096a642c019048d0f761d883dc989312b4258840d09a9311662281c51d4531166248c45039a3212624c1cb038e073c6244e4d81f23932751c1c9038e318a750c4091d3f115c74ecdf700c93a6e27981d10b222c542f781fd0c793a660eb80f91bfd3a5e02a857b10ba345c0a04e958066037c14e80649d2737dc6e44bad9d262eb406a8c089d27037406b8b969d2300fc0504e8f86221cc4275871c9d1b18bc29f85f49d1707640888190962b17bc58a4e8986e604e23f5c5d90cd107c604587eb03e13a1e3a78d11005619f41264e8583960dec09c4e838a7e187c2fa458b82a6162c0b74e81821607440d681908dbf1e0c36f4e7f8322065408c85f49cfb0b5c103880890030c1410583b106f6200273dc5bf0cc139e62b981409c2f1a2470b4e778d6e1af43a74e7588d61212739c43b099939c618783429cdf189c3304e6d899a028a735c417082a1d3a3ffc083060e0ec43ff4db786f636dc3ec82589cd30a1c6f64e67806201aa732c47f02d1200640082be9cc701740ef80d09cc3358c7294e5f8ee2189c3d0408d805e12ec6e487c3011939763de883f0a0d396e33d869a9cb30f241f94e5787f631da72ac3110679312e1fd8c4a97832f041fd8bac9ca70dc46f64e0d80ba3832728c66f0d29393e2ef817e9c9b19741004e4b861e078c7004d0b83c6342a724c5b90a6e1e2a723c40508a91bf637e80d09c8b1ecc0364e438212054a70cc1df00ba3862720c1f1011a1fae3e087ea9c7f096c00984569c7713dc71d438187120e043a74d0b863a342a71ec67b0ded38ee3cf8e309c730ddc6b24e37869a0ed271acd15002938ce2bd81409c630c743904e2f86da0fb23e4c7c9002938b6205846a9c571e7c3224e299a2209326e6cd570f7601b2400cdcd1001389e18e83ec9c4b1aac20284569c47139c2354e218f0616d270fc31d1bf5387621e869a9c37145c399480985fe202415e4e039b2620f20dac1b5013d376e3cf831d07e9375e1d683ec9b3703bc6cd44118822103c3a74dd180ca35646b2417d834205f26e6cd931bd90e5612c8d570f7601920bec10302f90e361c687470729372e12f8d8b08ad36e63db80648f8b017c3e247bf80fe1efa127c057049d1eae04287aa8f4b01643d24d6d837e35b20bec30702f91fd602b87f48577020c15d4d7f89ba35fa6c2c3091bb521762708d8490b701fc6dc485980c2380a42bc1bf1ba121560df8dca90a7136c6eb406580a60192035c05300d5096602b8258811f01fc04742bd81060af20bfc08102fd116602c845888af016422b408b80fe022a24bc085092d115602c845488bb016422e445b80b2116a12ec05704b9098602b826084b7015c12d425f80ae097a0a0c055028104ee02a813a827b015409e413f80aa04fa09cc055027112560428494811b01fc046485189fa12f215fc083057d126604284988f5321643d4484d90b2214240ac8591029212e42d8dcc8f47216c3d1483190b620c240ec81d10a9)) (q (ReplayFast.packedGroup 6 0x437e21e8f8ca1bb10f435150db84821a7286cc1d90222064a86bc3d713dd435639f8556a1a70e6455850d1874227a2867c5bf0b3d433628a8660a19716ac2cf50c9970e42c45ac50c78cde4002862c123218707b40d550c18cde1b1c34850bf84821a8a85ec75b0f2542ee13c82aea17303ec1a250b787c20e4285ac1d503be0592859c30910312bfe302860915fd42c62978f86a15f150c3a750ad92960ea452a50ab8a86053c2d450a987322a32853c1ed0ca542961cc8a96a1470e8c1d28986a1430ea44a6509f8a2e135284ec51b189107c60f88a6ca04b40940b65053a0a60e9484dc399112d2e9e28b8ba6a1330f541da509787aa2b6284acf930f0a1d5c51e509387aa3692848c123118d423e28f8732a11b1d743cb508b874a42261cc8aa6a10f0e941cc8aaca10b0e945c350839b4a28da840c517087a121283fc3a515c141f61d28b76a0f70e945bd5079874a232283bc93502462caa83ac3a912a541ce0e880d0a0e3112c26a506f8a3213526bcc0551af141b60f68656a0d70e9458f5069874a2ca2833c16908fa0592832c8f320c70e8446f50618ece1e8282fca6d20bb0e844f749f193e20e84538505b83da069282cc43f09a9415e18b871ea0ab16cc2d68a3aa0a7223c828c3a110d5413e1d089f4a09b074410041f18752254206bc0d703e1162e0f0858a8fff071c3ff500589e24012720c0d71c81412e3ad86b080cf03840334819850e2062824c53f1da53d0e02b8f429e9b13a47a64f4189ba3d0274ec0e11d393a5e0e68e9687bb0c1c1ee4db7861236da6a9c3011aa5348e3a58d229f7b07247de4e79839a39e279dc30f1e753d2e0eb8f4a9d13072c744408d81b6023215dc307057535fe0728d7e90bb016442e485b805e216a24ac4d9092937160ee8dc49d531dc47544de983be37a2823c6c7113d1f0e18d87c29bb7078c6ed4f0b81de3c2a726c1d71c993f060ee8fc085db0c541764b1583ba2c52676c31319d94116024824ca08713dc820c31701a140fe0c3900ca07b0d641c74f69845a3da281dc75d0f2540e62dc8560a06f172c78850358b8e1682819c6cb0456227a818c30d04ed348e1e283c71a4506d607581b484eb083c13a4e9f9d3e0972817c74b0d8940b606f87a4a05735646e450298e9a0e4a6a5c2a11a95409e2028458a04b390c0b747a59d3e1e92811c20504fa0962810c4f703c61e7c320501f8ee214fc318859ea03b18c4430501b809a04d280cc4251e6530fe61f8c82a02f1d843ab875d1705405607d80f70cd1404e07682f506854046592842515ed022e017808a9a8316446a04fc182323f02807c64f0a0d3a4605c80b704b21f6409f48d781d23a4246ac8d511b2109446b500d8a7217da805c1dd0bb540263a78411200f1a140154495880e12d424a50058de63d1268ec2171a39022e06a808b00c9400e01e868f0855371627785f10c8133de02e838b070634fc3a7841b00551c6e10782788e331c64067871a915b37140bf48a38606039c3938cf6914322b445185b1114122b62d985af115940061a587409fff14bc2aa4e41806a3902176c3bd05d93ff61b68f1a9ff715243a74ff9839a3fde2bd813a9feb1de41cb4e41834639027f9c7490acd3fc61bd88549fdf185c42487dc9fdb081412c4feb856e33827f4c3c903252f2e105824e8fe30c143f84b99979612e45cc4fd38ee63f4a7f3c6790d393f963a487430b493f8e33786909fc30c246ee4fdf837e2f4a7a3c7530f252e9e04e84d4973f0f5469a4b9d838a3d1a5c6cb8d173e2e2c0cf8b9c971b2e345c781a1174d2e360d1819d17193f567e88fd49d3f004c0028e9e9fbb14b42aa4fd981920314030805d0c863f643204bc980c2017429b85a4974b018402e805b179e2e942ba8bc89fb717743c74fd98a7e16927ebc2610fb205027eac0c7018a017c02e838d0eda0e4c1ac83f29fa7017c02e83e306b20e5a7e8c7670f113f3e030805f1f9b19e436240678f7220ac03384549f97356409f47a58f4a096a7e4c7490e9a08827e3c2d3078e0b3a6dccdb9107937a618c8de89f8b030c060879f0e453f0e20684a89f8317bc0cc4fbf9a7e09c27dec5e102fd3eee0e2810702813ee62a08fb788361d3a7dac5f10b4d3ece08a859502a53a3624e8e8c9f6307fc3334faf8b7e19847968b369f5b02742684fab89e21bbc20d84aa9d53189c2db86610a6e3aa42cf4fa9874a28e27d3cc4909a13e9624686e69f4701740684fa1811206aa7cfc7550f093e7629b8f9b8ef21d3a711c4871c46122a7ccc5d10f153e5e33886909f2b07547934f938ea61e127c8c73b0aa21a527c7c4a309a53e3633c869a9f1702242614f898ef2167a7c3c6050bc93e1633986e69f0710cc222802a9f03173c7834f7f8096029a7bec07d0565327e1b98c9e98d31d8c339874097ef19bc3a04bf398d22fdc25a8bf298d312dc25c8c689ef713f432845d78bae1e1a2e0c5c10fc93de62e985629eef01f42e38467090d3dd603e816c9ee71dd47044f718b6e3bb27b7cc2d033e2f627b6c6710d253dae24786e69ed31b543494f678ce20adc24786ec9ecb1ee401780649d43137c7504f638ce63d8615b86e89ebf14fc31885fc987f30fc0d08c22990f1e0c6434f5d8c4e19927adc6050bcd3d6629785569eaf0c4c10b82729eab356409c4f53861a083c15082729ea3) (q (ReplayFast.packedGroup 6 0xf941f380d10a3e095653189ef133e296c399833b04922544818822b0d9609546504ec9874229b2758c33b0e652a7e45a8a5e951b16cc88f492d8b66293a460c8d321da0f1c46d88c091b31a8c34e844b1d912306460848d153e23644968399110a2a32496cf85116a24b2743c5ab1b8713e432b4a9f891a230454f88d89643107c76b4a9fa0d20e9445a8b1e91830f1c46988c121da236a492c3110e65248e6e1873291b70f2446d49138eee0e4a46dc43d0a2e135434d87b10e96420403088da92071ec424548db887a135434d86a30e921d0c0248e869183240c46088d3078e248c49283c911e2236c498822f1226107c28b8e1b09aa0c7c04382e4924b0f244924923920623042468923152b123445a4923879224a47c28d271245240e1d288c122d2230424688b5079223b2460c8d3120623041d28eb11dbe048c5908399153e1e243b588c715293c0e1cc89ac9d633ac476fc51b1be53ac6091888516432da40f688c7034a450c5a44b1d910a2dd258dd0d506d52bc629f8ae38ef2052c2d148c191a6240c2468ae3116a23042468399154e3e146938aa29183123445a8123093a12341d18f85110a23044bf8b7115e209ac3bb851b0e6640f479d866695e32d8c463905b22862d02571c8d3074a240a540c51b1dbd240e4818a6f150243dc4f74a8194b62a044428a6c95030d643a98a810eee145c7a38795079e2b8c6f98a5095c718247588a369503298c88f85af209228da481c48d12062a02552c51b0cc12a0645a8a8095071d341e24a8194c227ac1eb8f3d14b20e8452f876922ed274619d833301a1240e1ac849d091a22d4481490b8a7e167a481c48d1f0a29643bb9177091a3e1452c877710fe1df4481851b0cce0ea4399894d1e76369a481ca6114be29342d981ed0ca60ea43048f85129a28cc52c814b04d61de41c948d391a645ec4819139121642a424688b50e0212347c28b1a921745ec481848d11b32364513490391a60f2489c8903121627444e9c39911f5274624683c90e0222d47c2892292170f2424688f1116a23b2481c8d322720f1c481890b091a24344e8839922be26b24e8c399150524361cc8aa492170f1c4698903227212341d288b50246242c4868089035607b41cc8aa7153a26ae3b385d6921b0e644d5490b87322a02481c48d22c224062468701116a3e1452c48d38792234c480890322f6242a481c48d116a2432480d17b078e234c48089bb15c60224513848d163a08bc1729171097d24068bd88d3091a240c480492d9a4e2c6a481c48d1f0a22d458d84f10956106489690f71515240645a8b2091b322d451148d38792449c1e389d111a6236448188db120245ec4924901845e1094480893112271a5439d866f0aaa24b42d5878c92031a5c3648695125a1cec489855491b345ec1e383c913a22364246890113a624ac7c284f1124612ac20c912d21ee23e2480c48d116a240246cc48d116a2362469c8d322f623c424688e311da274e2128ea509820b6c80c49d1a2f60f1c4e89165074a048c893848d13a62bc40448f0316ea130425f841f09f238542408b3f0b5643ae296855695e32bc457c916f06b21db427884ab1f6f10647db49d39362274c4ec84250ab615642d5852b0a5a43ac4e15165891a45ec8b049d1a2f645d41e389d095df05c42fb49d1874a2744577808922ca3aea577c48d1f0a22d45798d2715dd274624688b513aa3e1469389d0966716bc2d98b32a2eb45d48bdd0e722c545e61d0898ea2ef1e2452f5175878e123445a848d1422266c04484bf09f245d48b2c17122c945d675381a7149a079c3335173863e37f28b8c31f227545be4d88a83045e0d2c1b5516d89e203428b5c777207945a61e488f0a2cf1d142fb51658bee10648b1c4f1095545864cf8a5b142a457e212915d811213028adc99f142a02240d35121a2b244845155159874a43d2895d12b06d541968329157874a44728aac3991541447e3648f9ea15b42b41d2911ea2a7444c479515196d20e94528512b8e7e156269dca5b14de3e4c1d0912b0d9227bc19b8a6304d634ea8a6c3cf2299453e07780a0a29b0c7c200514b89f219828a4c3a520b9451e1cc8a84a28b0e8c4b1514382e221824a1c3a91285450687384aaa27f3e0c34d50ed8a8e063c2fb49138b5616bc8768912a27b139425550ed8a7e43b289dc4f90e6544e61f191378ee61e825afcb5f0b5a2cf289ac3370e6544ce2968558a2631484330512f8246155a896c3591e45435e86b8a6ea257296c36b8950a25318243295127882613b4255512594be3a94536512389020114244512187322a3a88fc3a312f144761cc88fca2370e6454c511992aa0e7c4f945e982e217a288bca1f13c628845158a2d0c0a0f5c69a49118b5e244288ac7530eb62dc2889c3a311a122d633886e6914b020445a85eb114944463b8874ea21f174c2b0510d8cda1a6a885c75d0c1e1e5a884c4b109ca1352708c5610ac610347085107874a2dd2740ce810cc944162e9878aa2070e8c4c451018752251287fc3a3131943f600e824aa1df008c87750fb8a8200aa87cc55b0aaa0da47c85035829640d287bc75f07ae1e5287ac3a113c543ce1d089e6a1e307cc06850ef819212c2876c7750b3d43ae3b5859ea1d309f435950e78836103434d50e58a8600aa871c6cd1f3d43863a487430b3d) (ReplayFast.packedGroup 6 0x8bc34b41a987f61e5a011c25500461714011912d0046069c12a848d035229145288cdd1c9228da0d4c1a9034e09540118f030baa1c0489c83bb074a2d245ac8b7516fa2ab429885e98eca431a1ddc7710e0e0eea2eac1a704aa008c78183c9210a346424683a516b224c45b4860503da194c1cc85ab155a2a8c29b8f888353450c011c255035214e42fb8a8b004506a612a85e9078e14e448f85f702e240fc0d3848d035223c452881ed22b506a629c85f702e206a42ea8399110a23ea48fc5e9187209522ead05b023a175478345e996c2095429c85f702e240fc0d3891f14da23c4528917b0bd244e482e45e983da456c69d85ab0bd2416a48fc1a704aa40fc29c85f702e20e944988b6920b604742e98f0683532bac48f81a913953e1e27291409e0713c42588419081a17542b041a784aa069c2e8878e987314e47cc44af87ae36920d3c255034e17142574a9f8e7a0daa257c4af034e123461c9143153d30e60d384af1872450c2469139116a422261cc3c918713a963bb86850e9d30e654a8c389cf7183c3028b38987312bc0d38d19091a450c5a98b7b16c624a430281ed0ca616ac44d8f8719ba2a9c2958f89168112be0d38c39095e103420c910f04a930e61d281a704aa12342e29143116a29045268cdd1c9228ca4a3c3a9128d30d61eb87969863026422484d4926701f424245c5878e17121ddc4b10f420eec7dc45c58b8a199c4998c3092030dac4808694986719fc11d869c96c3230412a41a784aa069c460c539220922961b482e4834f45ec0d347a78cfe08f434e41a784aa14e488287a704aa40fc1e385390bee23040d388a511ba08bc5a88f32914b095429c85f700460f1c460848d114a2734576808909822d4620f910e914b14e42fb81711149274e1cc89ae8f4f095481f83c70a7217dc460848d13aa274c545903f125214e42fb817116c607b482d811d0ac61e9c2d586530c122dec3808b1d9f0a2dc24e9c92902e2008c579891916c5069e0b8848d1346274c0d38a8b8a363ada0d3c8f314be295489281ed034a069c08e82db0ace107c79949d391e605c40118a1914aa24660448ea691830e9412a903f11822a5447648c1878e095429c85f7220a05c4246802312323a9c45a88c0804724cc2558029004600742e78e109267139475b49199332283c0d4c089098206a4480c41f023a159a460ca110112266a452d05b023a3de23d3c5bd168117a608e8f0688071ddc804434f80a201342b3425584aa0d3c51388c10bd213c425884190836100a2f4c255069e2ca41a78255074a289a201c40321510d3e46091430bd20d3c12a88c109e212c420c841b08062a2a2f4c255152a288a201c3590eda1d3a1a7c8c122860d3a1f2d0e7095d0d3e54a834e86a30d641e2434f84aa41ac46087a704aa28ac1a7913921e90d3e460914304aa28844608a1f145a18145158753091a288c3cb8ea5222e0f3c15a83590bd20f1212ac8c1228624041a891390e0223048778d19091a2c743b390610e0e24cc1f283e7096212b406889190052009c00e8403081a0f1c1e488a50a3e093409a825516a2274c091834f1e052d465a88b6119ba2cfa58ec8c106a21c0489c890120be441c58e8b7d155a2d6433787630a5e400258ec351120244e48a44aa396d22d2466e8b58926723043d3492b8a5e24762968b2e92032404460914292030d4489c8701091a240445a86e7073219cc5514919883224721a8c8c106a21e9e2e283c716390d4646087a706a2123449583c9123e42c448c492b879224ca48ec5c90b3d07c685181f0922f0e9452d47a786a223041e391430f4e12341e488b5123a24ac85889168b8b13942e24c31896245946244ba7866e37f25b2c1e70cd12d7e135916a96ab0d9c3a04b4386ce3e443a04a81874625ca4e3c07d0911270e20f8ba6935b0ea44a4490d8752255a1a8c8c122860d423d3c4f1163a171628d84ac86a3066c5a1848d118222941e38b55150213c425884ad0052009c00e824d026a145c27884b1081a1064201877d024634642468b1d121a17141a7c22f186a30cc6188c3909ba0164213836b0e7e0d441a785570f4e15bc4138e468b8b271c4e58cdd0732270c4d685c51f112c762788b650959243658e890c9503048c24683a513b22dd45ac915f0a5e432457c8b691502155a5aac48d148a29bc8b0852f21621794528860f0a3639ec51b4b439182450c8bb9175078e433c4608b4316aa2d7a5b2c66709e212c48b2909c96bf048c24688b5091a2d947c286e70e76155c2d587e50f1a2d7a5b2cb6321622d4a5a1d17722ea0f1c867812311822a545a18b5589e245ba5a1cd19091a2dec5aa8b6509e214bc66e84b1168610643b590cb0aad45de1d290cea2eb2304896516f8a3612c484e866722cb00740da50cf891a22d4867512d89e212b2867c8c1091a433c8969143a1ce13c4258512d9482298429790b10bca2934307851b1cf628ca867cd19091a12bc20c90e714822984508852f19de42c47c2860f149a29645198775219d43562bd8beca10f1cfc1b54edf8c121e4a545c399091a22d454548db831a0f9c2fb88d38e8a1e82460c8d321da0f1c46d88c09d930e9447e48c19182234c1e38ec9091a3b7c89c8fd1210d3b7e89c8fd11dbd41a61a587630e813b7e45a908a9d9344e4380849d1202221c4f78ec920c2)))) (q (q (ReplayFast.packedGroup 6 0x181469652a5829e3f92951d23b215d4a860a18392a53f052c94ecae30e9a3be294dc2a307254a663a2874702354a5e07480a2a0a7490c82952958cfa10e434d4c97a4da17ea586cb0d198e0ffc64b529395464342844d08903714a463bc85a4a51f0e34150869d251b1d2c3a18390a517098c110528984ce0fca902c75324094a1e35f874ea50b14bc2ac528383c60fca92cc7770d8939ee6729258833314e429e8198960339ec5808b4ea50307540dc527f8cfe1a7293ec359237d46163bc9184968f405c5a3527b8c12194293cc13103f6173c33281b91f82158a8a2d145143149de123820f237d49d630f88609973123c7c24ca3994632e460d82db194d328e65182d705ba305a651cc1105b2328a939c3d5076d49c691d8f9aa233061488c4f9b8a7e3e6a19ec0cf0679491633d869d248a014434d4dbb819636ea72ad23d1ca90cf6061833ca31f1d2c109918ea4df0adc16f4c85804a3212936c40d005549ae09d8009109549a657089a2a4cf106425451fd8e9a1d2c8fe521d8f2e34b490e51e5817e4792932c9850746299a902d0172409498e0a591bf1df2498618c8272a19f433c2fd5249863a1c8a2c4c58913b9477633d86f704224922689c547030a344c8b585fa923b477448e4d138bea17dc25581851a25497e8ee891d161d49760c185f6a4b71ddc92cd23b0e9d495e56a86091599495651d9253874625c2880c3a5220149461ea8ac4a49f0e4c926c1150e9d492e91d838e95c3281c15b8a6c8b132e1c15b8ae08b0316042c48d10a15f1de485752498dee491e37f82cca48b19ec37b8dbf0d3948ee1ad923aa487017c06392109b37012c6cd524183c205b291fc14302cd48f606080c30e4548ee1ae802aa4730c6c13952378f261e643ad83d515b948d618d8278928f0e944a34b018c122cba57fcaff160148ce0c285fa92830e941d48940a1ff0f543cb490d921a0e9487f4181830204a40f981b8a4633e0c917c7790a860d743a7522d99ca00ac09685629feb4084320863b03c23fd2915c14702cd48a63cc8f3d16ae18145b3522783e60792912c39914fd488e0a5838ca4431d341c7521f8b6629da90ec75b15552c361fc83fb19292c06580860f1619486e4b483a3145548661eb83d514fd485e0c185faa42b05442d44bbf977e0a7c14d82891771479e086810f0e9d43c63a991e697a30d741c741f983f243c2486c90d14e9216e5e8885b18511ffe10587fea4270f5479e521180ba03141f9838ca233151c2fb4b478eaa2d1a82fc93f20be4462907ca710652255249fc3a5127d48362a284aa945f0e945174c4989e6122224dc4d11892126c687520b88be1222904c6c90da62992903c2631f9148163ad8b44a407030405f83f4a403275c1178a66a147428c53651ff845e08b449e41f58cc219ac31581f4a3fb107484251fb845e28628fcc4251ffd47de1d28992a3eb119c2df8486a3e70e9453951f1874a28a28f7c5d90fad47b64ed822f14e147ae84d888ea3d301f42ec848aa3cf1d743af8a96a3cb030c32245d78eda175a8f1c357002947860fd91df8a2a38128eec52f0a622c228d9c6c72365147628e850d01a1476e1d28a60a3b32ccc581c5b116053de60988f78a3af1c9c40351d58eea1d3c803c683200d384e21d8e12a3a71a1413286c4a3a3119c2ff9034967716bc59d51cf84c6472a5acc41f16b1472608e91c8a39b34ac51349b78b6216cc4db51cb80fa0aba8e4c41f0ad1471e2dc8eeca38b1ddc135868308c21b12827c3a5209d470e1d28a2ca38329d41cc8ab2a37f1de469c51bd874a29328ddc3a1074a27aa8dcc3a5144545e68aa8a54a1e70e948bc4375874a43ca1b7c40106de0dd43a051b780fa121a8a3d147143146d688d8a48a3673db439582d7234d46c611789c4a35f02ec4108616a35b0d2c8cb51ab8bfe1e5a8d4c4fd0cad469e33886e8a34b10ec69e51a38c6e118c2d04dd98a1637628d0c0611bf5467e0148548a33b123c25e519b8c9212f28ccc4251fb9465e3b28740a32b39ac23551938b4616942798640a323107c34d518f8d360144123457f8eca15fa8c6c0c30c85462e06685289a8712346a1518989de12b28c3c3250e5546162a0874ea307139425645eb891a17aa8c0c609217945fe27e872c95370e6454d517d864e1caa8bbc4450d3d45d621e84cca2df16cc329516b89de12aa3e4c4f90bfe1942093c7c9024d3bfe77f8d34a2831dd48a0481f88ce1222215c7a3103e10aa8b2c22322c319e434f515f8bfe1e828adc7772281450e2ff8f46a283119c36251258a5e179a88bc14b1fe9442639b85549e4319e479051078a5e3d6a882c2430d453b363188ecc927f0e841d4893ea1eb19fc11d86a0a0e302648384cf582aa33d2593c755164d43be274849d0999433e2778642a197017402d816aa19319cc37450a9a152292c3008a3ca15318243028a2ea13b1b643688a64a1133c740b2508586be0d840154f29810a3ca2835c3a520bf0e641d1895ca07f4424269503984861a7a804c74d0e8a0f8c1c84fb9881a12aa781c35f0cfe1d3a6d3c537207134f609885d30ad134ee3bb8da69873183c81d4b618eda34f25acc52b0ac12bae366872895470e948aa4a8b88823e324e5cd11048d247e37388fb8e6a1e522e4c5c90f19175627e8089097d1716193872c877700ac1af900884ab) (ReplayFast.packedGroup 6 0x107c7ff52e784464b9a9d1c4410d454e8628b84d0a73f022409181aaa07314b481c47d78b961f5a9cec4411b4d4e6e1ea87949edf07b42004c7184d60ac2615cf6f185530b66018c71034230b29ccc5310bcd40be3a3902ea72f2f643478be29beb09ac362874b071d217642e8df51f794e5628b843d09aa1a8c6c78e1aa72700a40138362a72304ac0a285bd02d53fce2238ff31dc94e3e0138545261317ec98485f4a71b19fc11e8ee4a7171b3439553898b8e3bba9c3c4f11c614e069c08a2aa70b088c1595383a41229643668a5ca4a70e949295381884a28629bfc4630b494df6102827f04b94dee19b8e1aa6f3132c6f5537783ee18a433252ef8b564bba9bac52726c94dce0918920a6e32cac3638b24a6df0ccc13382b0a6db1494399536b86360342074c0ef01d212229b4c3a314bd4d9e291936583fe19aa9b1c777072d4d863af83db0f294b2e9658f84a6bf0adc66d535d883217b4258535ba3ce00aa9acc6310f414d5e1f18b5ea6ab14e42b193538bf64d4680585f4a69f011c053534d9f9e0e3a9a5c4470ac14a8e951802aa55b13dc95653498ee218e43d04403a476100a9a3c53f24cd4d162e5844ea687267450082b714c54d0602980df05fe02ea99fc537267b1de40a585a4a6771d5c3c252978b9e15a201fc03f252d26c625c82db13613b3e29b8ecea67319c499bc4250d214cd67b885b7009e1582999c53119dd4cc6085810f0bed4cbe28d84cca65b0dc4995c30904bd362e12f8d8b204d48863a292209b971aac1848dcaa6531dd48e992d900554c9e0e080e50f9d4c9638c871d264713dc3d053218cc203e43324b6f92f64c844bf89890d8e26124c1c97f12aa08bc49e497d845208ac52f497b96de260c4be86cd12f5260e36486d313052dbe36886d70db22dba4e5c04313954c869908b770d9e2dc2990c6cb0daa2dfa988c03126214c7e14e806ca63b00c46e4531b863a1c7a083c10702754c661888e00a62f3d3c166531583b60f0c73f531389de3f0a0c9c5df03254c461478064a61f04540a9530d89ca3ee2985c353076d4c260ee8190a60f1a6496f480197c22f4c5ea8bdb10022f72982c029004e0d8c2084c4f86e2313a981c0430d36092a175cd8f05d60882980c217062609c2703c0f31c0d4bfe276841308d54bf6751845725f70034009824ea5f34b542fd85f70d3e10348b552f78e52125445a52f58c4217da979c31b04ed4bc61d083a513c14bbe08e816ea5db052c0b652eb88ca398a974c6010ca54b9e13582ae9c170144705824ca5cb4b6491d91bea5c73f6c8fbd1f713654b8626c8504a5bf014412652dd8a423ada96dc07d25754b6634184690d894b5e3c287350d254b563a485f70bf6106c8b552cd8e9a1d1c2d152cb896a1ca2960c31b0555484623385a0a3d7337c155515f8bb2198a84dc05124d93c3e2638f0ea05b0c04816507995560e64533505783a2064200ac407007a0052829c0531ad5400e1518fd5841e09c27e9c4b5200539a61bb8e689c67138c7234dff89b615d47234cb781ea016c0f18dfe974b0c4c06848b189be102422a48a1838a04ea44cc1cd1c652256379905690f303bc27284c70142007425448738cf6436a438c4fd0ca9032644a887110e62264064876d00be01741cc8879112d22561d2887090f30e4c3a68894819321cc43880c90eda21e4450805f00ba0e941cc88a9112e3f4c1c68393113a0f3c3a688c700ba016c08e816503ce194c2ff8601116e2bbc96848739fa20322438c87110d603241d08fd1111d21c63b6805f00ba0e4c3a6887310e222562e9889490e721cc43c8fd5111e16c402e805b118e3f7408e841f02ca079c43c85b100c2016c9608656912b017402d816d1a52340a449c3cf22bd06ce06f8064835b1ee46e440c981921db402f805d074a06b41d0839310d506b6063805f074221ac1ac921081931db4064805f00ba47ac8298359072503262ee805d00b605ac06488931fb641e2064c0c9018a190c43c801f002e22c409a88950c122e947ed88a100ba31bc02f8cb700b605b41438377035a06cc6468c2720a303540178dd09163031405e805d00b604c4100816c912b3f6c44a88b091330e944584895874a21ca3b6d0511fb6223c96a90510eda3f6c96688c88edb414443c889921361d9c3b6876b112a0e64439509b911e22c43bc909a9133414443c856b1132223c96592d58ee6426a44cc8790c121d9c3b6889307322262828c3a520a14b3e1e892d0a0a34b5443c90510ef21dcc9678872a5ab017c02e83a5074221ac3b9838d11260f3c69a52d382ee36d2968c34d076d4b3e3048892a59b1d443c952cb919218244584895912a182444c52c98cde1b2434852c3826a05aa45dc5d3258521e67ed88bb074a21e2963c57b00cd4b163bb92590e960e5a961c4411e214b0627c8484914315ac45088a90b5a22ea95fc3171e9e3f1a749c6c124710f760e383dc9aa70ddc6a9409d813a134a6b9c0551ae5019e0338d1510ae00440018e92973b02045ce52bd808634ba95dc4670b8e122295cc31d20c14ade2e18f5ca56b1a6c6198f82935726ac959caad074a27ba958c0f91b314abe193840083fb1c1c0fe52ad86223cda955c6210ccd4aa603e814b221b171c0b550398aae15541b3841f221a1d027e7c35d06b61ddc7e78679238a3e0c81c923aa54f)) (q (ReplayFast.packedGroup 6 0x2f7c61d87dd0f06210c2da4c4b89b6116c2ba8c4182b22f4a61ec20f0495308607884db1022115c22a86ab0aea15bc5ed8bd317da0c6c0e984f71f452046078805b09b620ac4168d8d1a2a355c41e881118762f7c6108c36987703c402d8311255a3cec0688e0d17da2f840e88bd302020dcc44c48119056204427b8bed0ade19247104c3781ce1c9c2834c218c922fb40eb80d105fa0c5c18d8bdd17b6082c355828504b5307e277935c982f051c1c84c1180ae1f3c1278837002612625e5c0831795302e262930c9813136c65b8be8980f17c468c4c0388ea2f925f8c36d07e91af65ec82ed85da2f72284c6a503ae13cc03086c117b62fbc18082850a123a640688be901e22e2c5f886bd17cd2fc604284d900d11af65f780f117161b045ed82850d4a075c5f88be118062f4c35e837b17c64cac11a8e949807119c14286a517420db49958d6317ff1ecc98f4bf188ce075c279879f03fe190a5d9cd5317a514265f786c117b60a1418086a5062e1c5c3878bdd0106082c3f8824f0ff620fc0eb84f308ce190c323865d17d21c9c26c850917ce12cc8934bad8152072c5e98159156f01b45c546bd88161b045ed8bef00c24ab45ef82850d6e1af45e98ab722d63ed437186f3175a200255bc6c117b601845f792ad17be0c0435b86bd096613145f480e70e4e2eb45f081cb156d2eb60eb831d0f3e0fd41f983590e9e17b46a04ab780c24ab45ef8bef0d822f6c142840d03ae13bc5f08ab717aa17c47da84b1175a1c3c5cd80d101e22e2a55bcbe100c24ab45ef8bef0d822f6c142840d03ae05c45d98599175a2e848b586f90de62f741a883b1156d2ece5cd847117152eb635b8061081a10fc21d84671742496c08a85ed0a912e860a98fb3022639da5cdcddd17a52e4e1fe8be0971f0ffc5eb4adb85122fba567c3bd0796347a2c1c1310bb5105e2b18d290bb509de19d873301ea0aca046c6c1063613d4046827708d64bfc20b4277811a078c0ea8e1504ee16fc2908668882f00a420b82790dee0fac3914277811a1b0418d84f500be117c13b83eb0e462b3c3a485830a7e150c37b85a715b600ac13183cf0d822b5c4864adb8a2e006c21f8e9300ea122a56bc7950ea648a2567c08d04ee078c1c381df1da12aa683d8a6084ef0234360831b04ee077c0ea8a7d8b8e3dd253dcaa907a22b6a4d8c3d707aa29ea48ec3d707aa29f22c6c58d0b061d3a0a4c5910b2e34fa050c9b104ed0236046814906361b04046841325fe13d49a487230dde24740504ac1a4320f549d883d7243d247602f869d0d36111448e871a82931b0497f8e490b7214dc2d38f110c6611c42fb81d103b205b2050c0a10291054615d8dab1f75052602f808d08261b0497f831b04ee0544749801b11a90286360808d25fe02840f081d70b0e18cc2d38e1b054a05b2050c08d09ea1b0418d92ff014216ac0a487331c3611d49a38ab513631c6c15941498b561b0404692ff0292054494e4149854a023427a85ab0d820c6c97f805f0f86006c012814902da05f40fc8134901316743a740a1811a104c360831b25fe02842d385171c360a942e3805f091610fc4048279123b054446ad23b1df12026012817d026a05240f9816c82fb05240b540a1811a13d4360831b25fe4d2439180bf0a7e3b7492e817d066e1ccc2398ab50f861c6c00d80a105f505f6360808d25fe14fc92e84f506364d243918edd04f61b8c05f8725014a2474399847308ea11b455a87c30e36006c0128203194604d40a4816703a226c40be8c171736306c9d78c1082fb05f465f8c7d034223520bec809175605f45e1480981aa022c40481a118fd2ad60a889bb8ef2168a4d8cc3b174230dc61e8beb01aa39f248ec6c1011a4bfc29f84f506364d243918edd08261cc47a982a5123a1f0c00d93cb2775247629f81510ef23b42046c6c109ea4f3423584170dee4f349e486c1063613d4235802904f222141b68e2d082e1a6c00e802704f602fc22882510e4a1c8c3b987a103c2075c0ee86350c5a0d4403e839102ca05b41a4811d0b5611cc2e98733026a3d4c19b8c2103360234267891d136226ec1d28ac4923b155c297852d145e24724ddc9b1074a26f45728b0f1ece2c7a4d8ca25144628ac35ac66f0eaa1ad2046c4cf03ba075c0f085ff171e2ad48a8865307f619441da89bb175a26c40468bb2937732ac2ad82db13752ad65608acf15ae47e455a4b8f83ba075c0f08c0b17262e3c6014bc18d921e125c7cc09180e2e3c01e8db8972703941fd8b9317e2307c5e08bfe98431cc419b8e6c9817302c1fd8c20975b2eb46204bc1806637425d6cbad178200cc6e88c4b18bd310672b8c8089734f3c62084b917d14f3e25d84b517cd4b861d882be9b7303846dc92e0a79b1b0418d84f526921c8c37b874b043609e40a88ef8a79700a410d869d089d4f2627a8e930d8200a423553c78b5a486a9e2c1bf278715d409f500f89b6403a9e0c7d51ae20aea9dfc3a512994ef6028844ea77713c4242848b0956171c37c846aa773011c09a53b7809e04d2970c4b525c14ed61d2894e99431ee40354bbb802211525d8cbbb19420a7c5d84bbb85260a545dd53b383ee19a28c7c1f70cc92a768c78248935327a44d4822f15394ec61ea83d714f14ebe06f8e7ca75b045c0c853ab83da34da9d4c46d0d354e9e0fd91eea74b) (q (ReplayFast.packedGroup 6 0x5645e98573068a349439882d517d2228c5f284f51c3e3cec3e88bdd17c20744105837b02a22f5262fc31903aa03c402d8bef1bf603445f284eb18bd37ee02d80f103aa0c646fd4e2183aa312a70fc4f501e2016c7ca831717c20344706830903ae07445e98bed06f6040470f87db1aae408c5ec8e211cf30fe45ef4e21854e0b9c6924e1f9cf211dc5f54ddf8d56387c5f24261876205fa005c1cb00aa0dec00588291b22364c0078260801700240058fd68fb309843ec8fba901f06fc0e084c597a60e145f0427f81061b045f2805917de034c06180bf018209fc5c580f501e21f445f48bd717be136c39382ff05ae0a44403832d101e20fc710900f17d509fe10382230d822f945f786a501a6030c018829700ca3a843d987b50f762f9c3fe827f0f5a20345ef82ff05ae0af411b832d0dc64e5c393840d17d21314255427f81f62fa413f84db17431b045f2427f81ee2f5c07d8be901a602fc3e9882500621a94041827f17ca3a74429856b00222e8405a830717c21ae435f8dd717a615ec09c8bed06da376a6ebc38502a6044c9264ba180a635b44258bd3037a07045ea8be1070a3c7213fc0fb17d200c461d86a50f66358c13f858d8d822f6a13fc207060a09fc12d439581e62e2c01880fb17d2034c05f80b909b2136c26e8be717ca2fb42cc92ff17421b041b68293072a2f6a0a4c0f3171600c407b8bd701f62fa406980c1037e375c5ed814909b2136c9148be717ca09cc13c92ff04f60db42b58fcb00c9052606980f3171603dc5eb8dd717b606fc0188083018603042c68be5029209cc13c827b06da01946b687b3060e1f4c5f0813f06fe0e1c2b591948b1b03dc5eb80f3171606fc02980fb17d2034c06180bf00ce15ec98e856b17da1ef43db883f1b9a2f8471d879f0e4a377c321414981a603cc5c580fb17d203dc5eb8dd717b6086410d8029037e014c061846b0b1a15ac0a48beb263a2fb432787b30f6e1f4c4228dcd027e186c5f0836d0f22480a914c4d909b613745f38be517da052497f4dd7837e0c1440c4db385fe0b5c6eb8db2997f15ac2bd8cbe9af307340e18bd317ae05646bc8b8a9f8b0c6401281171f8a1d3c857877504f13f1607f80250ad60c6402f86b904e609e413d836d027a1f7468a882f0f7248a45f290ab1a163f1437788b117cd48a60ed84f501a22ade03c80d3156d487e41287d3243e0db41c2813f17a5487e6738cdf17ca47e6352845aa2a30c7c27c81e700f203f286ac59917d9373e26e8dcea0f7034c5f480f517163ed698f8bee9e330f0c0f18f189f6720645ed4fa38dc60b4a798c83d107235dc9354f259b563a7a3e8c05b0fa120c61fd8be0892b03ec5f480f717ae034c06180bf17c63cc46e387b30f7a20c441f84950a06177c323864d0c7a2fb273ec29f08ae37de6fb806c9b9b020c18388288a13051c02e836d09ae39f45c58f250a1237349b58bda9e4b39f45c580ad0172052c1b68f2517d2136c26c8be517ce11bc97f8be30d4a1b046e38bdb0f660a1c6b1825e9e4b39f45c584d70296051c02e847317ca3c9427184df17da2f9c32c8fa30c8618f45ed87730bda0e0c18d874f01a23eac37786b90a3e4c927d1c4f9028e0db47928be11d2201747958dcc86170c041828bdf06162f727bac4eb0f3e19643214f258296051c02e84d709c62fb43cf8d0b0c8619642844e7d82b239f45f48e9117c211d45f2831d0fed39f60a5805d09b613645f28be708264bfc73e87770d8201cc92545098296142403c816e8a1302b405b8f2b01ee136c26c84dd17be2f945f38bed0a124bfa6e6c0ad0172135c068831706222f745ef820b0506373412c4e9187f62f5a73ec4dd17da01e46854e6d88223c9272bc05f262201945ec802d041e00cc015841117c538860df815d17a5381e0ae8bea9bbb1e4430d4db188ae36ae3558bee9af32f7c073828f006201943d9882509ee13c45f68be7116215ec2b78bd31aa7056c5f54cb797d2136c02c8bef114632dc5eb4cbf82a62f4a65bc217041e0bec0798de717d20c345ee808300be381c39283c71a1a1c1c5f683f31afe2f8441f8307264d24ee1078bd9196e085c5f7821b08e21a7c9cb893b1bce2f8c01e847508ee2f741018cbf05aa08dc3f687fd1aa607540e88be105762f526a9cbe917d600a45eb864f12ea19a4314862d03c611ac4c083c717c209b44d84cbf841e085c5ec8cb717de086c238869f272e36c449dcbdd17b22f7c17d82d7127532de10d821717ba088c0798bdf05f60b5c2388bef0d3e4e5c49dc291127532ae07880f319032f5c63ec3ff17bd302668590d49777083c151827281530a3405447f789c630245f640a98fee2f6c0548bbb05fa02e417f830317ba2f8410b88b108b62f9c35286f309e209e492483e31b5d02a6415882f1a2a1ef49e2813d027e2f5c00180a9039607340328be117da2e2c18c8cb717de317e4518be897771fdc5ed8bbb1716037c98887b30fa604f409f8011016e11525ddcbbb09b6039c22a800d1af22f5c2298bee97772fa45dd84e317da0c6c6048c4b87f22f825ddce4708f62f8a3fbc30106ee08148118e910fee1fec68a882f177604f261dc0e100c930861818be09147114c408c16317d5114e078805b09b60164610800d08122f9c40884f118961aac2298bdb063603440dd81d703aa2fb45f086491146) (ReplayFast.packedGroup 6 0x2fbc0078b8b00422f6c23f847508f62fac5f28be30d56409c2b78575085a2fb23dac6ab180510b60f08bd2801f2fbc0108bdb0516003c06e8bd703a607440ea8bd317aa2f841bd8c7d1b6e34540028ca0801f003c0108bdb051606ec2168be50d564bf41848be1119a1fd2216c42d17ce02140108bdb05161f7c5f6800f0dba2fac3da8dc718111ed6042802117b61ecc3db87d31e862f840ef81db17a638e45ea46dd80422f6c14587df17da01b43d987b70fa63d0c5f081df03b62f4c5ea857302022282216c02117b60a2c007846d17c601b401987b50f761fbc4208453060a0c045ee8bdf0de610b4747445380422f6c02b81bb1ad602045ea81d903b6114a216c4670d4a11b45f1847317d6449c259851521be256410893970dba2ccc216495981963f1a007c02117b60a2c05687df17da138c5f2800f1c891f7e0108bdb037607840f18bd31fc22f82229cb9b17c10a861bd8be0801f358c3ef87d3017200845ed82a10d4a1fc412d825f17ba080c007845317a60dec5f081d503c62f5c5f688570ae611cc5f544538376033406581d903c22f545f684e117ce104c37982d309620eb472742a18fa61ff4056802117b606ec2298be105422fb40f08fe117a5114e0ea81df03b6078c5eb8bd302022fb442b84e10ad64bfc5f342a1815a02e40108bdb037603342ff84e117ce104c97f8b9b03b22f547a290050dc62f7410592e08043114c15087d312b22f7c152802117c23a440e9816318f9038e07180df17ff2f5c0548b8a80430a843e98bff0376077c0ed87f517a604045f2813b00421f0a4acc3ff07f22f5c0ea8be08feb06ec0ef81db03c62f4c0808ff717d90a8622987b3054225645c542a197de114c3fa8c4117be0a847338bd89883037c98f4bff88a631045c5922905422f7c5f780df17fe114c91482a117be0db4811522998822e2c1b687f517b200c403587b30fa638cc5f0836d0fa63a4463ec1d303a231f2811c7d3189638ce0ef81db18fb38cc5e94c4188a625660548c7d17ad114e9148452919b34543dc806c88a7408c5e987f50436083c46689590b8e11f42298bef0d3e4e5c4b648cd919a31045e948cda0462f5c0ea8be103a22f543fa80cd0196031410c821717ba0f141d881f903562332620cb8b0fea0374811820f17b200c403287b30fa620c40dd81db0042040409d445388ee2f942bd8bed03c6114c5f04959815205a23fac0cb2496256480187f492b3492c620895917a531069358c41249549ae13d80cb04e2083c3fa4c41a4d609b409b8bef18820a6c5ef526b81962eec3fac7f517b1492e9258bee86830d045ef524b853e2e2a811c0cb04e63a4c5f2827106da1a940dd924b17da138c9148bd30af6408a914c1df03a648a2926cbed2497078c0eb922990622f5a811c13f1faf1f744178fbb8af6116a74fce1f17ad39e63d987d31d1131f61528c7c9c6735945ea4e2188da2f8a70fc3fd17bd30262378be28043085c5ee820f17b2008470f86c104fe30245f24e1f842e2f741078bd90ad600a40108dcb17ca15ec2ba8bed17d613dc685879f03c605247a58f7501f937ee3608dcb89ea11aa6c5c0fb09d6379a62fc28b0d563a7a620cbd301522f5c40782a5061a0db413986a502d2419c23f847717c62fa45f2840509b6115c4158d151aca04fc5ea857b17da077427b87d092b302a45eb87ad870a20c2354c29317b11a9e07b8e0c846f00c461d87bd107e1ecc41284f109ee2f9c5f68d87116215bc2bd85770d521a9c5f58bd3046e35fc0ad8bd6846f030c0188c3b0f6a1eb418687250d8e0d0c3a082d5041208da49dcbd311470e14625481180be0e0c3a78411022a33942a4480181522e3a3fac29517dd114e74880a997de1fd45f288a317d202a4229416386e62f4a054c15102c60a8c5ec8fbb17c61fd45f28bef11462fa462f8be100b631041b980a888a711fc5f5416397de1fd45f2880102c62fac0a88c5f17c21e0c229815917a615d41b9895d1c2a2562229cbef02c62fac3fa8be508a62fa423d8be302a2317c5f0805b06da20445ec8c410153072c2ba93c301521f745ef882f061a38cc74c8bec90230db43fa8be517de20040b18beb02a2317c5f08043041e05641258bd30d1a072c9e187db10823884352923890031fd45f2815117de09ec14a829b17b22f7c021820f1ea6228c1258be908f63e323fac7f502b2054462f8bef00b60a5414d8bd917be010c7a98d4b0d860e44230923a8feb054427a87f512763a4a3fac15118be2f841528e788fb311dc5f241519022054413d8bdb17de03c402d8fbb17c61fd45f484eb10022f9420287d917ba3e5418b8be11d3238345f68bd309c60dec6e547d98fea2fa4275815104f603c402d87d9062237ec5ef48018fea362a3eccbdb04160c1415a84eb25623a6470687d88feb054413d8bdb17de03c402d845317ca13d470f8bdd060a082c7eb80d11c1a075c3ecc1d503a22f4c5f68be117aa20042b9837b0fb21fd437186a50f221c8a7ebc31d062239e45f04fbb88fa2fac5f7847b08e22fa42298be49c431e0c36e4d8b88ea2fa20a8cbdb02a22f7c6c58be509ea37ee078805b1c42034418e8c4a9b172fbc142816317d60c0422986ab17d211ec5f1815917a615d41bb8d8a82a32fbc0a8847f17d211dc4518be482a32f6c5f5805b17de4ab45f6831101e2))))) (q (q (q (ReplayFast.packedGroup 6 0x141c35286b90e161c3417390af022a151c5e9864517da3f5c44c450786da02c405a80ab05fa03fc012827304f618645ef830317c20e145e9850710022e2a30cc00b1ea60a945ec8b8b08a6362c5f445b5804e00943e186c10dde0d7430c4307816216d41ae830717c20e145e980270d82372c2a18fc502350c1e1ae80b30162009c1838bdd0d821bc430cd0af1b9516d605880250f8505063da8140816702c417e80ff004a02cc27a84f709e22f945f68be70c3209e41b685b517a615ec44c87b59a2e22c22dac02501620bf430c8279022a0e2c1c28be1257e16d230cc0b309ea2f942788be7081213dc5f680b1017203fc0138019003e1a9422b88270fc218641d690851f7a0b9c08c8bd48c3302cc38a86a509e22f9c27b8bed09ea2f9405882fd01fe009400582d317ba0c1c5f083f71bd20db413fce9717a502ce05880b901560bf40138019003e009400580d101660b4c5ee82ff060e2f7c5f087d117160ef435286b90d8209fc5f78be517b2352c1b6925b070a39f414f811917a6001c6e88bd4877b1c7419d827281670bf400f800b01a202c40138019004a421405982e704f21c74139872306760f8c6108bde85cf1ae494340b3804e007c00c9085075a02c417e80ff004a002c08a85470232150c5e984b117aa2f9c05986a50d822f94129885d1c562fb2129c3c71a3a0f12059c2790e460f8c7e3835081632f6c184830517c22f741de8bdb06022f7c00582fd01621f445c5830917c2007c79d8bd706162fa41828bdd017202ac013802505a61bc41f68d6706ba42bc3cf87b50e162fb408a8dcb17a64b1c5f240b197b60c245f082fd001602c41f984f117ce13d45f2840909ee2fb41828bdd06122f8405c80ff075a0f0c5ea8fbd0fc636346d840b189e22f9c27a8be5081213dc5f6801f06162fa41828bdd06022f7c1848be1017202d405980b105fa03fc01287910e220b3c16982e7075a0f0c5ec8bd5040a17847de87e30fd21ea442480310c322e2c32682528617002c275830a8f6b1e74378874e8dbb13c43778f448a0f233409c4453806209ec072806300162fbc22980651bce1ecc07b88450a0e140c5e9450797ae141c41845b5860e2f72283c31b00160e146ed920317da1e443ce84dd0386193430d856b1bae086c35c82788a0704dc0b244b987f603dc5eb445389ea08dc5f24011839601540728453092e1ecc3db88250fa604fc09c856b00224f245f284db10a637343528f5717b9125e0728dc888a7072c0038003006204e45ec87dd1ea620bc3528853174106ce14181b2885b1f442424257905e2f8c07281bb17ca136c80784051c8e1c9422b856f0d4a2fb471d8b928377193c0dd8bed09ba076661b8bee837701841fe8be122a2342a0a8c4f50016037618887d080d30c446cc406781ba3722010c08305ae201a007cdc717c5002e0078be900161374926400b801e2fa40dd815117ae019c5f081df03b6078c5e9810117da19340058beb0ae604ec3ee8843109216d46a38f40801700845c5800b0fb1019e0a88e908043003c5f480e500422f6c0338081000200245ea81d903b62f4c5f0902b1d09019e0078be901ca019c0108bdb03762fbc145806906122f840ef81db17a62f5403687b30fa638e20a8c00f17d203940108bdb037605440e981d517162f4c8598be081cb03840728bfe84a702a45eb40678d4a002c5f2800f17d203340658253171602a45eb847108ee2fbc5f18beb0c9e019c0058be5001e2fa40108bdb00ae06ec12b92ff0ad610b405d884b104220e428184b30b4e177c319861717d910b60058be5082600845ed8309060a2f845ee81db03c6401212bc00f17d200845ed80570376032c5f384b9080e140c41e883b1072208c419884b1fa6125c182830117b21b8c5ee8bdf04220b9c1674253885a00845ed830904ae094c5f088cd1c6510b6352802117b610b45f58bef05161b740008452885b002c5f2802117b606ec06680cb08de2fbc5f1828b0066414c033c083010a02045ee8be717aa4bfc37981db26921c8a005c00f17d200845ed84db00162f4c0ef81d317c22f5c18480e500ce2e2c6d587a505430a2c5f74067801e2fa426d800b17a607645ea8081037600845ed805703a62f5c07281df17c20c2405d8821105236340f08bed019a032c6e7872500ce2fac2b78f4108b61e4435287208017003c5f484db00422f6c0dd842d17ae0394005857b17da078c0ee8be117aa0404184837b010235ca033c47d17de38945f1400b801e2fa42168bd701ca136c0058be103b62f545ce87b5001e2fa42168bd700162f840f18bed0c9a136c072806717160a845f5802117b606ec066830517ba11f422d8be310563634410883d0c36140c283879109721c9444a47b5804236ac5ed400b801e2fa42168bd709b603940108bdb061236ac005442d801e2fa426d802117b605440e881d703aa2e2c5ea8bed17c203842bd8d848543003c5f484db00422f6c2ba82a117ae05440e881d517162f545f080e11b090a862ba800f17d2136c0108bdb00ae06ec072864f05421f746bb882f107e210c22a845b201e16d4006882906024e2a007c02117b62fbc144800e854300845ed93c50fea0a82007c42d17de003c5c5802117b61f7c5e981df17c21ed499647df8fbe003c5c580a9026e05a23efc00f08fe2e2a216c7fb105e) (ReplayFast.packedGroup 6 0x15c5e98055015603fc2ff81cd09ba095c5c580a908ee2f5c5f78beb0b4619a46ba8f311afe192c3b583b90d9a22f212bc027027a11ac2b581ad80ae2f4c05580ff027606b46ba416387862f7209ec00506da015c5e98025019e09e41bb8bda800b13d409e8d150f72095c5c5800517b6058c5ef80e31f69003e236800e838f015c01284dd17da1f0c2da835d180e4d7408d4163804a002c0e3830d1bce21640b18be8800b095c5c5813d1a2a1ee43ed8d570156082c0028bdf015a071a12bc13d0fba20fc054847508e211dc5eb8be917d6095c0a88bde800b02ac150800500c9082e14181b3000b001412c413d80ae2f4c013820b038a2f5408b811904be015c5e980ff0ad604f212fce7708d5082e02b8bd301fe04e20e3c31100ae2f4c05580ff003e002c06887d101a603dc5c58bd7037e04e46b981ad9a2a00040d6416389b22f9c36085b50779044602b816281631f9c40287e31b26082c1bd82bb0646096202bc0ab01fe009c0888113022a2f5404080b1038e0c4418e831706362f7c5f08bdd17b6038c1d8805704c2097c5f287e917da1b745f38fbd09c2358212fc0b106222f7c18d8bdb05020c745f0831717ba394c058831b17b6015c0888bd5063a2f8418b8bdd0762082c1888bdf01c6071c0678081015603fc01387f31b2635c43f08829057e05fc26f86e304bd0986058831b17b60c5c5ee820b06222f7c071831d17c2033c0888bd5022a044c05586a51cee2f945f7828507ba1fe412d425f8bbe12c45f3424f8632312a0e3c0b1018204445ea801f0392071c5f68d0b17c102c61c4801f001602c406880d304c22f841838bdb00ae04445ea8081022a044c055802706f2097c371850517ce126412787df0e9e1bc41fa8bdd06da053c1058ded0fe6364c6b8883310520afc0bc83b2849f002c130824f17c112660058113022a09845f0825f0a0a2f9c3528e7709322f92282c6ef049e1d3a12fc3790712007c00580b101a2034c1308be1060e2f6c08a8113022202ac01392490e3e1a9473b872517ca12645f387ff095612cc28f8ddb17d20db426d85051c06097a24cc389003e002c05880d101a60c1c5ed811117aa02ac26f92fd037a2f5c05487a517150de61c4801f001602c406880d304c22f841838bdb00ae04445ea8081022a044c05580ff004e00943c8879d0f3e1d3c5f681c906f22f9c27085e101761f343e78d691042355c41b8fbd0c3a0eb42b583b305a62f747178dec87671b8c34084991b9610245f2438981620c1c5ed837d17dd0de637787fe849f1e741c483f481630c1c5ed8adb016213d45f240b1860e2f6c36180b117ba082c26b805702222f5404080ab01fe13dc2788bed17ce072405d8829049e35a46c686ad0d5e3ef445883b30aee1d02058c11117aa02c40e484f717d902c626b830717b6015c0888bd5010202ac05d87cf1ad220dc26b80ff004a13d427b84f117ca2fb45f385e11f7a10240584261860e2f6c02b811117aa020405580ff004a071c36187b51ad2098426b84f509ee13c43e78be517da2f9c41b85e11f7a10241d886bb093109863da8d690d8604445ea81c7060e2f6c0408115022602ac012800b04c21a9473b8be517de0df41ee8bdd1f8e0de437186f317da2f9c27185e118210f760e380ab01fe009c10583b117961fc40bf84df0fe6177c5f38d7109621b8c15f437d80160a141458bdf0fa22e2a1bccfc70de21bcc3a785fb1045098600f800b01a21ed46b486c302222f540e3830717b6045408980ff004e00943ef880906f22f9c3fa8fc71a1e2f742ef826086f3009c40487e917ca1b0c0888bd5010202ac0e3830717b6015c0898115003e002c06887df0f9e20dc3da881b1ad203fc01284090fde3f1c3918bdd0f221e6c1d883dd0e9e05fc1be83790cda178a3f7c05700161b8c24c85df10461d3c37887ee90471e6c2cd864490131b0c0888bd5010202ac0e3830717b6015c0138113022a007c00580d10fbe1f3c41b87b51ad203fc0128bed10122f9c2f08fbd07622f747e386f10dc61d3c24c840917ca16746e5480997aa1fd43ffc5f709611fd602b86e30de61fbe3ff8bdc8fbf1f7c5f684e309c22f945f386dd9b961b7440447df80161fa45f284db17d21f7c26f8be68fbf1f7c28f852722d63eac37d874f0b36190a3f4c5991b951ed6361811117aa071c1838bdb00ae020408a81130156007c00587b90176135c06887b517da1fa426d84d917ca2f9c2cc8e7725fd1fa63dc811117aa071c04080ab060e2f6c02b86c30176007c00584d701a21ed45f68be91e56380474f47df8e3a1c8437787d98f361d3a3dac4dd17d203ec83d8bde8d87007c00580d301ca03442758be88d771b8c7e38bdc860f050c18345078d761b0c3a74307822a044c01280b385ce09e2058c499075a3e8a055c02505fa02c4283827901562f4c089811505cd02ae17e801f001602cc01280b10a0e09e438680d10e1609c41838be5016a03fc055807b0cb7002c7fc813b17da15ac2ba864317d6196c28140ab85fa002c05980250162141c13c870d04e209ec38586a5060e2f9405c80ab004e00643ee8d15105e1ee422b8fbb08b6001c204840517da15ac2ba806517ce2f8c322864317d62e2c2f685f11dd24d148018fe68c332fa407d80f517be4c7c5c54507860e2f9405980b1017203fc005836d06ba)) (q (ReplayFast.packedGroup 6 0x2f82002c027000a2f940078bd5022e046400684d709c6137c26d8bed17ce2fa42f884b109521bbc3a7879b0a2a3712006c13d001a2fb40bf80b301be015c5e980ab01fe02ec0dd8bd6817700145f280bb17b6007c0068bed255a2f7c0e380a9171636ac81641c781762f6c0068bed003e071c5eb80a9255a2e2c1418bde838f04f40bf800d17da02cc06f805717a602ac07f81bb837e35d209ec13d01be02ec5ed805717a602ac07f831d062e2f845ee81cb06f637e209ec0e30275037e0068bed01be038c059813b86222f7a06fc00517ca015c5e9857517d615ac0068bed038e015c5e980bb17b60ddc02b8bd3015603fc06f817f1ae5037e06f8083062e2f7206fc05701be2f4a05dc31b001a2fb40078bd50232045c02b8bd3015603fc00f8025001602cc05d82e702fe13dc13c80d106da36440e58be10f3e3f140dd91e4822309ec03640bb801a2fb4059800f17aa046408b805717a602ac07f802501762e2c0548bd7037e0b9c0bf813d04f102ee0028be500ae2f4c2ba8beb0ad602ec0068bed016602ac07f8025027604440e3c1bf03962f5c0d68be08377063c1f941ad89ee1e7c7a5413b801a2fb40078bd5004e002c042800117ce372427785f109521ef431e84b3107e378a088c0551ae61f3c3e2836d105e001c13c86a510a502ee0068bed0166003c5ea800517ca015c5e980550156007c0058be91d3213a45eb80d1037e03d45c581ad0ad615d45f586590c7a17c45f3808510961ecc30c8bee8167007c00580d301ca03442748be8801b003c5ea8119022e009409d8bdb01760c64006836d0165003609d8bdb01760c6402b8bd3039a00145f2857b001e2f5408c8117015603fc01288990fba20bc3618d91010602140068bdd17ce11741e186a51b5e09e437a83870e9d02ee00f800b01762f840028be501fe015c5e98111113235dc09d8bdb039a15ec02a80ab1b2237345ee831302fd04ee09d8bdf00ae2f4c0e6800517ca15ec05580ff06221b0c6ba817f801e2f540138025010602145ee817f17cd04ee02b8bd3039a00145f2857b015603fc071813b171602a45eb8d75004a020c0428bdd17ce06ec3798dd48377003c5ea83c3172504ee071813a82ff13c437982d3031e12c209dc05717a602ac0e6881881633a8c97d845c801f00145f2805717a601540558081038a09645ef81c701c61a9400787af17d9003e0dd8be104b22f7c058801f0016038c12b80d1001e2f6c02b800517ca2f4c3cf813b09b61fdc7958b8b17ae2fc442a413b83762f843cf825917be02c400f800b01c6095c068805717a60714040817100aa02ac07f802700321f1c3f0813b06da0fdc1d6908502fe046c2ef854323c904ee12c8bdf01c604ea0ddc25917be003c5ed805717a60dec0dd4259801e2f6c02b8bd3038a02ac00583110d86095c3e888191715095e02b8bd3038a02040028be500aa02ac26b84f109ee1f3c5f38bed105e10242bd8454838f015c5e9800f17b60ddc5ef80b1001e2f6c0028be500ae2f4c00f800b03762f840e384d709b61fdc0688f2b171621545eb41c797be06ec5f080e300ae2f4c0e28081000a2f9405580ff001636442b5857b0aea2fb45f58e3b1eea1cca0ddc0b101c6003c5ed813b000a2f9402b8bd3003e002c26b84db01a22fa407a8f2b17163fc45eb40b181c6003c5ed805702e24a645e981c5000a2f9405580ff004e002c067831d062e2f845ee837b076202c409d817f09c6137c26d85df17da2f9c5f484b10e2619146cb85431b29003e00f800b001e02ee06980e501c62fa40348bde801f020402b8bd3038a02ac02a800f037602ec68a80ff004a0c6c13c836d027106ee0028be5003e002c27184db17da2fa418d92b11c023202007c171000a2f9402b801f004a002c00783190d8606ec138836d06ba046c2a385430276135c27180d117da1e7c8f241bb83762fa400783190d86015c5e981c5010200145f28055015603fc00f800b09d62fbc068861901ea1ecc3e9884b09c6196c3cf8bec837709ac00783190d861a9402b8bd3038a02040028be500aa02ac26d87cf105e3eec6ed8bec827b0db46b9413b80ae2f4c04081c501bf03fc0558d72801f2f840028be5003e002c18d800f09ae136c0688be91e5603ec5eb8b9317bd003e02b831b0d862f4c0e2808100aa02ac07f80bb1a2a044409c4005801e163402b8bd306ee0012007c05717a603fc013813d08d615ac0dd8be908ea2e2c06f80b7015a04ec6ac800e81bf009c09e81bb17d211d45c5846d17c600cc02b8bef08d615ac5e980ff003e002c0e38bed039a04ec12b8d1501a6037c3dc80d117be01ac186828b17b5071e0dd8be9027a001402b8bd3003e002c0e38bdf1c9603ec5f08de706f62f6a0e3c1bb17d211d45c5805717a6007c0718257037e072c5eb8be11e56342a0ddc027027a11ac2a1800506da015c5e980ab003e09645f685870b2e06ec0e381bf039607145eb8be117aa3cec08b8bdf0e9e3c643368bdd17162fac07284f917de122c98f8727053a107c3dd880d10820cb416b87830d2a1b820e3c027027a11ac02b81bb171603942b58bd3015603fc09d82571e5234545f387b9038e01b41508bda8377009c09e846b04b22fb42c38beb0ad6015c5e980ff01522f5c0df813b0fba054441f81bb17bd096607284f9004e04f423585430ad6) (q (ReplayFast.packedGroup 6 0x72c0e7820481bf04ec5ee80b1000e2f94030800f00422f6c18080a91716038c029800b01be20a40428be709da410209dc0b1001e00845ed830101522e2c0718053010620a406fc0a91716003c010813717b502ee058800717ca0184007802117b60c040548b8b01c6014c00584e717de034418b8bdd010602ec41487b701bd02ee0038be500c2139c00580d1063a2f8418b8bdd01522e2c007802117b60a0c0e080bb17ae37b411a8bac823306fc5eb40b182762fb4007802117b60c0407180a917160a0c058811917c2001c5f280611a1504ee007802117b60c0407180a917160a0c058811917c2001c5f28061001613742708be917ce0c746bd40df9d2a3882058c00717ca01840548b8b001e00845ed828301c60014005850902a616645f684dd09c22fa45f38bef1af64c7c70c83170f662f847308bdc800f001400580b1016e037c003856b0a12054a058c02117b636ac007830101522e2c14180e30f49001e06f805d0162137c0038be68163003c0108bdb060202a45c5828301c636ac058400782762fa40058d7b001e00845ed80a917160a0c5f783170d562f743f887fb1ac620bc3d98459000e06ca06fc00f00422f6c05480de8277003c0108bdb060202a45c5828301c6136c6d587a4817700841b88bda80430084127800e804300845f4805f00163662010c05f001e02a45c5800b17de0a7406880bb09ea2f9401084f709e209e45f68be706da086449d857b028222c4001815081772fbc05d846517c902ee35280a91716003c07184f117ce361c41787bd263d02ce17f813a801f2f7c0078bee815b192472e8c3a801f02a45c5800b015a1a9405981c317b6017c0dd8f5317b2071c5f2800f0175071e05481c71715070e056800b0d562f9418891a0815b02b4054805d02d617642e380c882a320bc3de8c3a81cb34fc13940bb846e2fa2056c0a91716002c007831117d2034407284d709ea13c427b8be517ce2fb46c38085105a36346ab80ad01663a840188bd91ea62f6c7a187f105da2f82059c0a917160a2c14b8bdb1ea62f62056c00b001e2fa40548b8b09e22f9c27a8be51b0e20bc3de882d1aae363404284f717da135c07283110e2a02b45ed86bf017602cc03240bb81522e2c0028003006600c45f18bd91a96083c736836d070609fa056c0a91716002c7a18c5f17e22f82054c00b00b602a4655880117be0c44056870301a102a60a88be517de02a45eb81c317b61aac05d80c10186034c07980f506fa2f7c5f482590602136c12b8fdf25f902ee0a88be517de070c5ed86ab01522f5c02d800b04c202ec5ef800f062203745f480d117ce136c27b840917da115c67c8d7e81772f6c0a88bef00b6002c142825f01a213ac05d8be884bf02a412f8bd684c32fbc0548bd700b6002c39280ad17be1c9c1308be8815b02b41888344838705445f280ad17de02a45eb805b00160c6c9798f5724722eec4078bdd17b2070c06884eb17d232dc14887250e4e0d02148c0a917ae13ac5f484f717da0394041815117ca01640568dcf05fe0cf45ef41c3810605445f2805917de034c07980f517be2fa417f82d70522136c8eb415182a22f7c0e180f517d202a48a88bd6840b43545e941c389ea016c00580d101522f5c18e8be102a2387a09dc2d7065902b64008bdf0016016c09d80e5015904ee4008bdf054e2f641528bdb040a03cc13d8bef01522f5c02d8005001604ec3e884d7038602d41858309060a2fa45f08bdd02a2037427b8ddf17ca2f9c5f684090c9a115c415882d1042355c12e836d197e186c30b87910bc236845ea41c397de002c4008bdf02761f4426b82a517b609ec0548bd702a213dc5f28bed0d56070c97e413b900204ea130c4eb01a2097e18e8b9284b30c0426d86ab186e20f46c68d931c7d037627880dc84af02a45eb864f1c0d02ee5f28bdb0602039426b84f109ee2f9c5f680bb1b564bf205dc1c3039a2f5c5e980a901762e2c6fb88b080430c7c2788be709ee2fb4204808500b2039426b8251041e085c5ec8bdd05fe35e401087cd10521c9c4028d8d057a115422b86e50af21aca10cc1cd039e13120e3c4f50375018e27981bb038e2fac279805f00160c6c03180d0838f13cc237858717c64bfc0198be717de06ec5ef829d0e4e36e20ddc00b1bce05267a98bd901f62fa40a48453206105265f780f717ae05243d68bd28293034c7a98bd9052e01b43d987d301ee2f5c1b681491aca2f745ea83fb1eae085c5f083351e2d018e5ef80630b56030405083f917c20e140b540678062034c033806517ae0a3c07b8bde82ff08641c18278827b0014005856b0aea2f4c1c28152826f0a0c07187b700d904665e981cb1735040633d86a081bf2ecc5c540bb8ade354a055c30d1d262f941398405015502ce14f8bee81571a9402f800b17de02ac056c00f17d102ae07284db1cf901a61878d2480af00345f684e317ca11cc09b8166801f03ec034400d971602b405b80b9001e002c98c800c801f017c7d9400d97ae2f7c5c98bd71716015c5ed84d700160034068879f0156003c6e28be709be2f9436085251c61003e00584d70f3e190c2b5800d015a00140808bd5001e0eb442b83f71a2a0dfc1c387b90532395a055c00b166d015e05680b701722062007c79f016e135c32190210ad6177c4568856801b0c6c18e8bdb1fe2) (ReplayFast.packedGroup 6 0x2f7c1818be105fe2f741808bdb017202d40078bd3000a2f9401087b3243e15ac09e857b17d606b45f6400580020c0c5f082ff17ba0c045ed80b9016a001c06980c301522e2c00286c119ce0dfc1c391950ad6395c90f87b28003003c5e9800701a602a45c58001016e00340058f2a801b0004054800d000e03f4007805717a5003600080b7001e2f4c00380d301522e2c07d8be900173ecc0058be501522e2c26e8bed0d82018a005c00f17a6001c05484db09c62fa4795800d17d9002600380c1041e09ec1398777017a02a45c5800506fe39b414c8be301562f7a000c007017a02a45c580050022004c5ed800104f6000c1bf838705320a4c5ef8bd9041e02c40558be2800709ec0548b8b1a9a1aa2000c00f17a6000c08c800300421eec40687b3104a1ff40078bd3039a2fb40e28bd50022004c5ed800101762f7c002800906fe0e1c0058be500622f640198bdd042e2b3c79f4033800e034c15e80b30dc61c9478f4031800e3cac0078bd3017a00140588be3080a37fc22a8beb0ad606b2005c0071e56003c5e981cd17da07145ea80a91716018c74d85068013001c79581e7000600843de883f0f7621043d987fd001e2f4c0e28bd5039a00440098bdb000202ec5ef80c100163c6c5ee800917b21c6c3528bef0e4e30dc36f86528013081c6d940038022004c5ed800101762f7c0078bd3000e034c0548b8b00a635ac0168003006600c46b98be317b20db40884001801e2f4c00380d3018202a45c5800b01060204057800100122f745ea806507861ecc3e98e2f0271004e56d8011001e2f4c00380c10016037c00981c5039a2f545f680210f66358c6ed879f06da0fcc6f6816280272b6c009800681bf003c5e9800701a602a45c58083010202bc5ee8bd51ffa356a05dc00f17a6001c07b8bd7037e004e06980a91716014c6a84011801e2f4c00380d301522e2c5f081cb00222f6c1508fe08023003c5e980a91716001c0098bdf01ee2f5c0088be101a6352c5ec8031017635b403280091cf102ee0548b8b1a962f640188007001e2f4c07d8be90396034c029827b26022f746e687b7092d004e00880a91716004c147828301be2f641078bda8027001c06980a91716014c0078bd317c2072c00988291b26212c3d980bb17b60dec10540bb8022003c5e98be1039602a45c58053000e034c009884b0f6602ec5f180e3005a00c45ec8111841e001c06080bd01522e2c00282790d4a00ac936840b17ce2f943d58bee81c7003c5e98be1039602a45c58053000e034c0098d6a817702a45c580330175004e0088be1001e2f4c041800100122f740098bd90422037c73c80ba81bf001c06080a9171609ec141827117b502ee00380d3015201945c5401397c202a45c58009001e2f4c0e5800701a60dcc05d401197c2004c0088bda817704e46ac931080230044004800106da003c5e981cb000e034c0548b8b1eaa3722008c011000e2fa479580fb1d3d00460078bd3039602a45c5836d002236045ef40b1841e39b2008c00701522e2c0078bd306da052413580108027003c128838c801f003c0a5801280cf161424440138026003c00380a91716019c5ed81490eea02ea033c007002603dc00780a90162019c4128007002603ec5f4800f0ad6136c6d5845a8177019c41280070026003c2b580c101522e2c0a48d4b0d4a2f6401880bb1f7e36b42ca820317ca0e5422d40bb800e02a45c5801302921a9407d8be901ee003c2b5827b1d3a02c60b7858f17c9019e007800701522e2c00980b117b605243ba87b301a602f400280671b8e2f645f18d4b041e0e0c73640b18f6602a45c5828700432adc0034013801e004c5f2859917da163c5f580a917162f7c0108bdb026e20f40588be909ba19240ec40b197be001c07c8b8e80272f7c0108bdb060202a45c58283001e15ac05887b3104a358c6d5825b00261162058c0a917162f7c05d8021801e052c0108be50b2a167469f87c28043003c0a58bdf000e034c06080a9171600843d9931117b2083c088827080432094007814b0ad600845f680a9000e030405886a5014102c6271882508b50086007856b000e030405480050b26166c2c58d3f1e5609e426d91f8801f0014005815300422f7c00788a317b5003e0078be51b5600845ef830101522e2c141800f17ca001400581530a12001c06987a48043003c5f280050016054c284836d000e034c0548b8b00422f841c28bdb050e01b43d98d631e49008625c8006801f003c0ad8bd710620014005800f01522e2c0a98509000e11bc0ad802101fa12545f38bef053e4bfc3528be301a6371c3d98d6306da0e145ed8ded26fa1af2010c473001f001c054800f1e5605ba007c007015200840078bde804302a45c58beb09f2001400581530a12001c06980c3063e03f40ff829900da1ef441f81d90c922fb4321879f1895003e07b816e800f001c5f284f5000e2f940548b8b00422f6c06f800f17a6072c5f0800b00c23c9c5ee80e30f66358c734400f8162001c5f28061001e00845ed80a917160a0c002800b02a60db407187b31ac637b48208bdc81c702a45c5800f004202ee5ed828301c601b2058c13b17c2037c0038be500c202c45e981cd1a162fb2058c0bb17d202c40038be500422f6c00780a91716163c2cc8beb17da192409b883d03b104ee06f800717ca)))) (q (q (ReplayFast.packedGroup 6 0xef452881ed11e234ac51b8a6f0c120fec69a46198262178e2e98ef28b9b19446a185e48b6b14ac3a4859da3221552127c59f077a29440f688f1017229ac7ed8a6d110e0e842ce89ef14c61c047f38a6f03e20fec12790828b3f0ef452881ed11e23f6c53685b10b66473451b459d8b3a3f6c53683a113de0ef452881ed11e2079c44386d112a201f40d98129028605922cec0b914d63f6c5368f931f3e29bc204c70114c502e62ce8a6308123f6c53683bd14a202e451385b303e20e844f787770f0a1d5c51b814b19d608da2cecfdb14da10241de8a510172289c3aa81c68b0b0c843954409877a29443928fdb081229b205cc7251fb629b42c280b90da62a2c52d45859fb629b41de8a510b0a28dc29b85bd1a5623c40f68e49142a13f432a85ff15c641722c9c631203e449c76145859fb629b41de8a5108af16c499d442b8cde19dc21540a9944e0ef452885b30ca628dc1de8a51144e02a45358585081302e422b8409133e28542c6c4fd0b8916163ab81c681530fec3be81f10152161469a870714dd02a60f383a113de28dc51381470a5a0ef452885b30aae0474054409380f2024c07e4585877a294451385b30efa221c0f889d1227619422bcc5d31e2111a62ff8a6f0ea611a2282c48b1c5a1222234c3bd14a214142bc85ab0b6211a22bcca6f0f2e29bc1ea8a03077a294485391688813102453545778a723de2282ca371c2a141453645098266141e22185648a0b28dc53783a113de34d41e783d51dc60d6450145039d8a1a6a271cfcd0636126226dc26d04410ef61de8d0114d910169878e430ac50ef62ec83bd14de1df420285ff110e138c51b81f1074227bc03884da89c70ef4537840509bf17fc81d44dba17a298a26cc4310ac1135e098816e898b17640b744b78b9e34a21dec4b70796267c1de8a6b096e07ec2e284f91c0912de1d089ef0ee6101431084b706b20f8c1c783910973436412944b7880a188452288f10c4e28dc29885ff140612c60bb85e688af29ac36c845712a1126627b871e88af29ac05c86d308ad125e1fc872a892b090486e447788ce1dd429b859e880b101450a84738bb24332204c6d321be296a202c409144e0c1c2028a36860f173c18344058812289c2e7866108ba29142028a6f0c1e11cc2eb8f4714d911ce537860f21ae34d4234c78f14d911767888c0b1d8510261de8a6b1d72101453788870bb219940f38409255e100479e899f0652298c4a8878d001e29b452d83a1015e27bc0388a3688130ef45358a6f079e435c1ea85d7140629b41d48aeb0812254222dc4f90fd510162ec84050cc21994990888708b313ac0054405a0c21e842028a6c88af003c52d44558016397a183cf710a6e0c1c2b044538b8616821dec5d91a0214841de86691bfa249407b88872766034427a848900fa07c2204cb5f14c510163b9905c877b14841de43f78eee37d21dcc733077234321dec5d907790f763688733067625421dec66b110e0c2a1dcc33b03e10ece3a6835906b6064464b4395824606921c4c9f1070f0e641d28ab086ff413c8e0407f80fe014c6c1437d86b2045c82b437b8eea16921bcc63324b90d8e04482e48227044c1b1434585f60f1c6ea43418cf63872189c6f7062e1c82185d2ad0e650b9e06180c105ce1c82184cc8520350c1e3308cf50cc90c16165822086070d341b5430187220e4c18c80e485df17343c742ed8cde4cda171c3cf0bfe4a7a16ec3a312790b5e3188af0858b052c6a28141247649da15fc63120910a861508728857b18c429f8edc8543192485e429f80661d24774429d8b5a4662149c1b907920662105ce170ded081610582048523148c335428f8e960d741ad913e851714e425193530acd00c633d803302023e3c108804905de00c2144c9bb1f12053c79a42878322065c0ee85f4850b2f1c25b8bc485072fcc633427f8ede1e8213ece270f4109860ea820101820fb212fc10f21f5096e312866909ce168212cc45f0ef214dc221847124764e448df8d3f0055095e9a8880280e31dd41358d392446052c93e874d0e96168c2d28d4909e6078c23480d124b60c3c03881410551093e13587771a720d743a6927d24464b649728705257a04bc85a83f2846f171c7044235a52645e210cd2191565085e5808b6c84170a245d8420597620a1c13e8bb483b30c5c16641c78b661e120e1c68900650706762869e837f13f439441bb8b8e46da0d9d2b518663b147c19104835b051c1ac90b682c71bfc37e41518cf245da0a4c7370aad0506026804302d504f62338fcc8277352473141399cbe0c7472f83eb0c4e3eba09bc639242904664ed89cd09fa26ca088c05f063645b2004c009183a304c16b8c1881c7145426a40df8e8a1d341c840bd8d8e1ca205dc70726ea034205cca630d9a29aa058c05f016102de29b934a816b022417140b39d6a4be2057c5af233102ae2b184790acd02a603e816480c7078c3214057858a1bda019c4a30ded00c604f80c101de346c1674021899a37bc269401396021e4a008c74b0e860e3a007c2411fcd003626e81cf1095002e18e8f388013002465d82db1951002616e82d91949001e0ed9280800b0c44398834280071c6439084f10ded00060078bd30152140c000800701522e2c07b8bdf06020c0c5ed8be1000a000c147800917b10016000800701ee) (ReplayFast.packedGroup 6 0x477c46b40398102095c2b583cb05aa303443c82f105f20bdc3548c9d1926324464a8c99040e0a3401e840701ea00e49dc815701fe313402a8e35020d00e60408169185e1664081803919361fb402c87a281eb05b40b781452771035e32e86250c4e18a42cd85c30c8e0f2c3f280d702d205b402d804101ea04d4013810d01a218bc1e383ef033e417a317c7791aaa235206bc7e504ae0f1c16a814b07de448482f84690a5e035c31781a10aad18be13d805d05aa022c5d780f501a2067e1978b0c81af14bc0cf81bd01ae00d42ab459b8b860f2c1e385371ee20c1c25e812b0c521aa4317805d0296166c98285bb0de610247a782fb1c021eae197905e8c5f170c25e83070cba11ec0b644bd8a6e158220dc3f918fd104e73784591eb9095e12b85bf078e095c1e592751d16187c3d586610b4211d40b542578836152c1e383cb08261de470a853f046a16f48e3856104ae12343ff87cf083e417c4288389097a13e489a441b88261de43ba87510e8638541e383cb08360dfc82f8795078e0dfc90c8ac1123a447c86d87ae882738541e383cb083614fc3fa88030bee17fc317863308261eb43e688c9126e2db40f6837f121a194c32a814b0f8a16ac27c8071226a1f845c484fd15f91f3620d83a514ae23d451681ed22dd1eb61e383cb1c2a1fd4401853f0bee104c20d85bd0f5a1f341bf44138fea104c3fe47cd8d7e1664783853f0ac2013c206923b24e218cc20d812b200e1f323fec53f0bee0f1c29f8e150bfe226c3fe8a7f029608dc32d47fd87aa1e623dac11b200d104e29f87f50bee17fc1e383cb08360e943da83a50a7e1fd42fb86330bfe200c1e383cb08362e7c29f886f11c207b469a8653079e0f5c2d989df101a27e435f812b0266369c20983b3005634fc88b47f5878e0f2c20d81710ffa17fc80587f5100a20241d2880c901f2b0c3668abe901b1ed447090a70b5616cc78389f8900b1fd41e383cb08361ff480585ff100a295c47a90a70b5616cc7838a2c900b0e943fac3cb078e1ff480585ff02e2385420d87f5126e2db453a81ed0ca616ac783839516591fd61e383cb0ffa18cc0c8801f0bfe05c470a841b0a7e2024503880507320e8c2d58a7f12c201c43fa480987aa1e5c39c9272900b2b5485388fe9003359c17d43d187a24c2a3ffce151c9244823fec53f078e0f2c3efce8b1da1106e318901d0ee21e8420d87de8fc30f1c3f087cc8ff71d2c1ae913e8ff30e9485047f7a20629c23face8b275a1f323f9d36912fd1f861e3924307961b7c251923b0fc2026c11f82fa8f6f0e944a1468b949a07b447645a9874a284220dc7790a7e18c480e87a10f6e0fa41f585f509e23a2c20d8fab0dde06442d480250d6e1a2c9ca871c8fe314fc82682010c6617da3f7c61f15491fa61cc83a1140d1f9e28b89228fc71f943e747e19ace36bc1c647df83b609f23edccdf05f51f3e97891468f9b0e4c1c8928906011f16197833501a11db63b68bc88f872dac0f689348f773eac2fa47b9874625823dbc53f0c6240743b887a12222076c9d647b593fa2e7c52b47b3a0fa29723d7c9b114f51eb63b68fd88f5749d430f8e808f4b05c4770476b87aa4b42334c6f30ac5065e80590570cd1045e08b81968e7f0f6c69646fda1e21d9455946f596022d72379c12b026600aa201c1430805116607c8458846f1dd411b46e58eba3b7a36fc4a1271d020e04193408c93009432446dd8ba61422361c5231f61001607d80048d83085498346bf8b7a4cfa35ec30f1af91aee2728f0e8d5f017c5d246ad8f22481231ec77d0c791aae29b93348d5303bc9bc467780b64af232dcf47246d196669a921c8c9f0d74927464d89ee3fd2324c0191a2518f63a98b468c3718d446d459f86b63a920d3c6e3034d164e37b84f5208111a61ba91b48813013469741c5861a3cda083c1c5020d0e2e1c58e6a87bb17c468743bd862e1bcc75743b98e8a40a2127c51522e902a605c8a6b049e02a43b8870708123f6c53688870e02298c36486d114b625440d987090a86051476886391a660ee2054cfdb14da0ef42ff80a903e2093c20480b914d63f6c53688870e02298c36485d314b63bcc09581b2877b3f6c53680b914d6093c20488870e02298c1d089ef0ee61e841f581fd0a4a0f72127cfdb14da0ef45288a6f08d2093c30486050c3628da127cfdb14da10243c1824f077a194c5284409877a29447ed8a6d0812115c51b44098b8e3f6c53683bd14a2164c51385b3081229bc1d089ef03e20b5c9548a45023a3d622c9c59f079e10245378fdb14da392429b85b90b26291469588f1074227bc57183e30bfe280c0bb84b10e7e0eda2cfc3bd14a2102453780b914d63f6c53687710f4217fc1278887269207f432980790b66289c2d5852503e20e844f78ed704b21222204c7910b3e102230dca45074241244f7459f9fb629b423483bd14a216cc5138ecf20b910267ed8f9314d9093e2048a6f1fb629b42cf861b049e3e4a30dc40914de186c7ed8a6d077a294451b86090151093e1278a5b1fb629b43648a63081211a4233903520b910261278a5b017229ac7ed8a6d0c7a1b24204463d877a294430d8a27017229ac7ed8a6d038e1c043aa8a628c3b44240e3461b877a29440f688f1017229ac30d8fdb14da34ac51b8757049e296c2cf87011782298a30dcfdb14da)) (q (ReplayFast.packedGroup 6 0xf2c20982990296171c13082f90b8211149db923b11aa009491792a5079e498c34c847108020c7c15945c184ae42fc2e0894884c3104c2cd803704ae014c69b814b147e25241308a41214e447c2ff8a4319d63b4a309c5c703ce07b4976807d215917062cd80531a6d03c60a583a90b8e4aa40b4894902ee03c22cdc03707961df4475885f0b3616cc4728da70742022c12c86be8b370f2c8318257079623a4029859b1eb223922cdc85f08271afc12c8da681b7052c53e4053806e0f2c08e83a505fa014c20980db07524aa44654413823a1df42cd85b30825036e02980370efa047406d81ed0b35139e2cc820081b7014c12b83a501b604741d484e702ee1702273c3a900a6095c1d2811d09ce170695489488b374aa485644e780a60bf401b825707960e9408e83c70296045c27392a901e30ea43be90ad220214bc7ad89570b320804078910c8b3307549a444e78b8e31e208bc117032a076c77144e1810e134a130ca3f0b66287a029c2fd006e095c1e583a50efa036c1d0811d13d2278c4f388df10d616cc29781771eb627d42e38771006e095c1e583c720be4e2403e826102fa1e8410092ad0182014a239d23b00561a247ce4413a552440217ec11d238d0be63d38f8d0cf248c206dc11d238e0f1c1e583a101b604749548940820710f40804059a38e448201bc05905fa0f1c01b85ab02060be42e082570796104c1cc8a75149223cc20dc1771b39104e1d08058880f1aa41a242fd80b20f1c2e087e881eb281c07a88fe80b3040c1e383cb04ae00dc2e080650b560be41bf83d500b217fc17e83a511fa2a640bb876a85fb34d44f9405987aa16ac17c83ef0cca079c17e811d1ee20164183c08b0246448202cc9e711be27cc0bb8059032a321a17ec4691a6e022a17cc7710c4e1e847ae81d504f90bde3148ab4839b139c1f841038ef200dc2d58059020612f45e483070d7e1894236866b039a3b020e5c4670d7d05660bb8b0f02462922081c3c7006e16ac02c82f70c4e072c1e5810302b1073e1e38d5d100105160a2869a82b3081c1ae81ce82070f1c01b85ab00b20bdc31381cb0c4a07fc08181cf02961de43a685a502d60f1c0e5815901a10bde1e38059029600dc2d58f2d259a073a15dca491a6e23ca14cc027003a04d20e4c77903910a3600b801f00b64b0a103c14b02d24bb40208134839f3b8c8df831908260fca0a2cec5048a1a8a01cc7a7227d00de1e385c300b200e47378037039605120e6c14b0b861aac25e86bf0816041a0e5c14b0ef2017c03080c70b4a0fcc3a69116828b01642e180390cc219ac737862503fe00dc0a2810302961de40b58ec102b207262d2819f81be0c641dc415988be052c0398106828b052c3bc81ff0b861aac25e8bc90d7e102c0688107a47618ba081c3c724860f2c08186bd07e6359c18c91bf06ba4ee480d82fa8207052c1e5928d244648bc35793b92036071417d40f582462b1206dc9df11ee048c53b40378b86095c1e583c70fca11a401b808302ee419206bc39911e5022e76488de81071fa4032c9df074a29fa01bc5c3078e0164713825707960654641803705e6106a01bc5c3078e095c1e58059032a389c641803718020bdc20d40378b860f1c02c8e2704ae0f2c0ca8c8318f600e43f28c8b20be09ec23486610bfe19ac2b580db006e44948908f7102be05545d58c4700ca0dcc02ac1cb1f9500e61e38257079601640ca803900aa170c3f2808b0106389c72f8c8301ab0dfc90c83d507ae0e944ef408b8b864adc63c8d5d07f6320a041c14b1c9a3cb42d0929f09ce3cea02ac039078e095c1e58059032a170c323856b18fe020c1b6814b188e0fe41ff8c8318f2393464685a1259a07348df8055027e0c6464487dd07e613844248ddc8107170c02c8039078e095c1e5819518fe0fe47138c8280a70f1c1e5805280b3170c9bb4053832a0fb463f83f9190500e62e18257079600e499086651e5a463c04181c91cbe014c0a581590fca03540458ccb198e33245de81cf10f235ec82f846906fe306c17e827b00b103562e1803900a61f940a5808304ae022c06b8cca8117170c01c80530fca052c8c787ab1f5d014e0e480830b8600e48c793210c8e095c2b582d50b42015404582e905ee0bcc14682fd01aa11d402940d58206334a029c171188a05140cf820701ea041c6378bf91746035402940f58faa1f746b88849057603d466a428d8b8616842738f2d01a1072604185c30072463c79686652642191c12b856b078e386471385a11a0e2b8c27380551f2a1bdc045830f1d1e1cc467590b88117332c664808b18b1020e2e18039231e3cb43329321078e020c70c85a11b3e139c22a41459986315c045c1c90289020e2e180390cca191c12b856b0796022c43c82f107f2020a0cfccaf18a605162f084e11fde041a081ccc1195a31b410393c1020d020e66a8cd3197a07242f084e10c2e211c4108d770106041c5e1815918c1022e2e180390cca05c432382570ad60b541fc8cd50392022c63085a1020e01543ee8cd3109203d62f084e10c2d022e611815502b230fc5e182990115035e2f0846880ff08e411f802a80b3184c03f405588e6169a029c0810bc213848d78b9d00a62e8a01cc59b0b8618a4313865d01ae00e402a805907fe306a02cc3c71aba0fec61140558b86166c32e83cb01ea) (q (ReplayFast.packedGroup 6 0x98c157403781ea0f2c47983c711fe0d3400b8915027e00dc497876117ed04fe29888c1123500de1e58017122a0f1c47f892111e6424c49b812101ea00dc1a687410e1624c445a848d027e195c2b88654827f13e47394121879604fa07ac0370796248447983c711fe0d3400b8915120a03d44949093126e0e8c4688121126a13f48d486550ada15c45fb8741125e04fe338870b126104861e58017122a0f1c47f9093126e0484380892e82430f2c47983c711fe0d3400b89150ec22fdc89a84f90cae15b432a40f5879623cc1e388ff069a005c48a808f125e1d8407a866d0cf61d04298891b25aa05c474592d1259e0f3c94688fc81eb0f2c47990db222500de1e5892103de07a447983c711fe218c4338865002e245401b808f125203d41cc83fb11fa045c08e81330256401c090891b221624dc385830325a238dc66e8931044e08cc0bd849109260ae46af41218a721b7c92d41178ba63c5207ac3cb1242005c48a80f5126a0fec6d28701126d03d61e58921120a13f41ff872c811f0f2c479800f222500de1e588f3125e0e641d188fd11a20f2c0f38865078e174c03e816d02de3a2c0a18147026606cc49480370a72230478885fb0bee0ecc218926d19ee45ac03f82c30d12088201bc3cb002e24543b088f3078e23fc1a6891b006b14c45fb4017879600dc00b808f1c2a03d401a890f0732081c47e40359c2a0f2c00b80f5006a24bc12b891b011e14bc08b811d024224a4337906911fa4aa488941219c2a0f2c00b80f5011e04fc70a83cb002e03d401b82571242246c29790dd120a056420f8fff024233bc247919a82b3385407a8017079643744828257123614bc04783c711fe0d3401a892f02021a84498874919de31a42ff8ed311f904fe120911282433ad449841179c2a0f2c00b80f5011e447400b83cb04ae385407a891b0a5e15647ac841f01ea38541e58017006e24842a58035125e023c1d180f111a242fc4948425120a4dec49a86c7054224dc2cc8201012e41ba07ac037002e095c70a808f078e03d456a8b4f1546081c58b812302ee4b441fd8d3681eb005c12b8e15011e045c540808f04ae385400b8117116e03d4091854b079604845a98241217e06cc86d841f086611142a1855b08d216ac0a5807d1da603c49528107056613cc79b4121802e095c70a8117011e0f1c568803516ae03d4091854b03da00dc1e5812115d24dec5ad86c71fc611a4909841f035603c45ae80870b32135428c8200824319bc091830300fa4cdc11186c705660cdc5ad41178242385401a8017078e045c0bb8add01ea14bc04781230a9607b401b83cb1eb2156420f90bf15b219bc2128ab926f62b7c36382a120fe41a40d58a7f010e1354078851909cd048608b8177011e005c70a83c70f71045e04781ed072a03d60f6801704ae385404783c701ea04845878ac502ee448496883c70796095c00b8e15022e052c3bc836d158a22a413d856b079e0fe41e9925124462cb413393490f4213dc06880d3066a01dc6398c43175203ac09f8bfd1a2a3d92090c1ed04ae38540908159238e047469b846882b300dc10341219c2a023c00b8037078e0e641038a7e81eb00dc70a80f5040e417a07ac0171c2a486a029c33704823ad402940d98ec62fda047ce15002e0f1c1e58257006e023c06c8a71006a299c50388f314aa07b4524817701ea02a485e8a750e0e195427c86731ed628647d380871d4d03d607a86fb15ae29d207ac3d50df629d206cca0711e629240bb8a5503da195427e8a191c920562047c017078e281c1e588f304ae29240bb803714aa07b401a8a671122223416a85ff0c06181c3028a750ee21e841e7831d0802023c538920f06560c844148d8d01b21c7407a87290d8e21cc52f40f582ee07b444684fd143239245158d3702421efc75340d98ad6030c06684f509e208040ca8c75116231da047c0370bfe005c12b8a4914aa181453a87710f420f3c1e588f303da00d453384010c0e180c1e38a0702ee224444682d50e4a1bec0548673011e09ec37482ff1d4e0364403408f92aa0a6c14086b30e720eda029c3cb048242fc39987a7080d00d600b803704ae1dd41308e1500a6295452481ed01ea17fc30186070c0a29d43d08701079e1c2c054840114e20f1c503817703da224444682d5241e0cac190800f0f8e297c3e08d37116a123c7538035011d03d600b8e15078e014c503826104ae00dc1e58a4902ee29540f680f502b3449451540f5a38e047415d40598a5e05dc89285570c9634da029c0371c2a016455180532159016607a8257002e098470a805907464eac88d805312e503d61e380171c2a0e8c1cc8a7f00a6258202cc0170796095c70a8261078e047409182fd01ea05641a680171c2a016490d814b04d60e341e783b684c3098444283cb002e098417c83a311a2014e0a5805285f3221447942618796005c13085c911e509861e580171c2a447200bc3a5002d081e2dc876d082503c62e3814b02d24bb4103807d004a150c086823724c5014e6758236803f14dc8e385bd0d7e1bcc2058560802f00dc1e58053002e007c02d805d1a0605940b685bd0269014e01b825700a60f1c07889fd13f60e844ef841304c227e2078c59b006e095c02983a101e227a49d589e684c316cc7ac40f18752166c01b825707961df420980f10c26) (ReplayFast.packedGroup 6 0x343a0bdc3cf244505e60bc817b1abd1f06012919e8f7f0fe439747b580b619ec25186f705961ed42a2844b1cb51ed6251867b0dee1ebe1df8ee88787016c774818f1dba128c1e1820b1a16147c3d6c09109a11bbe2518033262a17e233ac6210e921bbc2fa4583874a02a21bec05b1c2d0aee02d862108710a360ff92aa850b18843324275856a0b82064c4350ac1031e1428b94818b0aec6278c5080c3177c254405f9e1606e202ec27518c5016e1be83a1074a21ac02f805d0772018402d85d90191016e02e805f077201841c6837d074a031c062805b219605b408e81e70cea0e4c0648359051a07ec43783f30b06217c97a8d3710e919d63bb805d00be0ee4030837d074a0324441828d1dce107c22092c910fd0df67ed805f00ba016c4478399112e0e341dc83cf00c203242ec828d219605b425b811d06fa0e4c3b987770ce90df643281e7018e03141ac837d113a0fcc97a8d37116d0186030805d0b8e4a423d5c5d922610a3602e805b051a05b233ac8c51e7a2322146c1fb05190dc61b9837118a90ae615c8cb4885719d4215476d8b5e3f7236fc27518c11abe37b8317262d0be617c87288d13479c2af84088d0f0d7477146698cfe083c34e465d87d64d22325c9b7138216bc4dc463f8b864eca0d1c1a3185518be5808599874a0c820d1cc2d034606745fd4321a1520c8451f457b9f2624322bac3830296172440845738bda13bc93345038ef216947f2874d05410ca6191832913b511f667285668547109426142a1a30a4a8a13ac2750af615cc667427599a215d466a404385420a8c021859908fa0a8c107804300b609d40a185030495166615082a3041e166415082a3041e09d4930928d2605184e37985648b931d3c2a2c5470a89150611b854121c915162a2802a8b33010c1258679260515c63a487b485072fcc1418bf5097631aa23ecf8d18790a86151820f247216642b8805b041e0a8c23d847d00f217243bb8043086648ec12386b907960a8430946178b5e16cc4b54613872205a468586610c0f075410045c98546083c021805b04e2092c0a18f828b832624193893c8b37043c790824a8b330a8c1078271863609c22b8c2a3041e010c12544e7821e406a249c66b03ae1982248c521090110e63d0866508b21982209c5af21c5101e0ff80fc87a72c1c5b58b4b0b5a2caa1e0c3a5149d0ede8f98b88876b098c15443b39fd20f121bbc18f0a8e046a195c1db07824eb2190ca570c1e28c217ec6870d121bca17cc4b50dcd0ba668d87c91db90aee1bb8c9e85730ddc63242a180b601049ad428192ae08ac11689a484c304a40dc42578a7e168a110ca3d0b5e28b210dcb8317121b1c5bd41efa55a1e820acc51b0e66134407680d6828b05143d38f82824315bc2b98c5c81af13446e984cc806f0f2c4798017122a00dc3b08765125e23f41d188d1011f01f413582af05e60ac201bc3cb002e245401b890f0a5a23cc1e388ff069a023c4948bf70e8224bc09080d6811f0f2c479808f120a1254889408f8796005c48a8037121e14b447983c711fe0d34047892f0ec2056449487410ce624c44399112839f176429091ef061619820acc3cb002e2454047892f0ec200dc487852d11e60f1c47f834d17ed023e1e58037121e005c48a852d11e6023c49484250746035c468812100fa46b434a92e711f9035e1e58017122a0f1c47f89370eba4e6a01bc0d7079600dc47988650b963b9c2b487490e9a14ec29e839911fa1bcc889807f00fa098c11082e90551035e1e588f322260f2c00b891503de14c40e788f3078e23fc1a680d70cda1a043a08761125d035e1e5803702b207bc2ef821b01ae23f400b89150a62073c47983c711fe0d3443286f7056a0b0c1da83d5126e1dcc385892f04ae1d845fb892884af10e42268e7a84374c4c31f8eb681af0f2c06b41ef8796246c01b83c711fe23cc00b8915073223f410d81ee84670b0c344928a84370f3c1ea8937040f1dcc31087a083df14e4968817125ea403449b81e98bfe42320e7c3cb11e644741e58931078e073c013853b081a4c2448d83cb02b224140f48f6a839f073c2e58036839f0f2c0e7893083d319c43398929001e24ba0e7c3cb02b200dc47983c711fe0d344328017122a07bc0e7892f0ec219cc0f482070a561d02103c77303de158c3a786f3043600441c983eb07d22cdc0aa866a83d34e6c49b41cf87960f1c1358777071e0e4c0a1814700fe07a40e78d491bd507a638a81e883df1d341ad866883d31ddc135838f07260fac1f4814301a201fc19a80770551056601b83cb10ca23cc00b891507320e8c47e88d10b9e05643a887610eba24bc49b826b03de1c540f48449086a48ec1c783eb07d2034428e936482b300dc1e585cf11e60e8c468839911fa21940ac8931087615842b4853b0a7a1bcc03f82c3240d07be13587770d02193c10385610ad21d3429d81ef0de5081e2248435247600ac0f7c07f032b0b0c1104159879600dc0ac892911e60e8c46885cf26f624d41cc88fd10ca1b8c0ca826b087607a678885610ad21d243a6853b0a7a1bcc81f807f05e208820cac671125e1b1c358872908a213e421d807d0905056601b83cb11e60e8c46885cf048203d69a587491dc900de1e5886501ea00dc9c6815904823b947f9867d0de505661e59152806f0f2c01b8928827f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ac3bf887508a226644758a3106c614b43cb85570c2a100444ece4105c9114622888939ede239a43ac31f10d723d47b78a5690731ddc1e486bd07e6051c1c98165025e206a09bc26b0eee37d41c6846510e902e609b88a3017112662dc853700fa1afc6958ecf27221b74976846308be00ac424880504c60ac2148c467029608dc81a853f2042037a09bc77d11420a442e388870e9209ac233902f09324a9438a8717026e20e406880752246121c07d88ce852302e414888a289af07ec26b438b8a2a3b5a148c77d1142224c1c58893113a1c5c148438b915a21aa0bfc26704c605fc01584310716121a449c0b91126228a474c4cd25fe1212451c3a52411224e451877704d6471403e88b118e20abc188807f19f60d0c07d88930ba623660b78ed70abe1022449c0b90da6224c1d28a52912709ac157822318e20c7c05c86d31f5202e4369877d04d60e945148451076e1c2c9ab889288a314b430485b108a200442bec3cf1b4911463a9925908a215f243fc26b10fe0aba449c3a5134202a49378a0481731df405c889311b22dbc09cc1390b7e052c03e92ed03fe07dc4748267071a49f46ae82b091d316fc3fa80d111c3118c4e3400b83fe002a46dc5bf00fa07ec97648d9817209bc44948d58c4e10e224cc4670ef209ac8e2888723a61a0495290e10056126403a8311090e233e02882ac84df052c11b84670e9240d492c86290c4a09bc06887f500f24aea44ac07d11620abc419802b1cd6121a449c86f112a224a466c07b18e1225644a80b910bb1c5c38a88538bb221743fa8852852317643bb826b238a01f44588c71055e01fc1a18cfb052122f633586650c461fd244ec89d1179225644a88a29193183c1c783cf2119231621886f2912b02e444a88bda38a09ac3bb807d116231c4157807f06220d0c45bd1e50d85225644a80b9113b471413587770bb201f463882af113a22c403f901b02de0c4467d48b186ba4a8244ec5391f0204ac2044895912a228c05c889d115b1c5c0fac5d903ea21743fa489d817221ae0fd826b0eee47142ec807d02de05b4097814710360e3c18e8e58817302e48de472784da496205cc86f0efa02e4450427f9ec2266a05cc7270d9a1e0c44e88670eee09ac8e2807d055e31c4111886b0e161c5405c8bd1071e01fc1ad904525be001426a827f0bfe3dec2d440b9863e0fac1f480d1066a0e9405c926f133521ae44e91db10d60e941ea8da514651c9e1e4872691530e945194727a37a21bc3938899874a23b2393c7271132228e3be88a1874a3aaa44cc6cd10ce2d7c1e7807d18e20c7c7b7487f8e2a4714135877700ea01ec40d838f07260fa4731486b8b8e01c2393c78310de1b6443f897b10d625d44af877703da41b485387270bfe10041e783d50f42260243fc895238a09ac3bb887f00fa31c4157831f113222761d289fe9133088c1d280a90d1610041e7926f17a201fc4cd488f911e496244ac86f11271b34433488f88ca1c7a43fd1bd10de1b6443f897b0d02223c4c0889312da119c92c826f04da225244bc177220d225623385c70296072c81a854101e21ffc89148938efe3b7a447c70b12f521fe8de886f10fe1b34447868110cd223e366877f10ce221c1d289ff14c228cc1ea8da2910f09ac8ad488389e6034243fc6cd0e16219a43cc6531126100243ac14701a121be1d28a5c90d7249c36c88ce90cf0e9452c45b789fa3e2a1edc3db254d12f62db84bc84af187c12b48658a3619aa431c70d0e1e034242fc35903c20774129839690bb18b48c74859883e047477a48578ee24d6242ac2b7234d214e9b280d09097107c34b4849818233f231bc63701a1031e0638b99096a12ec5cb48478c5a1e82422c6010ca9210e40d839283e705bc0b581f302a515d61888342800f09f400387a08997098c01544b784c6093202fd279096e04c42e781fb0ad219ac332804b09963f0402f40a581da029202dc05b0ae91a2602d868888fb016c23e484180b6410a41fc05b20e5140e02d85028b93016c2e4454580b615122b8c05b0ae110e602d84388543016c150461380b6184a2a0c05b0a810bf602d82fc803f016c00f447380b611ca204c05b081107be02d81ee838b016c0e2407f80b601fa379c05b0de5051602d8144839f016c0e7410780b6041a201c05b0805164e02d85928073016c01c47fb80b61fea22ac05b08a90b1602d82c488b3016c22c430b80b60c2a41ec05b13a1082e02d820a84b3016c12c41c180b60702147c05b051d097e02d825e9077016c803483980b64752144c05b051101c602d80708177016c05d416380b6058a41bc05b1af520ce02d8e6c9063016c84d400b80b6002a417c05b11a920b602d925a9057016c762482780b64ca20fec05b03f906ce02d81b283f3016c0fc482580b647f2411c05b24d9208602d922c8a3b016c28e481b80b648ea40cc05b1bb1204602d90848777016c1dd480d80b62362404c05b1c21201e02d8f82900b016c79b480180b63cea198c05b06611ffe02d8e988ffb016c68540d180b603423fac05b166d00ae02d802a8fdb016c67247e9879e10023f2c35907c63b8a3f0c1ed25d11f763108edc83eb016c0fa47d584463db23e6c62125ea48342fc47c99cfe17e23e3c425038e1cd434847c581ae1f1404f40eb8a362a94335849b01d606d406b87c5803a) (ReplayFast.packedGroup 6 0xf241aa847d10fa245c1e588670ce60e944ff899b14220adc3768577091e290243ec6c910fa160a23ec3cb0a2e384c21d8e1b18620b4497f84d5090a06dc15382a50ace3f2423e487d8ce20f2c48d83a5133a284c5008f670aee290a1aac3cb0ee6197438385370b72369c41e8509086238a44108263055a01ec0fe4127817205fc37d81270b0509fe0218486824f224c339849911e20f2447b91d90eaa066c13f83a51466288c440887d142227fc29685570aaa1d0401d8421020a0d54093427f912619cc05c8499079223dc2b8937b074a09fc4ff4893912623de03986c911ee23c41d28a13146a0a7451248f7817201cc2b8817f0df61264364937b0792160c8d383a52685126624c88f72379246e7d28e1291ef23dc24c889891ef1e0c0bf81ed0ee602e42b886530bfe1e8438383eb11891ade41e908f01a1126624c86c900e60f0224cc6b702fe1b242b88073093223dc1d28a3511de290c2d887e091ef01f43b985390786098c68882ae91e302e42b8817f1193197438388c5907a1ccc3bfc52503f91ade0bf80b90ae21dfc35b48bd835a233475881fc8d6f01cc05c83a50d9222f447781ed0ee61ada45ec5b10b662c123bfc07d26de197438385c7119a20f476b83310566386c705417f8efe05fc8de43c38ba63c1c4628f1082ff1dfc8ed83c3119204c40398571117a0d6424c877f11520e942e9807d1a7a3de42bb816b08861d1429e817f148123262b883c309321dfc46485b1115123264548609074a1a2c32943c38efe46f41e1877f23b50f0e464877f078647641e4877f074a23c430490a711d923c63bf8a3291931dfc8ed88bd878622f43aa939b0efe1b9456443c3919215c403983c3017123262b880b900fa4dbc34348bd8efe224e03988668eff1b24039882300e61b243bf83c090f34bfc2c9477f8efe02e4039857107861b94364807310870e9451a43c386b201f49b78779029612642e392a924fa3b8c0d68263119a271c76b846308be013c43a844f04be48f41e1919282ff05fc464477f8d9201cc3bf8823874a29a23d5d2ff09991dfe2b880b900fa4dbc34386c900e61dfc56983d51a8d1dfe3a986c900e61b949cd8aca8daf3c1c80693311d16415c0b6468780fa1de40a584990b8e4aa49768d7d0d0e037c94f85a50ffe118c76b81f9276d1ae6383870910a51ade836917110f115c6039857086630cc439945718ae2219c36893be8ae31b2436b93b48a0f39940b244ada01a13bc23043798a7e0de2230c53926a5117605f918c88b30fac1f488cc880714e43a740738f5602e40e5840300e6078c38088f0826f14842898525112501ce20187ab0ba604dc0e5845900e609b435c93c9070a117424081d508621bcc0b4407388b202e43d584030e0a1c0c2e98073123a122492c902f107601e40a1812b0efe0342039c7ab0806174c23086b708ba0754039847124561bcc2af859e80e71eac35b845d028e118422c85d30eee122c039884288bb116405c87ab08061c0c38287010ba61ddc06883f300f20d64245874f0abe05bc400873288b302e409b87ab0396100c37c87050e06174c28b852508b211742568e630a0e09b435c93c9123a05b40b487ed08f610743794507880602e43d58705119a076c38185251cc6174c2b8891d24b240bc41d812b0a0d15c605c87ab08061c0c29287051cc6174c22c847502d9100e3d585d3017204dc0e5870108061c0c38288bd03c2246c962891d04da1ae43f688f70ba61484466863b03ba14e42fd8f111e0e1b74095882288071eac2e980b9026e072c2b88403028e246c8918481258a10c413686b911e9100e05c81370f56072c2b887030e0a174c06880790912122c23093c91236110c9108402924f05dc67445718df21c142e98517119a1174896814712364b1413686b9123a1fb42b888f4923b174c0398443090d246e23093c926c61d3436e881a91ef12048918431105915c6218841c8a0f1d24283857091eb1fb441648f18e0623c23d5c7ab0bfe02e409b877d0e023d1c48648f18e0a22f6321864501a217640ff88bc919f010c24248cd8a26149406847ab817204dc2a0894701721eac09b877d215a1c04372890c812707e40688331012522b65818b10914725942d889669143051c1c6454395fe3d1a2a0c4670296171c1379035046e3f942a1853f0e0249646cb826d03ae1504039922b090e04bc9db489380c6078c1f480d090eb0f7c1f080d090131424404443590d6158c2b084350de521ae29d87ed0de611242b446838d0a1a0a41cc64303ba17ea341c7490d061bcc2b1477f83b615c2326c1f702d9185628d8aa506162192228c4090acd04de05c813704d6119c381902f0e021c1430a84510c5218cc32646158e0a221c3a4826b0e06119c8559215104e034441e80750a4a0ab40288484826f02e438081370a421c142ec861500fa271c638846506762004731816c826f21ac8e283a5026e02e413586f90c2a01f41e7936f18e20abc18f8337044620e46c7887511d628844cc83630efe283a43acd350c12224a435c3a5238a02e4135861500fa0f3c9b78c71063e20e4435477f918210ec81f461584d61ddc6fa838d09ea051c382845181a220f446641378172152c8e2826b0eee01f4458936f18e20abc19d82230e0204dc1e78839203611442d5860702dd11461d28337063e)) (q (ReplayFast.packedGroup 6 0x1ddc135934c8cb7285c054848f148d19063bc867b1d6a396c09b90db1866103e0f288311066103c1ac86ae8c2f052c069877900e6185c121823b027201f495485c702da097c2818ed10ae2117c0eb881b020e19047cd87ff0c5f1a6424546178296034c034813900fa171c7be82af02da099c67d83c70d0d17b633c88868b333f9c0f2cc33048600aa087c7ed0259034e1d480690b320fc408785d900e63e342198051103619e43bb806903ca034c01c41e59f1a10cc028881b21be19e43bb82470cd2079430b8fcd071e49142368e77001612a42f687ea8c2f1ddc136888f063a0e3a228c1570771043e034810f08a2043c0348599874a159e4a786cd12a5150e02681291221150676a8e2289c7091409d869a88e32064478848488a31b6436883a514c9033e06080cf0a51113658386d906ef185c451410f80e61ddc226838300d2043c222843310363f3473b837724420f3c3de444d84da1ddc039867907061114219802b105a206c2e4814300d2043c1bb877d0c5e037a1f8cfe700e50e0e7c6807286ef19e43bb84671f9a09b41bb8807026e138c8554377919e1a7a173c38302d507963bb866909ea3f32087c0730cf21ddc03484eb03ca1e9c34d847b21be00e49d487fb08f214a47e680f905ce043c91f41e580e619e43bb8fe70d364ea42228fcd04da091a0b0c5d901a5057635182a7090901a60e78068825b1bcc77e40fd8032113444992950d361d243a18450814f04b42b3406980e601a40d98143014e01cc14780690366009c54584411b4e174c07e41378cf648ba053c0a700e601a448e81b3051e01f40a1812926de05940b592a90b560f246be928d01be1a6c08d841f030a04dc8e185551ffe14b459841378efa166432d40fd8d361a8c71187432535029e034807300fa029c19b82410565029e034807d123a01cc0d9801918660a3c09b867b054211c405385ab0a0a033443c40a788e201cc14780690366006461981370cf60a8472d841f028601f401380a7108e0ac46fd89c702c203f41bb815d109a470a0aec84d0a8503f6034807303660a3c00c8c33026e19ec1508e5b083e21f40ae91dd091a03f48e183a5134a079450d40fd87e20e9407e81e5132e2644849899883cb45742aa852d11cd03f64fb8a0b2126283a053c13700e601a40d9807d02860594085811d08e224741478019186619ec150863d1cb6107c0ae80a7127601cc3ca8793079e17fc94781e501fa058a238c073051e01a40d98019186604dc33d82a11cb601f40a1815d04f60db4289847108f2042c8f3816d1c9a1e0c00c80a722ce16646138bcf18de414464643f1874a150209bc87d00e601a40d9814300fa24744a8813707e205940b685ab26de3abc013811d021624c41a883cf1b96121420f894292634dbc49e928f0e6504de0398069036624744a8807d02ba050c01384f9227a04dc711816b02da107c08e810b021e079c72685fd0f06195c2ad8b1316322bfc85e413780e601a40d9802702ba44f403e936f119a13e448e863d028616ac23c869b0e924a341e7813703b617f449883a50642194452b495187e203c243ec07300d201f40d981430d461a74159841f251a211c1e7887d02ca16ac08e89439a8e24ea49ec3f3019a248a49dc55b238524c62cc8796923b01cc034889583660064619828f1f1a1ddc1358fcd08de225243cc5050912030c43c491b900e2446415869a92130a3c18048c58882174c46240118cfe09cc00845718b8e4dfa034c07300d20a3c2b8877d121a42b43728946909b3ffc2ad8fdd023a0ddc517480b828e0f841c647bd8efa24348568da5128d15064728a0922ba2652238c52508f611e40b7816b1092383209dc881028620aa034c0730cf21c147c687771fce0974381854100d207e416c803902750cb655d85b1157904ee039828f02763c8216cc129247d04ee0398f8d088a1c0c7f38777051e091c334870507920e4c09d922084bb11c40218fcc84072c642d88b0a80d301cc14787770cf201a401c85411fce034e0a183930086479c0b5406980e615045458fe71f1a1114381877702ba0a3c392868d1efe091c6df8309040619a47e6870508e205ac0a380d101a601a2036c911121101a63bb86a506da0e3c0b78069177e1b6c427884d103a358c40587bd04ba01b45db8b9117720bfc16c832c8a8301cc54585411f1a111433c8777051e11bc7e6826d100e17240a1877d072218be1e7890d0efa1d4c317879682bb057448d81b28b0f34642c391189237387433e87430a2e10f403e8ed7210222c42e38dfa922f48f404f415d9c3a19f43a18749087a145c86e815d0916010c458867682bb387486e90df1102171c70e867f0cfa145c86f843d0286057401588f7a1020124478d2ff099d1c8e8b5802287e3212491e83f10e45231694a869b0e9219fc30948818e962202449c6a30d3a113441548818e8615da406c6a3086e2032423c847251d21f6159816d108f0cec303457787260e443349260816f16f405b4571a4c619a48df44998a3e143c068447d81860fc6066820082ff1c1c46281278ee60fac42340b99f4a056202fc3c900bd00fe7bf803f091501ce05c81270ae201cc0bf835487830f5488543558a4217644e38ed707e238b20bfc127027215c2093c127237a01cc09386c90781049e24c80b902fe1bec2b88073024e) (q (ReplayFast.packedGroup 6 0x418c05c858f074a0e8400889e1131e004430b870113e9185e00887830cd2185c868466983da246477f8f0902e217fc80689e68c9f1df41ce808a8c2f14848a18eb68b330504126458f8b1e165600891588b1f0e942c7801120c5163e008804301720e941d089e113d6263c2128f8b09f202bc96d89e482c3048c843912e817302e428b843b1c2613543d884851182346205cc0110efa44841d08161002202e420f83a501523ccc4f540b98e02145c008909f0f62121423383a5015227ac4fa89e50ce21b9405c89e882c300440b08567874a263a0b0c01102c2237c11788f882c3010c00885670a2e0e9405489eb0ce202e44d485b325b605822b3c0110d1e46ea09ec775027900fe6f8803e8a871d5c3ac8a928a83088c351444d8e1209e2207c11d035509de310827687071df41c4427786561e820b0c5550ab614b409189e481770e944f240739ffe0dd2021c93f00230044462807280771c2409385cf0175004601d80730022010c33d8eb51cb6436c61982430cf61dcc13b835d0b921d3c01381430722402468f8e3d0e22058213bc67b081d05fe3a486210f75046e466873280b705341c8404387060044021803b00e6016c093817f00fa176422683e90fea3b5c4e384331b95016e008838300761dcc039807d00b6088c1208243047609dc2a0835d02860e441f1811b083e1a648f3874f02d614ac2d583a501521554407899526be28a208dc03b0a820d743b9801102860e441f183eb1162099c01380730706016c121823b04ee090403e80430d361d2433688330ace046c0b283a50152163c32485428b1f413423e80f91ce9159e039803b0706004402d8243047609dc1208773008601f42a0835d1162099c0a1839107d61a6c419866d07c6042c1d280a925aa150e2a186ed26861b342b389a08a8301cc0d98010889b1dcc9928267075f0c4415842778ee60a3c48d814311620e447a984590e65016e008807d0706010c01d877300e609dc7be82af04ce016c33e81b302864a341f58541075e0cd4068858f025211f40b685ab00e6437401d87730086004413b805b0e920e0c03e8f7d055e099c33e81b302864a341f58541075e0cd42c7841f0899163e83383cb0401113608e810b25f2156c1d28543144228a44288a08875f107c03e844d19f616ac833811d074a156c1d74541a17e0d0c06180fb1ce9016e03e82af04c61a1c1338f7d21b61a7c3a7844500b610442a28d0919f6419a21bc4370d3511361598cfb02d90cd619a8077056509de38387090ee61a7413b874b01a210b61f58c1687070e0c01d801100e61dcc1f8c26b0cf2193c8e281e4870700ec43f801084ff38f438884a882c310f4254413b84fe3f32008c0110a8210b42ca803b02760fac1f483f100861dcc03986790e2a03441c187a70ff6058448d43838ee60e0c31086c2885b00442a08073085a1e9c0088043089a19e434d841f0ff63c84295858e885b00442a083f1007604ec1f1822300221c2c2164595802215041f8807300a23e32216c3a5015225041d4895326be24e21c1cc851a8a091c2a48d10827704ec008854082770fc41c1805100e619e4219882d085a04ec01c442d80760fc41c1805100e610cc40d8773190a10b21f8c01107e215061d285408aef214c31584388277045406f4011807601cc38387090e02010c3b9813b0022107c34c828f0e9e14ac2bb83eb08b21ccc3e885050b56163e2aa91008aef1dcc34c828f0e9e1c042bb8115085b02c41c74011807601cc38387090e02010c3b9869b0e96465400883eb08b210b4399401180221a6a09dc0730d461a74222807300761c0409d404380e64e740214567856e28122a1c0a90cb61b34509848f1485010e01d856700e6150c02145678086232401d4067907a4db40684043874a010c0338541a13a159a210c7730a824c92033c04300761dcc039865d0e0e1c2414788cd01a21ccc079806700e600ec38480430cba2334399870701a203cc3b98420808700ec3b980730cf2119c9178fcd04da201c8b080430b8e121a2a1c14b00fa4aa42e3816d2346150c2228433105e041c40081f91efa4edc34c922e8a87171c0a591a300fa05b49548139091603e429490dd0db2150c1f582008a830c6c1cb44538e960c02033c4450aee053c41591110b2a019a210c69b091612143a4858f1211034e32e87070e1209dc06840698296114a01dc07300d2034c01d84411cb64e74368820c8817110477386a30a7614f40f2420d888201f42e9854080770e94069807300760834366842108162892210c03b0b32083436680730076396c20f83a50c2e1db451a420d80e600ec72d841f00d20e9430b820d145100ee1d280690cd200ec1d7ca290d9a289201dc07301a60e94334803b0d9a185c51a8a690b5e14b43728a4f1dee176485f8ed7133a13e42e2403b80d20e9401d8a72841b1db451c403b80d20e9430b8a390b5e0e940348617147214b4334807301a6299431e836d00761abc3728a52807702a433988891116285c2ab87410dd2155479e803b075e0834082842123c520ce40c88e88b3301cc069840b8cf6396c3bb826b1f9a102c32785988f7b07ec0b746d98d3606cc0a1928c8da31ddc1358fcd09ea4c6c9a646af849e10f428a92ff12651a1e3a5835d100e1a7a334c0d300d201cc3bb826b1f9a13d498d80d300e6) (ReplayFast.packedGroup 6 0x1bf628a91e88acf46ec2e78f97083e3c4444740b780861df405b8567046a1bf4890878501c21d5420f8f8d0b41221e3be905f001e3e7c2d04567816e0e84021877d237608d482f91211f2e071c20f87550eae16847bb80ba816f159c1d080430efa221c05b823508ae02ea444c5b10f09221e2b383a10efa08d444485b1110d22268dd83a100863e5c3c2841f0eae369c05d48879c9202ea2b3c5670dfa010c1d088890ace1df411a905f25e244840e380e11f261d543ab841f06fe168445187011eee0e2444389a68acf22241d080430acd22b620f84c28acf1df411a905f25e2228c45685ab0c3211042bc808b06ea3b5c24784f9097e02242b348ad8efa3e4c7cf837f0b421c041c484fd23520ffc39748a38efa217c449c1bf07112226021888900864bc48dd8f97083e15e4447c3751117123c45a48898efa08d497891bb0f8e44820f9c1f320bd221e27e8ce290fb17fc5b248798d221cec2ac486d8b5e1e12434c5ab0fdf107c3e2c5171dad0de63b883788937170c432851b0fde2a940ff87c50935217e029905e81733a0c30f80230171201e12882ae8f4b17fc27c915e8dfb1df411a85b32241024e46680928db7176486f843d049e145407192ff0f62120a324d0a70f4a416a31fc6db143a16c4510427784ee1d3a31cd2ff090518de338869116b21d022e6c6010b9909c600782708c53343c011461d8c7218da2dfc30d04f1165628a8ee7099a307c75b42c18fda0b047e445078ee216fa1f0c3e110bd135e2e784d6895b1d5c37e42778e8e09da21bc6290c7d0c3e1878cfa882f009c32441998cfa10da070c5b30c3902b607080ac810b066420b4015810a0052230c5a120f101b603685b30b62241a1c1c461095603342ed84ac84ef1d3413b92f483771044027c04f089d04f627c872880e71fb477e404380221df482f80730a0e2134021407387061b3400885a1002224fc00881bb074201cc2838043027a0b3c1e483830b2a452400883a5001e263c4f289df1fba0adc20f916519b506ee4628506827b01f486f85c725b604f423380cf09d609940dd81f90da2201a426c783025206ca285c5c70a162382419c5d90a2a20ca3c1c07d03f613121a3cb790d922e0217ac2f5068d16fe2df88d488ef14c430784b0863716e423b4043808600441c186cd0b41010e021831b0f06141c1d2840b002247a496d841f0742278c3b689e482a3090c0a848278ede0aea3c1c3830d9a00442d0882707060e940088783109a418a427c94b0b662512426c3a1002227a44f0884789fa41b2419c43d1dad0b3e41982cf151120ce2d985b1150d209e86f8506901f28942d78a348ff70c9c1b147bb823a1d662ec8eee8ddb107c7bb431b86360e0c1d284f900220e842e2898e8db716cc36cc5af14610e0e00880730705196e20f8f110cb518b62e5876f087218b438b87f48d533af472f431b802224fc18d80110a0e1e9c12090bf0d5211ec36c832f21751b668f582fa8637004418d893e84e31e9c138813c8da305bc084816c8d5f1d148e987ec863701cc007831a8a0f01cc18dc0110efa0e2436991ba8303406c283407380e6010a0aec5b91de901ce03991350a2e01cc19b815d0302004418d86a5847e1a6611c84d886370aac66f831b05f609e400d8f0a8d0f10ec26a4345888601342b4415d808605740398345226913663f685d309b2158a1a2c181002207cc0398181068a08fc11c87ed015613662e984d90de50d1619b82ab04ca0d1446b82b28c2f119c41341df83c2077c3d04587949a16cc51142cf8b5e2a42101c2030b662cea151c52506610606039804300a606020c4c18d0bf50606021815d00220604111877d2376448497890192291060603983371ef90576021937b00e5028e01185f88143028415840738546185c38380730312010c0d987090032057415380d101460602153c33b26d9057628b90dd087a386c8ba82a702ba122c2c392fe83130a8c30b8707079a010c0d98c330e120b3c033836107ce06241e2437986f218c413e4669966622b22a1c3e7269103f63aa8542814f03f43a480a710550a8e30b82a30cd2004403980430366009c32485a122920dd465c92f08cd3185c15180730a2e437421e90711c3a19fc1238ed700fa171c474464f8b8e482a151c07305460bfe2908733124613d429085d9138e3952151c2a3118a185a151c7830efa00441bf82a300861df417f80730022448411a85a10d9246ec0d985b5004e1c8c85e85ff0c0a17d41ba42a380e60a8c30bc073002246ec36485a187420e944f6458f925a289217fc77d00220dfc1d08011074a351c1ea89de8547145c76390dd0092245a05cc53f10c217d474591270b4101ce03980b90022010c0f9c07d1a5604c42e98f790a7a07ca039c0b9274e1c043c180b90086163c1518f8d0366107c21986490efa004403991208547163c02180b90efa004489091bb046a0bfc97884f9084a01f432b855b0546079c08e8087271242222c7c0430e02145c17fc77d00220dfc11a92db0742004437280ba82c3148475b830b0fad039e2ec86148173004405c90df0e023e3420f8fe704461a94392804304f61a3436d884f02c20e844f088df10da21a44c789f501121d4c2618363016a039c17f8f47001a1e520b0c0110c9e02e47f38a8b044600443be878302c2448205cc3a50022)))) (q (q (ReplayFast.packedGroup 6 0x16ac17f8a0503f60b64229850704050b6603e82d909960aba101c8db104503ce07982ff1d6a066c50881fb0bb20b4442d40f387920bfa069c4451d6a107c17f8a050d3a0f2493f874b0e86105c35980d30b561a743a5874904061c2438380f300cf10b4033420391e20cb410183a506422e7a478ced324c646fc4788ee281a728444f48a050f0a0e1442180d3220127a67c98785070a2c9a359d3a705fd05361d28a2481e71a7422292390e0e1d2c384877310560534068936d01e61acc4f44417882e27b2531c3e904ce488a42dc66b08f6366c6588cc518520b6c42d4a5b928e16c485642ffa7460bfa52cc77d0843251c22b90ac862f1dcc1ac83e308424c940a1831707651ace0a783828c2714dc2de8612832b098c0ca457b8bfe43b2182c26306090bfe17f857b108628443c284530d3a19b403e8f7d055e0c7c1288a590b5e1cac3598b2294b30e943958a3885ff15ec42182ff1422014c523c4530f09192e2318874870b44243c2430d8a5a383a17fca110af6291c17f88430c961e1217fca470af6281417f87731d6a176452c845300fa3df451b82af061a05b41c2932494b328442bd8a5190861e12523c57b05fe2814508869d0e0e1c243a58843085a1e142d5845300fa27a233ec83d1ef915ee502869d0d4649fc33e84450af51aa63548627148b13d403448438eae1d5442142ff85fe2814508869d0d4649fc33e84450af618f43c284530b5600ac03e8f7d02861b44946847d100115ee3a1874b0e92171c0a58d0701e2498c2b88107100a3df217fceb50bb20bfc2bd8a4508a601f451b816f0da20a649db8e22948b15ec5028eb505fe1e042ec80f1104628de03e8f7d055e0c3467d48238efa24344118a2f879e1e52411d143253d15ee508857a8f930c7c7be457b8f0a1d4c3aa882289b71df42bd4453a20216bc4a343838e92114a189d3551e0e3c442068382819b0d6c26d40578946015c18984f7019a1f22513c1dd01a1074e0b7816b03a6054a443c4a30626221c27580d6942b051c6b34a119d6a010a502ceb5005d280e5728089137927ee5a68acd07b62a5a4fac0bf231505363b9814c8b8301e42824329865217024f8c81909a927be3d88d6f25d927b641585c8872f1b5449a414d87d605341cb49eb819a12aa4f4c8cd0a0927865798b53091e2dd2049c70701251c46389871101a1258e4b186d515f5277e4c386d5170927465ad86d512e527064b48b1f0daa2caa17ac04905e926ee3388353232d14d64b08adf0daa2b62214c535085126064c08aec93432a3c4d08a96937326e454b8761155526e63b18765168926de389857693634bfc24049a996922da42d68b288d9f1b3c8c349a79062396a4d0c5ad1541267e2d68a8e933b0ddc4bc89710b5a25a24c8ce4d061526062d68ae69243248448785ad122925ee1a98bf692eb2c5c2128aec92db0524385819081b30d4c06c442d8ee610b24b5cb2f118e2d3a4b3c95f0cc125965668f631691112e22586a092bf31242824959a12e2dea4abc26304ce000a4a8c7731297241c2bb449b89362bea4a2c6950e7619bc2ac8b2490a71c4c38888528aef17642bb488f911e2dd24a1cb45164a16b45b3493d8c561c4c429493b8dee1c4c659427f84fe103471e47db8fb60ab2498c6951e6619bc5be492d8056097c08485a2882310447fd491d8a2e246e70d833b01ad245e09381fc9223145c06b44a78056129c10549098fea1202483c77307d236a2325cb0722fa192a47cc713059923c6133928291d31d5c3aa8b3c91a719bc35947dd80221e12377c5ff229518e631c84cc865b0cb42d785b3158d19d631086750fba1bbc46946878a2e1a1a473d0c91651238674684a306250b8604482e091bf07fc0b148d78bb24d9a46acf490565233e9209024911f2b6415b89d487cb2ca41f28ac48ab7156c7c88554910f0304061872080ef01dc0b7485f80ee07fc0b64807800a0ac23e6cf330f991f8e07c85048b7f0acc2df82ae8f9b2ca457c9199169107660ec86f6868f43c43ca421b868e086a38bcb8316ce18245a246f5819602fc1a146cd88d6120a361cb690c122d221a3c3470d9a1b4c5b94003859a000a358c0d10fea11942444595916a2c7228ec5b90862117c24344dda19e17da24dc4251655085e58082170dea18045a644919f860c4a1f2c2b713790e2e07c852886f30c4438e42578ef2170c0a5825686eb1dcc15d428d8ce642f42b786b0840f158429092dd0922124c6a04191824e081c31087c909e212ac3e680270321081e1f182068293049c38a87170a3a0a3406840bb8876165205bcf23107620b2056c1490f0902867668378805f452401780bb016e010c056877d20be0e24050837f04e31d4c05cc4970f29028603e85c31cbe189c18e86c30e520d0c27c881f014102b605d838b00861df4138905f110e1684120807d0f0219cc40386b2805f1df405b838b01764e9c39285c3111e010c42f849b01720f9482f91210fc60dd413d852f091e3364677807d0a4200fc5e68cd7184a00bc26e80ac90bf0e2c3be885e8177223c1d080430efa02ec4519120911f1df482f80b708160e2a2b3c5211dad0e2e8dd85670efa448482f80b70742010c44792f1119e170c7cb841f0715233e05d88a38eae21b2447d3392375159e05b80432376159c97880b70efa417c0218f97083e) (ReplayFast.packedGroup 6 0x1ac3b9813480d70e9450d8271142d0056052859f00121edc052814b0b86217c078801500121edc05292a9023a03c40f38257074a238c50d8a0d1a6e01ac4fb417b86ca1a4a00ad1a308a9002600480a500220e940bd817f0b56072c00a85b1128e220451a8fe3083e05d40df8a3882eb3df43988ed6802b152c3c083a9074a00441b6877d215a23ac5188881149e081c3b98881149e19bc03e887710f616ac008836d1fc61a4c20f89e50a621d041a48907085a09d45298585002a15bc308860d0d6a09447f682771b2607ac4144015841217942f384b102ea005213bc2a9229a0e3a13ac8cd1dad081e52b8a3110ee152c3378fe3113e107c2bc89e5064211dc29885e50bce1d040ba8209002b0d5c00a41cb83961f1c2d88a1c83971b64510417f814a004400483a502f605fc0e5820708ae251a103c0110f0a21fc42141cba67628c20bfcf9314ae115c51e417b87520e9400480a50b8e05ec0bf884f0a6e09642b0417f814a002403e80db109211f40e5817f014a0024954811d01b6079c0bd85c7074a00442cd82d710fe163c10387c71326287c69b87e513f1081e1768a2082ff029447880a50012036c2e3879100e24aa408e81e702f60e94008858f05da116c472841703563df40448337094905ee05283a500221d2c7c9817f02f644020bfc009014a01f406d884908fa05fc0e5c6bf1d9e096422f8805076a184a0bfc0db03ce00442cd8a212352105c32e867c82f7072c18040af876a00aa004c0a5001202bc2cf85cf0efa0e941d4817b0ee605fc1038947129210e429885ff19de02e40f84207814a0024057859f02f61dcc03e813482f70e94008877d121a22042e78a6906aa29cc7f1841f11f64b2c05441358aee031e1338311055102e63b9857701820152057c009014a02bc008877d121a4404212874b1f2e114c0f880f103fe0152057c009014a0e9405c88810022031c3b98843015e289450e85d906ea287c2988bf70692252a057c011015d031e51682210e9502e60a585c310be220400880b9024e397c31383e9234201a205cca2d05da29a202ac1270e2100b62128558801300b400487530f220294008877d1f2616ac02a81f10ce23e5c7b6863705f2107c1b28f11040e41d202ac0a5005a002444080111f2616ac3a9859f06aa0e940548f970172196c45a402d80121d4c05280111f260154016888100d60e9405480af143a0a34512406b86b200447c985ab02963b8c42f83cf1a6a17fc32540558efa440499c81f0805b029444080a50022002413b807d04f600447c985ab0f220db4053856b04ae052c18c80db25520d749668e4d0532013c9dc81350bfe46240638283005a34d402a806a80131b5c052817b078e0d6418283a5075224e4465808900121ddc34081cb035a100c3a78947129214f488583cf07f209d41d94009814a05ec1e383a9060a0e9449c80111f2616ac36b8791129e3f8c20f8f110ac24a5c103853b0de64d3c19f82cb00110c1605280111f2616ac36b817b06b21e44440859f11f6107c22184310d2219b4182810e8daf02940bd835900223e4c36b84531dc60f3c69a80f10bfe07fc325c64b00d11b5e052801102f60f1c1ac83a511021b5c0578355132a45f451446d79dc60f3c6a3417b87520e940bd80a500223e4c2d588ef1282232c5cf85ff1d9e251c23b89491e223c1c36b900d08f6065a477c0a5110205ec05280111f2616ac1d2879100fa167c47d841f1fc628d44778a0108ee2e7c52185ff0dad23ee1aa807d1e22158494b88b70e8a1d243a6853b0de6098c0ca82a91ce20e3a2cfc25909790bde29c859f078505ee05280111f2616ac1d283a902f625042299101173e052c17685ff2422253a0bdc8fb0e9a22040088f930b5609dc0a582f7267a2b8c42f84f30bfe034469a826702f523ee0088791110209dc18cd1bf1dc60c646be80f084ef0e940578a25242627e2057c2ed015e28d20bfc53902fe09da416c6811059103e1ea88fa814b24fc3be80a50da61b241c485a10df200ba052c3a50efa26fc11a87cf0f8e44843be82350f9e0e8404581ed0ba602944f38388814b01f47be833b06660cdc052898f0112303c23e8e0d081e05aa4f3c4fd0f931f2439749e5944215e451f49bf937e1df44f2838893c70e944f149e58da63df418f872a93c70e844f249cf93c640dc4f349bf805e266436489b58df216824ccc02f0df21df423084ad083e3f8a1cec66f21d2227a140cf9305024b5a167c39d059d264e47287c711c523c612c8da6910309ac8e5485b845e0d8a3a5c42507090cb696b8f93045e0cb22cdca57145a1f1c50d4567a17a15bc82544ad8bb2159a066c685019905e62b584ac819314ec0644081810205e2086c10d0b35096612c86be8d6719e4440469f8f6e45120cbc10b032d12964cc89930f8e265222dc66f15d64cdc27e8a20882f294c3e38a28880f284c2128a24860314dc3bc814b0d7e1b74180845f10350cb64e789b50f8e26fa17fc5ff08b50b662918079080d080e9c98fb681e7129401140e186b2402479040d3a3ca4052053cfe701a60bfc07080a70d3d038622080d38d460bfc1e5841f05fe28145088433088a034c07982030b560b643be910101c242b216cca3705b1080e17f8a0514221e1442185c7029627a41c291a3020e44040fc82d881e7111421980f30f02)) (q (ReplayFast.packedGroup 6 0x98c91083b9028e0854173809f063a27c2173c0c30a321b3210ac4631101083e8d281cd80d6073410780110d1a085417380091c160c04178c4ad00fa47a463885230ae90b9e00881cd042a083c035868d03f6176403e816f025e0b9c178877303ea0aec14680c685e34e9c1f483a5074d0b9e03e91c511024ef48f4800518e108564a388a32201083e00882f10022101c4408472839b0854035805f079a00242e7834509b2083c40583590422009446b822300220b9c1d9869707be21d420f81cd12110b9e008800904461202154c16f02d6051c17342158ba60854035868d05520c3c124834500fa09349b78029041e0ac419683cd101623341c6cdcb138d0cb62e981311ef20f240b7816b24421a9c38386bc861f0854154884300221df40048d3d088613643c291cf14b50aa62e980110e021c1452c807d04d60e341588703107908563be806b002208540048d3d0886136421085d300fa098c18782a8842b174c1a2868d00d6093410882150052088c008832d0dee13c42548481909615e2187c1311a5205bc187922088c7174c3bb824900fa09ac8e28c7111620c441a18cfb01f6236222dce7105610b9e23e87e304010b0e2b482e7016106ee2e3814b0ef2118c2b890350e9a13a40dd84808137098c6c4406b858601ac137806b05220b0a035c4a508b60b0c00885d900d6145404d885d092e114c26d449788761364245826d083901ae25285d908b6251c16180110d1a228c88082f710ba22dc24b86830eee01ac1a2824b103609b41c9838f24b20c7497544a588b6004452c44978796002222dc08f05850cb67b685828587005c16181cf06590cbe4c88aa4865b0f2c196416d83f6176403e816d028e0cbc3fa895f0cc50cbe133832f056111461d283a9129d0cb619688430586004422880bb148d037e4d884cc8177037c05d44518bb2251c008868d0012228c111806b22020d1426c820f10963b9c94b84511c4510762b084510ad10cb620e82c30dfa107c138884300220cb43c2441d801208fc11c84d906010bf603e850509ea271a161c01705850b4e2e3850b01e20d5c7be81c5838a200494f42c38022210c22d877d215a22244a340df8ba610ec08b878b01921bcc17e87450e9a388c161807902ae372c37b8391033e12049c383eb106d024e3b98707012606b439981f9028e0fac21682d302da4a3489b80df1036023423c86352312107222dc45b08e7210c190445b8796065435280088137026c21f80e2882f0f3c91044078efa1a7c85687c7220101c63bc85c3029633ac2d1862700e1100e3a6850887d30e9484a438d9016051c1c68d7d02d904b61358d3b24420d6c09643b587d622820e4c10708be07221d3c1cb0442203c1bed38b07f2351a1bbc07d05f249f49118d5d05510d5e078807d05f2488c40082a883970e940e5432d80220e947f1880e86430044182431987c640f2182c2eb0f090c06004822300221a4c34b866f074a101a17cc779255222c480d42f184464b5c175c3a50c7d065621d8579087601f42e981170ac2032409587490e9a21ac03f8263032a0aa4175903e80b703441f5805a85db01f426b42cb83f6381207bc0f7107d0b2604c9058851b09343e08e28830b0df40c28ee8850709941584277953e1a4a13ac32d0b3509661bb83a70c7d076635d86f703b20b2427588630e4101ae01490fc808701ac02186c90da61df41c486f908c101ae035877d04b208d413a85b30b6209dc890427580d60a0c724827485071df412c8235224224fc1c2841f038e115c3aa89e31eee118212cc259209e24fc035828304e21df489085af0a0e278a141c259209e141c13ad33b13c50966035877d04b208d413a8f930b6209de72489e284eb1df412c8235224216cc7c9427188761bf212ccf930b5600bc035877d04b209c41c4417b82f62fda12cc51b10ca124c46f42098ba610d20c8c22f05bd025e0c8804b8a36128c68d84d10096025c178829f0416062c0b142078a56158a0f5c51508763adc2e58ee7252e19ac60f8d6f099d072e51485af147106fe4d58aae8323128c0ac417f8c123dea035d2f1074a00bc3be806b0da61b244da838880d70024111877d00d608d4449802f0df2227c2d0406b805e0024111877d00d60e2444f85a102fe1c2c827417f927e0e8403e8697083e10948f491f5139e13e44f187bf221501ae4cc893e8013029c00485a900d60024053819102fe0e940088a3308ae29320c8c0a70012072c0bf806b074a06fc4768a33015229840c88a410a6233bc49385ff227227fa0e5c0a7001205fc03583a5037e02e453041bf874a0ea44a6801111020d544338a5d02eb125c79e4135891a0ad437b406b874a01ac01781350012029c2cf8a4d0d160ea44a685bd1d9e17fc32a84fd14ba09640ba406b874a0024053813502fe0ea4035894c82ff029c00491ba826b002405391bb074a0ea40088a23129a05fc2c38135070a107c2e3817482ff0e9405380090752253447691bb04ae290495480f1023a079c0d58d37011227fc1e3899a826b2934345858723522972052c263237d01ae35f853725521b7422f812b08e5005600b83cc801300243db80a5002a01ac44083a5141e282c50985b1223d01ae05288f1001202943db92a9023a005400883a51412283c2d980ac802b00243db80a50022005403e888106aa) (q (ReplayFast.packedGroup 6 0x1cbc1b283ff0caa1d042b68656825b221400280fb011e1a34096817f009f029495480db04da171c23e804e82ff4304020894302fd04b602088850d1a05fc2d583d32552036c0dd804f871601f476b864f009d03ee00280fb00822214096849b12ea08cc80886c70cde01044428693044607243e44233910a01f49ab8c7111020c7c111870b046626f421292e284670b7c1f2842515f249bc55c412d910a010403e812d2552036c531811d19f631c412b412d910a0104096823302fd07e652a90551455072608c84fd23f505fe0bf90c1039105fe53890f9165504b6442807d0d1a1c546388881238a3d2411193bd0e163b5c2d587cc81f70104442800501f604b424d901112ea1b1c0bf80a52552036c13685c7023a11f41408357038a088c7be417f82fe1b1c337869303f208bc1b489bd04b7231c4e241f9862a29d2096c00501f60104442807d03f204b405292a901b609b408e847d06ae071412bd385128904b60968233928643041e941f98b56171c096c169025a47b436381c9964a43e453340fb80fa1a340208d2718e222048e283110686088c9de829101f63b5c2d5812d093625d40bfc13f084a13f4596927b161104fe57e8f0115cd04b62ad8b2d162e2b94595817f161101ce3b98318800b0014039810f8b9e01f496e87d70a4203e40ff936f1106271a07cc1470c9901ce039800501f21dcc03e857701a608fc06340f9800a01cc03bc07d00ee04cc07c84d880ef173c77e85690a7a14ec221807f0392043a039c00500e604cc03b80d392a20d6c26c4077800a01cc099807d09b2098c158800500e604cc09581f90b9e01dc069857480ef0104002807700e6175c08e825a80ef01c403e82f7238a22dc6388e71025901ce2e78efd0e8a1d3403981270872241c31580d103fe01da039cf810b9e15a47b88efd00fa22dc221807304c6116c91040af9dfa14ec7c08f71025a01f445b8e7118e10016057813304660014057812b00fa1bcc03f813e84a3174c1e38312846700a426c41f9814a1afc22f802a81f308e409f40af800a07e404785d300fa05ac0b78143028e212423e86a7040203e41288431088601fc05741c984c60b040e4420b847208ca002c20b0ba601f408b843b1c9203240028e2280673b740198ee908ba0774420420b96c201040fc807d04ae082c052851d0de5082e3468257023a001412d812b026601f42e982c30446093410880291c460aa420f820b12610b0e09991cf09b10aa62d38cf3138d0a0644f827714cd096e03e83c30af2098c20f82af04461a5439e866f06d6299a002c12b026601f42e9877711024714638883b000a1a24245425780fa174c954816f02d6212423e86a718e20aa2128c565082a120a0b4c1691fc6275a0fcc3cb03f21dcc09882511ef21d3429e89070ba601f4161816f05620cb467d425180fa3de469e82af0a7a14ec22184ca83f307e41e48f790a7a1d1409885d300fa0b0c0b792210d7a0ac20fcc3c91ef207243f684431a7907261318fc9244228541dc419f8d862e1a0b4c2551fc6299a0afc85904ed041e1358912815b08bc13b404d809a093203cc515099a038c24680870bca21f40d5406b80aa1aa2020c68d00d6057c0e6819f04ae01042e18107015a44041d283a903f2252428d8aa510ca14bc2ff81ff0bca123406b4041820e067c0af85c3029607ec12d92ed02d2010428a8079039210dc06841f9815a1df40cf815f0a0e24341d283a912a60df41378450833f1a34035815f039a02b4880877d215a067c2d983a50752232c0f6911f0ca64744228419f815a1df4856868d00d6057c0e680ad220216cc0a58011074a0a042e391a3223e071c2288737046e119c2ab819f206a04740fc8cf0815b1a34035815f039a0be40568507029b052c2e1885f01b607dc1bb826701a2189452240ad85f21a34035815f039a00441d280db255211f408e835704a209ac056878111a6163a056c0ad223e053217cc15f04eb0294136c14b0ef24aa42e38129025e00ac12f845f0b49041e346806b02be0734008877d020e101c2e18507121a1d4c411410780d61a340af814b0022029408380090446093496b85ab0281041e0af88db020d02961ad80a4820f01ac346815f039a052c00881070012088c96b85ab028212dc17c41078d1a01ac0af81cd029600440838f9304ea298c06d85c7234607e2083c14b020e4aa43a4874d077204bc13182a0820f052c3bc85ab0b4a036c954857108be04bc08381f8839b392429b85bd1a56052c3bc8009028238a20afc15f039a251c22980112675088628a85d90c71073603e8011074a07343b9826d017215dc05487d5018d07361d281cd02be01ac008826d06aa0c3c0e5880f044219bc18ac56722fa265a187c01107d10c061d2899522fa47c2136c01102be0bac0e68a50841f145c68d41cd874a22041118011039a1c2c7b680a8839b01ac0af81cd00221a34107821580fa31c418888810bb214541788615138e4b7c1a18465042222dc0e1871e841f0bac1f4415f839a01ac107815f0ba61a1c28b843b1205057e0e680110efa08544a387570ba6045c21d80c904da388c0af87850b62477c856426d839a174c3c58745086a0d6c08b813300d60854346824904da0334489838f062a051c40c8496842b01ac10781cd0d1a174c08b843b00fa10d4064878b0266) (ReplayFast.packedGroup 6 0x261410d9252816f001444290ad0082440c0e483c700820014442911307462214002804112c2089c4b980b7023a0da44258efa816f14e482d864902e216ac2fd8f111e0e1424206841f0256206c86080b71309089e0bb93ab1b6a0da4929815f8b7a057a066c0cd0869086e0a5853f046d060610d822d1ed209dc39d8123162e2cb45628181161d086e4bc898d12d225cc44b8960842b09dc90d83a302462342105c9bd024623720e4c88500821a340028249035a29c44aa89a3064a08ac19f8ca8835b2214020868d000a061612491ff067e0ca465441818c0a12c20afc15f0d2d05fe2d68f0082d3109407d414d82ee2922061c17725a1024e1ad820a807b030c24f850d01ad00ce01e8185006500f60c288e0800b00f40498359000a049c89c89070c56235c0684005800a00f4049807d0d1a05040a48355078e175c2ec80410d1a06040b4821b034a1ab40a6841f084a088457a414da1f2053408e854f06ce048c0b78bf703f624ba0b4c17f030205a4212849b22fa26ca0c0d371165645f44de414d8ab244ac29691b0812700f4002868d0282024c283814786aa176403e80f905fa1fd4288852304ce01541bc82b081271a34002803d0282176403e85d7008205241aa8093029a051c37e841f020a14b409f81a50ab205b40c04147828e109409f81ad0349053659692510d5a1e520a4c8db0299024e2ec807d06aa024c0a481a5035a051c28a8966835b0414296802d023a1ef40c041a594e21b1c533418186d2048c49a9047125d05260a4814702ff088420f8168829310940b4414795fa2bdc9098ab882831ddc038808f11020bc4705843f042a0524146413f9fc603ec5334105959a2d349098b4481f71a5c1b4887881272cb45929213158900f601e80050126052c05292a901b6171c136847d06ae07147be814109ce26441444093807a01f49b7800501f6041419b937b0e663df404d82b10df6233422c823f028e10b489b809306ba075c0c04105800a00f407d87010ee601f4082813f0a2e386c19d81fd076a10b40d68ced011a1214217843f103504fe4428041027e1094808938113022b9c337817b8ec2095a09fc041039219bc09f81f9147605ce8cc8a18827f010434a81a502f504160208005007a03ec380877300fa4dbc4428a2b162e26f41178b250cde1a5420f86fb027e0b7c172810507ca021c57281ad08e104fe03e868d063e0ffc7be82b10e0e098c126801d08d6388c7438484820b26f416f83630df6243c1e483e481f700f44428005008203ec19b808f1efa088c082813f02e64dec4ba41739ca22d9a09fc173084a4dec09f4173866e3df4111855b1ca2250a082cb09162e2cb480b86090f2e0f1c92840fb807a2214002804101f605cc52a8b39139a2db4296822f0eba041437c8b670cde2d0c12b8695005a16ac3f78980820b2ce452a8b69020a19c420f897504ae145c2d58ed682e70104002803d110a03ec0b98233044e07e40bf8a3a8467221420f84250466145c3d589328467010409f4227839219bc0d2c25b0d2905ce0208005007a221407d807d04d631c444091c50df2088c0828425027e107c28b893308ca20f426a81470092206c489413f930204fa082cf331352156a07dc04116122c5c3728b2c809f10b44838818807b221407d841f009e001401e80a501b6171c136847d06ae07140b9810482f708bc4e64173814a09b495482990b8e036c3bc8f7d1dae08fc726892c820b029413685c702961a342cc82d2807b001402780fb046601041408105007a05cc52a8b6716721b1c29687610cde05ea0b9c281061e1b1c16a827b00820db41e5817311220eac44681f9147623cc40a858520da429c27d85010c1620a20b9c66f0d8e1a4c0208369044e231c48a81ed034a06ac0438d05118e22cc45786c7084e108c20f93ab02e625ac3d48f8f106a4bdc5a4430f8082299c5a289430a5a44bc1e5892e807b12cc0208a2b114e22ac5848b250d8e19bc3b08693007a089c1b28bf70a6610a2082c00504660a04020810514aa2d9c161c2c1139904160208005009e03ec11982810586109c211827b00820db4187904704b622441d5888d134607e451d8813044a14b43b090eb0f4604145fb425b845e0da412d430f883e299c5a2894313ae4804296912f064e24bc17283c9010e2b749378b7d1f1e134c5ab848d19b90be65a289431e022e0a161ca2b137a2c94160c22f208d0a060208b2b16fe2d2c1e9866f0ec20a0212bc52d04ad0a06296804114e2095e5aa90ea846703ec20f804f00fa023c63888810dea0c4480989f0837704b40bfcf0114e904b6296912f1e0224da07dc885000a013c07d8041025a06ec0bf41c9a402250c2ad412d80fa023c63888810dea0c4467d834304460a44096855b0b5607e40b7811d225504b61488881044601f46388311063e28ac58b8b0903922b1409692ef060507269ab8b5f0afa2cb2096c9bd025a1c2c1f282de825b2b145848b17165a0fcc22e860907aa0fdc666846f19a903ee0278005008203ec09681bba5520474052826d05a6088c4a2412d80822cac1e9804121f229c207dc00500822cac538829107a643e2027c005110a03ec0478041025a40449c0849b03761a3402741bb8d8e19bc02089750376109457389810a5a1a4c1b4855683771b1c337804115ca2c2427e87610d26))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8412b90eb0aaa049408f858d0855013e442800513aa0014027858d15e5013e2e9807d087610d431c835b009d000e442800314ea1b9451d412d820e0e3c0f281150701000e09b8895026e22140018b4d168a1d6c3ca879307aa17fc10b8acd002b43b40d94003826e0544442800303220f2409689430b5a46045964003826e054403e88851d6a19ec11d8003033e460400a419f965a16b41e481ba8007000c4ab83ae8323064435687930dca1c5c0cf89c51ec62b320a8c20d274647140a88679047623d20c8cb870b1243245c14137910a00145a0800516f618243ae91810f2e2dc41e78b5f12b102de619867b016e04da0c2c3a520e904de6198eb5026e269c8ee418189464c22096c12d1e022cb20b4d24705a105861a6855706d206020adc52f1ffe19442f2841f1a8504fe3ad879681f70b744d140e78eae1d5459a40e3869a060206fc005039a46e2066c3a5134902ee1ac83e3120e4c9205cc67304ad02de1ac869b0d3a0144150404185f22d9a00ac9431e01001600a80b70d72221402080cd002a02dc2ec8375110a00140208a81017607ec28391df0cca02e40739252817702dc00a812701c602ec2908707066102ee0028885002a02dc34680bb10ba2dba05dc041000a221400a80b72226038c05d921b024617641ba8a810a5e005405b85d9110a001442e8507017207c499c85590d3e107c28a80de817701040028885016e00542ec837515021dcc754885d017210e492980bb01cf07c42ff853119de1a7a071c041000a221400a80b70d1a09248ff86b906520cfc42e8b6f195102de00a85d90082221400280b712aa038c0b08a2b01ce0a54365861514ce1a7c37c901903e1039e4428041016e005407181611456039c9c08f97027e1be405440e3910a010405b80cd800a1a347558226816f0054442800500821a3405b93a7019a2dbc1379253079624343ae93a703f61a3412491ff067e0ca464783fb0f29033605b83cb110a00140208015274e1a340c240b7802a073c0668015016e0104002888522261a345b7826f24a6038c90d81230a5a15643478303078e14d2071c005110a243400a80cd0d1a2dbc13792530eba010405b82f71502183c1e3822a819b00542ec8041000a2214889890d019a486c0b4869f01c6440c19791ee81c714540918885000a010407d8277083e08b4071808702ea06ac4c281e707f609bc3f581e924a5033605b8005110a243400a85d9000a22142cf9253019a09dc8e48696819b22140208005222608b41e389610ed60f5423b8171042a2a0205bc041000a2214889801523fe0b7405b85d90c2a1a7c8b98362816f0104002888505ba47fc3469113121a0054881832906c61a7c2ec8515035a2dbc36a80b704de25c205bc75d0f2617fc3304015910a0014020868d016e005475589550d96299c3808005110a010405b801512aa1b2c533829102b60f240208885016e005400289550d96299c148815b078e01040028885016e00544aa8295053623cc53a86cb14ce0a4451d8a550d1a09244d182df06c63c0415a8a190b5603340fc415b94ea086c52a4015816e221400280410d1a00541d1815b0fca07244b087090df61974383834d03e20344151819083030adc16f83f91ea1056e0ad83c902b60014442804103021bec1e581f112c20d340c8c2dd056e3d441fc8190830325841e5868d16de47fc16e832905be0adc38589de82b722140029253215a1dcc0c0835907c601cc0ad87090df61c0411b913682b71dcc0028885215a494c020818107c60d641c89113078e42b40f6868d049247fc16e833f0652323c1b1815b02aa1a7c6538117133906060208005110a444c4b0834d03021bec38081f1130a1d845fb852d0a6222d44b48a81091a174c9aa4181910a0014020868d16de4b4c4e882f72122270200ac01507920014442890d002a02dc020868d046634ac0e483a312d2005c4428005008225841a683d523fe0b747a881f10df2060418189850eb62d0a00ac885000a243400a835904aa0e8c00288850082052c77c83cf05223cf44c24255800a221448690ad0dca494a00ac01504670014442890d008242b412a925284571a3487f853483930a445b7415f872e234205bc041110a072400280b702be08ac4aa870114ce005c51d8761073908ae0af83c70082221400290ad0392243410d801702bd086e50383d51b4a28ea0e4c15f078e0f2c00a8005110a02dc0e486fb03e242b4020911324a608ac5408f6d1f2e086c1b4841f0a723c442d586488457180429883a3096225820e4c15f0796057c1e38041000a221411581c9121908ae856890d045a25841ea8da5002a494a10ad00d0bfe005c846925282bf001444280b70082057c4aa89a3045608ca0afc0b702be0014442804123fe3db437d81f082bf057c1e4821484ab0e8c8498960842b0014442890d0082001444291ff03930724349415f8082001444282dd23fe02dc7b681f102be1bec486415f815a09543498215023a107c39a815f1df6004a11bc25304e62c5469f42339eda1a4c054866f0df2299a05bc885008202dc0028227a41e1cac53841c9874606062078960816f07241e581c9016e0f1c0c0821b800a2214856804122260854116836912d2258446393ab24a60afc4b94181800a221485680412226440c4868215030208b490d817502fe) (ReplayFast.packedGroup 6 0x360098895001a0d54001400d80262254001814704f60db402783ab1026000c00985d714e2299c51d8761134622344488a75106628643ca87930b8a0f6427f800c809f000c0a380670006004c2eb85d900fa20cc02780db15f62cac5a5852d13b624d483b803f018d013e00180130bae019c42688330bb203344e28b4d16122b9c48a86ad0f26022402785ff1d7614ac577892a81b707ec36881b2819b405c419807d0bb200fc066852d01b6037c49b8afd0246022400082991c464edc7d081e70da1037e2ec87930dde171206dc0cd13ba26cc10588dd0f2a0fec1fc872d0ab2034e25d81aa819b26f44878b2d15ca280c19383630f2a0da41fd81aa818f022400085590532107c71140bb87f64e7a057c515049e10f436d81991d8e0b2472d81b52556343c33340678026102c0014013800604e4002800300ce004c05789d503f6176403e814102de04bc05d81f512a2031c1ad824c817700145a08b710ec24e9c5bb8b7b0b8a1e943c940af9a02000a033c003000a340452f89d5168224a42ec8013163e0504296835516ee013e09185c509f22c842ac4013800a000c68085d913aa043c5bb804116f6004c3bb82f11102471405786830d1101062ec89510806034a009cb4116e21d842e2879309f217fc30789c716a64bfc76140038006004c44280050ff20064856805b128d00662e38019058a029a009c003110a001400987f30b8e0b141478fe724fe498a00cc43d21be1de40a585c707060b1435040138006221400290ad01f61fcc009828f118a486c020869f0032454c0278955147607e47ee8323083e1a8c72d822303e20f249378a06809f494c2d690390b6a1d8479083a31309006600287f3118a486c85680890032255451d81f91fba0c8c20f854105c9010628b90df087a437470e8199190a1d243a1882b0cee23da009c88500061fdc19490ad0082004c8bf869e8027486c07d87f7065200143f990ad21be10f4009804f00ce00143f980fb24a616b405b8a81079202e40f890eb06d249bc3dc40b98cf60404251893a816f16b4300815a809f437c90d80fb0fee42b4027806792aa1b3c533404fa2a600668489252802742b4486801900250106442800301f60ca400287f30882186402091530d3e15041b140418ba6110407a811721be03246de85d30ac2107491083b905ce386431c401980321b945a54019803227143678b4480331ab476f4013931a25c48c08984800700140018013003201043bc91bd014a052c06d85c704da0a3c77c839308fa013c0e2936c8033006405c8041800600640098151002a004417580e70f0900660098003000a46f2009c0130082232400c405b8022115a020c01300320104052814b14c6036c2e392a919f63df4121825f0a063b4c22f87ff03ca3b5c360922e808300640098003000a34c406f80a50296298c06d85c7255209b43f285b3059a33ec2cc89ef194500660018019002a000c00c88430022083418240198026000c00880051a6201f400c887f26ae1c2c6388223063e115c16f8ac9056e2cfa00cc005002223a41d288891465004e009805b186601042f680b70031016e0018011074a016c066917d14e5016e00187530082004c00881c7273a0c02020c0030026005431e801102a20c1200ac777238a437c7e7826b0cf204b405340138006004c052814b039a171c136859905a60022009c00500220e9451985b107d1000e442800500062d8c0098015051e1c243838066802b004c4428003000a2d8c08f80150ee6049200acb69139a2d9c05d8f6315a9004e442800316da27340028b63002617b43208b6716d21d6c7b18ad506b228bc7714013800622145b68b3918722d3c3ae800516c61e543c983d50bfe005456a40038006004c4648013000601042f680b7186600660d9923d0032009c0a7882f009f036c13686068083004c03e80db014a052c2e3826d0b3211f47be81c5055d004e0018885000a004c52f828f036601043b987090e0e0a9c02d4041910a00140098a5f000606cc07f8a3b0e4a09ec1b68a7502860eac40988171b4a1f4c40e83cf07f23a24370928f18b5004e00180130ee61c24020828f054e06cc383805a8083000c442800513aa1bec0028b750e022dc433987090ee63d8445e8ad880272214027828f036605440a18107026e1ab402086e5020a42f42bd8012826f2d345969017026d013e002888516821b945bd40038006221402780b98ef201f406d80a50296171c954826d109233ec7be82430a06097c22f8ed308123934317922e809f0014148804f01b602942e392a90fca079c13682d7023a2b644948d3716a5013e0028b7b222a171c3c982e30f29000e0018773009e04944428003009e02e44d18a67023e02a405d867315c21ba205cc04f00061dcc05c812587e221fa05cc003009e047c44280bb02a202e44eb8b4512862c9456e816116f902e6001804f023e221405d81510ee6049405c41618a5a058205dc7730175049609289650ec204de2d69038824b0f94473411f8ee6396c75a867b088a10f411d81b3051e17240a1874f04fe402447c40b9937a27142d68761023e02e44ec411f9cb63ad433d841f088a08ec1478fff0b922722027c003110a00144ea8b77064e013c43f93570e16088c44782de809f00144428a5f1682275445f88c316e2013c58f852d0b5a)) (q (ReplayFast.packedGroup 6 0x1c44f98a970a5614e45478123117101de02b8aa1094601ac7748edd0bfe01dc15a83bf1dd205c453f8eb313e501de37b8681217a2aaa038c19b156201c420f8edd09461c2c555879b011e38f403b408f9dd23b740ee86f10f5e4eb43a74077a1822a9a038cee91dba07742ff90ef1a363e3c07780d10e1e2aac85e8713156501ae29f86e5152d015e02b86f900d62ac202bc19b0cea025c02b874900e23b7202bc057110d01c60cd867515663c148788ef080d701ac3858ab3078e086453f89f30ed638dc0b88177056a0a7c54c406b935e0c9c86f8aa700aa0b94043851509aa107c21d89f3151e048c8954069923e1e642f0876a80bb29fc559821900ba17fc3cc405d93e61dac0b88861068d016e19c82ba80ab08bc4f9404f845e3942020c7291a861b9a01dc51522bd00e62cb85911a21007e2e38f1c802339ac6e5400982420172002d0670d35000e00283cb0005001600885d9000600142eb800900d600e4034801e80731ddc7c68fe70cf21e9c222825d0072050c086816a803f002400885d70bb20014035800300761dcc1ba804f08821114219881b003e009433f84108077002400885d70006001403580410076013a020c1cf002100ee00480110bae0014035844100b6107c4868041000600ec1e380550a5a104c8a985590246484c503406b8ff21fca027c4e30d4500460278291009e0024008800300d30a3c3d39262809f00240088885118a013c02a805b000605140a186b300cf1a6c20f8fdc80b7251c92a4055a202486a027d0ad04b24f1c92a404188a2499201dc1850fed007e40d802b028622c49308390802b19fc11e86a08023002400287f9110a002400287f28013002400b8002801b01fc17d4009800600445d3801f000600241208014801322140028009000a221400f805b0019007e0088003174e000c0088053002222140028003066e007c55487090e0200ec0208b7502360fac89b85950c6a2782020c0050022221400f86fb155100ee008937b0005007e0088885000a000c5b18b41003e05fc02a401f866e3df411f809b09b1005686e80a68023000c00a8011048201f42ec81b321b63df40a186d1063e4a340f387e8802b000c008800f0482221403e8151092a42fc0d980a7083e436c7be8335028619b418f928d003e16ac00a8b4b165629c40bd8b7e802b0054573917f1671007e368816b03aa04a410040159fba2c5c8bf8ae48023000c002803b0bae0044554808f028d004600280030076175c0208055001a1ecc00a808f0022104c00285d70f6600343ae805515e6297c3ca83f907f605b43968929003e048c0694041800a00ec2eb804f00822aa2027c03b00061e4403b403b910a00ec0018005011e019c027800c80cf0014004404f800a000c02780110ec201543ee800514be424401b4055a3722c7a027c6690b5a2c7a01dc0030796221400a8003000a1ecc00680090076016c579892916a600f627e81ed108900ee1e1809304a100560018005110a005400686fd083e10ec1e5801f0eda46e200fca5f12522c7c00cc1232265005600183cb0006023c4428005032a003400880090ec20c8452f892921222c7a008c86716e100364548b40801346f45b14003800a0034004800300321fe2001c0090296000c2e180a510be007c0088917029100460018009014a007c0a585c310be01c403581488013000c00893a70012001400687f9007a029c6428d45000600443be804f121a1dcc09387090e0e00ec06883090a4e07fc955854913961312008c00d0012251c3ab80050ff2004400a8619148d0056002800d00121fe401e80a70f6e000c2ec833f0efa378416c804f121a0dd402a801503e2123c7c2885d08a1013e4a38011009e114c7c9404f800a1fe405385d90bc622ec2208dbd002a158420b910a807b000c0068009000a1fe428a82cb0db500561d289ac8013000c00485d900fa0d5463880f926de0cec3584009801a000c0048015028e00f4053823b0486210c20585d900fa03e400887850396013c2a2872909f2271c4af850509da17d2027c8b70e32176433d8e5b0866124415485110b26271a004c03d00060034008800511521d5c00482ed10da46e2004c00d000a16a40048223000a003444c8d310ff621ba01ec003001a00440028833115200f403e82f1044100f620f843b237216bc1c240138a2a172c75b81eb092600f4322400d8026003400185d7274e0ca43fb80c70595004e001804f00263aa43138e5f00d213d400580f08027000c027812700261c04384870701a2149c2ec85c08027000c027801300ce25b41e6835907c601cc070870b0971019e00680030026013c2eb832922a603ec19f81270db61a7c04485d906ea00fc16c805503e20c5c1688c1515c20adc3dc404f8006013c1378003039e013c00680030026175c8a980fb0652019c34f8fe704460d8a033c0030db6004a027c003001a004c02787790b86052c16283830d39013e00680030026175c02781cf06521fdc03380c789f21cb2033c0fb06520cfc48686ad22a61b6c34f80890bb21fac01f85ff03523012027c00d0006004c2eb804f0a42004c001800d0bae013c6fe89251a49013e48683290fee1b6c07d81e722a61a7c044836303560da44aa8a67052a05d2009c003001a00142eb87f2801b00340018507001a000c009840b0291) (q (ReplayFast.packedGroup 6 0xc743ce8576803b188400e85d900b500760e784f1003a1c740ff81f70e21007627886212572034c389874525ea00741e583c720ae009c02384aa803b13c4060845501a61d1497a8713011a12ac7dc801d004e07040d98d44811b06bc36d40638606000c53f405580aa26ba00fc01f0c5101462ec88ce8093025c4f94047892a01aa022c0030f9d007e1e3801f079200dc9ca8248806f007c1e38045006e018a022c045008e307c00f83c7272a03841ee849d01220234714804900a2427a048c2111a41011e1e3891c808b0f1c011891c803f007c3da801f008a063c4064045803e000c051869d1bb6348a00fc0030a2e011400f806301ee008c25083dd09aa376c21f8094808b011400f806301ee008c25083dd019a03141e383c90f62376c1e2809506c2024402381530c3e1fc42c540cd81ee131c00f8063004612841ee849d06a221d40768732818b0f1c00f806307921ec407b84c9008a008c25083dd093a376c04a8091008e03443828165040249d41104045803e018c1e380451b76386a052c78900d5018e251829f038602940c686ff02c612643d64045878e01141e480630e12186c24c891a80c701141e3801f07920564062833b0666035c24c850f031a03342fc880300c5031600f80450e66031406692c1093103360c68a830311031628f87fd063a17e40c6849880ab0154553408d80461d1c1e281e301ba0332022c01f004617c41e484a1093a0f1c062899101ba078c0f083c5012a0d840468449276e01140b2408d8a2e13543d88485011a0aba06ec7050d6d0316011849d018a12743f340c58c6a1c2435b401f877e0f1c07b84a31a420b1c10f821d004a347424e8023183e1f6407c851b24ea188c6f287cb10820374185883d01da19ac26a846f0d8a49643b483f502a600bc00f8205018a257207cc3c701ee128c0118c1f0bfe348410f821d1a3a127415a85171246450426e806303c24d8c7a7802f0ea21da43c98b87234e2dea07bd3a1078e0f2448880ed211d03d613291ca81e7000c4f9403380662a62009c5cb1e26004a038c103014d00c6038803081e31df4077c0030711039e1f1835907650386014801d049901de9c1807681bf000c54483991441036e3b3806a81a7188418e87a081371d5404d40cd89ee1e7c92440c7907218ea05ec63f03f102e62a29233005501a61ea8068816741dc53840b1891e247a052c18f094d026e3b1875b156502660019120812f23f40918a8e8013002436f4093800646ea047c00313c6429451d4077834a297a01cc3710571007e4c1801f12fa47fc4d1401f92fe25f44ea4005a1ce001427884a8800b023c39990e7000a1be48b14005813200e42f9809300ee3714873808f000a446492e81e5003e2a7419e84ab0cf60c443a787d10006025c3bd85dd0a09007e122823d0055001604c82f3079a026c04c8039012601dc6e290e721da06340f2901b004603cc33d83110fa23494002816f0006007a04dcfab1d9502667d5869c8073026434e80990d36439c01c85f70e8a1d342a381e50162488404d406d80da248204dc7450f12417a04cd0e70e9219ec8b585f6812f385482f4039811e3eac34d85f10ae602cc17983bd081a0c2c49280390d36014404a82f305ea36ec0f282610799025640883c480731a6c02882f309de024c04780770c861f4441e8247007216042444093811e1ccc49284f11f561a6c34e8fc300a20254049830b1c0902562f880f70ccd024e17986670bee349411d8544811f000c7c38e5b08f211b42728fc3011e024c4858f871d6a396c2068093012a11e43c3847b012e04240f2905e812f396c75a80510cf60264408809681331d3c08a81d2812f084c08940959f0e396c23c8093011e13947e185250cf63b2c23d8e5b1d6a05ac206867b23ce10249db85f3244e058a049c5251f0e396c75a84e51f86023c3a28093047a058c92e9167031a0f32049c74509ca3f0c41885f70316024a047c08f012714940b1408f89ca396c7e18eb50cf615cc03b81d703c218cc23d84790df2000c3c7877b1a2220c48f3816680ef1bec8bd406b8006417a02ec6f90095015e0018042806f084428b8057006e10fc02484d480af387433d8d208097000c017403b8006118201bc211049900ce01987b500ae2a9a019c04b00762a840198ab1006e1bec55984a300ae2a9c71e8169004a01ac0c04057809626bc0198ab10df22aac33780550d2a107c107404b80662ac437d8ab300762a8437c8aab078e005c10c8a970c1204fa01bc03315621bec1e48a7f033600cc55886f915560d04553866f006e26bc02a89f3069a012c54785391201012e01d8aa1079229fc1a6803315621be45558341154e19bc559875b00aa2fdc34a852b083e1534174403b894600cc55886f91556012c99789af083e27cc1a0804f154d00ce392805711fa00cc02e862100750176392805711fa0f2402e40338682023c4d78aa700aa01dc5598aa10066107c03586951dba1cd4778408f80ee2acc55087250682015c47e8aa709463eb427c80bd15561c3c0359217103101de1a08033083e2a9c38590c1155500ce392834100ae23f455384a3013a26bc02a80330e16411c55540338e4a015c47e8eeb094602741e48aa11f1e025404c8d1b156601ac90b80330d020762038c3c90946027405c405780ae2a8403b8ab3057a) (ReplayFast.packedGroup 6 0x2c3b3877124be1dbc01d80b70ea2019c392804113e6297c03b917d13460f1c09d4041805e00ec09b804120022a9a020c02f007604dc36380410d22107c212806f013a2be2037c6fd00d50106363800b005e1e440df8a9919724304542841f0081019e3b38773005e00dc033806f01be14541cc8ab1226a01aa06fc7670ee600dc033806f01be0e644d540df816e00dc00580670ece1dc43b9802f24be01bc869851b01c2107c16580de81c300dc28d82cb006e4cbc1e6879b034d01be00580c500de03842ec80ea81c3146c16540df81d616ac2aa40678ece1dcc017805d006e002c0338a5f14924e0406280a91432123c03793a701f61302037cba700d5019e3b38773005e434c03580370ede1dc41aa405d806e019c02e806f006e1d9c3b7803b1f0a02be246824e80df1dcc3b389ab0152276424a839b130d01763b3806f00ce276402e90a280df1d9c01b800b0ee2497c3b7803b0ee61d44005806f013a2a6465c8a84813b19cc800406f801602745244067806e002c3b387710ede00ec0338a49015201bc04eccb9143101be16a80ae80cf00dc00587670ede00ec3b987430f220e640df8a9919723874542405d8e86436a01bc7670ede01bc01b805d006e1dcc01787670df603ba02ed0e3007500de04e805d00ce177c01b876700de1dcc54780330ece1dbc01d86730ee21dcc54b852d0ea2037c09a40678ece01bc3b9809d151e019c55040df8792383c53f40678ece1dcc54280df154e1dc454b874300cd037e3b887670ee60a7454b40b78ece026204ec399006d017601b87670ede00ec03787730ee2497c02e809d16122a5c1a5855515ce107c2128b411cb631a45a4409d80ba1d9c3b8925f00de1dcc3a1809d151e2a142aa841f084a1a6c553409d8ece1dbc01d809d0cde02dc01b409d8ece02643c8811f013a00dc1a5805d0ece1dc492f876f007601bc3a8860101be2bcc07086fb1ef62dda070c1370e81037e0378743274a1a6a04ec05d0ece1dc492f806f0e86037c5768555083e109434d8b6280bb1d9c3b880370ee6023c8aa87670ede00ec02e809d026e01bc3b980e1153218040ad8a8e826f19bc3398b7481c300dc3b380b78ee2497c1a587510e8102763a18e1c80bb1d0c70e805d0ece1dc492f80370ede00ec3b986fb15622d2c2f48b7680bb1d9c3b8925f006e1dbc01d87730ea21d0c02e8a8f069638745fb8b1e80bb1d9c3b8808f0ea21d9c3b9806f0ede00ec01b877124be017401b87431c3a1d9c070405d8f223f7408f841f00ba02dc300912f218e23f404e80db891a179205bc55707964dca02ec0b7058500de3b3876f00761dc40468a3b145600dc062805d14be0a7450c80db134646cc0548137016e292209bc7450f363b7206dc7670ede00ec3b88a3b14be1dcc4f98751078e04da02ec76714561dc451d852d00de1d0c2ce40378ece28ac3b989f300de1d0c09c803714be1a6c20f805c806f1d9c3b880db0ede01bc3b98751007628ac51d852d13e600dc09dc97b140d00de51d808d079223cc09d80370fc2292209dca3b02e628aa09cc76714561dc451d80db00de1d0c86d8a5f26f64e047ee4137940e0d4c2968bf6806700cc5564135952e23f4296912e80df1d9c03787710ece02f43b982ce80df1dc405e8773026a0e6403741358ece1dc405e877322a904be03e86d0825b11e43c7400587de00148ee40ff8ec20c32068c05300d5017637d8003005e02a44d18fff0aaa29242968feb0e0e28ec02e8a068143034405085ab19fe01aa050c0f30df6000c01780a1083e231407f89711fba25a2037c99f152d017602e806e824f07741e240a18d361d0c052406f8ee2000c29f885701423d7c38481db06560fb4781818f13da01bc068c771014901be0688243107a01bc15940a78896029a092c7751eee119c8e992de81e70e7c1d18fdb075203ca090c0892189047e08f8fd10181047e52580031535046e7e8806a822b13a451340fb943223cc04489a280bb439c00f405b80b61df400180431a56009c07d877d0d921b4c01d805d01dd03ee3be811e81af05fc047405b800603ec07886d300b6035c3a9877d004e071c04c40fb805e1be43be802701322a3407d405b800600bc02d870b01f5016e3be81150006010c02d811b01ee1f1c04c8d2b023f115c047411b8006010c3be91a501321d5408a81c700b504563be86c90da603ec38080ee822724140f68aec8223024c0708a5e821f0534503410da1e205e45a64107900207ba082c0871159040e302879881ff1d9c05240a38006256c0c28989014625dc2ee8cff13163854257896e81fb000c045401f803e1c8a07dc0030b4103e6001837e81ef000c97840ed80062a8a070c00321150376342872681af000c82740d381fa26e2066c00320d503160788a708183000c23440b582764582051cd01030a262204bc41f02b9025615a8cda81231234428408d80b63f6c52a405b8efa009a023c0b5026a457201cc5391df63e3c14581b11dd1009e001823480273924009401d800627f41cc8a788017002c2ec88268017002c2ec82848017000c013801d0e0e002a013c01d0c421e843a287070e124bd40ff883e803b0074310802720c21e8472f87450bea4bd424692ff1e3a07440ff87110222011c32f8c0b007246dc5b74039807600e44d58f2f0dcd011e3108df2804f)))) (q (q (ReplayFast.packedGroup 6 0x1d60f6887080e703c400190f7028900de1e38147006e03c2007c03b001e01aa01cc0d1022100c603a8073018a020406082bd0072057405e81431fba107c0188d1b00ee04f2040c03b00e602041a08076810301cc040808386820442040c013028614bc0a380c5011a40cc8238fe300ce08c4112841f0846020c040855300b201c413a80d9028902060a38013028605ac0ad860319c6161427c8501099a02042f54083828614bc046815d017a173203ac70b00e500e638580390076107c22390c1022101ce16a8179028e3384014404d9fce00ea01bd3610053000c0a2402582e2416a00fc07100370e6407e401183da0522006c01100060032008c01100ea1ccc19b811a8023006c00881cf0ba600da00dc01100ea1dc400d87010e0e141200dc075124a1ccc38387d100fa36ea008c0a500fa01d43838733020e029403a873306761c0401280110e9a020c1b0835f07920abc00d816503be07f200dc04d118a406a008c0a500ea1bec0088d210e0e1ccc19d883d00e60f9c0934011823630cc03a873302361c2403a8701067601cc30e8011003e01f4014801b090a113c2e98488803f006c03a86fb0792027c014801f09a101ce3d083e703f9009603a86fb0e021dcc38483e306b244e499183e10e6620f4050802500e6347412980e50bde039a050c77307c64c8c03a86fb22720f84399883d0e121c04139807280eb000c03a870125e61c2438d87311ef901d61e38fd10e6201d405087010efe150c39883e700ea1bec30d81730f360f8406980bf0196045401d81890ce603fc75783c50e9a0d2408f816f0e8105ce0e787a1006e231407f82b1049103fe156806a80eb1cc47e88e1b0efe073c37d847508fe11ec1f380bf0196186c8c180ff02e61e8408a83c5104a01d403541738e8a158401b40ff81963abc155806a81430ac405040839a7e48d2006cfd1001a1bec0c44053804201ea006c083001a1c0401d86730dc6014c0bc86e880a700843808f6300750036041806b00a60444380803b0ce60cdc70d800d0556088c00b808f047e08e434a84d902e603fc04c40e3869a0d2c032400d80d6069408886fb031200341e581a7004208bc1cc80e300c9069e0a281471fd601ea006c1a70e0201ac38482790052009400d8cdf079a0cdc006914f0e65069e009851700821c1c0358709034a069c35b81df0df606240888733054a041c0b281b7152a13420d3d37b079906963808c330899067e0798066833318c406041959dae01aa0c8c153045e47da0c6c39900ad062e1cc80648313000c9598399015100be0178962804300bc0104185805e27ea019c02f0065060601789a081f700bc07d417b805e495a024c02f00910436017810c822700bc0894055805e0152031c02f00c502ce01780b282f300bc9344175805e06920afc02f02bd05ce017938082df00bc92f416d805e1f0a08cc02f023105ae017888c82d300bc5a54163805e2a5a0b0c02f167105760178a3a82b300bc5424153805e28620a8c02f15cd053e0178afa829b00bc576414b805e24d20a4c02f11b9051e0178a06828b00bc4f94143805e28aa0a0c02f151d04fe0178978827700bc4ed4139805e273209bc02f16d504d60178aa0826700bc57e412b805e2d32094c02f16d9045e0178ab2821f00bc55c40f7805e2b7a078c02f14e9036e01789ae819300bc55840b9805e23fa056c02f126d027601789c4812700bc4b8407b805e268a038c02f11e5019e017895480af00bc4ae404b805e2452023c5b7083e03aa021c539018100be001802f00861df4088867b1cb6107c1a080f700e2088c02b804700960e8407e405780ae01ea025c77d0006010c08886190096026402b802f0cf601ac1a08e5b0366027461980f7083e10cc094800501de1e0c01385b31ffe030404880b880af000c01780430efa0444439806a8087015c00183cb0085017e2fa80c080b74034060405780f6016c02b80670efa03c40fd806b0da61d6402f811d015901ee00190f280cf015c9d3805a80a301f40fd85d9204a01448c7405f8efa07ec02f93a70132031436991e101ee1094348873b005a1eec03540059d6a0f2400240218006274a005c00b0181004e00985d11e1a3e62009c43b0ba615840098117234a230403d81330042123429580c11c92009c2f280158c02023a009c43b0412045c08e807b234a004c46080c10006392400a80670192024c08780db14fe1d94566410f91fa1d9448a40db82ee0e6482d8aa0819323cc50389f3021e0f42049c01300f610ec10480150006019c9128117041210ec00a81110ba6158429580c902560d34035807f01ea2fdc01d407b84e201aa009c3c900f6024c1e3801281272304724807b018210ec04982170ba6045c0998561078e14ac06d8020812710ec001805b005e396c049407b918210ec2e9811701920f1c09a806b00f6353c81f4135918210ec2e985610e8a045c1e3852b02660304010848d00d601ec2f287110bfe0f9c3d0407b887601ec28c848a823f0d3c71440c19fb60302075c12306d6088c03e916121ea16fa070c4250d29037e07891ec816f1b1c01d40a78b5a023a037c4e909e6271a02ec3730afd012e025877d00ba1bec0378027013203bc01d85b321c5027612180a680df1c2c025406780b6024a02ec003005e26dc020c03710a61dcc017805d006e) (q (ReplayFast.packedGroup 6 0x5c0888da7083e013c01040ab81e202ac8d5802280df005c2dd806f097a4e7420f8111016a038401d40b58b7601ac03786ab08ce1dd48e984d880df16e406f877508ce01bc22080b480df471c2dc853701be3dcc0ab831b002e004c07a92db024a01bc46a40f58b7601aa02bc0db0452015a074c36b01e60d2c02b40dfa73a16e429b8561083e16ec01d81110cde1a5400b841f0b76037c08840e18cde1a5406fd0c101bd02be01d90c90311025e03d80c510aa45f40c4870b02e900c603d83ad0062031405785ff012d02be03d83ad0062004c00580a5015e179400540dd81023b4a050c17101420f440a340d980e2008c2ff8074819f13f402240c7811604d402480912185005600a802681871cd4088875f0132015407040ab87ae0512052c52f0131028e00680c500ee45f204fc13321ee0562049c2231fce0152048c0db01120562039c08b01860192015c073005611e43c6402f814a0eea015c443088201ac015807308f61364132880680570444017846d00e600ac316803701261a6412580dd0121024e039802b022200bc316846d006e136406e80f501231b540c6402f813e03ba015c4eb013e1104088807309f2107c23d801308f2110c218846d13ea033c1c5852901d200ac0178137029e05a4048860126660624340870b076e024c3a2853d0abe1fb435782930d8a064c06e815f01463f545c682970345024e009814f0c024ccc0c4882d01923de40a5841b1f1603dc1e3813a8123004c04f807308f2110c218846d13ea00ac048809301420212049c04308f2158c039809f002611b4221843113ea00ac048802f029e024c1e385da8123010c02d80e701223d32049c14b09f2107c7c5813a81231c2c605402b8a6e1dd41bd8eed021220ec0158d3f228100be04f847908da13ac009838b13ea110c23d8073005e157c3f680dd080a059a017c44102221b5423c846d09d6004c218844300e613e420f802f02c2024c0a88091015634a40258f8b013a46740c4870b105a0f1c0c240ab81b2158a048c41f012100be04f84eb00263d24220846d0862110c23c847b022201cc20f80ab0ac603ec0178c0b00be039c063810b0ede20ec0158d3f0d8900be009870b1e9a017c02d848d10120a0c428802e81f711e420f8073013e1104275847b088610c423680ab0ac6044436a80130a5227d409f80d918161c2c4168f4d080a04d4094920307ae002206cc05f01ce031c085876f23a600aa055c11100260e2c4fa84f90156062441690248157004c8ce802f029a30e4099876f23a620840898844813f1104009809f00e6110c035846d0d5e044429285130a42003427c841f016602ac06c86f918150366073805f0216031c08a82690c2d02ce37c81890ce21a548ce8190813f11ec0358337056601ac221869880e704b404f844100e5027e04f812d001a03e204fc12d013e009c096803b013e13e420f80b301b211ec2208111016e19bc07d8017020e130c34a808704460f2c08d833700061f6a08dc16d02d2182432a41078026011207dc1110cde1a54001805481b304b403540b381660db429b853d0abe157423d81d2816704b401d875b08f234a461a85ff0732008a054c0430ac5027e290844105de01ce08880b701dd008e0118073039e0312039c02300fe01ec03980978b8a13e4333866103ce4abc1e787a10b9e0102011c071011a07b40838147012e02a482d811d1d4e021c05980c5001a03c401186051e12441c2f385ab040e050a011c08d0046017c268809f1b85008e06c802281670234038809700fe07b405480b300f502a6038808d00fe01ec48c8152812f05c4083814700e202340f6807f00f6025c054805b028603fc06080d90a561d3404f80230aae03140d092af1d7e0f3c15a83c4815301fc03d8071011a07b405480c501674abc1e78003028a0f5c078801300821e82054c00d01e21814014c89b0051025e03f8071011a07b4079806702e2054c07d81ab012e016c054808101ca123425f84c109f2107c76c40a9811a057405e91a9225202ca04bc15300e202340f680f300ce025c0ae86010fc214c44228cef00ea16ac05e84f90152031476b86f908620e3204bc071011a07b403f80fb035604740a9807b012e050c08d90b10baa02ce078800d0165046e038808d03da01fc07d81ab023a054c0798067091e178405480750166003437c92a901e205141eb8658812f01c404b85e1214e16ac7764097812e1302083c07100fe01ec03983ad011a07b40068031018a054c957832705c20ec448c407f80e20f1c01b8147001a031403f81530236049c0468847023e027c08381710181041e1e38107028d046e01b800d018a01fc0a98071078e051c2ff8075011a002c31381772732057204fc081008602f2030c20300c101fe01b813d00e2023408d811f029201fc2ff90a7002602f203fc037023604f41e3814701e6019c08f814902ba030407f852b0e921064021809f091a036403f8143017a02a47ee8f85083e00ec3508881022226ec0a2414981020664060411f878e051c08f8070827b00dc1e3814700e2049e005811f82ee041a08dc3c7028e05c4083c3d1005103062fb80c081ff17e406040e78bf60302072c5fd0181036625180c081a3060c06040cb8c6a030205fc61f018102960c780c08143061c060409f8a8e0302040c53f0181) (ReplayFast.packedGroup 6 0x8607c83c7000200843ca800302190086006806f078e003401080bb0035005e07c818907aa1e5448f80b10f321ce43ae848d0bfe49cc0b880e50102023a006c0030792026400280ef001a038c00b803101aa0f2c1cc811701b60c9c7a88401242649cc01d81bd007212cc0198093020622740314039802e0034071803101aa0f2c1cc811701b63d44939817121320ad4909803b031205643ca8751021a00e40618e3d0e1a018201cc1590102030407380bf091a04d401f8850806300340028387001a005c01883cb0732036c15b8cdb04460b547b1804d00a900c600681890732001c385803b0062411c041403184460f2c75a8054802f062c006c00d0792051a006c3cb028a001467083ad02f200349b080f8801b0314003803100ed001600681cf000a03c4046806f0792051c849815d000605141ed889b0142013a002c003000a019c02b839900920c0a002c067069a0eb400b8039001a000c06a80f900a6012c7a8811103120d04002405780ce0eb400680d5002e088c07c839900ae0152033c017039e0034063800101f20264028c0d701d9005e1e58099039e005c076404b845e103c34a40478006035201cc099001a012c1e4841f0072051c07883d500a210940888f8d008d01460cf8153001a03c49d38edb011a1b940ae4039809601444e18045084a00e2028c04b00a60f2420f8051044608bc351811080a300341cc80630aa2000c07c836701aa01947a88189081e1be4707809b0075012e0358051013201b420f8053004e019c006804b0b8e1f1400d81210089012e03e804b02fe02b203ec123118e023a033c071004607b42ff86530caa03cc2d584f91dae019a036c06b083e12b2028c09900a2005e03688c7002e023a036c05f00fd0146028807e80bf048c00d4051804e2e9c066404f8bfe02ba01ec0fb003900d6020819901021f7c0a4402d8086174c05485610862003e02780b4800f00d4003802f011e003c02280eb005a13f400388451b6a079c0b8803d0262014201ec00f007a00b4969801a80a334f408281b8805b003c022800701d600f41d68043005a123402f80e70bfe032c7bd85ab010900b6003800f008a03ac02180f4802b11048874007808a00f401a800f01d613f40038099005a04741cc8014807f107c2128108805b14bc1819285005a088c20f8111007e04040c44015801e03ac01e83ad000e00542e38003006a033403e8041271205f40f388710bfe09f200ac0030c8e00540c08f7a807f4674247841f084a3e1401f8110800f02640038035001e01440f6801a80a3003c028817101d646a42d68149011d014601e8035001e001c07584fd0c8e4b441e88051235221c41ca806d0bfe03740454051811203aa003c00f01d6001c2ff81991ef6029c04c4007813200d41cc800300a2003c07584fd006a00f41d68647008206040b191a921d6047400380871d5a123407f817125a202261fe872c80a300f41d680410102052476980d104f900d6007809102a603ac1e5858d00f5003e00680ef00a200d40138189001e0444022888b0015003e0228189001e32e40054051806a009c0298189001600f415b86eb008900d60288035007a01de08880530e1600ec160800d012d00d60288111004e002c001803d079601fc1a6870b002e00ec0698035011d0146028806b0cf6436c0294051804e000c01e83ad05aa01ac1e6850700a100f601e800b004e03ac06f80e107920244022802100360224083403d807a032403b8070819300f400d80778792037a01ec00301c2037c0008077019203ac19391f7007a0272064c0eb019e1cb40754091801a031406c815280ef038406f8001012201ec0a9815d0a62003406283270336008c17085ff056a1794677848d031238f43858111007601dc86084b519c5024607080df000200341cc815901b602440648163026a0c9c29882e106c60ad402a83690356079c085848d091e38f40c4410b8bca0bfc25f41099cb60442083c327114a430a07dc1ed017103d65a8885081d7003407740e980060192070c3c701bf051c063c003031502d6073916b018102ce79e879500761cdc08686ed0ab102be04080c080030f24000409f8006027a01fd1610075000600081cf007d025639e8694807f000c017803f018e00bc03a8003000200fc024808b026a07b40359395028201540d58091163621a489540579fce011e79e803a807f0e6403a400181de000c03a8021005e01d4023802722ae0e640248141064e00fc02b883301220b942e183650001015e01f802f0282044402a904722561bb401d403f80ae03a2000c36b045e0444022803f01124e7c075800103ce04bc9db4047a2ae02541a5809900d6048c023409580920c9c0f6905b080205c41e790c3012a0dac111805505b6024c75a80ae812b0d241b280950789011e1b58223045e044402390dd0089029675a822306d5028e2ff80fe80eb00bc038807b004617fc037800d0c4e0664062808d014a0c9c03a81ed0caa054c001806b09f2051496d836f014619b470e406f804617fc014c02901e1013e085828713d6176a017d39d0b723bb4027831b0a6e16e47b981e100de1be423387751a5616ec0888013002e0034084815502ae1b743eb881f0a3a121c27c85131816107c0598dc1005e0a1a027c5bb007634ac037800d000616ec04d80ab0b76))) (q (ReplayFast.packedGroup 5 0xf5400383c7001e0444017800d005200ac0cb802300b605a42ff80b7105a004a00ec0050222001c1e380010086003c00e80f70b963bf47738509083e10c4860803b006a00344168065073200da01ac0010067010c7bc4005878e0004018800f005e191c01980f702f6001432a83cb007900ce0188001005e424c0474031800e03e2014c40f0d21009606a80728013002406f40238eba1e5c2ff860f00b5007e2e78efd0ac2047420f809506d500660038001005e04340554009800200bc003808f01f2000c1d680d52216000c00383ad07de0354000802f011e03e408680190b9e007c2ff805b1d16002200fc0010006001c06a80f9005e04343cb4019800200bc0478da3004d005e000802f011d004e000802f02561cfc0b1400f80260002003c0010026001a006c043001d002e09c86090139001600e84fd021d000600280ef001a002c04c801f00020f1c1cc805f00c5000600f8019001a002c00b86e300060e6400d80f900a60c1c193836302b2018c0198001004330e4047401f8016005c00f800307320da41b280a500a9007e005800d0036002c00c83c7003e026200cc099001a002c00b86e3000e000c1cc801b060e00cc29785570b564a1420f80190446040402a83c700f2019402c80ec80330034005800307320c1c03183c7002e1b8c001800700160e64019800d060e026400d9285083e14bc2ab85ab000201e40c0400b82860034038800d00fe008c2ff801900de01d40ae852d0016003403f807502ba14b403d80230bfe005c95780030092017449e80bc8033003401185ff002e00a4006807f008201d40ae89b7118e023200bc00d002e00840a1807f00ea057429680250aae15642d580bd083e0062012c017031200340108071028601fc003807502ba14b403d8327004617fc001804900164abc1b7805d0ce216ac05e8111087a0062005c1ed011a06742f3800a8043026400b800d004214b4297800b0062006c04780ed004a0522018c00d00bd0086006805f001a006c00b800d07320084283803101da00d49d580e880630f1c0004021811e15642ab85ab002e231c20f80270033001c28a8194802f02640068017003201c40068099002e00640c480f121ee03a41ea891f0f2a1e6424687390bfe49cc0b8817701fd006600c801f81f2011c0918003016601aa00cc189015a02e41ea876b00d2247c3cc8171091a028a00bc00d003e005c04f800d078e000404c81890062044400c802101e1006600080f9011e006420f875d187222d43c9848d0bfe03fc0b884e11d7500c60068099078e000436d806f00a203e2010c02309be057200bc09901f2005c01090f701d1) (q (ReplayFast.packedGroup 3 0x3c001805301fa01141fc805506c500260028031000200bc885808e800f001c01b800300120e6400383c7004a0012004c001000607ca002c03500160f1c00280010086003c01785d3005a158421886f91b960022005c00100660004021800d006204440078001005e000c0298019004e023c022822f003636941fc8362800b003c0888005006a004c005800301de1f3c00c832710b6455a005c031001e000401781390232002c00886548027001401a80010086003608880010006014c00c822f003d001600e80050062000401783d5001a05843ae8794801b00040218f790002010c7738431083e172c2848efd0062) (ReplayFast.packedGroup 1 0x3f6c0008005008600540014005800200bc0108030800700c4002801700060f241e080de800700c400483d7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36186 : (runProg 6 (evenMask 217) (s36186,get4 s36186 0) p36186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h58 h61 h64 h69 h76 h90 h94 h96 h100 h116 h119
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u96 96),(R Z5335 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6928,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,Z2402⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),Z5458,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R u100 Z1865 100) u116 116),Z7364,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u1 Z389 1),Z5006,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5754,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2050,(R u119 Z2856 119)⟩,⟨⟨Z626,Z5182,Z626,Z626⟩,⟨Z1379,Z5867,Z1379,Z1379⟩,Z2216,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z5375 u90 90),Z859,Z859⟩,⟨Z1717,Z7004,Z1717,Z1717⟩,Z2430⟩,⟨⟨(R Z295 u69 69),Z4554,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z997,Z5492,Z997,Z997⟩,⟨Z1902,(R Z7499 u116 116),Z1902,Z1902⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z458,Z5040,Z458,Z458⟩,⟨(R u32 Z1191 32),Z5778,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u100 Z2073 100),(R u119 Z2876 119)⟩,⟨⟨Z657,(R Z5205 u90 90),Z657,Z657⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6744,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2237,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z903,(R Z5391 u90 90),Z903,Z903⟩,⟨(R u100 Z1752 100),Z7158,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2451⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5547,Z1054,Z1054⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7674,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u119 Z2658 119)⟩,⟨⟨Z519,(R Z5074 u90 90),Z519,Z519⟩,⟨Z1231,Z5805,Z1231,Z1231⟩,(R u121 Z2123 121),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z713 7),Z5278,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z6850,Z1485,Z1485⟩,Z2274,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5407 u90 90),Z943,Z943⟩,⟨(R u100 Z1794 100),Z7261,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z2501 u110 110) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4938 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5586,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u7 Z1992 7),(R Z2692 u36 36)⟩,⟨⟨(R u76 Z585 76),Z5113,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1280 121),Z5839,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2183 u110 110) u122 122),(R u57 Z3032 57)⟩,⟨⟨(R u71 Z749 71),(R Z5316 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1591,Z6892,Z1591,Z1591⟩,Z2310,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z819 1),(R Z5363 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1672 1),Z6940,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2407⟩,⟨⟨Z267,(R Z4301 u90 90),Z267,Z267⟩,⟨(R u28 Z979 28),Z5466,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7384,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u65 Z415 65),Z5014,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5759,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2056 u36 36),(R u119 Z2860 119)⟩,⟨⟨Z637,Z5190,Z637,Z637⟩,⟨Z1386,Z5872,Z1386,Z1386⟩,Z2221,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R Z5379 u90 90),Z875,Z875⟩,⟨(R Z1734 u36 36),(R Z7032 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2434⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),Z5498,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1919 u69 69),(R Z7520 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2621⟩,⟨⟨(R u76 Z467 76),Z5045,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u32 Z1200 32),Z5784,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2080,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5215,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6768,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2241,Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z912 u90 90),(R Z5395 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1756,Z7185,Z1756,Z1756⟩,Z2459⟩,⟨⟨(R u71 Z329 71),Z4730,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z5553,Z1062,Z1062⟩,⟨Z1957,Z7719,Z1957,Z1957⟩,Z2668⟩,⟨⟨(R u76 Z526 76),(R Z5080 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1235,Z5812,Z1235,Z1235⟩,Z2131,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z720 7),Z5290,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6866,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u76 Z2278 76),Z3385⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4253 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z950,(R Z5411 u90 90),Z950,Z950⟩,⟨Z1805,Z7267,Z1805,Z1805⟩,(R Z2505 u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z4944 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1104 94),Z5730,(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R u71 Z2012 71),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5155,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1302 28),Z5848,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2188 u110 110) u122 122),(R u121 Z3046 121)⟩,⟨⟨(R u32 Z768 32),(R Z5320 u90 90),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1597,Z6896,Z1597,Z1597⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5367 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6955,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2414⟩,⟨⟨Z286,(R Z4307 u90 90),Z286,Z286⟩,⟨Z983,Z5474,Z983,Z983⟩,⟨Z1885,Z7407,Z1885,Z1885⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z424 65),Z5022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5768,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u100 Z2061 100),(R u119 Z2865 119)⟩,⟨⟨(R Z646 u69 69),(R Z5194 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1390 u92 92),Z6718,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2226,Z3211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z5383 u90 90),Z883,Z883⟩,⟨(R u100 Z1740 100),Z7087,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2439⟩,⟨⟨(R u7 Z309 7),Z4614,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5506,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1923 u69 69),(R Z7562 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R Z2634 u55 55) u179 179)⟩,⟨⟨(R u76 Z479 76),Z5052,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1212,Z5795,Z1212,Z1212⟩,(R u57 Z2095 57),(R u119 Z2914 119)⟩,⟨⟨Z683,Z5264,Z683,Z683⟩,⟨Z1461,Z6793,Z1461,Z1461⟩,Z2248,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5399 u90 90),Z917,Z917⟩,⟨Z1765,Z7206,Z1765,Z1765⟩,(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4919,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1073 u69 69),Z5564,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7779,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2675⟩,⟨⟨Z538,(R Z5084 u90 90),Z538,Z538⟩,⟨(R u57 Z1245 57),Z5824,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2145,Z3018⟩,⟨⟨(R u71 Z733 71),Z5298,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1554 32),(R Z6879 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u100 Z2282 100),Z3417⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4274 u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z964,(R Z5415 u90 90),Z964,Z964⟩,⟨(R u100 Z1848 100),Z7293,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z365 71),(R Z4948 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1110 94),Z5739,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u119 (R u71 Z2019 71) 119),(R u119 Z2758 119)⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨(R u28 Z1346 28),Z5855,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2195,(R u121 Z3056 121)⟩,⟨⟨(R Z780 u12 12),(R Z5324 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1602 u96 96),Z6908,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2336,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5371 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z6980 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2425⟩,⟨⟨Z291,Z4366,Z291,Z291⟩,⟨(R u28 Z987 28),Z5486,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1897,Z7464,Z1897,Z1897⟩,Z2596⟩,⟨⟨(R u65 Z431 65),Z5032,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5773,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2069 100),(R u119 Z2872 119)⟩,⟨⟨(R Z651 u69 69),(R Z5201 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6726,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2233,(R (R (R (R Z3235 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z891,(R Z5387 u90 90),Z891,Z891⟩,⟨Z1746,Z7092,Z1746,Z1746⟩,Z2446⟩,⟨⟨(R u7 Z316 7),Z4655,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1038,Z5540,Z1038,Z1038⟩,⟨Z1931,Z7639,Z1931,Z1931⟩,(R u119 Z2652 119)⟩,⟨⟨(R Z514 u12 12),(R Z5057 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1224,Z5800,Z1224,Z1224⟩,(R u121 Z2115 121),(R u57 Z2941 57)⟩,⟨⟨(R Z700 u110 110),Z5270,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6807,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u100 Z2270 100),Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R Z5403 u90 90),Z938,Z938⟩,⟨(R Z1789 u36 36),Z7244,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2485⟩,⟨⟨(R u7 Z337 7),Z4931,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z7838 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2684⟩,⟨⟨(R u76 Z577 76),Z5093,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1274 121),Z5833,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z742 71),Z5308,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 Z1562 32),Z6887,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u100 (R u76 Z2286 76) 100),Z3427⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4286 u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z969,Z5424,Z969,Z969⟩,⟨(R u100 Z1855 100),Z7303,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z369 71),Z4960,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1119 94),Z5748,(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2030,(R u119 Z2852 119)⟩,⟨⟨Z615,Z5176,Z615,Z615⟩,⟨Z1352,Z5861,Z1352,Z1352⟩,Z2206,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z795 76),(R Z5330 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6913,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2345 u110 110) u125 125),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5336 u90 90),Z811,Z811⟩,⟨Z1659,Z6932,Z1659,Z1659⟩,Z2403⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z5460,Z976,Z976⟩,⟨(R u100 Z1866 100),Z7366,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u1 Z392 1),Z5008,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5755,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2052 u36 36),(R u119 Z2857 119)⟩,⟨⟨Z629,Z5184,Z629,Z629⟩,⟨Z1381,Z5868,Z1381,Z1381⟩,Z2217,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5376 u90 90),Z864,Z864⟩,⟨Z1720,Z7005,Z1720,Z1720⟩,Z2431⟩,⟨⟨(R Z296 u69 69),Z4562,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z999,Z5494,Z999,Z999⟩,⟨Z1905,Z7508,Z1905,Z1905⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨(R u32 Z1193 32),Z5780,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u100 Z2074 100),(R u119 Z2877 119)⟩,⟨⟨Z663,(R Z5206 u90 90),Z663,Z663⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6760,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2238,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z5392 u90 90),Z906,Z906⟩,⟨(R u100 Z1753 100),Z7177,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2452⟩,⟨⟨(R u71 Z322 71),Z4687,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1056,Z5548,Z1056,Z1056⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7682,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2659⟩,⟨⟨(R u76 Z522 76),(R Z5077 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1232 u96 96),Z5806,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u121 Z2125 121),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z714 7),Z5281,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z6852,Z1487,Z1487⟩,(R u76 Z2275 76),Z3375⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,⟨Z945,(R Z5408 u90 90),Z945,Z945⟩,⟨(R u100 Z1796 100),Z7262,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2502 u110 110)⟩,⟨⟨(R u7 Z342 7),(R Z4941 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5713,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u7 Z1995 7),Z2719⟩,⟨⟨(R u76 Z590 76),Z5146,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1282 u90 90),Z5841,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2185 u110 110) u122 122),(R u57 Z3033 57)⟩,⟨⟨(R u71 Z751 71),(R Z5317 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1592,Z6893,Z1592,Z1592⟩,Z2313,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5364 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6941,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2408⟩,⟨⟨Z268,(R Z4303 u90 90),Z268,Z268⟩,⟨Z980,Z5467,Z980,Z980⟩,⟨(R (R u100 Z1870 100) u116 116),Z7388,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2556⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5760,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u100 Z2057 100),(R u119 Z2862 119)⟩,⟨⟨Z638,Z5191,Z638,Z638⟩,⟨Z1387,Z6713,Z1387,Z1387⟩,Z2222,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z877,(R Z5380 u90 90),Z877,Z877⟩,⟨(R Z1735 u36 36),Z7054,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2435⟩,⟨⟨(R u7 Z305 7),Z4583,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5501,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1920 u69 69),Z7531,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2623⟩,⟨⟨(R u76 Z470 76),Z5046,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 Z1202 32),Z5786,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2083,(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5216,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6775,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2242,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z914 u90 90),(R Z5396 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1757,Z7196,Z1757,Z1757⟩,Z2461⟩,⟨⟨(R u71 Z330 71),(R Z4905 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1067,Z5554,Z1067,Z1067⟩,⟨Z1963,Z7727,Z1963,Z1963⟩,Z2670⟩,⟨⟨(R u76 Z529 76),(R Z5081 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u57 Z1239 57),Z5814,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2136,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z722 7),Z5294,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6869,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u100 Z2279 100),Z3386⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4254 u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z952,(R Z5412 u90 90),Z952,Z952⟩,⟨Z1817,Z7278,Z1817,Z1817⟩,(R (R Z2506 u110 110) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4945 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,Z5734,Z1105,Z1105⟩,(R u119 (R u71 Z2013 71) 119),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5158,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5850,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,Z2189,(R u121 Z3047 121)⟩,⟨⟨(R u32 Z772 32),(R Z5321 u90 90),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1598,Z6897,Z1598,Z1598⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3581,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5368 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z6957 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2415⟩,⟨⟨Z287,(R Z4310 u90 90),Z287,Z287⟩,⟨(R u28 Z984 28),Z5476,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1888,Z7430,Z1888,Z1888⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z427 65),Z5025,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5769,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 Z2062 100),(R u119 Z2866 119)⟩,⟨⟨(R Z647 u69 69),(R Z5197 u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1391 u92 92),Z6722,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2228,(R (R (R (R Z3232 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,(R Z5384 u90 90),Z884,Z884⟩,⟨(R u100 Z1741 100),Z7088,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2440⟩,⟨⟨(R u7 Z312 7),Z4615,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5508,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1924,(R Z7586 u116 116),Z1924,Z1924⟩,(R (R Z2635 u55 55) u179 179)⟩,⟨⟨(R u76 Z481 76),Z5053,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1215,Z5796,Z1215,Z1215⟩,(R u57 Z2097 57),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z689,Z5266,Z689,Z689⟩,⟨Z1464,Z6797,Z1464,Z1464⟩,Z2254,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z5400 u90 90),Z924,Z924⟩,⟨Z1779,Z7211,Z1779,Z1779⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨Z334,(R Z4921 u90 90),Z334,Z334⟩,⟨(R Z1075 u69 69),Z5567,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7783,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2677⟩,⟨⟨Z545,(R Z5085 u90 90),Z545,Z545⟩,⟨(R u57 Z1248 57),Z5826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2151,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z736 71),Z5299,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1556 32),Z6884,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u100 (R u76 Z2283 76) 100),Z3422⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4278 u90 90),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z966,(R Z5416 u90 90),Z966,Z966⟩,⟨(R u100 Z1849 100),Z7296,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z366 71),(R Z4950 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1113 94),Z5741,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R u71 Z2021 71),(R u119 Z2761 119)⟩,⟨⟨Z605,Z5170,Z605,Z605⟩,⟨(R u28 Z1347 28),Z5856,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2196,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z785 76),(R Z5325 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1603 u96 96),Z6909,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2339,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5372 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6988,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2426⟩,⟨⟨Z292,Z4403,Z292,Z292⟩,⟨(R u28 Z988 28),Z5487,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1898,Z7470,Z1898,Z1898⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨Z436,Z5034,Z436,Z436⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5774,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2070,(R u119 Z2873 119)⟩,⟨⟨Z652,(R Z5202 u90 90),Z652,Z652⟩,⟨(R u28 Z1396 28),Z6727,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2234,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z5388 u90 90),Z894,Z894⟩,⟨(R u100 Z1749 100),Z7114,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2448⟩,⟨⟨(R u7 Z317 7),Z4666,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5542,Z1044,Z1044⟩,⟨Z1937,(R Z7641 u116 116),Z1937,Z1937⟩,Z2655⟩,⟨⟨(R Z515 u12 12),Z5067,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1227,Z5801,Z1227,Z1227⟩,(R u121 Z2117 121),(R u57 Z2945 57)⟩,⟨⟨Z705,Z5273,Z705,Z705⟩,⟨(R u94 Z1474 94),(R Z6816 u116 116),(R u94 Z1474 94),(R u94 Z1474 94)⟩,Z2271,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R Z5404 u90 90),Z940,Z940⟩,⟨(R Z1790 u36 36),(R Z7246 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2487⟩,⟨⟨(R u7 Z338 7),Z4933,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,Z5576,Z1082,Z1082⟩,(R u7 Z1984 7),(R Z2689 u36 36)⟩,⟨⟨(R u76 Z579 76),Z5099,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1276 121),Z5835,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R u57 Z3029 57)⟩,⟨⟨(R u71 Z745 71),Z5310,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,Z6888,Z1566,Z1566⟩,(R u76 Z2287 76),Z3428⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4287 u90 90),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z970,Z5425,Z970,Z970⟩,⟨(R u100 Z1857 100),Z7316,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z370 71),Z4962,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),Z5750,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2038,(R u119 Z2853 119)⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1358,Z5862,Z1358,Z1358⟩,Z2207,Z3069⟩,⟨⟨(R u76 Z797 76),(R Z5332 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6918,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2346 u110 110) u125 125),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5337 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6935,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2404⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,Z5462,Z977,Z977⟩,⟨(R (R u100 Z1867 100) u116 116),Z7367,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u1 Z395 1),Z5010,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1141 7),Z5756,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2053 u36 36),(R u119 Z2858 119)⟩,⟨⟨Z632,Z5185,Z632,Z632⟩,⟨Z1384,Z5869,Z1384,Z1384⟩,Z2219,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z871,(R Z5377 u90 90),Z871,Z871⟩,⟨Z1729,(R Z7025 u116 116),Z1729,Z1729⟩,Z2432⟩,⟨⟨(R Z297 u69 69),Z4575,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z5495,Z1002,Z1002⟩,⟨Z1911,(R Z7510 u116 116),Z1911,Z1911⟩,Z2613⟩,⟨⟨Z460,Z5043,Z460,Z460⟩,⟨Z1195,Z5781,Z1195,Z1195⟩,(R u100 Z2075 100),Z2878⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5207 u90 90),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6761,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2239,Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z5393 u90 90),Z909,Z909⟩,⟨(R u100 Z1754 100),Z7179,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2453⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,Z5549,Z1058,Z1058⟩,⟨Z1951,(R Z7683 u116 116),Z1951,Z1951⟩,(R Z2663 u116 116)⟩,⟨⟨(R u76 Z523 76),(R Z5078 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1233 u96 96),Z5809,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u121 Z2126 121),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z716 7),Z5283,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z6857,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u100 Z2276 100),Z3382⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4114,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z947,(R Z5409 u90 90),Z947,Z947⟩,⟨(R u100 Z1797 100),(R Z7263 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R Z2503 u110 110) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z4942 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5715,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2007 71),Z2738⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5148,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1290 28),Z5842,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2186 u122 122),(R u57 Z3034 57)⟩,⟨⟨Z754,(R Z5318 u90 90),Z754,Z754⟩,⟨Z1594,Z6894,Z1594,Z1594⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R Z5365 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),Z6942,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2412⟩,⟨⟨Z269,(R Z4305 u90 90),Z269,Z269⟩,⟨(R u28 Z981 28),Z5469,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1871,Z7392,Z1871,Z1871⟩,Z2560⟩,⟨⟨(R u65 Z421 65),Z5017,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5761,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2058,(R u119 Z2863 119)⟩,⟨⟨Z641,Z5192,Z641,Z641⟩,⟨(R Z1388 u92 92),Z6715,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2223,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z879,(R Z5381 u90 90),Z879,Z879⟩,⟨(R Z1738 u36 36),Z7068,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2437⟩,⟨⟨(R u7 Z306 7),Z4594,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1019 u116 116),Z5504,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1921 u69 69),Z7553,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2629⟩,⟨⟨Z473,Z5047,Z473,Z473⟩,⟨Z1205,Z5788,Z1205,Z1205⟩,(R u57 Z2086 57),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩,⟨⟨Z679,Z5218,Z679,Z679⟩,⟨Z1447,Z6787,Z1447,Z1447⟩,Z2243,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),(R Z5397 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1758,Z7198,Z1758,Z1758⟩,Z2463⟩,⟨⟨(R u71 Z331 71),Z4907,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1070 u69 69),Z5557,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7773,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2671⟩,⟨⟨Z531,(R Z5082 u90 90),Z531,Z531⟩,⟨(R u57 Z1242 57),Z5816,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2138,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R Z6872 u116 116),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,Z2280,Z3388⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4255 u90 90),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z958,(R Z5413 u90 90),Z958,Z958⟩,⟨(R u100 Z1845 100),Z7279,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2507⟩,⟨⟨(R u71 Z363 71),(R Z4946 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1107 94),Z5736,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u71 Z2016 71),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5159,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1341,Z5852,Z1341,Z1341⟩,Z2190,(R u121 Z3048 121)⟩,⟨⟨(R u32 Z774 32),(R Z5322 u90 90),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1600 u96 96),Z6898,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2332,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5369 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z6971,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2420⟩,⟨⟨Z288,Z4334,Z288,Z288⟩,⟨(R u28 Z985 28),Z5477,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1893,Z7440,Z1893,Z1893⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z428 65),Z5027,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5771,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 Z2067 100),(R u119 Z2868 119)⟩,⟨⟨(R Z649 u69 69),(R Z5198 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1392 u92 92),Z6723,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2230,(R (R (R (R Z3233 u55 55) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z885,(R Z5385 u90 90),Z885,Z885⟩,⟨Z1743,Z7090,Z1743,Z1743⟩,Z2443⟩,⟨⟨(R u7 Z314 7),Z4635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z5538,Z1023,Z1023⟩,⟨Z1925,(R Z7603 u116 116),Z1925,Z1925⟩,(R (R Z2639 u55 55) u179 179)⟩,⟨⟨(R Z491 u90 90),Z5054,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1220,Z5797,Z1220,Z1220⟩,(R u57 Z2099 57),(R u57 Z2939 57)⟩,⟨⟨(R u94 Z692 94),Z5267,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6804 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2267 u12 12) u36 36),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R Z5401 u90 90),Z926,Z926⟩,⟨(R Z1787 u36 36),(R Z7225 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z335 7),Z4926,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,Z5570,Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),Z7791,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2679⟩,⟨⟨(R u76 Z573 76),(R Z5086 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1253 57),Z5827,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1557 32),Z6885,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u76 Z2284 76),Z3424⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4282 u90 90),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z967,(R Z5417 u90 90),Z967,Z967⟩,⟨(R u100 Z1851 100),Z7300,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 Z367 71),(R Z4951 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z5744,Z1114,Z1114⟩,(R u119 (R u71 Z2022 71) 119),Z2764⟩,⟨⟨Z606,Z5172,Z606,Z606⟩,⟨(R u28 Z1348 28),Z5858,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2198,(R u121 Z3058 121)⟩,⟨⟨Z788,(R Z5326 u90 90),Z788,Z788⟩,⟨(R Z1604 u96 96),Z6911,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R Z2342 u110 110) u125 125),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5373 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6990 u116 116),Z1706,Z1706⟩,Z2427⟩,⟨⟨Z293,Z4414,Z293,Z293⟩,⟨Z989,Z5488,Z989,Z989⟩,⟨Z1899,Z7475,Z1899,Z1899⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5775,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2071,(R u119 Z2874 119)⟩,⟨⟨Z653,(R Z5203 u90 90),Z653,Z653⟩,⟨(R u28 Z1398 28),Z6732,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2235,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z5389 u90 90),Z897,Z897⟩,⟨(R u100 Z1750 100),Z7124,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2449⟩,⟨⟨(R u71 Z319 71),Z4667,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7656,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u119 Z2656 119)⟩,⟨⟨(R Z517 u12 12),Z5071,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1229 u96 96),Z5802,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u121 Z2119 121),(R u57 Z2946 57)⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z6835,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R u76 Z2272 76),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R Z5405 u90 90),Z941,Z941⟩,⟨Z1791,Z7258,Z1791,Z1791⟩,Z2489⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,Z5579,Z1088,Z1088⟩,(R u7 Z1986 7),(R Z2690 u36 36)⟩,⟨⟨(R u76 Z581 76),Z5100,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1277 121),Z5837,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2164,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z746 71),Z5312,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1579,Z6889,Z1579,Z1579⟩,(R u100 (R u76 Z2288 76) 100),Z3430⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4289 u90 90),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u28 Z972 28),Z5426,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1859 100),Z7339,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2541 121)⟩,⟨⟨Z386,Z4964,Z386,Z386⟩,⟨Z1129,Z5752,Z1129,Z1129⟩,Z2044,(R u119 Z2854 119)⟩,⟨⟨Z620,Z5180,Z620,Z620⟩,⟨Z1359,Z5864,Z1359,Z1359⟩,(R Z2210 u171 171),Z3071⟩,⟨⟨Z799,(R Z5333 u90 90),Z799,Z799⟩,⟨(R u32 Z1614 32),Z6921,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2347 u125 125),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5338 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6938,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2405⟩,⟨⟨Z247,(R Z4298 u90 90),Z247,Z247⟩,⟨(R u28 Z978 28),Z5464,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7368 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u1 Z398 1),Z5012,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5758,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2055 u36 36),(R u119 Z2859 119)⟩,⟨⟨Z635,Z5188,Z635,Z635⟩,⟨Z1385,Z5871,Z1385,Z1385⟩,Z2220,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,(R Z5378 u90 90),Z873,Z873⟩,⟨Z1732,Z7031,Z1732,Z1732⟩,Z2433⟩,⟨⟨(R Z298 u69 69),Z4581,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1008,Z5497,Z1008,Z1008⟩,⟨Z1914,Z7518,Z1914,Z1914⟩,Z2616⟩,⟨⟨(R Z461 u12 12),Z5044,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u32 Z1197 32),Z5782,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2076,Z2897⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5213,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1409 28),Z6764,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2240,Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z911 u90 90),(R Z5394 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1755,Z7184,Z1755,Z1755⟩,Z2454⟩,⟨⟨(R u71 Z328 71),Z4703,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,Z5552,Z1060,Z1060⟩,⟨Z1954,Z7701,Z1954,Z1954⟩,Z2667⟩,⟨⟨(R u76 Z525 76),(R Z5079 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1234 u96 96),Z5810,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u121 Z2128 121),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z719 7),Z5288,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6858,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u100 (R u76 Z2277 76) 100),Z3384⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4115,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z948,(R Z5410 u90 90),Z948,Z948⟩,⟨(R u100 Z1799 100),Z7266,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2504 u110 110) u128 128)⟩,⟨⟨(R u7 Z344 7),(R Z4943 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1103,Z5723,Z1103,Z1103⟩,(R u71 Z2010 71),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩,⟨⟨(R u76 Z594 76),Z5150,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1291 28),Z5845,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2187 u110 110) u122 122),(R u121 Z3045 121)⟩,⟨⟨Z758,(R Z5319 u90 90),Z758,Z758⟩,⟨Z1595,Z6895,Z1595,Z1595⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5366 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z6944 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2413⟩,⟨⟨Z270,(R Z4306 u90 90),Z270,Z270⟩,⟨Z982,Z5471,Z982,Z982⟩,⟨Z1879,Z7400,Z1879,Z1879⟩,Z2576⟩,⟨⟨(R u65 Z422 65),Z5019,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5766,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2059,(R u119 Z2864 119)⟩,⟨⟨Z644,(R Z5193 u90 90),Z644,Z644⟩,⟨(R Z1389 u92 92),Z6716,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2224,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z5382 u90 90),Z882,Z882⟩,⟨(R u100 Z1739 100),Z7078,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2438⟩,⟨⟨(R u7 Z308 7),Z4613,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5505,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1922 u69 69),Z7561,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2633⟩,⟨⟨(R u76 Z477 76),Z5049,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1209,Z5794,Z1209,Z1209⟩,(R u57 Z2089 57),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u94 Z681 94),Z5220,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1458,Z6789,Z1458,Z1458⟩,Z2245,Z3326⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z916 u90 90),(R Z5398 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1763,Z7202,Z1763,Z1763⟩,Z2472⟩,⟨⟨(R u71 Z332 71),Z4915,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u69 69),Z5562,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1973 u118 118),Z7778,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2673⟩,⟨⟨Z535,(R Z5083 u90 90),Z535,Z535⟩,⟨(R u57 Z1244 57),Z5821,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2140,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z725 7),Z5297,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z6878,Z1553,Z1553⟩,(R u76 Z2281 76),Z3390⟩⟩,⟨⟨⟨Z179,(R Z4258 u90 90),Z179,Z179⟩,⟨Z961,(R Z5414 u90 90),Z961,Z961⟩,⟨(R u100 Z1846 100),Z7287,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z364 71),(R Z4947 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,Z5738,Z1108,Z1108⟩,(R u71 Z2018 71),(R u119 Z2757 119)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5162,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1342 28),Z5854,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2194,(R u121 Z3055 121)⟩,⟨⟨(R u32 Z778 32),(R Z5323 u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1601 u96 96),(R Z6899 u116 116),(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2334,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3587,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5370 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z6978,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2423⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨Z986,Z5479,Z986,Z986⟩,⟨Z1894,Z7457,Z1894,Z1894⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u65 Z430 65),Z5030,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5772,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u100 Z2068 100),(R u119 Z2869 119)⟩,⟨⟨(R Z650 u69 69),(R Z5199 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1393,Z6725,Z1393,Z1393⟩,Z2232,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z5386 u90 90),Z887,Z887⟩,⟨Z1744,Z7091,Z1744,Z1744⟩,Z2444⟩,⟨⟨(R u7 Z315 7),Z4642,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5539,Z1032,Z1032⟩,⟨Z1928,Z7627,Z1928,Z1928⟩,(R u119 Z2651 119)⟩,⟨⟨Z493,Z5056,Z493,Z493⟩,⟨Z1221,Z5799,Z1221,Z1221⟩,(R u121 Z2112 121),(R u57 Z2940 57)⟩,⟨⟨(R u94 Z695 94),Z5268,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6806,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2269,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z5402 u90 90),Z935,Z935⟩,⟨(R Z1788 u36 36),Z7234,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z336 7),Z4927,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5573,Z1077,Z1077⟩,⟨Z1977,(R Z7835 u116 116),Z1977,Z1977⟩,Z2681⟩,⟨⟨(R u76 Z574 76),(R Z5087 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1256,Z5830,Z1256,Z1256⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u57 Z3021 57)⟩,⟨⟨(R u71 Z740 71),Z5305,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1560 32),Z6886,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u100 Z2285 100),Z3425⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4285 u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z968,Z5421,Z968,Z968⟩,⟨(R u100 Z1853 100),Z7301,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u71 Z368 71),Z4952,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1116 94),Z5745,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u119 (R u71 Z2023 71) 119),(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z609,Z5175,Z609,Z609⟩,⟨(R u28 Z1349 28),Z5860,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2200,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z791 76),(R Z5329 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1605,Z6912,Z1605,Z1605⟩,(R (R Z2344 u110 110) u125 125),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5374 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z7001,Z1712,Z1712⟩,Z2428⟩,⟨⟨(R Z294 u69 69),Z4535,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z990 28),Z5490,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1900,Z7492,Z1900,Z1900⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨Z450,Z5038,Z450,Z450⟩,⟨Z1182,Z5777,Z1182,Z1182⟩,Z2072,(R u119 Z2875 119)⟩,⟨⟨Z654,(R Z5204 u90 90),Z654,Z654⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6733,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2236,(R u119 Z3257 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z902,(R Z5390 u90 90),Z902,Z902⟩,⟨(R u100 Z1751 100),Z7141,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2450⟩,⟨⟨(R u71 Z320 71),Z4685,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5546,Z1049,Z1049⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7663,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u119 Z2657 119)⟩,⟨⟨(R Z518 u12 12),(R Z5073 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1230 u96 96),Z5803,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u121 Z2121 121),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z710 7),Z5276,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1481 94),(R Z6837 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u100 Z2273 100),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z5406 u90 90),Z942,Z942⟩,⟨(R u100 Z1793 100),Z7259,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2498⟩,⟨⟨(R u7 Z340 7),(R Z4937 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5584,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u7 Z1990 7),(R Z2691 u36 36)⟩,⟨⟨(R u76 Z583 76),Z5109,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1279 121),Z5838,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2171,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z748 71),(R Z5313 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1590,Z6890,Z1590,Z1590⟩,Z2295,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,Z5429,Z973,Z973⟩,⟨(R u100 Z1862 100),Z7349,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2542 121)⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨(R u7 Z1132 7),Z5753,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2046,(R u119 Z2855 119)⟩,⟨⟨Z625,Z5181,Z625,Z625⟩,⟨Z1378,Z5866,Z1378,Z1378⟩,(R Z2212 u171 171),(R u28 Z3080 28)⟩,⟨⟨(R u76 Z802 76),(R Z5334 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6923,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2401,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36186 ok36186)
