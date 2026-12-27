import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37662 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7114129419) (lf 7674737338654227218470) (lf 155653)) (node (lf 58827831894059) (lf 9150611980239078457396) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 8486511197877514797142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 738671705165299720) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 7822239228152575868956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1026920779055136822) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 138001997414408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 909828284765110280) (lf 3514795) (lf 3514795))) (node (node (lf 14429905043) (lf 1116978477951549468) (lf 14429905043) (lf 14429905043)) (node (lf 1116998273120780468) (lf 963875879145504832) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558295504352788506) (lf 138000118136864) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178821) (lf 7453250294686092181516) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 8264961099116549947444) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1008926169741606984) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 1130525564072607792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424627) (lf 7674674281662374150170) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 1008926172627337306) (lf 7969930285327948841008) (lf 1597603)) (node (lf 1351104630041640972) (lf 1116992771199549494) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1008926171754922074) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 828746997589819400) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 8412580074508629049372) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 105561572507706) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 1130494775330652172) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3195163) (lf 972886377069330440) (lf 3195163) (lf 3195163))) (node (node (lf 1261056277933621256) (lf 1116987273641410604) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 96111964126363120197550110) (lf 8412670166292385923136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 1130504672546062372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391821) (lf 747678904554356756) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 8265096220299510841420) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383)) (node (lf 85769020735495) (lf 972885277557686304) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 73735) (lf 1117018059967332363) (lf 7969930289725995352120) (lf 73735)) (node (lf 3288719399) (lf 1035927976699035702) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1035951068054077536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 792723697592205320) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 112158642372666) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 137998641659924) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195179) (lf 7231790286609372577804) (lf 3195179) (lf 3195179))) (node (node (lf 981870491076804746) (lf 94566456295468) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115624272048) (lf 981890280339488832) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018385) (lf 1103489671985922086) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 6789149498030877360148) (lf 3408215) (lf 3408215))) (node (node (lf 1026915284114751620) (lf 7896125296833490157620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 8486529206778466173004) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1941733) (lf 1130514570432561222) (lf 1941733) (lf 1941733)) (node (lf 98960878764043) (lf 7453277329477995986980) (lf 98960878764043) (lf 98960878764043)))) (node (node (node (lf 42334217805837) (lf 7895981168451274506268) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 8043744286519220420662) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 137998641561608) (lf 5839167571) (lf 5839167571)) (node (lf 8523735103) (lf 1071947978161569800) (lf 8523735103) (lf 8523735103))) (node (node (lf 5704687637) (lf 9150548916650155622428) (lf 5704687637) (lf 5704687637)) (node (lf 8120639543) (lf 1117012562409111610) (lf 8120639543) (lf 8120639543)) (node (lf 123709622509781) (lf 137999044313114) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522869) (lf 747674506507845644) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 981879285223211052) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 963882476215304264) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 7674737328758622568468) (lf 3539301) (lf 3539301))) (node (node (lf 2617548809) (lf 8486466143189543338036) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221763) (lf 8412724220483030745172) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958097) (lf 1130525566220091472) (lf 1958097) (lf 1958097)) (node (lf 125351036928011) (lf 7453277330577507614758) (lf 125351036928011) (lf 125351036928011))))) (node (node (node (node (lf 548883) (lf 1035940071326973963) (lf 7453277332776530870314) (lf 548883)) (node (lf 90068884532267569981440010) (lf 1035926878798266420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 828743699054886920) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 819740902544556060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 100064014712886) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 134704670638088) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 1071957873766367240) (lf 3244301) (lf 3244301))) (node (node (lf 14362787986) (lf 7822230229749414133804) (lf 14362787986) (lf 14362787986)) (node (lf 34638576115739) (lf 1035933474257174592) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331868826) (lf 138001460477984) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211591) (lf 7453277316283856453644) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 9150404814656219037748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026932878448541828) (lf 1117015860944044104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 1103490772705525816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 792723697592205344) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 119853881704459) (lf 7969849224932702535736) (lf 2483101701)) (node (lf 95119232770189) (lf 7896071254737473241142) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1026940570264436826) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 936833390257324040) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 918820090991411228) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 119852807815226) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110881991) (lf 1130507969470382092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490077) (lf 972891874627551240) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 7822284272944942678060) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372719) (lf 954868682575216704) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 1130512369127571492) (lf 123710025195679) (lf 123710025195679)) (node (lf 3539277) (lf 891794094777696276) (lf 3539277) (lf 3539277))) (node (node (lf 6778363941) (lf 864790092957876276) (lf 6778363941) (lf 6778363941)) (node (lf 126458200178887) (lf 8412679180088710447180) (lf 126458200178887) (lf 126458200178887)) (node (lf 1892581) (lf 1130522266477199422) (lf 1892581) (lf 1892581)) (node (lf 85770362912779) (lf 6494001601647080685604) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 139273) (lf 1117019159478976523) (lf 7305793463174249873470) (lf 139273)) (node (lf 4228243499) (lf 7822338321638029361206) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 9150621013826612281444) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117028512710705334) (lf 909817289648668680) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 7896161312436369653788) (lf 10403094675) (lf 10403094675)) (node (lf 12819292327) (lf 116555346772026) (lf 12819292327) (lf 12819292327)) (node (lf 66526426882121) (lf 1130496974890811412) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375405) (lf 7969660049559096819724) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 918828889097732140) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953518256) (lf 9150593972437638709312) (lf 12953518256) (lf 12953518256)) (node (lf 123710025179345) (lf 1103496269055787046) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440987) (lf 7231889370199221420052) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 918833287144243252) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1035940072937799756) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130522267014070342) (lf 15906676909) (lf 15906676909)) (node (lf 1008905281906409524) (lf 7674674287159932289060) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 81000834017453136398098442) (lf 6715425576528734748700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 963870382929657910) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 134701180551176) (lf 14430150867) (lf 14430150867)) (node (lf 1040505) (lf 936842186350477320) (lf 1040505) (lf 1040505))) (node (node (lf 117110136283283) (lf 981870487788011548) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 123152416636986) (lf 66524816023605) (lf 66524816023605)) (node (lf 1117015867454570708) (lf 1130500273828397082) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 891789696731185164) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 963886874261880904) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 738675003700281370) (lf 3457383) (lf 3457383))) (node (node (lf 3825606693) (lf 8265123228703135580212) (lf 3825606693) (lf 3825606693)) (node (lf 927853687049044106) (lf 8486529211176512684116) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941681) (lf 1130534363252768862) (lf 1941681) (lf 1941681)) (node (lf 8456192011) (lf 7231952430489609371686) (lf 8456192011) (lf 8456192011))))) (node (node (node (node (lf 1204357) (lf 1008922871206674443) (lf 7010591507102250238000) (lf 1204357)) (node (lf 95668988559498) (lf 100060390441014) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062963875027697804) (lf 1035945570495938646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056419) (lf 909808493555515400) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 85769020981276) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869924) (lf 954868679756480570) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1098997070630109332) (lf 134706147213320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211535) (lf 936853181466918920) (lf 3211535) (lf 3211535))) (node (node (lf 3825475605) (lf 8486313016404165951532) (lf 3825475605) (lf 3825475605)) (node (lf 1414164371814629402) (lf 7822338327135587500096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 138002265882656) (lf 1826911) (lf 1826911)) (node (lf 3408201) (lf 6051225691885624573972) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 1116991671687921716) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 125352782102600) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 1130517868027969592) (lf 15504007335) (lf 15504007335)) (node (lf 3539321) (lf 909818389160312864) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 1026943867054456843) (lf 7969876246530466807864) (lf 4630618117)) (node (lf 130303739076749) (lf 8486367065097252634678) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1117012562409242714) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 96760244731912) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1008892084880998428) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161703) (lf 7114129466) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577667287) (lf 1130512367516958732) (lf 16577667287) (lf 16577667287)) (node (lf 3277089) (lf 5682263784414951669772) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 8486466149786613104704) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 1103500666968145956) (lf 122610245099679) (lf 122610245099679)) (node (lf 3342673) (lf 6789140490831622602772) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565667) (lf 981883680853655604) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 8265123241897275113548) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644882660) (lf 1130512371275055172) (lf 16644882660) (lf 16644882660)) (node (lf 864785690750451723) (lf 7969741127546529169444) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 221195) (lf 136348770959466) (lf 8781623061066245931070) (lf 221195)) (node (lf 7449600047) (lf 918834387998048310) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 1117018060370149476) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 765703198936973320) (lf 16712130745) (lf 16712130745))) (node (node (lf 1466515) (lf 954848890023739420) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651925158) (lf 1008923970718318650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 1130507970007253012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 6125012663782550487052) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635340) (lf 9150539918246993887276) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 9150611986836148224064) (lf 5033746499) (lf 5033746499)) (node (lf 123709958062288) (lf 1130525563401519142) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 7674674278363839266836) (lf 3277151) (lf 3277151))) (node (node (lf 127005875364007) (lf 8043735278220454035508) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8043744303011894837332) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 1130534361642156102) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116991671687872523) (lf 7969885242734605287460) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 112710479126669) (lf 7527082315773431414812) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460911) (lf 8412697182392592056374) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 134701985955848) (lf 14698602707) (lf 14698602707)) (node (lf 991297) (lf 891809487940616200) (lf 991297) (lf 991297))) (node (node (lf 117110136283269) (lf 9150593952646429409308) (lf 117110136283269) (lf 117110136283269)) (node (lf 532537) (lf 125352782102586) (lf 532537) (lf 532537)) (node (lf 136354476007638) (lf 1130512368456482842) (lf 136354476007638) (lf 136354476007638)) (node (lf 3473723) (lf 6789140486433576091660) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 94566456573996) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 1117009263874179144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 1130511270421233712) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 882790193923620890) (lf 3457387) (lf 3457387))) (node (node (lf 1333096279248781348) (lf 9150566944242804670516) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1679437) (lf 1035944470984310868) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 738667307118723080) (lf 974947) (lf 974947)) (node (lf 1026926274868150283) (lf 7969822193439333613606) (lf 1026926274868150283) (lf 1026926274868150283))))) (node (node (node (node (lf 1335435) (lf 1008923970718318603) (lf 8781478938181588418608) (lf 1335435)) (node (lf 24741897609229) (lf 1008906378532044854) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 8412724223781565628506) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 84664543035400) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 7822284264148849655836) (lf 1433759) (lf 1433759)) (node (lf 1387139475112755220) (lf 1026926274868150330) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1761367) (lf 1130488178260787212) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 936856480001851400) (lf 3326223) (lf 3326223))) (node (node (lf 3825475593) (lf 8412535047308448284716) (lf 3825475593) (lf 3825475593)) (node (lf 69823350956091) (lf 918839885556187200) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 1130494776941264932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195211) (lf 7231817312605183361044) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 136347495776328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 1130525564609478712) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 936849882931986464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 123153758814219) (lf 7674737348549831868472) (lf 13221601413)) (node (lf 1062944631225090188) (lf 954863182198407222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 114354578259976) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 1116978477548503068) (lf 14026940557) (lf 14026940557)) (node (lf 12416639155) (lf 1008918473160097850) (lf 12416639155) (lf 12416639155)) (node (lf 9076798002144061571270) (lf 1103500665357533196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 120407194837147) (lf 954857684640268332) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 8412697187890150195264) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 1130500274633703462) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 7674584206371291693076) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565637) (lf 98963160629300) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 981896877409255500) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545429098538) (lf 1130522266879852612) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1035922479140667403) (lf 7674611236765148987428) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1269899) (lf 136348771008632) (lf 7969930297422576746566) (lf 1269899)) (node (lf 16040468655) (lf 8412670160794827784246) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 136347898544234) (lf 14027432081) (lf 14027432081)) (node (lf 2056429) (lf 891803990382395400) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 8265105201110486532124) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 1008926169741606970) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 1103496267847827476) (lf 8120901717) (lf 8120901717)) (node (lf 3391797) (lf 7231817308207136849932) (lf 3391797) (lf 3391797))) (node (node (lf 10537353364) (lf 9150548925446248644652) (lf 10537353364) (lf 10537353364)) (node (lf 15235326147) (lf 1035933475868033088) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 1130504672948715562) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 7305793440084505690132) (lf 3391845) (lf 3391845))) (node (node (lf 126456052433063) (lf 954862084163272756) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385855918090) (lf 963886876946251860) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1130525565817438282) (lf 131407076245678) (lf 131407076245678)) (node (lf 116553870163979) (lf 6789167522324991524902) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 112711552835717) (lf 9150395794262824747036) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 8486511180285328752694) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 138001460477960) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 1071953475719790600) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 9150620974244193681436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 136347495776314) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 1130525562596212762) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 6789149493632830849036) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 7527091336166825705524) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1026938369496236104) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 1103496269726875696) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 7453232287984164061210) (lf 3309935) (lf 3309935))) (node (node (lf 1400875) (lf 1008905279691817012) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8412697199984778100822) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 909804095508938760) (lf 811059) (lf 811059)) (node (lf 1116998270033264704) (lf 7969849215037097885734) (lf 1116998270033264704) (lf 1116998270033264704)))))) (node (node (node (node (node (lf 286725) (lf 8456306699) (lf 7969885243834116915238) (lf 286725)) (node (lf 90067113590792198824411146) (lf 1026919679543509044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9150593984532266614870) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 747678904554258440) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 7896026204447548293148) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 9150620988537844842550) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 138002265882632) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 936849882931986440) (lf 3547567) (lf 3547567))) (node (node (lf 14429905055) (lf 6715425585324827770924) (lf 14429905055) (lf 14429905055)) (node (lf 136351858475188) (lf 981890277923422272) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610245066907) (lf 138000520839200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195205) (lf 6789194529629104635916) (lf 3195205) (lf 3195205))) (node (node (lf 4362346513) (lf 8412535051706494795828) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182341) (lf 119853881704520) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455)) (node (lf 3473779) (lf 7969849208440028119066) (lf 3473779) (lf 3473779)))) (node (node (node (lf 873787397950750852) (lf 1026940568519524363) (lf 7231979461982978293816) (lf 873787397950750852)) (node (lf 1351106279510409228) (lf 100064014319670) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 8486529214475047567450) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 855768595756695560) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 864776897476165660) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319140) (lf 112155286896698) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856315822150) (lf 1130496974353940492) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3277083) (lf 999907975236206600) (lf 3277083) (lf 3277083))) (node (node (lf 10330573028833030733832) (lf 94566456180780) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 96114251527134608856825886) (lf 8486457142587358347328) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 1130507971080994852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440973) (lf 828743699054985236) (lf 3440973) (lf 3440973))) (node (node (lf 8338730055520019054755) (lf 8486367063997741006900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117661570228418) (lf 8486457149184428113996) (lf 117661570228418) (lf 117661570228418)) (node (lf 135805726941351) (lf 1130512370872401982) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235967004) (lf 936857579513495584) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 319495) (lf 1117018061242564708) (lf 8191291218610912624696) (lf 319495)) (node (lf 4228259887) (lf 100062672257078) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1117015860944126048) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 828752495148040200) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 918820093004709916) (lf 3422773267) (lf 3422773267)) (node (lf 16577405111) (lf 963886874261880890) (lf 16577405111) (lf 16577405111)) (node (lf 5973401685) (lf 1103472078591655956) (lf 5973401685) (lf 5973401685)) (node (lf 3260715) (lf 7305577262904345001996) (lf 3260715) (lf 3260715))) (node (node (lf 981871590588432522) (lf 7822338316140471222316) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953567416) (lf 8412724209487914467392) (lf 12953567416) (lf 12953567416)) (node (lf 53332690018337) (lf 1130511269750145062) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 7453232284685629177876) (lf 3424599) (lf 3424599))) (node (node (lf 1026919682161262724) (lf 8043699249423435006004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460469257547055112) (lf 9150611993433217990732) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941709) (lf 1103496271203270726) (lf 1941709) (lf 1941709)) (node (lf 954862082686615563) (lf 7969786163542802956324) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 80999653353768227677749252) (lf 8412490002516081475612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8265105215404137693238) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 137999044263944) (lf 6107603027) (lf 6107603027)) (node (lf 8523604031) (lf 792726996127137800) (lf 8523604031) (lf 8523604031))) (node (node (lf 46732801187861) (lf 963856090620674076) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 119855223881786) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043093) (lf 1130493676758532122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3359031) (lf 828739301008474124) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 8412724198492798189612) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1035940071326974024) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 1130517867088445482) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 7969885233938512265236) (lf 3359079) (lf 3359079))) (node (node (lf 3825606695) (lf 963869283418030132) (lf 3825606695) (lf 3825606695)) (node (lf 120410416439491) (lf 8486511196778003169364) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958065) (lf 1130534362313244752) (lf 1958065) (lf 1958065)) (node (lf 126453166161978) (lf 7969786164642314584102) (lf 126453166161978) (lf 126453166161978))))) (node (node (node (node (lf 548899) (lf 112157300195339) (lf 7453340383171314171946) (lf 548899)) (node (lf 783720904639398026) (lf 1116991671688314932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 1026938371241181270) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 855765297221763080) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 864776894657544220) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1116992771602710582) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 138003205521416) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 882809985133166600) (lf 3293453) (lf 3293453))) (node (node (lf 14362787998) (lf 7896017206044386557996) (lf 14362787998) (lf 14362787998)) (node (lf 34638576050203) (lf 105560230395968) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331803290) (lf 138001863180320) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227975) (lf 7969849200743446724620) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 819754096684089396) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 123153758814280) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400238163494748198) (lf 1130512370469748792) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 909817289648668704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 119856096428122) (lf 7305793459875714990136) (lf 4630585349)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1035947768177016922) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 999883785980035080) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 954848888547246108) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296204436) (lf 123151745351738) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653084887) (lf 1103489670241091596) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178785) (lf 999913472794427400) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 8043645201829859950636) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 8043744292016778559552) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025162959) (lf 1130514568150859812) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178833) (lf 972858889278324756) (lf 3178833) (lf 3178833))) (node (node (lf 6778429477) (lf 918833285130944564) (lf 6778429477) (lf 6778429477)) (node (lf 1035945575865442498) (lf 8486466156383682871372) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16711999717) (lf 1130525565012131902) (lf 16711999717) (lf 16711999717)) (node (lf 810742494416699403) (lf 6789149506826970382372) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 598025) (lf 1117019160754192486) (lf 7969876249829001691198) (lf 598025)) (node (lf 7449468971) (lf 8043699250522946633782) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1035953267077333092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 936838887815544840) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 8043735265026314502172) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 1117009263874179130) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 1130500273425743892) (lf 5973401673) (lf 5973401673)) (node (lf 3440941) (lf 8191020978444014092300) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1008911878103760960) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1130517866820010022) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473755) (lf 6789194534027151147028) (lf 3473755) (lf 3473755))) (node (node (lf 6912663591) (lf 9150503893848021368884) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 1117004865827848268) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906480301) (lf 1103503967784779846) (lf 15906480301) (lf 15906480301)) (node (lf 1026919677798285323) (lf 7969822192339821985828) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 86321394720901) (lf 810733698726395932) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477613) (lf 9150548930943806783542) (lf 4362477613) (lf 4362477613)) (node (lf 14698586323) (lf 137999715434504) (lf 14698586323) (lf 14698586323)) (node (lf 1040481) (lf 999892582073188360) (lf 1040481) (lf 1040481))) (node (node (lf 99516339626117) (lf 9150566931048665137180) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 1117015860944044090) (lf 466997) (lf 466997)) (node (lf 123159866687700) (lf 1130504671874973722) (lf 123159866687700) (lf 123159866687700)) (node (lf 3359035) (lf 6125057699778824273932) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 1026915281496997932) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1008922871206674504) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542276) (lf 1130504673351368752) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359083) (lf 747682203089240090) (lf 3359083) (lf 3359083))) (node (node (lf 3288637449) (lf 8412697181293080428596) (lf 3288637449) (lf 3288637449)) (node (lf 981897982156300426) (lf 9150611997831264501844) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906513073) (lf 666609712007053320) (lf 15906513073) (lf 15906513073)) (node (lf 105557948629003) (lf 7305739406784581795878) (lf 105557948629003) (lf 105557948629003))))) (node (node (node (node (lf 1335429) (lf 1035944469373550603) (lf 7305739412282139934768) (lf 1335429)) (node (lf 1417261) (lf 954863182198292534) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1117010363385987158) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 936830091722391560) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 1116978477548388380) (lf 1302667) (lf 1302667)) (node (lf 1387139475112869908) (lf 963875879145439290) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9002984002601856041108) (lf 138004682096648) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 972881979022753800) (lf 3244303) (lf 3244303))) (node (node (lf 5972959253) (lf 9150395803058917769260) (lf 5972959253) (lf 5972959253)) (node (lf 1414162721943142426) (lf 8043699256020504772672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 138002668584992) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 6125012668180596998164) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 98964502691892) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 126450951569480) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 1103500668310323256) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 909820588183601184) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 1035951066443415563) (lf 8191237175415384080440) (lf 4630683653)) (node (lf 792728653582860428) (lf 864791191127326774) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 119855224012890) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 101158828113928) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 1026906483658915868) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 136347495497786) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038163) (lf 1130514566540247052) (lf 14967038163) (lf 14967038163)) (node (lf 3293473) (lf 666609712812425228) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897477251082) (lf 864785693569187884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 9150548936441364922432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973774) (lf 1130525563267301412) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375445) (lf 7231862348601457147924) (lf 3375445) (lf 3375445))) (node (node (lf 125906229436579) (lf 1008905279020531764) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 8412697194487219961932) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 1103496271069052996) (lf 61030076604459) (lf 61030076604459)) (node (lf 918828887084204043) (lf 8191102056431446442020) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 352267) (lf 8456585223) (lf 7674737355146901635140) (lf 352267)) (node (lf 11879702699) (lf 7896161326730020814902) (lf 11879702699) (lf 11879702699)) (node (lf 15101206735) (lf 1117019159479009382) (lf 15101206735) (lf 15101206735)) (node (lf 16711884985) (lf 792724797103849480) (lf 16711884985) (lf 16711884985))) (node (node (lf 1728659) (lf 9150539909450900865052) (lf 1728659) (lf 1728659)) (node (lf 1515577) (lf 117654858416186) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 1130511268542185492) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 6272586616372495335436) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 954857687458938924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 1026926276613275712) (lf 13356277955) (lf 13356277955)) (node (lf 15101264080) (lf 1130534359494672422) (lf 15101264080) (lf 15101264080)) (node (lf 3318163) (lf 7969822183543728963604) (lf 3318163) (lf 3318163))) (node (node (lf 100067236438178) (lf 8265096207105371308084) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829979607107) (lf 8265105231896812109908) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 1130517869235929162) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 1116991672963498036) (lf 7969930278730879074340) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 112711552868493) (lf 8043591149838238384156) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 9150566945342316298294) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 138000520839176) (lf 14430134467) (lf 14430134467)) (node (lf 794689) (lf 909823886718533640) (lf 794689) (lf 794689))) (node (node (lf 810733704834072708) (lf 1008892086894460956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705081) (lf 126450951569466) (lf 8120705081) (lf 8120705081)) (node (lf 136354476007636) (lf 1130514567479771162) (lf 136354476007636) (lf 136354476007636)) (node (lf 3506491) (lf 7305649320498383061004) (lf 3506491) (lf 3506491))) (node (node (lf 14966579355) (lf 1116987274044571692) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 116556688949320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848296484) (lf 1103490772168654896) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506539) (lf 891797393312579610) (lf 3506539) (lf 3506539))) (node (node (lf 1333096278577676296) (lf 981883683269722164) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535388921925) (lf 1117009263874359380) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 792710503452475400) (lf 974931) (lf 974931)) (node (lf 1026926277485690944) (lf 8191183122324250886182) (lf 1026926277485690944) (lf 1026926277485690944))))) (node (node (node (node (lf 1597579) (lf 1035945568885194763) (lf 7969849220534656024624) (lf 1597579)) (node (lf 26941055082509) (lf 1026920777309962294) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 738675003700232200) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 7896071240443822080028) (lf 1695903) (lf 1695903)) (node (lf 101716973740197) (lf 1035933474257109050) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470535) (lf 137998104789004) (lf 52232641470535) (lf 52232641470535)) (node (lf 3408153) (lf 972885277557686280) (lf 3408153) (lf 3408153))) (node (node (lf 5972959241) (lf 819749698637578284) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956087) (lf 7896161332227578953792) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1130496975964553252) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260747) (lf 7305604288900155785236) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 7896071253637961613364) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 8456585288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781927) (lf 1103512762938409016) (lf 16577781927) (lf 16577781927)) (node (lf 3408255) (lf 972881979022753824) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 123154631475296) (lf 7969885253729721565240) (lf 11074183301)) (node (lf 1062946280693858444) (lf 963870381587365942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1026943868799320160) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 118753161641992) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 85770363273244) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 1035940071326974010) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130525561656688652) (lf 1777753) (lf 1777753)) (node (lf 3408169) (lf 6493920523659648335884) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 963864884029227052) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592305) (lf 8486484164185122619456) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926440472734) (lf 1103483074916057126) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 7969732111551181389844) (lf 3490133) (lf 3490133))) (node (node (lf 125906229436549) (lf 1116991671688036404) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 8412724216084984234060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545428901930) (lf 1130525565414785092) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94565113888779) (lf 8191120070829955956772) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1400971) (lf 6641602571436743295004) (lf 8191291226307494019142) (lf 1400971)) (node (lf 11745452199) (lf 8486457137089800208438) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 134699569741832) (lf 15101206673) (lf 15101206673)) (node (lf 2007277) (lf 909818389160312840) (lf 2007277) (lf 2007277))) (node (node (lf 3556941843) (lf 8412679153700431380508) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 1026940568519524410) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288969) (lf 1130517865612050452) (lf 6510288969) (lf 6510288969)) (node (lf 3424565) (lf 7305604284502109274124) (lf 3424565) (lf 3424565))) (node (node (lf 10537353356) (lf 963864886713696300) (lf 10537353356) (lf 10537353356)) (node (lf 13624729795) (lf 1116998268758081600) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7453367392674450538516) (lf 3424613) (lf 3424613))) (node (node (lf 1035927981531652258) (lf 9150539922645040398388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 8412697198885266473044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958125) (lf 1130534361910591562) (lf 1958125) (lf 1958125)) (node (lf 117653516009483) (lf 6789194543922755797030) (lf 117653516009483) (lf 117653516009483)))) (node (node (node (lf 112711552966797) (lf 810733703289798684) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 1008906379203444790) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 134703328296968) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 855785088431357960) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957683957892) (lf 1035913684658733084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 8456585274) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1130534358689366042) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309887) (lf 7453232280287582666764) (lf 3309887) (lf 3309887))) (node (node (lf 4362346525) (lf 7822239241346715402292) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 1035945568885194824) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676933) (lf 1130517867491098672) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 6494019610548032061466) (lf 3482023) (lf 3482023))) (node (node (lf 25841543503907) (lf 9150593965840568942644) (lf 25841543503907) (lf 25841543503907)) (node (lf 1495239061920104516) (lf 9150566962934502342742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 936825693675814920) (lf 679987) (lf 679987)) (node (lf 105561572507659) (lf 7305793449980110340134) (lf 105561572507659) (lf 105561572507659)))))) (node (node (node (node (node (lf 548869) (lf 981896874993221643) (lf 7969930279830390702118) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1035926877456089140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 1008923972731666518) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 765693303332175880) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 8264961085922410414108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170915) (lf 1035927978309894198) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 134704133701640) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 972878680487821320) (lf 3178765) (lf 3178765))) (node (node (lf 12215107730) (lf 7084360466799689891884) (lf 12215107730) (lf 12215107730)) (node (lf 136352328261814) (lf 1008911876090298432) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 134702522892320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342661) (lf 7231916387398939181068) (lf 3342661) (lf 3342661))) (node (node (lf 6509830161) (lf 8486322028001467220020) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276964839618) (lf 1117012562409111624) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 61029808136231) (lf 1103486374658949176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 747687700647411744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 1035947767908483083) (lf 7305766438277950718008) (lf 872488965)) (node (lf 97318390292645) (lf 864791188845625398) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1026940568922259546) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 891797393312530440) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 9150449837458353291292) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319124) (lf 116553870278714) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610110882003) (lf 1130500272888872972) (lf 122610110882003) (lf 122610110882003)) (node (lf 3375389) (lf 936859778536783880) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 864785691287486508) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 954868681233039424) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195735) (lf 1103489671851704356) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457357) (lf 855765297221861396) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 864790091615698996) (lf 1351717) (lf 1351717)) (node (lf 126457663250626) (lf 9150539935839179931724) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191)) (node (lf 1116978477548142599) (lf 972886377069330464) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 581639) (lf 125352782102539) (lf 8191327247407931654200) (lf 581639)) (node (lf 7449485359) (lf 1116992771199664182) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 123153758896224) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 882795691481792520) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 9150503880653881835548) (lf 5570256915) (lf 5570256915)) (node (lf 12819292339) (lf 981901273039798330) (lf 12819292339) (lf 12819292339)) (node (lf 53332287348809) (lf 1130493676355878932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 7896125292435443646508) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 8486511185782886891584) (lf 12953567408) (lf 12953567408)) (node (lf 6510338129) (lf 1130512369261789222) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 7674593213570546450452) (lf 3359067) (lf 3359067))) (node (node (lf 8412526040113556504708) (lf 8265060178308352278580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095304) (lf 1026932873683042380) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941677) (lf 1130517868967493702) (lf 1941677) (lf 1941677)) (node (lf 963869282075574283) (lf 7231952429390097743908) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 81000833945388945089052676) (lf 9150359765465805717532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 8412679167994082541622) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 16441933832) (lf 5704933395) (lf 5704933395)) (node (lf 69826438225983) (lf 828755793682972680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516339626131) (lf 8265123215508996046876) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 1026943867054456890) (lf 4362543157) (lf 4362543157)) (node (lf 136904298930391) (lf 1130494776270176282) (lf 136904298930391) (lf 136904298930391)) (node (lf 3408183) (lf 855760899175350284) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1117004865827602504) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1130522265135022122) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 7674755343157132083220) (lf 3408231) (lf 3408231))) (node (node (lf 3288653833) (lf 9150548929844295155764) (lf 3288653833) (lf 3288653833)) (node (lf 981897982156300482) (lf 9150593983432754987092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040730801) (lf 1130525566756962392) (lf 16040730801) (lf 16040730801)) (node (lf 9329000506) (lf 8781442903887011250214) (lf 9329000506) (lf 9329000506))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117004867103031372) (lf 7674755355251759988778) (lf 77978150488493595035746308)) (node (lf 95669055742090) (lf 98964503085108) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 1035945569153761366) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 882786895388639240) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 85766739279900) (lf 1302673) (lf 1302673)) (node (lf 819754100241744018) (lf 105557948629050) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 119311307415701) (lf 134705073340424) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 891817184522125320) (lf 3326221) (lf 3326221))) (node (node (lf 117659959279762) (lf 8043591158634331406380) (lf 117659959279762) (lf 117659959279762)) (node (lf 32439015923739) (lf 1116998268757803072) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 134703462531104) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293511) (lf 7305793435686459179020) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 963869282075623476) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1035953265466703944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911075) (lf 1130514569493037112) (lf 16040911075) (lf 16040911075)) (node (lf 3473785) (lf 792724797103849504) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 1117012563684425818) (lf 7453367412465659838520) (lf 1409392645)) (node (lf 130304007577765) (lf 8265006136212335362102) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 9150621008329054142554) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 90162369658888) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 963856087936204828) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 125351037042746) (lf 1499191) (lf 1499191)) (node (lf 14967054551) (lf 1130511268005314572) (lf 14967054551) (lf 14967054551)) (node (lf 3211553) (lf 1071971067906097160) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 8265006130714777223212) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550638) (lf 8265105220901695832128) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 1103496268921569316) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211601) (lf 6125057704176870785044) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 954862082686779444) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 9150548943038434689100) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 1130534361105285182) (lf 2040039) (lf 2040039)) (node (lf 94561892663307) (lf 7305658340891777351716) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 1138699) (lf 126452293746699) (lf 7969885257028256448574) (lf 1138699)) (node (lf 4228243495) (lf 8412634131997808754742) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1117018059967381604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264353848) (lf 972867685371379720) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 14161191059) (lf 14161191059)) (node (lf 16577454263) (lf 116556688949306) (lf 16577454263) (lf 16577454263)) (node (lf 8120901719) (lf 1103483073708097556) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 8781316788803793485836) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 918828890439909420) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8486529200181396406336) (lf 4765294659) (lf 4765294659)) (node (lf 15101313240) (lf 1103500667102363686) (lf 15101313240) (lf 15101313240)) (node (lf 3490139) (lf 7010591491709087449108) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 918833288486420532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 112158642618444) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1130525565549002822) (lf 1957999) (lf 1957999)) (node (lf 1026919680415924276) (lf 7969876235535350530084) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 112709673787525) (lf 7084360458003596869660) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 963870384271835190) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 137999849668616) (lf 14295916739) (lf 14295916739)) (node (lf 1040449) (lf 828759092217905160) (lf 1040449) (lf 1040449))) (node (node (lf 117108525670533) (lf 981870489130188828) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639541) (lf 123153758814266) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867454570708) (lf 1130507970409906202) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391803) (lf 6272631652368769122316) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 9150620983040286703660) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 1035944469373550664) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848542244) (lf 1130507971886301232) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391851) (lf 828746997589868570) (lf 3391851) (lf 3391851))) (node (node (lf 3825508361) (lf 8486484157588052852788) (lf 3825508361) (lf 3825508361)) (node (lf 981896882577490058) (lf 1026937271729553492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1712305) (lf 693631310173929480) (lf 1712305) (lf 1712305)) (node (lf 981890281211904064) (lf 7453313359374526644262) (lf 981890281211904064) (lf 981890281211904064))))) (node (node (node (node (lf 1597573) (lf 116556688949259) (lf 7453313364872084783152) (lf 1597573)) (node (lf 26941055131685) (lf 963870381587251254) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027648652) (lf 117656200757334) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056371) (lf 972858889278226440) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 85770363158556) (lf 1433739) (lf 1433739)) (node (lf 11363446580124630417428) (lf 981890277923356730) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098995421161226388) (lf 1103463281961631756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260687) (lf 891820483057057800) (lf 3260687) (lf 3260687))) (node (node (lf 3825377289) (lf 810742499382820908) (lf 3825377289) (lf 3825377289)) (node (lf 1564735) (lf 8412634137495366893632) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 138003608223776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490121) (lf 6789095454835348815892) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 864790089333997620) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 1117019159478976584) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911047) (lf 1130522266074546232) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 855785088431357984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 1117015860944044043) (lf 8781532985775163473976) (lf 10000375941)) (node (lf 1062946280693907620) (lf 9150449851752004452406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 1117012562812010586) (lf 13893198023) (lf 13893198023)) (node (lf 8523800631) (lf 107756703186952) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1035913683047874588) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544570728498) (lf 8456306746) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14430134471) (lf 1103496267310956556) (lf 14430134471) (lf 14430134471)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 9150449846254446313516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 963875881829974080) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 1130534359360454692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391829) (lf 7305649324896429572116) (lf 3391829) (lf 3391829))) (node (node (lf 99517413499013) (lf 1026919677798449204) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 8486484170782192386124) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 1130517868833275972) (lf 58830516477995) (lf 58830516477995)) (node (lf 1008900880973791243) (lf 6789167521225479897124) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 614411) (lf 8456585227) (lf 7969885260326791331908) (lf 614411)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 15101206733) (lf 126452293779558) (lf 15101206733) (lf 15101206733)) (node (lf 1121531563521802424) (lf 828753594659684360) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 954848891365916700) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 1117010363385823290) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426865737) (lf 1130512368053829652) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 6789095450437302304780) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 8412679162496524402732) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1035933474525855808) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 8191183112428646236180) (lf 3514795) (lf 3514795))) (node (node (lf 126455515504802) (lf 8412670159695316156468) (lf 126455515504802) (lf 126455515504802)) (node (lf 99739700883462732043010058) (lf 8486466160781729382484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 1103500669518282826) (lf 16040911055) (lf 16040911055)) (node (lf 98964502642699) (lf 8191327236412815376420) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 95118293049477) (lf 8412526031313100505116) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 981884782781349942) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 134702522892296) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 936845484885409800) (lf 3187075) (lf 3187075))) (node (node (lf 954848892909928580) (lf 9150611967044938924060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991289) (lf 1117019159478976570) (lf 991289) (lf 991289)) (node (lf 1794139) (lf 1130517866014703642) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 7453223273088327909388) (lf 3522875) (lf 3522875))) (node (node (lf 1564831) (lf 7084369478396991160372) (lf 1564831) (lf 1564831)) (node (lf 97926681115941660810297348) (lf 981902372551442504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789637) (lf 1130512369932877872) (lf 15369789637) (lf 15369789637)) (node (lf 3539307) (lf 6272631660065350516762) (lf 3539307) (lf 3539307))) (node (node (lf 1333096279248781320) (lf 8412724202890844700724) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 44535388921869) (lf 116556689129556) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 882782497342062600) (lf 974899) (lf 974899)) (node (lf 1035933474257109003) (lf 8781478932684030279718) (lf 1035933474257109003) (lf 1035933474257109003))))) (node (node (node (node (lf 1335443) (lf 117656200593419) (lf 7674728336952530599984) (lf 1335443)) (node (lf 1351106279510458404) (lf 1035927976698921014) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1008926170412744794) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 747682203089190920) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695919) (lf 8043645193033766928412) (lf 1695919) (lf 1695919)) (node (lf 101716973740181) (lf 105560230330426) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317907527) (lf 1103472078054785036) (lf 65427317907527) (lf 65427317907527)) (node (lf 3490073) (lf 909835981346619400) (lf 3490073) (lf 3490073))) (node (node (lf 5973155873) (lf 864785690750566444) (lf 5973155873) (lf 5973155873)) (node (lf 69823216705591) (lf 8043735284817523802176) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 1130500274499485732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342667) (lf 7674539170375017906196) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 8043645206227906461748) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 136347898544200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1130534360702631992) (lf 15503777959) (lf 15503777959)) (node (lf 864776894657298443) (lf 891820483057057824) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221666949) (lf 1035953265466703883) (lf 8191246182614638837816) (lf 13221666949)) (node (lf 1433647) (lf 981884780365283382) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1035951066711900256) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 747687700647411720) (lf 16712130791) (lf 16712130791))) (node (node (lf 114361021636748) (lf 7822338307344378200092) (lf 114361021636748) (lf 114361021636748)) (node (lf 12819308727) (lf 112157300195386) (lf 12819308727) (lf 12819308727)) (node (lf 53332287348821) (lf 1130534357749841932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457321) (lf 6789068428839538032652) (lf 3457321) (lf 3457321))) (node (node (lf 711654513434574986) (lf 1026915279751938092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592289) (lf 981890278997311552) (lf 4362592289) (lf 4362592289)) (node (lf 1004422578034032798) (lf 1130504672680280102) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539285) (lf 8191093040436098662420) (lf 3539285) (lf 3539285))) (node (node (lf 810742502000967812) (lf 98964502806580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 9150593979034708475980) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 1130534361507938372) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1116987274916986924) (lf 6789194542823244169252) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1663115) (lf 7527046286976412385308) (lf 8191327255104513048646) (lf 1663115)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 137998104625160) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16779215084) (lf 936839987327189000) (lf 16779215084) (lf 16779215084))) (node (node (lf 3557007381) (lf 8486466129995403804700) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 1035947767908483130) (lf 4362543159) (lf 4362543159)) (node (lf 8120967257) (lf 1130525562193559572) (lf 8120967257) (lf 8120967257)) (node (lf 3473717) (lf 8781343810401557757964) (lf 3473717) (lf 3473717))) (node (node (lf 86321998758028) (lf 8486484153190006341676) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 105561572851776) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 1130511270018580522) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 7674728321559367811092) (lf 3457381) (lf 3457381))) (node (node (lf 3288653861) (lf 954862085505450036) (lf 3288653861) (lf 3288653861)) (node (lf 113813212455107) (lf 9150566961834990714964) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040960209) (lf 1103500669920936016) (lf 16040960209) (lf 16040960209)) (node (lf 119852807700491) (lf 7231916401692590342182) (lf 119852807700491) (lf 119852807700491)))) (node (node (node (lf 6346382602072256233604) (lf 819740897981153308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1008906380545622070) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 138001863180296) (lf 48933972369477) (lf 48933972369477)) (node (lf 3318163) (lf 882806686598234120) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248516) (lf 1116978477548781596) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 136347898544186) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275482) (lf 137999715434528) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 6789167508031340363788) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 7896026217641687826484) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 1117010363385823304) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1103500667773452336) (lf 15906676901) (lf 15906676901)) (node (lf 3359091) (lf 7231952423892539605018) (lf 3359091) (lf 3359091))) (node (node (lf 32438747504683) (lf 1008905281033994292) (lf 32438747504683) (lf 32438747504683)) (node (lf 12248998395249496195084) (lf 981902374967394390) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1666396739890462770) (lf 693635708220506120) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119852807815179) (lf 7674728331454972461094) (lf 119852807815179) (lf 119852807815179)))))) (node (node (node (node (node (lf 286739) (lf 1026932871938015243) (lf 6789194546121779052586) (lf 286739)) (node (lf 90068884532267570048622602) (lf 9150620987438333214772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 8486529212276024311894) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 792714901499052040) (lf 2007219) (lf 2007219))) (node (node (lf 647185) (lf 819740901202378780) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 1116992771199942710) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 138002668584968) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 999900278654697480) (lf 3195149) (lf 3195149))) (node (node (lf 14362591378) (lf 810742495758942252) (lf 14362591378) (lf 14362591378)) (node (lf 136352328261812) (lf 1026926274868215872) (lf 136352328261812) (lf 136352328261812)) (node (lf 1126021967331868874) (lf 138001057775648) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162439) (lf 7305703363693911605260) (lf 3162439) (lf 3162439))) (node (node (lf 6510092321) (lf 819754095341912116) (lf 6510092321) (lf 6510092321)) (node (lf 954875284410613892) (lf 119855223881800) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219142) (lf 1130507972423172152) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 765702099425329184) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 1035947770391609434) (lf 7674701319752812838968) (lf 1409359877)) (node (lf 97318390292621) (lf 7822284278442500816950) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 909811792090447880) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 864776898818342940) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 117653516124218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384979) (lf 1103483073171226636) (lf 14564384979) (lf 14564384979)) (node (lf 3440925) (lf 999910174259494920) (lf 3440925) (lf 3440925))) (node (node (lf 50029859676187) (lf 7527136367765052981292) (lf 50029859676187) (lf 50029859676187)) (node (lf 96114251522628260181950494) (lf 9150539929242110165056) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 1103490771363348516) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490125) (lf 882786895388737556) (lf 3490125) (lf 3490125))) (node (node (lf 3557138469) (lf 9150449850652492824628) (lf 3557138469) (lf 3557138469)) (node (lf 126458200121538) (lf 954875279644983372) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870067985174806694) (lf 1130517868430622782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1116978478823964700) (lf 972891874627551264) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4899020805) (lf 126450951569419) (lf 8781650079365475319864) (lf 4899020805)) (node (lf 3154468903) (lf 100064014434358) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 1117015861346893920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 891802890870751240) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220755) (lf 918820094346887196) (lf 1220755) (lf 1220755)) (node (lf 12282388647) (lf 1008922871206674490) (lf 12282388647) (lf 12282388647)) (node (lf 6510288983) (lf 1130494775867523092) (lf 6510288983) (lf 6510288983)) (node (lf 3326251) (lf 7674512144379207122956) (lf 3326251) (lf 3326251))) (node (node (lf 18143888236565) (lf 8412634126500250615852) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 1008911876761583680) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 1130514568285077542) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391835) (lf 8191102047635353419796) (lf 3391835) (lf 3391835))) (node (node (lf 1026919682631049348) (lf 8486421107193269551156) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101460473106039078920) (lf 9150621000632472748108) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906676941) (lf 1103500669249847366) (lf 15906676941) (lf 15906676941)) (node (lf 981883680853491723) (lf 7305739405685070168100) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 81000834017446539126980612) (lf 774704906270769180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 8486466144289054965814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 16844587016) (lf 6107619411) (lf 6107619411)) (node (lf 14093884494345342271550) (lf 909820588183601160) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 117108525670547) (lf 8412697168098940895260) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 1035951066443415610) (lf 4362543157) (lf 4362543157)) (node (lf 136904298930389) (lf 1130496975293464602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424567) (lf 882782497342226444) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 1008900882987483180) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 112158642372680) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 1130525563669954602) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 7969930269934786052116) (lf 3424615) (lf 3424615))) (node (node (lf 3825524745) (lf 963869284760207412) (lf 3825524745) (lf 3825524745)) (node (lf 8043708269824413548682) (lf 1008922873220038740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941713) (lf 1130534362850115672) (lf 1941713) (lf 1941713)) (node (lf 136347495383051) (lf 7010591501604692099110) (lf 136347495383051) (lf 136347495383051))))) (node (node (node (node (lf 1138821) (lf 981901273039798283) (lf 8191264189316566958122) (lf 1138821)) (node (lf 94569476931722) (lf 1116991672091082804) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027697860) (lf 9150621006130030886998) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 891794094777597960) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1008892084880883740) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 918839882200645690) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 138003608223752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162383) (lf 909831583300042760) (lf 3162383) (lf 3162383))) (node (node (lf 2214764553) (lf 8264952087519248678956) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629418) (lf 105561572573248) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 138001997414432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342663) (lf 8781559983183671934988) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 1008905279020417076) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 1117018059967332424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007367) (lf 1103496270263746616) (lf 15504007367) (lf 15504007367)) (node (lf 3506553) (lf 828753594659684384) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 119856096591962) (lf 7674728341350577111096) (lf 2483134469)) (node (lf 130304007577741) (lf 8412580088802280210486) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1035947769519194202) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 91262015504392) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 981870486714122268) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 126450682888250) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 1103490769752735756) (lf 14564384967) (lf 14564384967)) (node (lf 3244321) (lf 999917870841004040) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 8412580083304722071596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 8412679173491640680512) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245099727) (lf 1130517866685792292) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244369) (lf 6493992585651732906004) (lf 3244369) (lf 3244369))) (node (node (lf 99517413499043) (lf 963869282075738164) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 963882478899740748) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040037) (lf 1103490773510832196) (lf 2040037) (lf 2040037)) (node (lf 94567328596012) (lf 7674593222366639472676) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 106507) (lf 136347495776267) (lf 7969930293024530235454) (lf 106507)) (node (lf 7449468967) (lf 9150503894947532996662) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 125352782151780) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130777) (lf 999889283538255880) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269907) (lf 8486457122796149047324) (lf 1269907) (lf 1269907)) (node (lf 16577388711) (lf 981902372551442490) (lf 16577388711) (lf 16577388711)) (node (lf 53332287332425) (lf 1130504671472320532) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506477) (lf 6051225687487578062860) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635348) (lf 8265096202707324796972) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1026926275271098432) (lf 5033730115) (lf 5033730115)) (node (lf 15101313232) (lf 1130522264866586662) (lf 15101313232) (lf 15101313232)) (node (lf 3539291) (lf 7231952420594004721684) (lf 3539291) (lf 3539291))) (node (node (lf 127005875298467) (lf 7896161325630509187124) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 1117004866230616140) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 1103512763877933126) (lf 69826438324327) (lf 69826438324327)) (node (lf 98963160465419) (lf 7674737337554715590692) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 95118293082253) (lf 810733699665920028) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702701) (lf 8265123229802647207990) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 138000118136840) (lf 14295916691) (lf 14295916691)) (node (lf 991329) (lf 882802288551657480) (lf 991329) (lf 991329))) (node (node (lf 117110136348821) (lf 8486511165991677591580) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 1117018059967332410) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 1130511268944838682) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440955) (lf 6493992581253686394892) (lf 3440955) (lf 3440955))) (node (node (lf 1302683) (lf 1116987273641803820) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 116555346772040) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441003) (lf 855768595756744730) (lf 3441003) (lf 3441003))) (node (node (lf 3825606665) (lf 981883681927544884) (lf 3825606665) (lf 3825606665)) (node (lf 981897982089117834) (lf 9150621005030519259220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130857723101360) (lf 76967961526280) (lf 130857723101360) (lf 130857723101360)) (node (lf 1008911876090232843) (lf 7674674288259443916838) (lf 1008911876090232843) (lf 1008911876090232843))))) (node (node (node (node (lf 1204363) (lf 981902372551442443) (lf 7969822198936891752496) (lf 1204363)) (node (lf 26941055131661) (lf 981884780365168694) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1117010363788755030) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 999880487445102600) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 864776895194464284) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 1008911876090232890) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070629994644) (lf 1130484879725854732) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293455) (lf 909834881834975240) (lf 3293455) (lf 3293455))) (node (node (lf 5972860937) (lf 7896026213243641315372) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 138004682096672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162443) (lf 7010456383720266088468) (lf 3162443) (lf 3162443))) (node (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 126452293746760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 1103503966845255736) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 891813885987192864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 1117015862219309152) (lf 7453376419664914595896) (lf 11074117765)) (node (lf 1062946280693907596) (lf 864791192469504054) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 8486529217773582450784) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 108856349032456) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 85769021095964) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 954875276826345530) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967038151) (lf 1130517865075179532) (lf 14967038151) (lf 14967038151)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))) (node (node (lf 87421711769747) (lf 864785694911365164) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 8265123235300205346880) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 1130496976098770982) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424597) (lf 7453223277486374420500) (lf 3424597) (lf 3424597))) (node (node (lf 125906229502117) (lf 1035926877187407924) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 9150566957436944203852) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 1103500669115629636) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1026915279751708683) (lf 7453250307880231714852) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1155211) (lf 136347898544139) (lf 7969930296323065118788) (lf 1155211)) (node (lf 12819243183) (lf 8265096208204882935862) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 1117019159881777254) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 882796790993436680) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 8043744272225569259548) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 117656200593466) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1130514567077117972) (lf 5973385289) (lf 5973385289)) (node (lf 3375413) (lf 7010456379322219577356) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 8486466138791496826924) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161584323) (lf 9150620994035402981440) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1103483075184492586) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 7969849205141493235732) (lf 3375461) (lf 3375461))) (node (node (lf 126456052375714) (lf 8486457135990288580660) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 1130522267282505802) (lf 16040911023) (lf 16040911023)) (node (lf 100059450884107) (lf 6494019617145101828134) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 112710479093893) (lf 8486313007608072929308) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 138001057775624) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 972874282441244680) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248530) (lf 1026906485403975708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 126452293746746) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 1130522264061280282) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 8781388846397831544844) (lf 3211583) (lf 3211583))) (node (node (lf 1826975) (lf 819754093060210740) (lf 1826975) (lf 1826975)) (node (lf 117111747289283) (lf 1008923970718318664) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 1130514568956166192) (lf 15369789605) (lf 15369789605)) (node (lf 3285391) (lf 6789149501329412243482) (lf 3285391) (lf 3285391))) (node (node (lf 1333096279248764936) (lf 8486511179185817124916) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 42336231399437) (lf 1117009264277127252) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 891789696731021320) (lf 811091) (lf 811091)) (node (lf 1116998268757737483) (lf 7231979452087373643814) (lf 1116998268757737483) (lf 1116998268757737483))))) (node (node (node (node (lf 1597587) (lf 1008926169741606923) (lf 7674737344151785357360) (lf 1597587)) (node (lf 1351106279510458380) (lf 100062672142390) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 765696601867108360) (lf 2040053) (lf 2040053))) (node (node (lf 927837191354318986) (lf 8265006121918684200988) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 99517816152213) (lf 1116998268757737530) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130493675819008012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522841) (lf 936857579513495560) (lf 3522841) (lf 3522841))) (node (node (lf 5973155849) (lf 94565114003500) (lf 5973155849) (lf 5973155849)) (node (lf 69823216705583) (lf 8265096213702441074752) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 1103483074781839396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375437) (lf 738671705165398036) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8043735291414593568844) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 1130511271360757822) (lf 131407143526599) (lf 131407143526599)) (node (lf 918820090991050759) (lf 936856480001851424) (lf 918820090991050759) (lf 918820090991050759)))) (node (node (node (lf 13221798021) (lf 125351439925259) (lf 7674755362948341383224) (lf 13221798021)) (node (lf 3288719403) (lf 1026920777310076982) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 765702099425329160) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 7896125283639350624284) (lf 1204243) (lf 1204243)) (node (lf 12416639143) (lf 1117004865827602490) (lf 12416639143) (lf 12416639143)) (node (lf 48934106603593) (lf 1130488178797658132) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522857) (lf 7010429357724455305228) (lf 3522857) (lf 3522857))) (node (node (lf 981871590655615114) (lf 1116987273641525292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 9150566950839874437184) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 6494001592850987663380) (lf 3359063) (lf 3359063))) (node (node (lf 1026919682631049378) (lf 7822338320538517733428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 1008918475173527628) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164155175485482) (lf 1103492972668338246) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 94566456066059) (lf 7305703376888051138596) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 1155085) (lf 7822194192156302082076) (lf 8191327260602071187536) (lf 1155085)) (node (lf 16040452267) (lf 954863185017077814) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 134700106678280) (lf 1728595) (lf 1728595)) (node (lf 8523735135) (lf 972868784883023880) (lf 8523735135) (lf 8523735135))) (node (node (lf 5704491029) (lf 963856089278496796) (lf 5704491029) (lf 5704491029)) (node (lf 466999) (lf 119853881704506) (lf 466999) (lf 466999)) (node (lf 8120901705) (lf 1130534358286712852) (lf 8120901705) (lf 8120901705)) (node (lf 3506485) (lf 738667307118886924) (lf 3506485) (lf 3506485))) (node (node (lf 10537304204) (lf 9150566939844758159404) (lf 10537304204) (lf 10537304204)) (node (lf 15235342531) (lf 1116998269160849472) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 7969876226739257507860) (lf 3506533) (lf 3506533))) (node (node (lf 3825524773) (lf 8043744285419708792884) (lf 3825524773) (lf 3825524773)) (node (lf 120410416455883) (lf 981901275455766612) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960177) (lf 1130522267685158992) (lf 16040960177) (lf 16040960177)) (node (lf 119856096297018) (lf 7305703377987562766374) (lf 119856096297018) (lf 119856096297018)))) (node (node (node (lf 7526974222789667537028) (lf 7084369465202851627036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 134703462531080) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 891813885987192840) (lf 3350935) (lf 3350935))) (node (node (lf 12282224787) (lf 85770363551772) (lf 12282224787) (lf 12282224787)) (node (lf 105565532897460) (lf 954868679756546112) (lf 105565532897460) (lf 105565532897460)) (node (lf 1558297154224209946) (lf 137999849668640) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 7231889365801174908940) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 8043600170231632674868) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 117656200593480) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1130522265537675312) (lf 15369543845) (lf 15369543845)) (node (lf 3391859) (lf 7305739400187512029210) (lf 3391859) (lf 3391859))) (node (node (lf 58827831877675) (lf 1026919678201331764) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104460) (lf 8412724221582542372950) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 81366008102920) (lf 2023669) (lf 2023669)) (node (lf 126450682888203) (lf 7969876236634862157862) (lf 126450682888203) (lf 126450682888203)))))))
set_option maxRecDepth 524288 in
private def p37662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f418b831d16b946f654483191465287e18d8a1ea37719648dcc4550bdd46de13f8290a36b36942128daca35f01648d751b38cd2282a8d8c171066946be107820d003a026486f51ad8cde31128d5c67118b143ee0b790faa3530a0418e8310a34f339c2d98cf2a32f09a489a919703c607bc636519784d244d48cb8d3d03ca31da8d2d07718c5468e11f82411a6d465e1349197009a4686132910ea30f109c2119186a33f0324886519d811a024c87a4cc19982467464b8147193146760a68149197d33066608ce10296326a8cdc8670cd221928cbd197002244028cbd197220305d4880513fa27e17628cbc175232d466615081bca32f00743d08265066a0cc417b81bd2319461613f9184a32b0584680816321f6339a3d0c2690f41445e1028089222e1b028c5c671126d45de8c5917719451e8688587a10099464e32b8d61212a357a8c8c65707d645fc1f8802500c9463e0c78585039946360ee81e518d5462e10d82171a351e860ba82bd066a025404e825d0f42340408280c71992043c63747a1a1f61e8467090fb020a031c8a6ccbf198f043c63147a1a1f6195c082810b003e031c1f78159198e1e840f28c60998f079463347a18cae051c08781131906322c2d984ad20ee23a233ac65719064254640404da216091489a918b009a05d415e832d066a0cdc04a809d04ba34dc08290fb19ca33fc0b191890cae007c06383ef198e05646a381470b661e84474808909ee1a3c6a886750a721aac29f8188809b0134028805319ca34dc0b8914ca31702b463651898cae109421491879a8e42546a251858522432418846eb8f321baa8c1c355082944de05680a7226e441462e518181360cd28bfc65700ba42541f58cb1080a37128bec0b1015a319a8bdcb5b22f319a45ae5177842a327a8bacd470b0a37028b9c7950d0d45c66a59105194145be32b8ce519e6161484a8cf0a2db37148b38de0a20f15b42fe91070ead197e32f8c32a2d700dc03e46b58d6a45a63ca86c0a27744ec35b5167887645428b2c1630292458e044806522c31a3c3c98684a2bf00e40405105885a4412387c4250852370234cc70f0cff022433f86988cf719ec8aec6930111456e04483990d2645663c2870aa2af010c0228d44a2ab062c10851538b0a0d441ce510580ae195c88251518cae45228a7c5850731453686f825d229700741085149896e14f28a3c657084a10a48a2cd77212a35d28a1c5b306a213dc1ed50fb80b243ea8a0d0951b991b5636a841f190d44fe20b867ca27b0174216809ea2771e1434946d5848a44dc33ec0890d2e09b433e86d4a27301440298ce6a26f02d40568c86a26b09840ba8331066a0aec1a4513384c20aec0e946a38eee1a8a898c2c9066944be164912ea1c70234871512f84c244b60ba8334a25706ac5ff5129867e449e15d832ca24b1e5435051238cb2448611b823b00b6097488fc1930421447633a872b089141f61f88657212a10242028dd11b7a378c022841b069a0eb488d8de9086e14e429e853f093241f288dc41b008a05ac044868f0d2619d433d872b0e16111c2898396a2331a8488bc7950d21442e8858d171b3a046464950f9811243e435551158cae04fe02c813ea1ef43dc0a480571979444e196833504ae0d22888c08d04f5442e885910f82ea0af419a510d82e2437a885c099057a345c649810f19be44260638104a20f1e643be50ff80b643fa882c40507d5421602e9084a20719f435c476d8f2e1db2880c2bd020943ee32b90faa1ff097410641bf837e004c0e350fd80b243ee0678142a1f31e4c34750f7828a051c0a48cdf197a43d601a807ca1e7195c213842321e3374484a8ddaa1df02340478334a1db0984875c19103a543a60ba8104a1cf0984872c19103a9438e1a48330a1c3005401081bca1bf195c86ec0590285436e1a99075065f0e9421d854a865b0cbc04c832ca1b309942ec86e981360cc2341c6830dd1432686486ea833b188c27186548337066c0ce861ca1af04ac0a750d58f0e1b663cb86d8a1a71894869449f8c6e0e4c24f50d385060a92868c6410c3e0bec32a50cf832a008a866c0370381432e30f846909c603bc24846e38f321b8a864c7990dad431e23184808f031e042fe473788b217ba34ec78b0e6d1a06340869ca18b0a94861c03b038143063298552a17f13f4188874d8e9a1d5437950bd8e661d163cc8744a17717fc32e50b9893e42de399873f8f321cfa85ac0dd052542ce35386db8f161b6a858c345215f09e4138809ea15b119c27e50ab8bb61972854c01d003e159a853c07102b5429631d84c70941428e30886030cb9428612d820aa13f171c1be840ea13b12fc84dc46108fd4266008801f070d425e14f80cb01e5425602e843506b60fba849c0c701e54246079801d0385423e21a908d874a16662c785990c39422e04b8022832b06540cb861ca11310d41d1508780ba323c842c43707dd420e21f809ea1031064225507f818e03d283ec397088e41ee38390798f261caa83bcc8309ee323a838c05d06aa41c283ac42f0a6f0d4c1d245338a6e026c2995073886214e2838c403085a0f9a837c1bb0366008a836c6130c0a1972835c25f041941a61e785baa0cf1e1c3acc7970eb141962e5865ca0c711b42378022a0c3066412d81da898b144c23384fa8783131422283930781) (ReplayFast.packedGroup 6 0x1c2c02381810d2a1ddc3a8868f0f261a140ba80990126491c332923b09ee358410691ef04264884659524780a202640498d5b041a47bc1099221195148ee0b0851f0a8e48ec921c5ed1ac548ee87d80990cae47bc0ad817d11d9060604d80990126010432b83c907de00841a583550422357469b914f2325011e215923f02c2010402880890d2a1ddc37c86930f0a1c2c34787930d0a05d404d80930cae1844304923b212a0fac1f785a707e20d2c0c08355088644149219245008e32c40a49190a48b01446a18ca100560524032404780a201042c28399008e0ec48b28caca487010467f8d0f1a16453e2c292128303024c04d865702ea10ac0b0804100a2022434a87770df248ec1f7834b212a1a4c3c2870b030233fc6898d0f076a453a0c0c1770a9e024c32b809b02ea10ac0b0804100a2022434a87770df248ec1f583f1212a1a3c3c9872b0d0a490c332830b06462bdc57681810a8e46442c28d4aa487369c6d18547076a111a91dc1610cae48f419e923b1b490cf6332830b067a0c8a91ec657247a3422920c5b315bd48fe0ba817721f6026432b80ab015a028c0578ce11a12345468b8d031936344c8f791051a0248f6688830b0b6613dc56f523b89ee197e2d9865ea40f195c2128429240d48169028088a47316cc6ad523784ea43fa91ac7970eff1dfc2fe5233831e0c2c918c213040548be29f844c942f195c50b831706362b8a916c65714562d0418e8a94a457084c8ce522984ea0d12913c09b013216b42ec5225893214fc2995221804a4882911c5830bb148860a48062a43f35a48998d34a43b092411f8d6ca437026c04c8421084a37346f485a58b4a176290cc5b31bb1461e32b9186a42f10ac90690f2a42b09446b450eb813243aa909c3b1073148462c181d4a41f151c226520d81360264905c5970bb1482621590f2942f195c53a8319142d481e68890951a1d481634a87770df1480e680913319f9471e19b821304f536766ce8d068d8b1d4c3624d9d80821854304810f0236333c8e38d95018e058c8fe8d991b3a041c084817505a1367624c84af1b16109c04486930f0a1c2c1cd85850bc6367268ecd1d1aaa447e02d911ea39b0af48e65201999235946b380c723f947ee8fd8cfaa267064c89950798a8e41e28ffc7930e5611328fec177095a041a8fdc30b1ad147e60c98236a3ef094c69b51f58bc634e28f9c0c7220147c60b18cfea3df015c113820ca3db19a445d50d5a1aa46da8f5d161011147a601b8229032606f28f3c691011144661858089223204ba83cc41d0112113483c868ea3cb35541858d6ca3c7016c564513380b6089410750e9832244ca665c0c721d1009e0128027198a325c87c8ccaa3c30c2c10151df8cde2e2a8eec4670a2613f28edc5131875476612b8330a3af014c10151c18a8602228dfd0df0192057a42ac0590cae004401d803710a945ae32c823b047233de1298210998f43ec08f46ed8bc6345a0e3c7970dd9047e0c2811f19d2318c0f781e519d60afc672411f98c6047c0e3833f197f33ac08c8ce0838f047c6638cbf018e061430a86090cb2012c8b582d119ca0bdc0f08ce119c6046c01d8cf701e603e40ad848d00ae02dc11581c7010217b42f185a9081e33ec5c983c922dd45ae0c282bf0685047e6638cbf030a047c025916b237e185430482d119ca078467182a10ca60c1a8dfc185057e33ac8d6c2f116151cc639886fd0d19047e08f916b84ae33b60ba8330823f33dc6638cbf030a180430a86090c2633b408f82d119ca078412680c719c60a8401d80f901e6123c0a2857f037e070c109822b044a062c64c8ce72272028c012820500c61a2e36287530d15047e0c2811f057e33aa8a6c0b7045609ea87cc057016e08ac8b54ae98cd2283233fc67f0e612b260cc825b0421234606e80e111a106168e490fb030a453253dc25503a5287e36e86bd8ef61af24c3d1ad18b121560af8140830b43ec0c24853a1f206222a1c7770d2906165648987143e46fc18a80c7020a04240b08177068a338467c8ae9030a33ec2f28cf50a8e311418e8a7a830b338424c82510cca10ac42a8853188a150c2a3817d030a33dc67a88ff011212bc0ad869319e244143c28cf30e16318c1a8804b072d2ba667c8987143e46fc18a91d719f61994631804b17352b264c38a1f237e0c5432b8afb15be43ec56480c7020a05dc8ed8cf8959343ec30086570c2632fc8ee8cf902ee47045748533095a124467b84d3159147068ec8ac92382042a8ecc15923b1477687d865715be2bec4c38a1f237e0c5428891db8cca145467d91d715d1476606f8890a383180430991c0a3af0d142f2854ea39f095487551cd867e0cb24c3d1cf239a470c4c390fb14660cfc887826104ca47640264987a3864734300861523ae261c15182a523a6467c8768ce503ce318a8ebc2eb238d47368e691d723b60b7c6c351db82ea444a8ebd1c3067e475c19a826104ca013487d91d999d2079463151d782ea470a8eac269068901360268d388e8f1e5c3a34cc7998e33828e9c6010c2a361c675919f054947463368c58a39f0cdc8e6c32d23851e263c58788a3971a5c04451c9a1f633828e3d0fb19d51cd63cb8734a38b09fc14951c3a1f633b28dec27f0621287e19b91bd143e2bea8e0c4e10921247e48f8971063224ca8dfca9d237b)) (q (ReplayFast.packedGroup 6 0x48f19139218a05840209187241a022434787930e56026c04986571ac634041da81771ace13dc2a38d61088e009e1f883ea800743ec00091e3227243140b08041230e483404486910f2a1b04350833b011a026404981450006009c66080ff0616471c09a80070182080c6698213007201f207fcd01028e3322013c003028a497487d800123c644e486281610082461c90680890d261e1438586910f2a1b04350833b011a024c013830b01fe04d467e8009000e32b4101821300fa496c1da8cb6804f051492e90fb0002478c89c90c502c201048c3920d01121a3c3c9872b011a024c6b18d01076a0524651803500fe0fc40be84468007051492e90fb0002478c89c90c502c201048c3920d01121a4c3c2870b0d221e54360833b04d204ac07f8cfd123e000c01480271a36327c9158202923f497448f925f82ee153a918c3f1088d247e0bb891e9a1706349184cfd8292340467e818d0432080a48fc33b230e431487d800123c644e40b08041241a022434987850e16497409580ff0252051434887950d8219dc04d80930c02195c32c86131a16051c0a49261018e32b448f925f20fe123c1bb83ef004610440c5919d001a084c1a882031ac1498666d8cdf19ba151c3328aec923f4974000809b0132024c30086570c2a19640638cad01e603d4151848d24be0afc48f840ea4bf026c04680930cae0fac03f8cb309ee32ea656c00123c6461c90690c5067643ec89c8161011a026401e80351946471c6564d0b8002478c8c3920d062a431419d90fb2272058404d808d0132024c32b8d171a0234548e3923d1a160d541f740ff828a000487d8099012601040c890f903aa074c6608583007616b40bb810301fe153c278802306960e641db83b51bbd49762f6833aa4b743ec00091e3227243140b08041230e483404486950eee1be434987850e160cec0468099073249662c1925783b209ec15683370641471e02080890d2a1ddc37c86930f0a1c2c34887950d820ec41a683990b0607540ec818b055a080c8e38320a4ab0cdc13d525380260752928c00123c643ec927ccc7234e33ea925ccb3197a13dc91fc5b307b5485632b866509ee23b2906c2492429481e34987850e160d2c0108041076248441cc50c5a30e10a421381771bd10cee000833b218a44d46b650c580020cec8629147241a360a446c149111948062d9866115f50f4e124830b0012002c09a83d30411431687d800123c644e419d8d550492058402080890d2a1ddc37c90fb067633a4000816101360264049920d1b0643140bb8d80a18b478c6aa82490616195c3328ae3064e13dc1568d77123f0fbc01081d286770004906891f000244d4684833b0002478c89a867f123e43ec89c81610082345c90380890d26338468083450f0a0c2c5508a9d0e1616cc862433b8002247c89a833b1a114316903809b0126010432b85cf1a2242541f78d0f06960d541cc83b11a1534ce84a8dd8923f43ec00091e32272058404c80410cb243148c391350bde0d1433f891f042608d411b8191220a07542ce870f0cfa0ce490b470f8e1e37442108dda923f43ec00091e322720584020810f0236485c900891f042a34ca90bc1771b55247e19c891d123e19f449b85d119f543ae34780889a67000408c81771a6643ac6cc50f3a20a369248ec33906162472862c001242e43ec00091e32272058404c8041230e44d433f80890d2a1ddc37c81eb03de43cc19c867d0426431469a8ce31a3619941858322a18b180430a819103aa074c2d482bf218a06fa879d0f31a45461e9068000a1e7361c875c2bf21d519fe90e82431ab5000687d81610132024c020817702ea0004879867f19ca33fc69f8d51230e0144055923f068a34e419c867d042608342f08d370a9e352c924c30b0a8e2a5a91fc5e3000119fe33f800102ee0794910c5e31b011bb62ca8d748cff00042e681e50dda178c05585e10cfe10746bd467fa1f6000491f80510b9a1bb48798161008219fc910523f8bc633a2376c6ed1a05488604d8099000217642f185950bc235d46bd854724270ed422651f586162b62879c00102ea43cc12682410bc635b2879c00102ea34fc12191f4800305d40008047808e093c1288d3e808f354c1268dac800348fc0ba81770132024c0238d531a2e36b46f480011ad208440c981e11a69000687d8cfb00a2058402090f301121a443ca86c10d42026c04680930cae0c2c0c78203042643dc09781330012000427b8ddb212a0fac1f78dd107e20d548b28dbd197a0ec4882911b1bc5011e91f817502ee43ec32b80471aa236ac67c92211ace0c2c9098425085245068a08dd8a42748846b3818f21f633e402881610136024c020865701121a4434987950f0a1b0438582090b66376484a83ef1b9a0d2c1aa8585242636ea910c099012608440c0c19303c234ca023d23f02ea05840208657085648841a280472492014404486930f0a1c2c0c0924f19fe34fc6a38d390cca492a927c09903ca49360f08d1ca4970ce427b8b40a49343ec9234047a44243ec023924799ca07946745221885648fc87d81610136024c02086572442331c67292472272339c8d380890b6642541f7869322de33c41a583550f0a33bc3859212a48f43ec91dd13303c2338a910c047244233fc0f09202a44310ac91f81610082014404486930f0a) (q (ReplayFast.packedGroup 6 0x22dc84a83eb07de0fc41a583551966498e6a590f583ca35ea659c16b00a20104057841d223602246d8868f0776447245bcd7703ca351a3d7c5e10f5e080400086570cb232cc87a805d212a0fac1f78355013e105403980b70a9e22dc93183b5076236d2931cab50a2a2aaa87ac7af09ee499a659c7af09ee10e493347af89ee0804000865921ea10cc2f2925124c235846bb9263013e015c6598237042e1eba931cd771ac20c5432c80b91a220d146598237123b085c48e52618cae017493183eaa4a3196402d820d0422027c0c99260a1eb080400086570cb2494412490f500ba425421c83eb07de027c2ec83f1004200541a58355082a01cc05b85970b52070493692719a8a49be0f28d74a4db446c69781e11a9543d627b816b00a201046e980af083a022434786930f261e14395870b21ea17642c1926b0b2a3702935c41d015e01041da844d0a260e6a87ac05109ee374c057816b0082107404486930f0a1c2c34887950d821a8434787930e56000404b8091087a37041da9211040643d40979269817e002492dc3970932041a908c0410316002c0c783992422351a87ac1450cb2084c87a807d010600e420750f59ba6107432c8411196601845608515088d335e0a28091012e051c0a48cd721ea32ca928c4f724b649749289192a4b73584915c05b159248aa92ad1eb00c522de67e91971ae908060008201116e36ac132910f066a366416481e71aa122de1858d6700b62b2412f8181842206046a84201a4aa080467e826500020cc488784f724ce017421c809f04f2438a100c5e109ee495492d86570cb2499c02e843907d60fbc1f8834b06aa105402f8201047a099488d90f28403196427b926700ba195c21c83eb07de0d5420a834b07e2000404f80b700e208046d3910f21c5080609583b52236080445b5267800236941329265a21e0cd46c682c903ce351a92dc5e124b5498e22c809ea4b7000432b865924b6017421c83eb24ba0fbc6ad835504ca443c20a809f016e438a92dcd611b4a016c12e8ac9221e351c0f38d8ca4ab13dc1859255123e016c564825f0422064c92e925aa4c302e411d525d80b6097c10880210cae10e41f7525b8006351a92ac30b24a3178427b80010cae196491e805d08720fac1f783f100420d2c1aa841500be494488d833b04be084288dc051015e0ed488d5251847a090c04f8211016e355291ecd6100b62b2412f922b8422351c0c9800383c234aa000d0fb000602b405180af000233a464c8cf5220a1794928521b8b3a0ea290cc5a51aea17946e252178bda35da8e3ccbb220a37828c3ccbd220a378a879cdab1b4e32a427b90f28677359c6518d6309ee44146b0400182ea000c05580a3193602bc68991050002478c68091871a2e48f40bb8d148007000487d809b0132195c001833b19e242542d29250a1ef36ac862c65f1b4933761858134867705dc19d4cd59ba2343c387841f029245fa19dc0030002026c04c833b02ea43c219dd18700020cec00190c519ba43ec8f1913902c2010404481750d2a1ddc3a886910f2a1c6436086a12272058404d808d0cae33540998131001243dc1858da31b5a425491f8da4a1ef1a543bb87510d221e5438c8d5b232634046b38d6907aa19941f8851f0a7e151c22e8d6299ab058404680930cae05148e390f719aa368c6849095028e05246d28cd1195216cc01a83d907e201fa66ac657061633545718adf212a48063329218a1ef345c6d690f70616084c09a80070405471e6ad8d011ace35a4332817d0a3d46763328327055a07642c185d2a2870c2c9004cdd82ee3372685d1e31abe169468550f1a1e209241258da30b4a36b2878d1e31ab6357c2d2920c9a17464c2128d6899a748346694cd5828a343c0a3814919aa32c487c919d1a1634a266ec0010676000c86291e3123e43ec89c81610082195c0ba8cfd061609240448cdd0d221e5435086c1230e04bc00382030412084c8788dcd1bd2425490c50f1a1f600048f1913902c2010404486950eee1be4001833b011a026427b8ddf0cca495419150c58136026432b90c52412373490d8d32a18b16942f28dcd083a371266ec1450002478c001891f02ea33f4124830b21f644e40b080410cae022434886950f2a1ddc36086f9230e43146e68de91a2a42540a381491bb2337465d85b3233a084c10350c599fa0924185865709ee377c332832302f6343c84a923c9bbf195c8784cfd8cae368c6d5909509ee369248fd19309ee359a001d0fb0002478c89c81610082461c862800319f6339c48f824b0111334e6ad824b1b59000e00190c5230e43ec00091e3227205840208175242e356c6d6824b01121a443ca871919a6450c6d24cd3a1f600048f19139218a05840208003230e36b46ad824b0112026c04c80930cae33261f7920706aa367a001d0c5230e43ec00091e322720584020920d0112000c48fd0c5230e000487d809b0132024c32b925107de481c1aa8cee8007497487d800123c644e486281610082461c90680890d2a1ddc3a880031ad2358c680891f02ee359c33285470a3d000e001925d21f600048f19139218a05840209187241a022434a87770df21a443ca86c10d420cec04680990616471c0978009000e080c109925b076e0ed46ef8db524ae05dc2d6854f195a030466d4cad891a13ca48fd25d21f6) (ReplayFast.packedGroup 6 0x247e1918001123e02ac05680af194a485e9428d12923f0cec100891f0f5e092c32b8323212a0174904816b00a20104044868f0d261e4c3c286850d6e485c93892a925364414838842d07d60fbc1f8834b24e616149228cfea553196494cc4430bdd485e100920900a205ac19d891f0f5e092c02080890d261e1435b870b0d1e1e4c39586090cae0c8c84a86110b4e000494292a9255e485c57b929924fb343c2a7927ca42f01440b5824b008202240959217254d4abe32b909500020cf4956cda306620cfc68792ab8232362a954d29b1b89485e34787930d56000490b9289a512151c68752a7800234fc198833f254b33fc951c1191a79485e34b87530ef2092c90b52a1855a0cd2942c05d25094a6e12580010082352c6d3818f0b0a0cd415681cca513368c19883370312343a48fc2010c12195c19190950c22169c19d816b00a2000418582492512199457b9261253602bc48f529b8cca196400092610bde482402080890d1e1a543c987770e561be494d8326a4c310b4930529b8cae0174000865925360fac1f7809f24c24a7e1aa929d816e105294dc6650c12195c84a86110b4e2bdc904842d2536161494c8d4aa537072c6a252998b0a0ed494bd20f19fd4a2694480a3015e461a944cd530492182432b90950c22169c904804101121a3c34986950f261e143bb872b0e161be49488657212a374402e9209000245dc19e8de3250b10b4903c0bb013d0cf602083b5067945de57b81cb064d0cf602e86570a3614541cb844706960fc41f6433b80020cec19e91e31ab636b61309130867b0cec19e8dad04ba094c88dcd3f03ca35b26d6c33d04020cec3d7832300ba00049448211032636b40238245049e0cc469c8d19067e07b469e4dad8cae0174108802107da0fc41f7842d03260834109920902d60144020865901121a3c3c986852509247e6a585851b891ebe8858dac867b0cec69b8d5b067a0cec6ad825724d90cf60f3910f1ab10cee191805d040248240b580510082195c32c833d013a08f41f583ef07e2008400a834b06aa1ebc8f18255123e35746aa911b00560ec4056833b0112017c34782370f261a14380806706e645dc2b481c08f5f0c8c02e8657067a02741f78021047a481c129820f0f5e4a5605680af194b32948828d7a8f5f084c1008657064601741f7801f241205ac02880010082022434a87770df24a4433292930886441494a87af064d4a56028804101121a3c3c9868500ba195c1f583f1025601a48c88ca10b0a41ea949c6590bdd4a466a9927f83ca360a903c32300ba195c19e809d07de0d2c1f583f1047a080448f8d69223649fc051833a867b0c8c02e8201241205ac02880410cae4a2419e91e3123e4834044928f20e210b46ae920707dd4a3e8f18d63076a4824028816b0082483404486970ea61de434787930e5635a433285d30b06017432b81d500424a361f6928b87e21122944c05d0002028405680a3015e0cec04f842d1af647bc65b433d84020c54023865706460174904816b00a2010432c80890d1e1e4c342833d24fe083410882130042064c1f783ed085a0fc4942c5ef23de4a14943c02500cd4a1665081e1193d49fe3328201241201440b58315008e010404486970ea61de448f8d37242f16142e9433d80ba014400086571ad2083410882130042064c1f68d3507e241f4014806719790c8e27b833d250a080427b8ddb242e358419e823d241205ac028800100820c8c024808886471994185816b0d2a1ddc37c8751064e0c8c15686730a42499624c810aa42f0cf427b927ea0f7022434b87530ef2174a19ec20109ee376c83d8d6104960cf4904816b00a201049328089015a485a932c20109ee41ec6b0833d00024a1c9328da4a50f1a543bb86f91bb6092c0b5830b0cca0c8c2f68d7706723442941cddb0c221824941507b89ee48aa19ec20109ee48240b580510082374c057833d047a022434a87770df249fc6b0907b250b36941308257116d4a0e2d3917515ed49fe04a8ac904a622da19ec4f71ba602bc1008ddb241205ac0288001008248ac6b0824b01121a543bb86f9067a49fc940d1311b4949fe6ed830b0cca374c2a78d1124fb151c576433d8002351c19e8da524ea0cc219ec24b02d60cf293ac1e703ca363419f8d76a0f713dc6ed816b049613dc19ec33d1a211ebe15681048403000432b87af0402017484a843907d60fbc6e683f106960d546dd83b120f6378493a927b8872498283dd275083602bc2ec8583089241ec93c42018bc21ebc100927584b2098c910cd8103ca3542100c7af1bc208049108d6722be17642c187af1bb2000493e8dab066a49d493d9277883201041a89276a4fb17642c18419015e0144020824901121a4434987950f0a1a84360870b07a649e493dc5951b9949e60209277876a0e62910c7af00b60602100c7af1bc2025c048843d1b9a06046b3820122bf058c68a4201876a1ebc6ec80af04020144020915f047e48828afc41922bd49d66ec8419015e0144020870b0f0a1a4c0448247059235428afc0890d1e1a443c987950e561b0422483f1079e0fcc1fa82071b7632ec109915e83032b240c047af8bc21eba33dc041084e19ec9394ca5815a028c652527380821c2c1cc83b11a8607946b8526d9aaa499e0f28d368f5f1ebc1318259047a027404a84f70cae)))) (q (q (ReplayFast.packedGroup 6 0x10432b83b5072e4894223432382d208040288657067a017484a843707de0084191889715924974108825324e210a4948489780ba195c21b83ef06aa00041e48315024a464c6ae842908360ec46b48d63220a49ec651815b04b234041a281491aaa0ce444b43238cae000421b853d093201741f783550696008484a831500820c8c564925d0422011c12980890d261e14385929124e201041cb839d076216146a143238cae000421b85390a7e01741f7835506960fac1f883c90082464c6ae832307621c1c38587930f0a1cac34984470112358c11e927b24190cf61008001079a47bc8e3825102d2080402880010082022434786930f261e14395870b067a478c6b0924524d7478c020865706a249ac191c0010082195c29e853909320e5c1db83b5064549ae2188d63076a48be1cb8499245e14ca19ed1c704a205a4100926506760cf4100926b24e700048b38d44a4d700048b3926ea1eb12a42a9433d84a205a445b80510082022434987850e16000432b8351067a34e4695809d0a7a14e424c8397076e0ed46a7cd4f0a92352a695c05b0422064c68cc1eb1a310cf61a8804101121a4c3c2870b0002195c2c29277073a126429e843121e90cee02d805100820224100800104a644cc6cc820d0422084c0c5833b193e0cf46e04c9f8cae10ec29e8539013e12a405d8552867b1a443ca86770d1e1e4c3428051008234a4658802906790cee028804101121a443ca86770d1e1e4c3428c9f005207846a38ca106a20cea64fc6910f2a19dc34787930d0a01440208d2b193e0d44012833b8676018a932c25100a205a402080890d261e1438580011ac234dc9189245a2ce357a918c0010082195c1a88585073a49dc24c8d63243f10c429e51c784020f348e351efa2ce1c3a8e3cd6900b62b246a9914f24fd46768b38dd0a2ef10c42a48538a29f35a402d8ac91aa6078490f43cd887e0f34894c26324150f3600085e319fa0f348b390f39aca370420c85e11b893596210841b1a2b17846e94cfd8486093469c43cd8002178c0b480510082022434987850e160f348b392708cf7097c2ca85d8879b195c000843f0a7a126429c8041247a0d441ce83970b060edc1da85d904be0c8e6b185491ac908061008323079a19ec6dd8dab19fa34526ddd0f300a205a41858dbaa1e7028c05791c69b7737a41258657212a3734214805d0082022434787930d0a36ec6c092a91bc244142168027197536ee32b90951b7637a46e6842904960104044868f0f261a4c3c2870b0d6e43cc34a87770df21a443ca86c10e56000412a92851bc244a493c858303aa07640c582ad0412173c193512980ba195c1a5928ca1e737a41258dcd085200040208d51031e16140e6839b055a499233dc323079a359c02e8ac91aa243cc33d4dbb8cae42546e683b1076a36ec8388de0a1e701741298180879b0c8c1e680ad1b0202bc2f68de095e716145794d9984a647ba1e6c3231bb20f346d590f31a2b354489a91291b32046468a50f3864633f633d891f8002095c198833f03ce36621e6c201064637a41e691e32286359a1e6c201064637a4212805102d2010412880890d221e543608d51079a359c2d9830b031e08221e6c3231aa208046f4842500a205a4020825101120f3433dc1e51b010f3602d86910f2a19dc34787930d0a0c8c028804104a647bc10682111976084c0c58025067b4a1c03183cd067704a4006432384020004191833b0cf60cf448f80ab014602bc8798261242e44d248fc33b04020c8c33d833d0f5e092c02e920902d60144020865701121a3c34987930f0a1a14395870b229e44d46b68cfd194a369c48f90f2804f085c013514f84024824028816b06760c8c33d833d0f5e092c02080890d261e14385868f0f261cac0008255250a453c8bb8001250a195c84a92af24fa329602e8041194932ce1da805d0082195c659514f80020954942805102d6092c095914f22ef369c894921722e304646c8514f84aa0104044868f0f261aac32b909500024a2402080890d1e1e4c39586930f0a1c2c02e8ca58cae0ed422684490a260fc41cb834b07d90cf60b5805106160cf412a929500ba195c19e809d07de008412a8249241201040448ca50d2a1a5c33287770ea61be43bc83270ba60ab42c181d6867b01241248001067a49849494cb3a4f20e6c1a5851324620fb2652d20904920104044868f0f261a1432c8d832532017432b91871bc6247e10b842d004f009c943433da412010404486970ea61de434a87770df2467400092852412010404486950eee1be434987850e161a3c3c9872b0cae42546e88de3067a0c9c156891f0b06076248fc04101121a4c3c2870b0d1e1e4c395926a8cf70cec1918201123e32cc33d80ad014602bc8798257194919ee10083230676247c65987af00ba195c04e83ef06aa0d2c11e9095241205ac028804101121a4c3c2870b229e095c938867b0b0a34e402681ef1a79453e10087af008233f469f914f1b3d32ce02e8657013a0fbc1aa834b07d60fc411e8609212a18442d381f9241205ac0288041062a0c2c1338cb30112028c057917f230e199457b858522e132ce11e86090c22169c0b586950eee1be48bb8665064e2bdc65981cb0bda352a8bbc6950eee1be434987850e16182430885a7241201046a98dd11b7a45dc1d8851b072d) (q (ReplayFast.packedGroup 6 0x47c404451ff8082081c1008657000214f424c85390a7e04a42f187af076a47fa912c3910cae45d42c2805d07de34dc0108cf6a3ff10a48cacabb07350f9621483910cae1a3c34987930f0a1cac3858447072e0e6c1f8834b07ca45d28b8c3b50252081c2f187af0852195c10080010a7214fc29e849900822af61a88397157747fc383420784021964218843f0bde000404e8129040210ec9568201087e10c432c85ef0002027409482010862081c6d38331067e45c46894207840210fc21886590bde04a41008437013a000455d9281232a04a4100843f0f5e081c1da8abca32b2aec1008437013a04a40009281082e01440948201087e1ebc103824b008204b404486930f0a1c2c34787930e560ed432b8351245d2aee0948201040e0ed421b809d00022aec8ca8d471b4a0cc40f3833f1b194656100843f02521ebc55ec5b315612aee0948201087e1ebc103824b086e105c04e80510002010409680890d261e1438586b7254e063c2c29277039a4a846d24207840210fc2188659040e17ba343c245049e34e2103c09d02520004103833ba3c644c46ad42078252080421f87af086e10ec2188417013a025c02880010082184430485a7040e2aec343833b1b3234dc1279231232a1a6219dc33b02c6326a343c65900be0fd42088686957735846d2820d04ea0cc2343cabd1582173c55d42078252080420b809d00a20004096812b0d0e081c19d8d991ab60cc419f8d010232356219dc129040210fc3d78437082e328c19d8ca08d0f04a4100843f0f5e10dc20b8d611a8e0cee127833a840f00941a883f500ca1a2434387850f2a1c2c396833c8253080400081290156081c8b38d0ea33b10c421d8dc4840f04a405580a3015e326c02b80ad1a06223418580a10002081c83e8d5d220a344a83ec255013d081e1008437040d35761c886110c12178c2d38d111a2e33fc2d98af2911b34046cc8c9a864732dc6cc8d62840f04a405780a3015a08042188d431ba635ec65b8d992286358a094c2010002195c32c832303f20c2c10383c900ba425421b83eb0a7204a4446907d232235d48c3917f1aba489402f82171bbe174411b8922a30f107c8948ddea0fb195c1008437212a000429c8d4520fa178c937507d80ba195c21b83eb212a0f246ef841f08aa3712446c1290402081c21b832306160924214841b111a44a46dcc05d0cae10dc000853907d6178c22a92629a2b0edc1d88db8911b017432b8201086e0fbc1aa800107d601440928dbd20fa461c1d88d1702b62232094c6570402000410384370a7214fc29e849900ba0fbc1aa834b07d60fc484a8323049205a4028804101121a3c34987930f0a1a14395870b1a2a36c4015812924e646446ba919d22fe085c033519d8776111a8c8c05d0cae0fbc1aa83eb0cb20954942929d013d04a6103805d0cae080421b83ef06aa4254000853907d60fc41a5853d09320c8c124805102d20104044868f0f261cac34987850e1634546d8802b0d221e5433b86850a7e063c0068129095a46446e483bf088d3456020833d072e0edc1d88db90a9236d2103c2010002081c68a919d23dd169613185a4a33b080419182071a2a0c2c21283d1233935761318d5ca33b000492285e3233949160009167244b0c546ba8d0f068a484619c8a9c9abb176422a85951b8934561c884210836345438742078646080400082071aba450c8f74d5d840e080400087e31bae44a46ae91efa2ce37026ebc0012339357632b820100021f8c29c853f0646092402881690082022434887950d821a3c3c9872b06161444939818f04120f3c8ce90810bc245b266bc1e50dd91f8e21d843f1ba1081e191830b0402000432b820722861f8c29c87e50cc22ad23f2c3b7076a375c2a48dd28fc70c8c124805102d2010404486910f2a1b0410391430fc6173434987850e160c2c1008659013a10c46e983b52422080c10985ef0122027402881690082022434a87770df21a4c3c2870b0d221e5435087e524b249e23f2c051001204bc66b8d108fc7081c2e683910646092402881690082022434987850d6e1c2c34887950d821a8418580010c2218242d391431a8e4a0c8ba818f039a1f8c10181e50636084c6bb8a9b0bda42bc6e98d1124f2335c004812e840f08043f282071bb622de21f9128840f0c8c124805102d2010404486930f0a1c2c34887950d821a8410080010cae0f4c103809d04c614f429c8499072e0edc1da8d5c8fcb1f9445b8323049201440b4804101121a4c3c2870b0d221e5436086a10d1e1e4c395830b03f20c5410083d323de471c13392138bc2498a3f2c323049201440b4804101121a3c3c9872b0402000432b922504aa081c6ed843f0bc214e46e9853f2425081e191824900a205a402080890d261e1438586910f2a1b04350868f0f261cac18582010002195c1e991c7076a49dc19e83970b060fc41e783f50932494c3f282070a7a084c048843f010232f2912d2250bc6376a912c323049201440b4804101121a4c3c2870b0d221e5436086a10d1e1e4c395830b0402000432b83d323de350c8e3853d0a72096424c8de3072e15246f3c3b71bcd47be00080410cae0ed419e8397079e1264104853d031e10fc6a951c78002010432b8d430a7a14e424c8397073a0edc2c185d91abb378c2a48de69a8710c421f8de2867b) (ReplayFast.packedGroup 6 0x1a4c3c2870b0d221e5435081270002000c1858181a4d204d2001c05102d2010404486930f0a1c2c8a792650b0a44cc93b800281ff110c09380510082195c07f8de5030236ac69f8da302d642546d285e3008e1ebc04486910f2a1a8438c8c9b23e9379632b841d083245020c0c169030203fc0938051000201042f1804701121a543bb87512462484c0288169008202240258657212a1a443ca8719024e01449018de506162b8c60d923f2465379632b90950d221e5438c812700a2453c6f28665170d480e34887950d421a3c3c9872b02d2480a918c6571b9a37443328ae30616357c917c25300b6083432fc277013d060607f812700a2010432b8097013a105c0c08dab1b4605ac84a843d1b4a011c3d780890d1e1a443c987950d0a1c648fa8005245e197c6ad522f9b320834654821307ea019a8fad23f07aa356c1fa8d991951326e32b90951b4a049c0288659069600241a781311b3e07840a28d230afe00fc87c84110711060620b80ff024e0144020865702d247d402380890d221a543ca87770e321d441ca9095245e06046de8c9b24620c2c91f8ae3246719946ec52318886195c32c8de50cca147c22283d51772464c6cc84109bcb37646b383d51b320fd465d4c9b81fe010409391f5082e01440b48047011236f41ca80010d221e5435086950eee1d449178181077e1a5c3a987790d261e1435b834b0012002c09a830b193612641d38583039a0c742e94c9b82d2105c04e80970a46359c6f28211095e326a6dec6910f2a1b04350816900a2377c8a783d31b7948be0b48417242735449128d528303195c84a86950eee1d4434887950e3205a420b8127242636f40c092258cca485e2a2851e8303105c04e8097024e01440c04dbd8d221e5438c86a102d2105c0488097024e01446ef914f07aa0c2c1f883f307ea04cc6de8cbd028a00e403f41818302376491f8d668a47199429152138d221e54350868f0f261cac0b484172407049c0288009026a04c40f0830b240605f42264395824e195c6e68d451ba21994571830b072947d60b48417013a025c0288439087a37046a2824d01121a3c34887930f2a1a1435086c10e3245d41ea800507a646566af8d99041a32c41098066a2eb0934048809700a20fc41f983f51b6232c46cc80391abe48cc0404d2982d201441e983959abe07848998d2881ff049c02880410cae1844304839108360ed407f85e3008e169c1ca8dab1a7e1ebc0b58585011230bc34786930f261e14395870b089a145c6ed439581fe178c023841b00a201040b483950111328691f83f51a6e36646504d118cca30ba1cac04108360ed41c885e30d261e143858ddb0d221e54350868f0f261cac0b486090c22169c32b8c1b072a017494583ea872b110c2a783b508360e5493c8585252e354260dc4430a9e049c32b8de91a2e453c2a391f4872b049c028865700120d441ca81311a2205f460d4ddb87220e5c1cd834b06a247fc8ba8dda81ff0ed420d8391024e014402086570c22182407f8dab1a7e05ac2f187af008e169c2c28089185e1a3c34987930f0a1cac385844d0a2e0e6a07fc41b0722110c028804102d2178c023844101121a443ca86a1232a1264093800101fd465634987850e161a443ca86a10d1e1e4c3958169012e0ed420d812700a2010432b839707360d2c00483ed026a04c41f8830b088e453c0be858519fd326e00e81068403010434886930f2a1e14350870b02520e5a07fc10702d2027404b8051003a02fc0638211026a04c418580fe825305a4093805100120d4409a830b2479049e00082010252049c05080ab015a028c0578d091a06326c12b80571a2645c6218809e840f14e428882070a92459c8b84207800245b2093c1270cae080400082070a7214f46da8549096e45c6687811b1b9136d632b8da98a7214f46aec4ad0aa52af613285d90ddb1654376888d83ca351219dd1671b45049e10086570002081c29c8129024e0cec55e9135111a046c6844abd8676049c1038129040201440208abd0f5e10a46a786870e161e14349808902c6340c0f28cfe957b0cec0939212911b369c2a48da887cb07946a5433b824e195c1008001040e14e429f853d093204a4954812d876a106c020812d04ca2aec1cb834b06a247fc6d241278722195c1008001040e14e429e812900a20104093919104aa0f942f187af0e1e0cec125889101124a042d9888c9123058c8988d08911b0d4412a84990002010434886930f2a1e1438c870b07ae0e5c1ce83f10762160c0ea80130032008483e80bb0aa636d4270838687cb049c12a8001040e464409492810082081c1008657000214f424c85390a7e0ed420d8abc825b106c2ec85832329049e10381290402014400080410bc61ebc21483e522e2353c38587850d2602240b181271a22342412b9216824f04a410385e30f5e10a4028800107ca45c402082011a9e1c2c3c286930112049c09681630e0e1e4c342812507923574446805f004a01941e7815b1121353e21483910cae000429e84990a7201046a7834b06a247fc8ba87e5073547fe32b91f180ba0fba8b8c23d0496093c69b8d4b00b6481a6a7c4290cae000429e84990a7201041cb839d076e16146a743e58252081c2f187af0852195c10080010a7214fc29e849900a201041da917107ca47fc2c292250496))) (q (ReplayFast.packedGroup 6 0x1a443ca871919aa356c3d78ca12322369266ac6930f0a1c2c34887950e321a8400191e3024e014400080410cae334429e849923220e5c48f800919b9334609380511bd2359c6dd8ca11bb1332637c800304aa478c09380510082195c2f18cd301121a443ca87191836356c3d78ca11b4a01746644c1b8d2a1ddc3a885110006478c093865718361994571851f0616151c68046f98006095400091310df132861a8923e9123195c5718ad90a2e2b3a37cc6f9112205a4191843b1b45224637c800323c6178c09386571122356c6d187af212a10ec87b48918006478c2f18cd300a2010404486950eee1d4437c81270cae36f4912889106162b7c57185b30b9e2b742ce8dcd086e3702448cd670876357a37cc00304aa000437c882782d2224237cc00323c6178c669812700a2010404488270d221e5438c86f91b561ebc21b8da506a247d237cc00323c6178c66980510082022434a87770df21a4c3c2870b0d221e5436086a1104e024412a812715760c2c09a8009000e49e410185830426495a55dd1e31ace10dc48fc6930f0a1c2c34787930e56478c9358d60904f0ed42f180970006095402880010082022434987850e16247c4138d871576160c0ea819103da348a55dc04101121a4c3c2870b24f207b41a5834d1a46367c0c8803f022a008c0638cd0923f110c1c8851108820ed40938657123e0c2c554491f8886000c12a928e904f095415f8a7b03b200742c1810d09320e6a410cda31abe00146e6432382d205ac6d54207824e195c100830b0a2e2b8a094c6930f0a1c2c34887950d4249dc93c81291b49000e0008003040e0c8c2f1825722164824214842522da4a1438791671bb10c8e20b8443083636d46f242078006095c00081270cae0c8c10388211a9602ec94285e5013e351c885805b105616cc69b48218006049c1918207104e442c12b800106620cfc32b88211576362c6c890950176363404f805b105616cc6ac482784ae0004198833f0bca079c6c84821840e0c8c001825700020cc419f81270cae184430483910bc6442c2d38abb0b0a36444139206840f0c8c001825700020cc40938657088636d42a7820719fe35442a38821215d081e1038315123e178c3d74abb82323282191cabb0646000c000825706620cfc0f385ed1b210c8e04b800304ae00041918cd502c6081c64f8d0e99ab0c8c00185e32216025c12b800106620cfc952825700020cc419f8ca1123e327c955491f9942335448f4ca18002095c198833f194133560288041049e022434787930e56012c9074ca183ce341a191c5e3076a000c885825700020cc419f832325492aee0018cff04ae0004198833f25450c8e000800304ae0cc419f8051049e079c6ce420782d6457a07fc65700b648e44154003800603fc2f68da681ff000c093800101fe081c2f18323072b459c19dc657082e000429c8127024a1c3c6e2910520e215240ad8db119aa37241de88ae8647195c20b80010a72049c092839108521c3c6f1928520e215241298d1523f62aa2103c4170cae178c9048de908521094699923081ff03fc001832302d2014402080010bc6011c04486930f0a1c2c19d8d4f0cae081a19dc657000214f424c85390082378c6eb85491bce376a191c1270cae18443048097013a10c421d843f086e350c8ce8d4b1ba6169c2c28c2b15ba30bc2d9831924ca2cec13a820c81ff000c09380010cae0cec2f180ff1aa2352c6a9866501762b8c417809f061647da07fc0030676178c02381270cae03fc1c89095072a0c8c1858adf24022b8a191c657212a0e440008abb0646464c129922a957737846b386b781763282191c1270002195c332882f0646027c12992428647049405d80b70646344c0ad83d3829248521cac16900a2010404486910f2a1c6436086a1024e195c6f1914f1bbe02ec185818f07a60f543ef813304060fc403081450426020c65e40ff824e000432b86110c12169c91880ff0b0a2b74617830b0cca48bc6b3433b8006049c32b85e3008e0cec1ca842f1bc2352c6f1866515c60c2c6b1913303c234ba19dc16900a2010404486950eee1d4409386570c2218241c885a7067635446a9833d8cca148c6178393170d0cee0b480510082022434987850d6e027404b81270cae03fc2c28add185e0c2c18e86651ace45540e640ff824e195c6f4914f000b0c2c3318ae280070cf40018d3f01fe000432b8d290a7a14e42f184990a7e0cec1da8abb000934a60938051087610fc21b8da30f5e36942c2835124ee47d43848cb18f2a1c62001c003067b106c20f84190bc6377a001c0ff0886000432b80030a7a14e42f1804721ea0cf2650c05b04a6027a19ec657000214f424c85e300a205a402080890d261e1438580050d221e5438c86c10d421a3c3c9872b0a7214fc6a28dd1095a37241df844707e20cf46e08c9b80ba0faa19ec12700a234a41fa923f196236646af400580820ed46ed400382d203fc0938051008210ec21f8437008e022434786910d261e4c3ca87850e561c6438580031a8a351c6a9835119420cf2001c05102d2010404486910f2a1c64360868f0f261a1421b843b013a025c0938003076a1f8c6e0917507b20f542d980052329000e02881690082022434887950e321b04350843f087610dc09380031b8245d469483d4800701440b480410112) (q (ReplayFast.packedGroup 6 0x1a543bb8751024e08046a98d4524e6352c21781811aa10c8e06280c307220c8c1ed86090c22169c00181270cae2b7c5718add0b9e4a4219ec0b900f90c8e0618207024e001406286090c220e442d3812900a2010402380890d2a1ddc3a886930f0a1c2c06186570402354c69b83231a9e0cf46a84323813a34aa100c1e5018504a60b481631a1103162f080c3000a0f92061c0050006049c00086571af6030c1008d83025235d4062842f064635542d9804b17050c8e12e9250825344d469c8d830cae18443048659072216142d38c2b15ba078409481f90b6607fc6bb895d220a08da094cd5504ba3472061c005000635ec02880411ada05a41008d8304a2022434a86970eee1d4c3a88779025235d42178d6d1b0609440b48127018636040c0c5230cca12642e98583075104a60018d6d02d2014402082011b06094404486930f0a1c2c34887950e3200146bd81270002195c0c091e31aaa04a437c83b719a245dc6bf41819b0635ec0c084311a9d080600180050bc235ea002c0030002001420b841b083237948c380c522ce106c44640c58cae4512002c4430006196400285ee809b07bc0f2804d1a79030e0009150800b001400080c304ca0cd41648003018a112455e40c59aea10f42d28abc8187001409386570186478c894843f087a2082061c0050402000432b8449018605a419191491b45030e0028201040e001410085cd0006049c02880410cae090c04486910f2a1a842da830b15be2b8c09a80c501861bb456e855b0c62161c3bfd2350ec916d6001800504021124933867b24e1112621e888c84031734001812700a2010432b8d6d1aea05a484a843d0cf635dc2d28d5523ca34e467e8adf15c6335c04485b515ba1a4431887950b0e1a843b281350f2e0314061877e800b110c0018659000a17ba0c0c3910c1218442d386571ada34e46c18d81025b19942c28c2e800b08041da81270cae001413285d90b5a2e1c3348b84800b080489480010cae00140b483230a7a14e424c853f025900161da8005025206041edc30b040f079469f4181824e195c554412980a20104001921d01121a4c3c2870b0d221e5435081f9024e00048f28180800b000c002812919fa090469f4129800a080402880410112499c92e825f244604a2002c0031ada355492e83cd000a3602100c443000619642f783db013a000421f820122620c8a100c3db013a00048988439087e0f6c048809d012e0ed4001812700a20104100921d01121a3c34881290f261e542c1872b0d42494c226844907e2081c6ec8dab07ea0c2c65d8133028a01fa103c6930f0a1c2c1da81270082195c1038da506a2209c1cb4201887210fc1ed91e3076a000c09380510082195c6ad8d671aaa090c044868f04021e4c395844d104f145c5c343db8886000c32c83db0bdd1be66b68cd31b051a1e023868722150f6e001843f07b605ac91043db887e000c9108003104e07e41ed91a3048e34e21edc8270002027437c8331066e10e4001882b07b649d46a343db80a2010404486930f0a1c2c34887950e321a3c3c9872b076a049c1a8927707b60e5c2c18499227e07fc226853f112120ae04e8d3903ce443c6b54827813a1be404b800300a249b410881931056209c1208d18904f027400188269057027404b800106620cdc936820d042610e402080890d261e14385882b227e160c0f292771a8d20ae04e8827a49a34e237cc43f00064884001911b000b0ed40018051008233f4044868f0f261cac2a2844c8007049c000865704d2000c8f18255000a105c37c8abb1a16486460d87af084a209c05d809f105e17444154c1ba412049c000865719ba0c2c19d87df193d2aee37c841704aa0e442108827250a17943874827a322374a37cc4170836107c20c8ddf0b4a46446e04005800609540008827000609540009131000a1be4001825523c609a40938001123e48646648cff1576306a664cda70f5e02ec9428d07013d2aee32b8aba9837195c6b48d5b1ac6199405d882f013d247e8ce891f1836332466a8cd319b933566d3842f1b45334e32b830b0cca2b8a664c91f1bc610bc6e84c1b9ac610bc6af491f886610f46e2400580060954000913100091f960448cb10d21001637c800304aa478c09380510002010432b80050bc6334c04486910d261e543c287190e16343c60d8cd519a214e48c8891f0fca0d4465091c69837000c12a86f9000a178c09380010cae332455dc30b15c61f7c332809f0176378a002c6f90006478c0288041000a306c66980891576369c2188daa95771a443ca87190df2306c00191e3024e014455d8cd1086210dc6a18ca11ba5306e21f84331bc1001637c800304aa478c09380510002010460d8cd301121a443ca8719000a343e6ad8da70f5e4a146508da4800b049c32b800519931be400191e32485306e32b84331b4e00146b146f98006095400088270df2000c000825522611be637c800304aa049c00086571992306c8948cff0f5e36ac6d19095193e341e07f8da499ff09548f181270002195c66e853d1bae464467f830b15be1f7c2d98c9f1b8133fe25b8d5e99bb195c6e68d671bd2425418592411bb1306e02880410df2000c12a8cc921e202248f181270cae178c60d8d5b0f5e368c84a90c499931be400191e3024e01440008041076a33242f18cd30112) (ReplayFast.packedGroup 6 0x334c6378d9902b60f4c62e433d8a9e000432b91a5191e321c633854715b103fe07f82b18002318a07fc0ff025b000463c40ff80a2178c07f805b04a608341098d99226605a4096832300020ac46414323817610bc04f42b18002324c2128c6d00860ac2096c05102d2178c387915701fe016c129820d04263664899812d06460cee05d9170825b178c30486110b4e000432b8c6d192632048d2812d191d0c8e0008c83056300046368c8718d63174126802f07ea02a4103d1eb00cd080e43e831b111503fe00585e301fe493a100c5471839050e2f6855281ff000432b86110c1231b463c8c8319260c2c2d98adf234a459c2d38af31901028e0008c670166321a005c00118dd000e0018249048e34fa001c2071ab500060058003000236b2001d0fb0402002c001800104ae0cc419f90fb197d002e00191c30016000c051820323c603fc157814302ca47220a1c657212a017400180010cb20c8c6788143003e0ac41f743238006000402090fb19d244e467d80ad0852022434987850e160c8c8ff801f06960d5467783b124b50c8e32c82b1885a17ba157c4392251028e051820323c643ec19d4203801643ec10040a3a1f6028c894800b0403000c92340a3801643ec05141278b2e075207fd21d0cfe3552051c003087e03fc2198203087a105c0208ce919e633d467c8cf1048601541da80890d1e1e4c395920f19c1002e00191c30bc6000432b8659024e002c8f1825504020cf419d844300ba0fac1f7929f20f9002e09380030002195c00580a300ba42541f78cf1003e050a051c5e3024e43ec000922f0675002e2f18047024e000c00080410cae002c29e849906460f2402e83eb07de0fc4010801f06960d5486f8cef19f633948b7802b076210a41ce87070e121c343c987950ea61c0433b86b906e60dc467b8003198e1564020913919ce063c8c7800d03c20ac41578465220d002e30485e30c220e442d38047024e000c00080410cae03fc00583c900ba0fbc00f834b06aa437c6778cfb19f245bc1d884290cca0e64426870b0f0a1a4c04480a30406441464c400b8bc6049c00590fb0006000467a86b70675002e2f1800301fe011c87d80af07221c3c0018cfb19ca33cc2c2800a8403195c100433b8006493a093c127067602742f191e321f60cf60018cc7000233d467d9285234d0cee093809d00060004191928521f633d2191c5e321f6000c6638cfb19ca48ec8d341278bc6000c191812701fe0cf48f1920d06750cf60018323024e03fc2f180470675049e04e80970006331c00087e3193e10dc09385b31b810cee87d80af082e027404b8003198e010432b8cf119f642548d38cf322663664106805519c63264109808900520fd48b080668647178c87d80af082e000c663804119f6094419191e32272469c21b80ff19f20224332868f0d261a543c987850eee1cac3858751194a485a191c00319f60e4466386570c2218242d38ce50b0a0cec8d3843719f20c8c688433b800648ea191c00319f633942c283910c1218442d38251015e110c20b804101fe110467c8665109a022434786930f261e14395870b1965081e1268d368403016488a81430192080404f4203815602bc6894201816e057a093c0030002195c6788d5f2296050a07fc16d21f633e2013c089223a1a3a005c04100aa1a6493b40058b0a30aa001c0490006002c00280ff221644d402681e5231100160058003024e195c01380ff009a00141858adf15c617441a28d1703030ce454a4005801603fc90480050cae46d43d78dab212a10a419d40ff8bc2002c00280010cae03fc6e290951ba6108c8b640ff8016105c89480050842109c6e98db91bc1030e50b922c804f002c00280030002009c904804d018610a421283950cae4502061cd6900b62b240f28d52809b451c6c140278016009c6ad804d23260f2421183cd1acd01362138d65112e359a013c41724ba19ec879400b8006030c0058027226a0132062d0950b4d009e00580050002099419a82010bc20b246a5400b81860014001812700a200040208657025203148f1867f01121a443ca86a10d821c640c08207004e080c6d387af1b4642546d280ff0b6648fc1ec800900160fc40988205028a084c10b8ca90172020a101c91f0cfe04a4028865706162b7c3ef813502664a4c00380c1028a080c1098217042a45fc19e8cd30b6647bc66e4027840e0604002812900a201040618003018a478c33f80890d221e5438c868f0f261a1409386570646369c3d78ca11b4a0174882842d004e32a2191c207030204a402880410186000c06291e30cfe022434987850e161a443ca87190d821a8409380010cae0c2c56f8ae30fbe04d40998009000e03040a282030426085c10a929306460cf466985cf19a20e7424c853c867b337c65e8d3500760cf2191c657024e0c2c3ef8ae300a20244218842d19a2492c332807d19be00ec69a4207818603148f1820703de3562103c0c523c6356c0018127057e285c1a2922c8303001409480510082030c00180c523c619fc04486910f2a1b043508263040e0c8c0c08da68647001409380510cae0c2c3ef81350266001c06081450406084c10b82150bc2336c65b8d2f225200ec048807c840f098c8f18d63030310cc90540c58186081c19180050252014402080c5008e022434b87530ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x19b44264cb38b8a015402982750b7717bc2e685bb108d32a60778490994b118c2804ca184ba46c264fc011037932661a983a28eff1dfc2c44c93807201fa193c30b064d323e64d918323e1322e150803b0385321e8b9870899070534031432184860ce48e58201064114be2978c8188e2141a63ec16f019e04f263cc5cb082531de0b7810498e711c4292850698df06fc0e08285054920ae1a984b710551686054803107f2019a2cfc59f0b421872636c4f50a79177e2ef865c98d7188c32e415d80ae0572633c5c50cb9318e1af835d0c39318602982492231317621783a498571c943a484fa983b095c13d4c1b88c613ea5c1c28305452bce291821c95bf005c0824ad982ea027a564c01d01e52af62f4865c957705dc0824a8f84b209ea50bc09d08b9247e2f5865c923b171411c48e984ae05e419d488b82f2222a45bc0f501fa032c15148a3869a0e5a44bc5c30cb92246083801f074522361ab838a91170994841482b88760e8a413c27f061d20861fc80648fc700840e147df885e0e8a3d7c42f08b91e8e2f3865c8f33023c04683308f2f00841c44795832a07023c9c61f0cb91e2e00e81c48f0b1aac0c447838cf21b5a1edc71507b51e0605c840d01011df61a9838a86af0d641ab861c8ef71b8c36b47798afa19723bbc1070ee3191c168423184621972103c04f040d1dae05291648ed30d6c847476780a647823b1c26925511d7602a8ca08eb701148c74755807642423a9c00123491d4601d91988e87023c871473b8cae421a393c00120ed04be028812e80cf013c033420580a60812098c051026104d60288134873301141cc4063809e018a1ebc05507ad0e5e0228396873b01141ce439b808a0e6a099c0510265073602181cc87ab01541ea4065809e0192034c04f00d1082602982088e4b1e2c3c047218f161d9a38ec78b0e851b9e3c586e68e331e2c3ad47178f2e1c82006c78500191c563c990ea8dff1e4c38b46f58dfe1bd2370c6ff0dc11b4637f86d08d7f1bfc35f469f8dfe1a7a389c7550e751c3e3aa87268e1b1d5438a46a98eaa1aa2385c77b0ee11c1e3bd87688e0b1dec39247038ef61c4a37ec77b0eb919e63cc86788df71e643b546f98f321d8a376c6fd0e091b563bb87508cef1e5433b46cd8f2a1c0a2fec7830bf919e63be85fc801b19e400646778cee0032360c30b02d20924190454382c6150a35cc42f2435067631f819c8d6f016c85046b18076425a1f3c05d07cd021602b80848103015c04042a78c4a0a9a154c62505510fa602e83e887db01741f6421180b60842105c05b0415083602d820c841f016c10744918c461242284c6570a11142e32b850a8a1b195c28645078cae141a03fc05700fd01f602b807c8107015c04145818c42160224bc623092d124e3118492891f188c24744958c461252152c62505490aae31282aa8547189415146558c3e195209ec0590279050602c81408a1f195c28740058792001233ac0010ce91a861ad90888d2f000464746958002322a349c001190d1a460008c808d1f000463e467f800231da33dc00118d9174e0008c6a8b6b000463045a5800231722a1c0510182051c09745238dba14663bd86cc88cb171c32e43ef8b9608d21edc72b08950c8e28d8519240a0c9a100c7530df5047e0f181e71ce5001687d804d04ae001489640898dfa1c72002c04d04ae05d41989237000231b40218c63009a319c0b1825702ea0ab402a8c6f048e0f6c08f8057016e178c04f910b082e001419d8c9f01463204044913b231d0016026910b000231b412b86570c2218248d28201064632042d38004840300046478c670cae321c2a78200823f01340008c6718c6095c32c815b18ba047c0a491a50f460cec643841107ea230a08fc00118ce047c32b815b18ba052447443db80020f6a1f2c89d0cda23b2026d0fb00990f6e63785e30b66324a026c04d05610cf61318126809b00040268c78830330843368b36809b0004641804d067a0d140c043d9832207020c0d1e3000231cc0c088b707b50cf609683cd0bc601348f180011926450c637418380b641aa026c2b1009a04b207fc25f0bb101361e683d902ee03fc1a2833d07ca34e4681804d1b063604021818287b3000464180ff067a0f641e983e507de11260008c6687df33f40008c6d07d605a402880b10086109404486930f0a1c2c19c80010cae0fbc29e849922ce454c64043ef80b6000404e8431041a084c36a43eb8002324a1f2c0ff068a0cf400086571926319c8d28c8f067219945a0418399fa05a4028865709ee19945a081870306147c04485430ea10f6607f8345067a0f641edc001192631bc63385b3061648421eccd552286360a19ec0ff067a016c12f821103260dce1e98001231a31b219ec33d02ee0dca19ec33d079b0004641433d800231b407f8345067a10cc67e865706e614e429f83cd00160c2c1ec85490002195c6338c8b06722a7454a83cf151e103463e8a8d22ce0ebc64043d981fe0f4a1e6c0430cb208dc0ad83cd07a60004633891d18b90f4e0008c72879b05a402886571aaa328c6808149014e0ce40c488a3113a1ac41e891c0872b1a54044437381fe0d140c0c0010cae31bc6398c67234a0c2c0c0433d800231bc1858657067a10fc6d440ff8562000463c80011906178c07f81770002324c8d28c8f18ce) (q (ReplayFast.packedGroup 6 0x36ea8c1c57b0cb945fe2e5807b082945de1a883d49c3306ac8db4def9bda37fc6f581491bf937b66f68def029638626f6c14d028e37b28bac1ad0ae545c68b28e7ea2df1d643a0516d8aae15aa8b3c275069145961da83bb20553d661da83bb1eb1458670783ad1c19457e6438064a2ab172432e4fdf81c212127d6cfad03d63f7a8a9c1ab1a1d45461498de10ad5453e0ee81e11ced343e68787fea297190432a51498db20a4a8a3c0e1238a1b7c3898daaa28b36748e2514383ca07847de4d138b9206dc68982a2a02707948095141869a0ebc1cb443d887a0e9289fc091011e176289dc35507cd44e612280a722b9140e28190dca263066c0e9512d89ee04d288ec3630c39073612381cca237055407e511982b6057c06490dca22b1c2c3a551078df61b5a87bc6e10f2219324eac9d501ba038446649d590ea037c4ea50f5820e005c04f50f388d243c6323861ca1d711b41c450e386da121439c873d0dfa1b842b885f9052943161b690b78ab215aa6d2c5f30bea369285ac36b0ad542861b68d06a12f056c0ac803501014246387875ea11f191c25c5089850e03a415450878ab21d5c37d85b6a107172c03d8236a0fb00e404250779caa3fa41d88feaa0d73f647f685b31fe93f962ac8f6f8ada343e68787609e9f015c02d85c9036e08e2792c5b31fc93c5e06f8daa9dcb188c44b4ed7835215ca760c05d00b2142a6f4c4e51ac920ee334883a9bcf1c4c23f4de59e463c540a48ebc9b8b170c6e24de38ada378637e86dc9b07015c02d82751b05377e13e90b49bb709f41494dd980c20f3c77a4dd789c233fa6e9cf1f02923ad26e8c4d90c99373619a83449b931b648db4dc580ba015c22a84109b8306a46b14dbd812a024c02e833500991e3e389878f0c9936ee2e0865c9b7315640ff85b89b6b134c8634db189c633fa6ccc05d00b236626d6c63b056936ae23084c3090136a631d84c301be128485b84809b4f005c00780f49b4b12046d1c2931b3b1b8439e4d9988d614326c8c0571b1b01640ad4adf81262b7a6c5c58d0c39360e2e282369b031bf42b54d7f83521ffa6b1c5590ad9357e6af8d629aef3d5c0a58f0a9abf357c792814b1dc9358e6b18f6e8d071a0c3c84d6d8c4a19726b5c05d00b211c42864d698c5e0a0416d82931acf1dec15a4d658c7e19526b1cf17029a3b5a6afc14702923afa34cc699072d356e12d819903a935566a981910b5207026a9c25521c9354601c80808343067c0d0861c9a9f014c11f91ca9a9716141cd454180aa108c38a45218a8214826a3c50920e1351681883bb2081350e7a883bb1e9d34fe21e83a89a6f007c668906301e934d62708ca988d232a2699c5590ae134be01f888c9a570fd41f98ec09a531a743b74d2389ee0f5268ec03b01f10f5e2d983d69a17016c12e809e81ab035486e4cd3807e008a668c5630c8a187265bc2730b9601cc11b484d8b02171c2e48084909305bc067810c908f10ec1d446c9886a1b2241ec64105f21952419c22f104b02dc040481b80f6057a409c257066920261a488e90aa51ffe2ab856c8e471be43ab45bb8aae441a1ffc4710a1103f6064813c81ef03f400880f6871f0e3c42683ff0b762124391882500a20154273881b10251ee6235848e8e47195c2dd88490c3e0154027865d0b8232dc2e1883d0ee62024387840106d61ffa364c35b07490ffe3358832871f0e3c1ff87b8871f0e3c2dd88490c3e1b2441e85c90cba334c309848f10251b262dd88490c3e1b2463343ff8ffe0e3c68580d90e4620f442383ff1025211e2478cd10e96146468c43ff86da0ffc26b84848d930e3c3ff8613108e123c1b68812871f0d9c1c786c910260df441e8847908e15643fa856b1a231c643b746c9871e1b243dc85cb19a716ec424861f19a6209467ac6570cb9334e02880551037334c65246c98ffe342c06c8367071e1b244098cf5106616ec42483ff213a120c40d84631a22209267ac4cf07fe1212364c37d107a346436486fb19e934660278053197706a4110438f90120e3c1b38055009e100438f86fb1a320dec65d4d199a1600f41c487238b7616bc424438f9012342c01e836701b21ffc02a804f10260e1c1aa840100a20154391871f0d3a1d1484e8485194a206c267882518e620ca1c2c385002a0e3a68bc0b90101345601c840906aa0e1a687c6e10521342e2dd88491a16204c30f805500a2334c65288250cae343c32e4d138c3216021ffc3ff0e71344631f84710a4a31cc25c83e107be0e92687c7ff1a16204c02a804f0b8620241b484010e3e1bec65b4d0b8922334c6684d0988d61242683c7350eb215ac2fb847e9a0311ac24a449388d2124a67fc469092133f614182a699f31bec3644cf786fa160267ac7f5108d33be86491c499c7110c25d854a99c3145427f4cd180a2015422f846b19a1337e0288055194a118c3a4869d0901337612e833099b71b343964cd781da125266ac5610abe008a32fc26f0cbd334e1ff874a99a314044124cc981de0aa2663c6d1044132fe13a85ee997b09fc1894cbb908e20f43fac05500a632ca2ddc66910990ffe3858cb70e0a015402785bb0f720ffc3fa4cb780aa014c2e0883d108e32ce2ac85bc8b77014c0278519043e09a4385870500aa16ec1ffc44307fe202422a88330cd621322ddc05500a616ea3faccb30fea) (ReplayFast.packedGroup 6 0x33ce926866d19e54936594867117ed46ae04d8104a2f745ec33691aaa48f491c925c66f0ce219a45a55247a48e19b43398c46a48f2d7c3358b48a487490c922c671107d490e507866d134d490600e801f042202748f850f38132026c879523f803e005407c523d8b9e308a91dc015038548e606c8292a4070c1c68f51f786c647c28d9c63f097143268648826a2871c4c3af51398872097c879512da22a1402879c211004247c285ec16f027d40363c386d90e6a0a4c2fd8480a013194c7194d439a8638227e0c0a9040d0f6e2a383da9f7711d430e4fb988c6329485e847e9f6f19a44534f93816a009a6a2cd451d093e462288f8b887217ba7c3cf870cda19cc61d4f8796a619ac5a14f7b8cda19c457e4f79954219ac54b4ce798c2339c33689fc997b32f486491b69e873d0c7bac66d0ce62f9a7a1cb1f0cd62ca22dfc55b0b9e16fa79bcb350cd62cb24cfcce713fa19b44cf4ef586da4272777c66b14193bb616d8dda9dd70e04769c1b90b0139ce22a854e9c9346cc5064da995da19a45754d4b8cae1e4a67dc36d1a6533ce3348b2699e319a45a94ce78ce619ac4d444bd899e134425e8b7c99cb2f943348be699b719a44794cc793f6320e33489fc98ef18a4317898a98c3269c41fc669135120ce0b48c609063013c89c4521883a1482193c249064d20860f391428cef010c33b481182d644b2405c62321e520062148d4a8f7702a441047b788c236a23dac02d19051d9e12487668ec717343b1475d88421d723adc24b0eb51ece01691f68f5b033c63b4743816e1d0a39dc0010e751eae028865700aa33cc84a8cf100a6339c8f18ce524ba33ec3088609198d1ca632b8141003e04fc04d91f102e2013206bc17301ad14162c88cda80d701ac282804f00aa17142e087ab0e5206fc77a47298b821714394471f99360fa4235835509291416282806b009e014c3d585c50b8206fc3948eec8a0b1eac2e287b307e214140098015041602741f445058f5617143d983f10a0a00841f4809d041914163d585c50d6e1704035804f0416071412987291be23bac0f28eee80d71eac282871f0f5a02e42a780b7011e1eec2e287b307e2015402780530b821edc0358801201e40347c985470f6a202c4184801811e1adc105819310651ede02a8053010a004c01b820b0e523eda3d6c5c50f6617041f88081006a00dc39480551c923cdc0878f8a8e3f1eac28287b307e21eb404880b919360fa4010801506aa0d8428485c5100202140aa84950f5617040e2871e8f5b1ecc1f885c51aa202040098015006e20fc1f4809d085a082c38fc7b300a6170438f87291f763ee42a78f870a8e20c41b788108e5306ac0d387b68e3f015402784010e3e1ca437586d119f21eb23ddc7b300aa013c02987ba99f301440298cbc907f005401a8d0107d920060478091041600841f447bb8f76170441f81ad04421b3c387840106d62002282c5c50b82141467c81bf0bd2014c02a8fb7201207ac7334cf98a0a1eac2e286b71ce6023c1058013032617a4419c055009e3b4c3d983f100a201540428cf902aa20ca739c7ab0b8a1adc28285c11ce617a40df804f00aa3b4e77a920303ba3c22739c6b70f660fc40408013006e00d41058253106533e667c8f78906701544198cf999f239240f28fc099f307740f08e7290673d0c7c8810f1cb514163d585c10f6617141f88051009e014c21b83e91936008400a8505038a083c7698f7510663dec0f58e1e998f16142d3838e8b5716ac1c747e1887612a464c47bb8b8a1eea3d6c04f00a61f843d68807835a08823d9c5c10f66170c40347b38b861eca405c7f5035a331c3ba47b38b8a013c02987b3035a202c1108cf90fe936ae0708daa8f9f139c32a47ab8b8a1eac2e087cb0f9e1fd491bc76f0e323702919c25503b148c60d4922f83e61ffc916c7590d7548ae00e8011038548960638011003e488e67f838aa44306440eb521d98c6317290dc0b9010507360c781cca43300ec07d4f8386de34ca6bbcd771f05218e31b862d0c66315a281c6470c8a0e9a06bc0d70a05217642e886306de217a90bc193038148562358508a42705cc07e52118152107c103520f8aca008a906c3530fbd3efe2ca843c8d6f066435b4fad9f5a07947df520b819e440243ac87510b606ac4314875834e06a443a5141818e0ae40824cdb8c16180c3088617033609540ea46cd807201f2223c3b907f200c4054841b069a336c8a0870922b21b34397837109a6111a66dc3b907f200c405484c3098e0dc466d8446a413130c2639207899a2f92902c46308fd14d627a8534a3af06f42c04d4fa3ae1b146a75203809e015477d52018cfe19728fdd17300c53efe0f08fbea3ef05348fb467780a6063c33b51f7814a01928fac617092947be27984f108d212528f2ce351c720eb471b51e1a0da12528e4c57f0551471e39e86e10531470e8e18e7f077a40aa8e1c3b7075e39f28e0c6950cb946d61da9040a34f0efc81c51a59b860eec6d751a3835a467614c91999bc215ca8cac703078d464e00283cc9f3b3e741da8f9e88cb18842324dbb8c4636ea8c8c57f1c01463e36e86bd03e5463631187a28ed701443b551898afe322a7b9cf7303c207ac80285ed1fc53dce7d88fd303ca17b47e14ee9876240ba76dcedb1ee6052c7744edb829a051c76d51878c42))) (q (ReplayFast.packedGroup 6 0x4f06548831d144d4efe18d831914414ef632093bc8197032c066861c94d718a453553bd85160b429ddc27f04fa28629dcc09f00de44629dbc62b18214c16177930484e701bc1398236a767135c5c34bd997b2135c9d94bd997b2132c5b953b5a76e135c9da53b79636132c57f53afa75e2c9a9d8c4d927614ed62618b00a767130c5bf53b1899a2c6a5ebcbd709ae130c5be53af89862cca9d6c4550aa5323e2088c8f07ba421249cc4d909be24e25b7c4d909be2dba49dc4cd09be24ea9d5c4d717392f5e5eb84cb16e14ea68cc829093170b8c4c553a785ae2a2a9d2cabb09714e8e83390b4a743156485a539f83f20f242de539d92da06b4503539b86a60e9a9ccc5590b6d4d6621c9358975b0f3c5d653978c9633ca199c25706654e563c3864ca6ff0dbc9bf5393809639329c8c66d1281438e07090e2a6b7119c9ad538f8cda2c5a58ecb1d0cda2f7a9c6c9350cda25ca9c5cb9d271319b4586535da6ba48129adc63b26b54e1e3a487191ac54e1616982a294d718cc31a8a6aa7070bf41a1535b8ab24d6a9c0c0910a794dfe1b68b64a6fb0dac76b537b88c6119c5eb444f88ae113c04f537985da0b8c4c150cd832643329afd35f05214a0e0d692831a654dde8578348a22b16dc88a84fea6eb190c30e920f8ac6483a9b9d2e500454dc61bb8494a6df00fc1c4936d804207029b5c2e516bd4da60258e42934f0bc44d353678b86105237fc47319a11a1637f8684a4a349449a64d4f831e08fc6a74d9d9b3a120a98ad3150dad4d960d69298a6c709f416c92a4a6c3450c7c1535f9bc234ca9aed1431a65379e1b784611bce3e0a9adc1ad04fa19e43ab8d62a6b3017404f53578bd20d229aac12502b14cd602593351dad4d4e386875ea53306ac48a4db59b6a4a6439c535186da2e9a9a7c05f02b54d362ac85b8a6971b443b05349a47248d29a3c1ad1fc948c60e59230a68b1b6434d5343839616229a0c43906c247c299fcca5267b44542db533b8906450c85b5339879e0fea99bc1ad25514cd63af870d078d4cce8a18572a66305640ad932f806a03e2996c0e11b454cae2d78ce4a653136c2638b68a64f135c2618b76a64b136c5b8532381361172990c47320dd4c7e0698108a5db4bb4262531d886e326a98dc4730c394c662168c9aa62f0f241b3840ea62b1d1427e531381d606ec15452bd84fa069c95e50a588ce144c85252a581c24a92988c3cf252d4c3e21b83e8a61b0da484e530b8b523102984c7050e714afe34e92bea60f004c01083869f730f3c7dc530585c60bcc4ba5209a12a12e21c0c5c7002a01dc1c09256a40f134c26b8b8897cf13745f344bda40e12f426e920917ad481e90393072609481e9038bd2a60f130426a8b76a5f70bbc17392faa60b2e2425f8c02a60713c4247530185e626a28c1c62123054bfe26684df16ed4bf602c815ca35746ac64d52fb85ae28d292bd25708254be617f8654a5ef0d541f4523988be17ec91c8494a5eb17043c952f3834e0a42978c46909c6123a977c35507d946ce23491b2a5db1c743a452eb806a01f2777c64b130d27e677789f8a5d30b945ad52538a2a494a8d9c4e32365307e60f866b18694b9e00f801501e54b9632285650c394b8e28d85151805048e0258122a5b3185c30692d8a5c301dc1bf8414a5b3073c2d34bff8a362ffa2b8c6db0e320a5c96c8570a0cf419c32652df86aa4b7601e8388a5b72c640308936979318a43158bc8a5b30d9c06c8494a5af378c14c52d58ede1c842c452d388d64b4601f803b0929475e2e091d683e348b40f852cf8b861e4a7e2c6531f894b365f08d7f129d32fe2e08c9b07da10b421c8cbf23ad4b2e2e28cbea593173413485eea58f1bf46bf52c588c20db48628de79bce1d7a961c46117f53ee61b48fb8968719bc3388b42a58319bc61d52bf81c2120295ec2d70521447688e887aa5772e7495cc66b171149b6641926ca56f31443368b50a56b10b495a5275807e0e2a683c36f1a0d261e4c3866924e94ad622a8c9aa567024404e827aa563037c2404da39b46121293bd2770ebd4abe1b7856aa55b273433489caa5571b7437e87fea55309f4148526f99b649ba953c5591bc54a966d18daaa5471cf434f8122a54311542a5527da4fa26a294cc559253142462009091216d4a7e2e685eea53b00dc04242db84fa0b6c148511d8cd221e21b0c361223925964b9866b12c94a6e1b68b66a5331bf42b651d7804200548eb5289813a024494452978ab6173c2db52958cda280a949c06108014a4605d827a990719bc641528f8cd2280a946c1ad00c20882945c6050a11336e3378cda977b2ef43358bce987331443358c38a51309ec7c551d786c60d548eb5287870e1602942c03700fd1dee159877b1bb54a0e6f08296a4e749cc7dbc6711f6d49ee3af87610dc21c4c93d8296a50310b42a5527f885a153a93ec5cf134549ee2fd8482a4f302e403f52778e261212672cce50cd619bc5fb52758cd6310a939c9010cda2292938cb170cda2f3a937c9010cd623c2936ca0f0cd627ea7c5c42d1f1549ae0d587fea4d310b41f4526786de426a932c35b086a0fa2931c2650bdd496e339866b0ff5496632185a6a4af47c42168414a4a7145c5fc4cd786fe335a928c76f0e3242da927c0f309294936926866d0cd22cfa926cb410ce230d23a6c74d0625) (q (ReplayFast.packedGroup 6 0x1d4401385c10c42505c923865d08aa195ca0ccc8f0a954f2e334867109be2c3a10ec1ff04394a2629283fe95e716a42e08fbb0ea2009ca0b8455082a10441bc928923fe35b49e58af2a82f18842e087510cba195ca089413809a4c8e60e941295e74c8c579541580960f0a579cb5f12e6283c57e901d04d6069c57993eca79719a49e5917b248619b45ab8a9f0ab6173c883c1ff27da441c2dc5413a32e0f4aa08cc9b25664fda991c67116b24c8c31590f6a81f14942a6540d86f64fc623684949f771d449234fb58c863eea12ec5c104b93bf68038fb504363bf21edc05d07b54e161e99197009909ee045809504f54cc62e086210bda197432b91ff19360de420a4a0d9326282450689150ab607fc2de5323935224dc0d393f0a37f19748df815aa3af475c1f4528783fe0c3a8f4c08d264544460b78106a21f09ac0fb4d158132444260ec79918392a3e89f8a8e8ea3009c2e086210cba056c0af8751233e48a23ddc0310f751d46310865d0c2219dc3a88580993f064c107475182b6057ca01919f0ea20d0a4c4c2df05d626225fdc04b1d352eb60b890dc8e87007464f46d397f62eb4609467782b6057c02c94030192467c01e804d07b70d54011426d87da157c1aa858084bb004c0109286823b072c5f140ff84ea08ea013c5c100ae03fc013826d023a097401b81b727be153c2a984ef0a5a14ac8579377068a17bc17b8265066909b62e0862101de197430986152392125208ec02704da1704310865d089213cc34a83db023a19fa1edc6210b82197415081130b6909b601380ff04bb1704310865d0cee18549c2402781fe1704310826d0cba184432b80270b0233dc01c8cbf009a503419f83d3232e08d412e910e804f03fc31085c10cba009c16983430e8647a40058053006e195c2249167069206f404080210322500c1f8867b23260ac40218247220a47c439d81630d26028c20b83da804f03fc31085c104da197433f80270da6184c0aa857f0929009e31085c10cba47a400580530cae04b402682490792441465f86750d260fc403d837d008a106c8eb868f0e760eb40b680a3004d09b62e0933104da03fc310865d0c22160468a804d05a60d24897d12f23254cc607f86210b82197432b803704da0b4c9988cbf009a50363a1916701014cc631085c10cba00dc03d81bd003a500c998426d81fe09b433b540b816e4f72a04c275046a0d14a03c25d04212f96267866917c950169f489128cef1704310865d0c2219fc2c08d15009a0cfc1e986770da747cc0ac46779a2a0134886909900f6465a136c0ff0afe09b40638d1c840b16cc102426da3d200dc19b85c10c42197432b868f0cfe002c2da8033280a06f4109807b04ea32fc1e9804d079a08fc874834f0cf605648be910d04da02fc33b86d2a80b0564a01c021003a195c86e910d01364ffe8ff804ca6430b440ba81068d6b188435a862127ce4c829fece85202e07947f840ff8b82188407f924727fa197430a931327be4ffc0728553280347f42a753ffa1f605629fec9a727f54e060469380a7f71704310865d060e19fa9efc4551a2d4f5613081d4a1e31b2498784b8a03f09942ec4137826e056280ed3df12e51d6e57e831715151ad614190f085d339d480e83b1203d03fe07f85a90b821884109807b05d2197430886570b020fb4114822b27aa0f34026800b0bde0f4c1f5832d226a08fc62e85b3055a19ec348818f0eb61ad410252e988f204ec974937ba61e1432974c5070a120fa409d908aa5874dec9618bdc85d301ec07f85a90b8218842af8581036e08a4115865d0cae002c183867f05d24fdc9ea83cd07d616cc33492e8a7f304e428453f79f16326a07fc5a901fd4fd683793e127e94f3e32293d30c394efe9df93cea7eb039415253f3863228429f8c9a9236e2a829f7c35327c14da655081ff16b94bfe0d393689cdb069c65e48219cda390c4108faa89bb137497f52e9a5d2282a9f6c1a7236d4fae069861ca7d326440ff8a0aa7bf31640ff8afc81ff03fc01c93df016e0204204827b04aa464c23253e78c8e3eea9f2c0e500454f7e07f85c10c424f7c1aa84091aa202448ff865ca7c70c1415153e1850a0a1c01153d186f64f429e9c28927a54f7e07f87810b824f5e9eb85eea7bb44fc2f7478180721e029edc09b07494f6625884a70c394f5e2e0862127ab269432e49a785d219a44d353cb8cda24d2736d3cb1cd903fe2bf80fea7a70a2c011532584c607524d2d0d9009917ce2f9847e81ff01ec2e0862101fe0d5467a83ec81ff00e407f80570b821884992837b0cba0fac9e883070cfe269c17782f113494f46077927ca79f2a7c18e8a34a64b00e403d85c10c420e1c0109325046a084432e825d00994c9613781d523261972903c2ab05520a0c1824be5a40e4c945f2527da1120aa41428022946728cc2e78a30934b49f44d253cd95f2173c57a53cb83d6077472a53c9888a0f1a9d8c0ef055503fe2e080ff0bc608d207fc5c10c4203fc04d843919ba013432e53afa7624eba9e3c4670a36127a9e2d0630046039c24844cf899e2f9e9e28be6a6d701ec20853018c360b42174d30105d24dac507530196be0bbc4d442e985d24c0250ac31906362852267cb9d17ee133c62353c589aa13445c5532989a64ca2736cfdb104239b24d3c2eb134d4f0e17882df1469) (ReplayFast.packedGroup 6 0x1e5e00987969c1f00d40424e0584c20aec8984dfd850a0a8a6a3c37d091d1d463a880228567072c14082b2926324c45aa81ff15352b2e90383069553196411a93849547190c518c4a7226124660c88c8a9207188c67a486ba7fe0d5402648539bae13843f0c03d091d1b0684d846121711abe18e8281061d062e357818b02963db2359c455081d1abe0a6818a8d5b05340a38ed08d571834980454396b22a6c18e8a308a8309840e943cb83fe2a8c1e78aa8864b097c108431f86162b2a161c42f07510b06160814b028e3b9a160ced9029a3dc20fec1fd1d8508060fd8eb683fb3ca40a48f1a83f73c4c0a48f2083173b8c0a38ed48313069c0d48a0081b7036c4c181a71231036e0d581a9120502961508348805b0a843aa400d801a017c01680db014a01340a1c3d32246465a097c74301e504460ec81d50582066a052c0a518d5036e2468142814b029400640c180360e22052c48d00d3179c2a9402d801a123478e8552801b00342a9945b0a9900360348111014a3c5402f815f005a14fc19b812f1bfa375c027800d0a921f84888907323fa007406d816303121ab435986ab224a45cc10080c100ca018c27a83f1042651640c58e8307ea3a020c5c2ad009e0af415f81fb1d4a3a441e5818a83f7013c1fa8e9d1d1e106c0c5c6c103161c5419286690f49062e11e824d0416394206dce251c4238a4022841b057a0afc7118e1d02ca0934429400d9bae153c906848700d204440528f15005a14fc19b812f009e188c8888d47001a058c0c486ad0d5644948b980c10a860194031818b03f6011438a80db1d0213dc74341fb9d4613dc74e418b87963a9c2138e9c81b7084c393823d03fa036c73584f71ccd036e105801d03420b0c084400d814a375c8888069022204bc016805f02be3c5402783370a7e38ac7128e211c4e059c022835103121abc35686ab22e61504031823d0426036c006818b03f6082c70f40dba22202fc06d810922020bdc711886b063e21ea6fecdd709ce4344166d0730a9904be08780699e2a0b342a984e728ba012c78a8dd7059a154c273945d0a9e14fc70987e11c1e106c02280a5009e0cdc88891fd1bfa0074008801f017e058c0c486ad0d5644948b98715025e3814034806307e200bc8c883889c0b08f410981fd1c09517602f815f23da22e2a2cc43722750b36a2c86231bae16d4166545b9bae15240bb849108de041aa2cc5b528b10b360ba9441020e0b141668329002e004400f93eb089e15d41c44f1d88063c7278ac1450c463c540a490670f455166311891f06894bde2c8861ca0cf1ca41584f1d885a4bda78ac6230aa6139c2468f151e3a419c9d1c5c50b8624fc0308b64a0cf154c2a787e1091a13840a4814d222237f278ec14d0b6a197278ac14d0aa612342da86230cba19a42a9848d09c205340a494591e2a154c27083671e3a17c42fa862f0c5a29b417b89e705261b7437e857b0ad6302a78ec55309760d9c78e46ed80221bb278ec5c50b86170478e8061128225ac4b8855927453c765e68bc50ab2419c2b54dfd9e363c741da8dfca8b30b4c9ab545785020c4278ad45722223c52a2bc119222237f2702c20b1c0951560b9813ca0e705dc08546ed803e0e22346c6ed0d1922c645d88b10a2a22ba477c17720e5221644281cb11dd096e0cc825b03a5514ea1881d901a6514604c8104a89f18f431f944d83b202640855111819e44421d5c43506b60eaaa25c1bf07b2512614182f700760a92a23d447169605f44535447830e05ec47954458b8a08d2a21c0c7021151060ba810aa29303848a452818a4e4a04283543f81c6376a0e2c03f038950f607790d2a5474a8c242543b886e0f9aa0bc625282d50e6831848e8a3b14741ca543786560d1aa1ac2f721a550ce17b8b82a847156437e870b284615b2945c6571ad948268429208a4bb497489c928b0bbd50c60cd81d6a85f10841a88396818303040b18130a85b04948de542b84fe19e2a14ce550b0a39faa13c7230b1550963ac876d0ffe508e9a681a503f208d2193c169064d508603d8c789dd7172c7754cf78b8e33da3dac0a50f69000e18a804d000649740234d37804234da190c1650641507e316864ca83743dc8e253fb807a426407a53d18726012c750533189de364a931c0dd2389435e3ac8572a167119c09584fc870f00f41c34fc1850e0a9266ed0d721664712579c25724c51fe602b805d08251d469e993e68a5f19b43fc441788c6120a137c17906610976283850d0a5e05cc04f40278b82009c3a88af327f606dc2d482391ab609740db85c1047609bc1f882390b52084c31093132836007499885ed0bc61b2404d841707be10dc6b690dd19ba1a5c2e9804722ae169434982b102d600bc7e0425d804e2bcc9fd81b71e9e09bc12e838327a150761f6804ca7f71d444d393faa837104433b891ea7f71d449fd5411807a03e29facd6b25d2008a3adc75b16bd4ede04d916b9936013212ec26f0b8208e402d86210aea09748b5865ca647158412e436588e60d92137c5c1047208ec2c0826f0ac2084298dc6472635218e43193b693d3274c90289e8a62708e411d826f04213eee0dd93f495e7009c3a88af305a6506c7dd85c10c42197430a865726260a9415180e503664c8c02692b528220f6c20a541b8ea2269c579541785063342579caf30976)))) (q (q (ReplayFast.packedGroup 6 0x27c2198ec6810f033c7588169017e005c00e81611d9a0734050947f013e3b1c2178431085a3b0c7658ec50cca13dc043871b0eba04c61088eb8810f51fc76384311d9610b476284f7010e1a8c36a81310a3e05fc75941cd9d9a033c7588169059e3adc0218051024e1414361839522ba1b548ac81cd093214847618801009637aa290c499019e3ac40b4801f096e12bc7658ec90cca148462e8ec6839b033c7588051024e05a41678eb700861b0c8e59103003e07342c283a71d8507361678eb7003a05841088eb9039a0ab408546c3885610a42128ecb1d863b1425b83aa8a0b058428286430c8a042a282cecd019e3ac40b482cf1d6e010c02880d301a2049c05f801f0022007464b8c950c3a15741088eb9031e0c2c28287670412084c2d98ec50d860e543518135038213d475a908503523b2c3328af08d87007c215841f08523b2c7638ec3096e1f7a282c051024e02fc36191690d46479c09a8429084a13d476190951d890b3e06980d1192e325496c82cf057e187475e85051bd54b6600e81d2824f4b6411e801d03a64b640938ecd04a20b2475f4127a5b208f400e8126a5b33adc1238eb9047a0074108507982ce41e22d1c28925b24b92102c24b040905866f581611d9a168c75b81e528ed51fe0598eb295470eb44514a31834208422d1cdeb1d66026464b8c9502c22a8c08c8ecd1d7a0afc0ec947f0b4628c29f8c59d03a905860b08aa39d92046c75941619d66026464b8c9502323af40b08eb7057e0764551947e82c3026ca4181191d7a194ca438ec30156058402081751d7e09440b78eb100a20e5436a915d22b205dc7658665291212649f85489809620029f8cecb1d62058404d84f109de14fc90a851f09ee3b148f8835527e1521e2578c99074613bca42c35d0929520e21581771d9552062f68ec6a8ff074c00e8108a8ef178c75d547581a24faa971c66925c505960b282430e2951ce2f080bca8e3014c124915c8a0b07bc2828eba99a70d5c669546f82ee041a9dfc1e51bd54cc675881631d65480e67791bc9b17164c6c550698b86425a82bd0691d360ed482b5069875a0ec47544f658546434c6f2c03b01e92bde672926d01c649ba0c5c18b1bc9150e2a18af7062e2a12695ca8116a60c5c5784a1b943628bc18e8a9894370c6c18c8a1a943b150c18d831914391d6e9df875a9a4b28b418e8a96993b34b469283f9193925964b2866910bf19bc4b3485b9a56217c070885a9a57037406f890889f7119c27d4cd99a563d721f9c3f31eca0fdc76343f387f20fcc76240af815e51d2666c61f0c46329e2a784f28d13169c2d8419984ea0c1a057c61f0c4a09d418380ae822b41a46ee40af815e51bc311862504ea0454682932f021e333208ac61f0c4a09d44d340af833202bc08a85c5240600a430f86230c4a09d41098307134e329c66c80630d1245640f08d3b0bc651cc2ce8d9b0b06362420f947707361264266933099b3187c0a294708333187c3128275060e269c2f68d8e822b171490181a5047251bc310861f0c4609d42f685b128fe07846a4859d0332370c1d88db3070a10441ed803d19b2187c3128114a8ff187c311862504ea0efc1da8307134e364c6c4947d895e13baa3dc03f0719329e30f8625060e269c6534115822a0c1c6c754798c3e189418389a71a3d03ee01e80faa40709d4a3c946f04ea187c312947b0232480aa3dc6230c4a043c68e8ccca8f3187c3128307134e3412a37c0c728ea09d4312861f28dd51de310861f0c4a2e3c0d589ba999b187c3128307134e3332a3ac27518e951ce6ad8d53047131d630f8625060e269c63a4ee380723b8aa38c6230c4a03dca37c307134e34140878ccca8db233c0708876a8d7038406f887aa8d300c43b5546786320c6c50c5465a8ca232426b88aca8cb132c26188aaa7e70c6c9f9546394be2b3418b8b2895af2b5c5368317166951864de866d1329517e09590bea8bb5174587867317155176336866b16094cf6009802107154bf607792fc8903118426084809ed3171c7b452b188c64ac27b4c37d0ff120ee337883a923b015c02d891c9e3f003c00c81c289f70f3c99e84fa9e23086410b8f2e9dc3015c02d8ee1046d374e6e98f109dbf3b7c7b4814b1e3d3b8602b800f00b600642e481c30465148e9f6852304393b6e0a58ee09cc3287c8db41fd9db607f26f8ce611be208546f94e61842e08647204e519ca216cc730545b891a0e2a8c7d18f05290a36010801f051951662e28792a3eb0df48fa8cf6a687007c23b93018a1a5154283521387be149c2834ed38b920e0c7695197847202dc03f51918ac206c467b51318cd226f2896c3b51a4d445631184eea17319a459a5069876a371a7e7c275037d35e605780ad1af13dc64fa81a9121d1f8e01f87e30715258e0d581a712c53db62fc8290822f044c08b8c649e4319a446a4f1b877a0efc6d94f1580e608ea649c40d19253b5600d8ed49e27038c45c4ee782f21532771c6210c461df276cc8d301c221e276ac6210c46196c007805d08220e32768c66d182d3a9e0708a069d4b3a741e790690bee44b274ec3cf22293a4613f8e8f83fe0c4a735c6392685399e037823a9c5706ac16b827d1fc938a625486a09c4f09848984e258c460b440ba93eb1016041a711c50d2426141a70fc315061d387672583b71f9d) (q (ReplayFast.packedGroup 6 0x104274fc03b219d3a6601c835508120e220b6c16d0cca41ea28fc51f1d2b415c1db83b3075e3a6228fc51f1d2a0ef41dc8e9e9d2b414c1df8e948a3f147c82a5171a2e240e2933c4e70a95465607680e7241d45a613081d887834d4c1e0505989c645040ce4e498b8a31aa159c63905652ba60c983249417171413a916901fd281628c822293f3049428647418e8227e20d1c1cf034527fe2738490901320241a149e38b9631aa4ecc463218e13f44e4c0d926a915762ae8cf69373194c8b3474195d2282c4ff89c913721d042a7854d088612ec27284e70096278c4ec8369261a465439c49ff8e8239ca4f7c36f1b02499a341c64d0d0636b23a0ce490e8237a431f84e50b5e27bc4ec93ad228127be3a089b90b5a28142d789ff0a4a27bc231836d0aae360426b847e9b03360439c47418b5a278c82c84e713b211844dc84bb0a22281424f87410e6a16bc77a89fea0b326e482c85af13fd41664f19059275a272282cc5ad140a0e4c2ab836b216a1d7c38684cb2829147e28f9058a753195c23592d30f294e461c2838b00721042994c55b0b9e1622298c53127f14c9e2b2821097a706dc9034b6989be133426c8b6896d74ca49938b6b09962f4a88bc053222d4dce01e945aa6d71d0c90c4c63851a318a998c0c727494bde13f8296a5b34aac14c52d784c2076a96ac2f917054a0e17e82a30c1e195293cd391124945062348cff091e00f41c4801f06b20d541a984b902ee44040829141009a202a35ac2830d6948f635d81f28d1b0a0491a437180620dc434680649edb06b43ac86d91eda15b28e6c36701b24a0a8b4c1bf038617148fc4d8d895a4442137c43f02f2056c1378d8d00b242bca39426f84ca09ba6c6cd8d1115455625690729133037407088989d2f09fc9d4471b886e1c6a0b0c42502c10fd674c83f51d2d440e01e923f0715085e02f82171df9430e17882df144941a663183a29f1b004c00e80f49f1326ac1b789ac9f0b03ac072920e9edf00f44464ecd85423472691d46d01be03744eb442d862e0c7458743e7885a0f9a211c4231a453b2e0ad803502b13b26141941726e53b1e2e289029d8b33540db843c9d8700d493c4ebf806a01fa75ecc63074d3aee0d592d69d7319bc5df4eb78c4a4f849ff861c9d6b28545144e318a524fe26aac1ab1aaa0a62716ce2d1d6a38c40f08f8c9d6b07ac0ee8e2e9c5b3e2471681e51f093ace2e290689d63007400881c0902319bc408864c984b30a491e8c249bd727ac4868d7f13d9362e1bf8494992b5124a194811902218a42fa85f11842362c6148c9513e606ac1768f6e9aab37842b74c958c5218bc53a864b192a50cc9264c958c4e18a43168bfd0c5e29d43158c2f1b1630a431282831bd606942f88eb11d6a169c1c88b8709be012c759836d1aaa3252759ceb30add3ad675a804b170d3ad661481a51866358c3af870d032e185c5c38c290c96137c64a83c7249a110ca1a92cb21853ace3af870d07853ac6314862b185e16443148c29034a0bd40e48eb10c5e29d43158c2f039e0a0c312882f0c5a2ff432593e7004606d4a25924c9d63000461981f3245a358a6f5c1a50ac60e7c98d85a7000207246198d6305ea48b40f94d8b8c5218ac2d48c2e9aab11a45ef48118c5220443158c2f186616a431489f318520bb42fa8c9783563f9264ac36706da2f7c270848e902318bc3148a750c96204417b924c902318a4313862f14ea18ac61785d70baa3254408882f15b12046314882f0c9620449264c958506165c1684811811a4dda400c5cb04751d76141943305ee50d41a082d10076355238dc35523e11c5638a88cb01ba274238ac0df01c221ca202c42d080a326a36ac62122a91b0e94b855b25a9167e04c81d48a4309d41a0451fa0ae0eec750450588d2351a260c0e3228a121221ec5c90b0110ce0ff86ae87af13049334395899a193219dc1b501e20aa2167c0b900f901de03b837f082509662e5936a84a7186430582d0841310740b68714839b102497740cf8162033a0cdc4051a2e00549344161869e0f5a098c4a9017f165469f404980923adc6f581e5026101266f5804902c202fa098c1311d7505fe6a991cf0b52512a09ac5a91aa504c664b8c951579049e0cd81d4819f09148ae40bf9d66041408c82bf1d79021e1a98fbe8093021c0248ecd04c63adc12c8432809304c404380cf1d62014406980d1024e325c64a817f1d76095405f8049026a166476141359d6e010c21491e728fe5202024c0bf010e05fc75d82551d6e010c0678eb10262014409386c323ce01246f540bf819e3ac4043817f1d76095c75f82531d720c2c12a8eb7031e04c404e8127017e007c8b49125041204d42d984f523e23b120bfd3bf1d6e37ac00e80d101a6325c64a81ef1d7a0afc0eb859b25ed04c60679330810f0b3c75b80871d7e37ac0f381e51d7a473475d4087819e3ac405f801d010e05fc35181cd087e10e40988eca839b021c06980d1192e32546c585d9010d04c67628811061604c20bfc08702fe033c7588169059e3adc021805101a60344093801f192e32541ca81cd1d960cec20d84191d863b1425b859f07550cee00f80d101a6021c0678eb102d2014409382cf1d6e010c0bf8395002e05840e68ecb1d8e0cec219d3bf1d75073664b8c95084e3b0c2cf843c82ff005c0b080a128fe) (ReplayFast.packedGroup 6 0x4fcca6e8683090a477c3118ab5050222ec34684bb0f120c542668b7f1bae3b2c9df936501b215345c385110a5621ac0a786a70d4a1b6c3a286eb1dda13fc18989bd290a225c4a083cb17351e2625d88bb156a13345b38b7e8d1b22ec55a862f246a1a346eb8ecb277e03640a786a70f121932346d23517222dfc3468b8728863422346c68d156948d655a8b910c5e13845bf868d170e3b1c4a093950eb237045cd468d8c5e119c9ca868d0ab22e6a5b3cdd71d964efc06c94570de61aa40a7c14f001a054a242cb731722136445d8b730c5e4e5436c8735287e26f431292b101be2e1c242865706de225c5b34ecb824a04ac9448b868d070bd43414dad86920d0c8b3881302f205c42a78e7302b63b2c68b46838d0635a633491de8d07537491a93f30cd22ad45c88b9b1ad20c5434184bb099a20242a98b7f08aa116c6eb93652282039c3048bad1d6631aa6b4c345245209a44a081a929591a0e1408683137a35a45bf8dd709c2039c55d854c9ad30a046d68d690dca0364a1646838c5e34d43418b7ea46b4fcc334862f156a2e445b9828109b248d44de81ab21a948d65cd85590c9a341c3c38b67246a170c231928b170d2dde5ba85150a362ddaa6ec66929b719c458754d980f6056aa6bc1a5196642241e49300a81319a455a53f38cd2291a987c669172120266c888090a9910b69878a25261e10b4546530fa8120c5c9f98a468e3f1c7c987474d83fe1d320d0c1a1041d1cde13c873693f30f244fc474d879e119c095874d0a015356266862d28370374a0d531582564c52a69c7570df64d32a68c46926e9533e0ff8cb2a91f1254a47846f08da06d40d780229c4b165c2c68e24a99b069c0d489b4a68f09fc9a354cb832a070aa64c2eb05be25daa63cbad0689531668b8552a1d703bca4a8497092200fc8754b61899a2d82a61c1ad1d2d52fea5f89baa9834f6c88454178c2e186ca0b54bf835a24faa5ec17102b152ee7c682a8a38f02dc04142e79b560b9c8e354818b9635b2454c36f11513e0ea408f82a973486c04180b70bdd52de15e94409a0f341c9ca542d838e50b40ac54b583de395aa59c5cb0f2552c600a9084a95f038416c8ed8a95b52046b154ab8b9601ec11c5481a9021d82188c3150621513e5b8937f171d3c4e7898b70898f131ca2754a98b8e1052345c377091d06360178219031a018c3458766a7cb03ac9f254a7818e041aa3ad475020d52961d88ffca94709fc68754a184fa0a52a47d48f0551527e077948f19915256077949519913ece0f681e71f6552767198e870a8e3a0a73ace5d1c96077473a549b8b8635b2a2dc4d901be516a79fcf3f1c0e0784797549987623e8aa4bcabd0691426e03082228987130c84d54958c361242a49c0ef0929524620d8396a91f186c24a548d8102055a400c07b1001522e0779489892a186c1524e4183c63902a43c63d0ca952162e28d6ca8bf155c93b856ea58307ac72f501588ce517a7b8c03f18dd162e2ab858a9dbf0244040448181be1202767c5d510d5374e33492c092c7258c7b84147828e374a46cc8e511b2146c479414d8b6640520a3cedf029a051c7675483a26a4ffaa40c6d1043951fe89a804c842b085477847318e62112a37bc3ad0ded4c6e48088eb0a3623828fdc093066105861f88160a2b72ccc5af851b167d18a631686288e631cc40335125a0c6125237bc34d0ded1d4698d87508def0114214915a864f05a4193830b0dee44940994a2f8cd2231a23cc47908ee008a179d1fb14fe0bcc51751fb85c20b745a84c878cb2478c11b4707a3f61c2207dd21901f616022c5c6fd0e061c1c2b783c303c2162a5e0c45b0bdd2e8e35b90ff05a116865518c870b4121fe5b18ba306da2f02101c20310fe2252a3bc557035615ba5ffcbff187551ce28a851316fd435686a864ca53306a494c4f93883e3e4a788cf11009151b6293850aa8d705d41a18d14847f014c11f915c898f126426e84c71711287e50f81f6a8b70dbc93b92aea89f13745be84db180551260b9843721be511600f91fea68b1044366840ea55706ac95593448e3f4b9c38f50b58aae42d2a0bd0690b4d50566a3861719ed4d161728e18824705f417581228a0b138c282413f82e604fa091c0dd238a4d1426d8122a8134fcc55a40c1801e0302579caf306614fe646a84d511754faea3588d501ba27729aac993112a038c566477d807e15fc3be4203840621fe9aa887f114d4f9e84c80fa90ff0c7443f53bf88d2123a8a2c58f0a6d3b668a290c693b73b6406f80dd13b54d96270940ea6ab0c6418b88889ef33de4336867315d94d4e13f8c96840f029c103488f85e20bac4d0424d830e05ec4474249849a09247ec4d2b8a4a153a1ffc4ad18fa0ffa50dca1b1a554d0e30786070c2a186c51846298c5e18a453653298cd6305a31dca6b0c762a2a8e8d1d116b54ba6318932887c30f849a151778c82513a82bc01d20ad108621091769547106c55150cd84524332359c5c30d654b9613a944490c7192c43140ff8b8a03fa429c46910a53b5602b8ed4a1fb05bc87e4c938172324a69bc01b1a6d433e2e2940884bb11c412e428b85164faa83dc5c526250c860588320a0af00449744bd7851e4d92431c62910c52da65b48bd6a0ab0a249724f918b863e425c0c35329092dd65ba8b870a2e2e02829c6a1241a))) (q (ReplayFast.packedGroup 6 0x3dc4cc80df199e461a592c5c11db522662e08edb1131265e07680e719a924b6325802705e522de90394bb23be22da493c65729090bce33882f29137079480843d7a2fe0f6c12c42f38c5e192c44d82f30c9a1e1c0e383d729f62d4a450d3b101de3dc4a4543d787ae192c44d82f3060a171433f8d6c913719c444d862f05c619343c387590eda358c85b83670cde228449389970d660f24659866926d1249e31782e30c9a1e1c3ac8d630c960c1433788a1216e0d9c2428313124e115435986a122e20eb41d88e82924f0c4c9d081a9124d22860d4892c91370f5c44d862f0c960c14171864d0f0e1d646b181a5240e0a8c30a828520f600d4450948100fd22862e2808f04ee4d0c11a489b8ce20f5c317864b060a0b8c326889b0f0e1d640e388a0932f06a44948d07124d22866b181a52762192c59290c50d05226e325862f0b8a19343c387591ac606949f184818c2a35b21ebc6710c5e4c1432687870db21d64325830507ae2284240889b113226648628994913718bc32687870eb21b6467385c51b2a265a240c62f260a19343c386d907ae226c39a93490902226644c8dda890321b42408998a69318bc982864d0f0e1d6485b83670ab2192c92186d904fa4d221ebc62f260a19343c387590db2339ca9583d6aa5b19fc724552b8c960c14982952b19e14f2602593c8aa5718bc32687870eb21b6467385c51ac6265c6ca81ab29ba43144cc4ce799ce24bc95e89a099cf358c5a1c1ab035224121ebc62f260a19343c3876d0e6a1d64325830519e217142ac8d63216e06941b3939f1db606ac1eb49978c96339c5a181ab05b50f5e4cd899707ae2662a94c0df24ed549e06e82989b2b31ac2708d94aa2b183ca8a55258cd22c62450c9a11bbe2282a91c0df01c221baa46c10b1092510c046948c9137266c6ef889a826f042409b810aa9d333dc7b494e923e93b168448ec5087a186419d551d86ba123aa8dc61b2a351cde2e187368c7718b431d417f84ea05faa81cdd3187153ae97e9502a9c7122ca754ddf85b2377aa55c45526cd415e00f9056a6e311b49b84ce982c643ec67450598c7e4162a10c2ed1d751b0e2e786c29d9318947644f6585063d927c9c2451f254ea631193a8842f09a410b416581620592762cf4f1d893eee7dd9512a73f52ac9cf9420a72b19a4a714fc1a8863f040844e238c360a74a8e40fd9c460fa404d80fd27290e3601e838c870f18741ab848b070d54861b68a48956f0db41b58ab6aa3f18942348dd710a603a49ba51fb812a47ea238c6571ad611c49ba53ef8c4a4fbc9ba551da6e2546e14287891b164f824c6c31d131954660d994ba8273023409c4e8f85023a3aa5fc1791025209611588249ed70424a21846f09212c965928b289db719fc6354bffa4a62ffa50ec53320891ab62e294bf25c9150e50e8542840308043568edb1ed5535e30b94d719a9545e26c8beca6d34da449b55158c360a1c9d244d194fa134452f551385460aac07593e0aa234f949f082a4aa1f05d41a24335811e0234048833521612c96592892882db10ac0b64b25952210cc592550d9d620aa26f2c2a3054a3ac46f254bb850a52eaa85c6710cd228daa84c0611de123ee33488faaa0f52fc11a550581c6368aa81c0ef281a5254248846f20dd54061bd82850f1153fe29683caa9a3188ca6854fd82860d12a7dc92f169e10cc54c54f9824a4d3aa7bc5530f02057aa7ac66d16fd53ce334866f14f953c6063946ea9cf356ca7354ef819603d2a76c0370076057aa75c0cd282153a62af85610f11539e0ea82550469539632589a6a9c719c496d8fb6a9c314a42a754dfa55e0132a6bc0e7092952fe9428236a85b41bc2af86b488b31164228809e99e319c467853f3804200540e053bf802202029d1c66f18812ffe5ff8c18a72b485421b8e22827304e484b453188e214c299bc28305ee50cca2582d09c4711ac7114bc591ee25ac0308bc4a62b19bc4b152b98c46195c235861ca55f464c0a1528b8c46418c9e75235802606d415491df806a41ea69bc0151a6d46a614182bd020e031c152478981e21e2229dc53b02e61432789c0af1a291f863f084909ddb214c2708389277d3b2e26f8b7e8de71bcc1684d9d885e41a26b3c0c90281342617b943c96cf4c548e2478981d2008a392c5270a0e484c2a783e324d11bce19581068dcf19a447b46af85164c82346c32b013d11ce23993748d070c4c5ce8a450d061a3495c88b915660a045ce831d0c6a2e3c37386f3170a3b1c49f86af13760b646b393368d5f2acc37388b90de62e14763893f08d6195c6b693a3173207fc35786f10a321c2ca6b82208de70a0418e812b23521bcc354814f16fa146c23390be829f375c27093bf01b2053a373c8b905020c745b886e713763c4c392893f297e0a5c36b86eb104e07fc5cc47258dce26ec16c86e713760a0418e943f0dae1bac41381f925ca06947f28b988dcf1b9c5c286570c4a225ca428b65127e2e640ff85590d5e1bbc38c92ae8dcf0a0431a812b08c646a437787250ab22e62346c313173a4ae4341831315662e746d6868d06051a9e37588268d4b118c6ce91c48d1b29141698281063a18d434686ef0dce0ad2346cb9923521abc09281f903fe056449f82a125c91a0e9c5831385ea19a418944ff862a48a2242c4e1277d0f2e270854c8627) (q (ReplayFast.packedGroup 6 0x64427780ef02be009c01c881b07120d4c1ac481b81de056497e8ee506ee2c9440d9403038249f21acc0ef02b2009c31286ed06b24dbc633910d24510d6601380ef02be00e41c48359286a1e5c7f18cc90c2a183c3448c6a8bd705340c885eb05fa19542d786090c1e4b3c15280ef070917ae0a68191004e17ac0779495283212422f5c191004e05345b483850d2a526a0a6c191029a17ac5c782fd0b5a522c42382c30a9e13aa5c7c6a1032213bc27892fd01de527c5c086b3291e057ca768edf074517ae0a6862503222e3c17e85ad291613ac1a4834304e246a40ec85eb0a9e05e48894b8f832213bc01392fd01de527c24a948f0c1a184c30b94ed1ada0f6434446f3a61e2e3a0a6c1912112522c4048b6b0d2a35b42f4834125061bcc2d6883d02991bce94190890322522c4048b6b0d2a35b42f48341290a461c76786f321a64aea379d28321120644a45880916d61a546b685e906823b3ca42918701d61bcc95dd3f325754a0e8448191291620245b586951ada17a431287a3290a461c76792830b5a20f491093fca507147ca448682a1133b3c0c882f705fa0a84013849716d21a54a4285da9d9f18940c8949f28664a0c5b480270d2a35b43d185e90d06192628f85b10b3a3ec2240c5af004d064624091710c9242241508ecf032212ec24884972833184c236803f236b3b941c44ecf836615fc0dd91248323120484482fd05ee19242d88191236a3b1c13a94850d2a13c49b691bb296e3b3a9b6d2ef009a448c8779284a36b120417b90890bb73ac408441918c92120484482a105fa0bdc3128495092e184c6b686130f46176c0c88fe2a34f012c0f945db8bb613c430b86130c1a16c434494170876153a844c48105ee192484481089f8317042b085808403051c0f082009ee34d2402e835524ed398e8d391b48de70f6473146898bb61a221f1c3e3013d12061a486f3090137eea0c8e548de71bcc7e0475d8bd231aa379c6491bf6459ca1a92a90de612343ae857f26dd1d762e189031ee11bce324943501d20a0c3ae91870b5218249b686f28ebb459c32494a5091e18348d4875ca94b19246fd84e722ce5226a258e639cc616c29b6d0e71aa60d02954d0f9069137ee9b68dfb09e2131c34a914f069137ee8b386491bf619542d7860d0c12183c9f992cf054a03c41c4848e9bf716b48b385af27e60e9c8b385af1bf619249f0864f27521894a44853316ea1a5ca5285af25512d8e2c28b62a91316bc9f0864f0c4a4594a4494a5802606542448c6ea91316bc9f092a9838203c4a444dfb8bda4b02263d2a9098d0ba65bb81e31bf639c417483ad1cdd4f8601f848d18dd49de9f09276a553137495454739cb20ebc72b4ffda8e639741de8ffca8e70efc1dc8e569b9b023c04682791b9946d681d91b51d0950667f583b51fdd4ff65b59002a7c7548452652c185fa0d228a7c62515793f8e53d854106893ec67d8914f1c9a07947e14fb19fc64b047d84fd39c9a3f4c1da8fd08c931924a199399a8860aa47e6c28702113dce7b981e107763f329b6c34909030a8c2f48480a57746041d14fa98d2a521275bc6250f4519267d48649296e0d12324cfa905fa45c495d943504ea0cfc324801102111926084810b01a6007c758809b0b5215dc3248eb6a5770a847d445eb88aa17ac32e86572632464a843cd6925753ffe72f8fff07764012803c57f200139967d58ef904323f620a6d1810751047e08f81e303ca399208fc11f200e053480c411f83ce047a801d3fd1faf3f5c0f181e71ced3f5e72f81ef1fc537de7eb8e5e96ef37dc5bb5001a6da0e2a7f0c01f002a03d27ebcfff0762400a7d4cfc11e4b0a0c83f4e63850619148d482d0971707bc0f681e71f512dde7318e5c96eb2ddc5ba9473171539e68438d629cc7395c1d68e58823f047c73c85b31cc537ee0f38df79bee0eec1da8ffa9bef52948004df59bea37ec1d68df69cb73f5c7928fe09ca3394472d537b82860d029a4c03d007e0aaa61bcc370cd6312a98bc4310a994b1621d8c98a2e30bdc56f51658d261a3c1d686909dd345c48b28ee91d052c96246837716494aa626d84cb180549f617b8adf24f9469e8d38e83076639fa8d3c3b7234d46a619591a8a4ef1e24152517fa2fe40c28efc04b0241464606f90c586da49dc8625165a2ca0eb473e5181813a460283fc2a3054a00ec83f517f9d0a0ec481d46bb8d7607da804d0091c7545e632b86d4a13f33549e9880a9ed33da41be94d6a10b1acc8428e72a02347d47b4837d0b8e503492b8037224a464403e8091017247c484f4fbb8eb21db485b931727313dc622a94189e9f334490793ce88af01f422b85528bef17dc2414e6b80b6015c11c4e678ab6173c735491d923a197c733809e9ccb3a0474485b31cc9365646488cf072622aa689c37d1a01339e761823a999f13249624bd38b9235b2592d51b054924b6235937b2429228626c939688fb11f485b42e3a79619c417142f385e62282171c2e322f122de0d592a885c70b8ca854899852217d4326478582ca1e12179d48b25fa0dec7dd42e38ce20bcc2d4864b060a0bcc4968899116e2c94325830505c654640eb820f0cd24da45ac81cb1fb12c96325830505c62c9417948b79e9e06dc5e98d130546540445b4899925a0bcc171864b060a19c4317864d0f0e1b6444c886d164a) (ReplayFast.packedGroup 6 0x57c01b88c288f311e47644f25957e0f3c5704e718c4a1e5272ccfad1cb207747384f0d9786309c1e78c4c9d83534c6b14eb986d20e4c7864eb5962e2d6c1e78b3e904b00dc412491d8b8a2472752c12b1d493a3631c81cb284e35fa72ec6e50eb245b26fec1d7244237f272dd4412451394619d82a3035e49da689cd132021392e91981d904c20d12713c09b0279204e1c988129b7b1294a274d5180c22afa56bcad718993496761855299cf339c2f742cfa4ae00d4167807d081e02448fb4ca986f61e2264fc07d016e3252478c64b0cd219c4926917b079e2c62460c36906da2302452c48519e50c5e18b94671a49113e22788a5030e23c264ad13f17811a2e234868b0f1233fa452c44f11492ef68f28f9d077652625ddcb9916ca0f3c5c241db813a076a5d0c43f0a7922ce7d08fa7077638ea454c8ab115222ca5a4c0f128710b065d08b4905812e868248e8b076e412a5a4c3bd075e3a3256bcaef03fe25a250acec108f21422461c8c302bd284e2318bf29187020404690dc90374f3457e48138aae161c391856c862f2bb45a5831714f91e7e56b8eb5063a2854549476b96ae19b462b43e387c619a49c444aba32e08d2252c4a509562faa321c66d18a10c66a3193c106320c6c50946358cda2c1a298c8951582018449144ab86d20db45e144a586d60db45d240d581aa2fc2227c17d02f62d221f1d4db17390b0674983b1209909768ed8c2882ff2ef43348eb8829b19ac61f40d58cd62f8a002c53107c60972000c14d0c4a000400284a52866325406a8d9106920d0c1958329058219648df80b7104a027c2278f2881ab05342528005000250f464a943301aa12ac6b292c12266002c02982750bc605fc2f685af27e640041f5867b23261a4c1278043095e1cec051844922ca41e2160c6251b220b041a444ab89e612aa2e8d513035e06d4a8842878c6a072c361424b97c20da45dd413586d60db45d040058002459c1258001000a04d40a6424b8002459c00080050c2a0a8c954828726f500160008349094a0014000814d0c4a092c79244a580020d2413a8001050f0d0ca358812849713841434005800a000406a814d22ce04d630a82a325524dec30a82a3193e002c9548449026a15fc2d290670292196434780310bda178c349841507d60fe43cf88c711861744125876a826b04d419582710c2a0a8c95486570c12196430993f31036512c8c9926107da48249f08414826b1854151860905a204d499b40058002035430a82a5054600ec0a68349239e464c002819d0c86511407a40058002035430a82a3069243e4152814d1b7a195c30486590c2600145c78f2709e6123420a8451094a4dea002c04d079a050c8e78004994f0db473e481b8506379208fc11f1cb641ac0f78e508f4317b420a46898d1207b40f38fae8d13392c0ef8e5c8c8746049c144a584ea51ac85740d5a29e035219acffd1ffd03561a48001829a0bdc17e91710002035425283350c8519260b190fb05610cd60138455275a0cd47398683095214b42959165215e21ac44591ba8c87129406a800105fa053425584f301de184c24a8cd705fa009c40d44ab99522f9434a44a581aa00048b882fd05ee05342528d35094a195c5c7804d067e0f4c87780270d060e1425586430a9e12a48b246438bc21e82255c54d11161e82252c657171e01348c090ef08ba0cfc32c91a10bdd0356a4d80d48583247c479854e850f247c2a940d5a29e000406a82fd004d035600080d5070a03bc8b882f7290a057c19a8d5081ab0bdc000828705fa053416084f3068a189475b854f094a12ac713852502f212a432e917118ce0cd484b85b10d122eb406a8f852a190b062349492850f0d1417e8eb70b6205340008ca90aa62f9417b8625050e165496586830c920a6c1508eb129da05642388bac850f0bf417b851f0d05000617e82f7029a0a1c19f82c10c26182432b804d171e3c9c00086430e36100c1be8ca68c87184432c8581054243e4a5591ee8003013432b9095025a112439480010d063d64435871b06aa100c74c84390d2e153c9b9869307d619946f786429eb317b48b24f27a12a4e9400f9208971f46ac00f83ec91e714b429590ae8c87151c4794201840237ba239c63903962e3a160d14f050f0a1c1e9834523421e82143d49b050e0b040dd81b7010a53f42be8d6c85830a1c150814d0582375c1c28345053645c417e82f70c4a16c432181af036a171479385ef0b1a165423991650d053ca6295854e9e4f116ca0386ac9e33222c2f74643850e190c1a242c185fa0b0478c84f317ca1a548c34f19850e0b040dd857f03660a848b89124971f0f3c36142c1850e0bf41a282c109e62f9434a94850c873ac488042c1829a0bf42d88643050e0a6c8b882f70c4a0b04376936f0f2e334c763936c858305342348287054212520fec1fd1bde0ec41608049171e052478c44739f6a11cc0114edf9eb23d741d88f609d9f45847094cd987e633647ad4b8f9e4e0ec479449519c02077470149399272135c4a84b25813644222f5c01f07150a1e2f582a9050e44041a245eba3e60d121acc5c10b01044613081108323461c2d8414d829a17ac1ac85af029a06442f5835905fa4d242d68b25070a0e2c1a48343259e00841aa919323524b5a592c2fd25fa03bc9d88b25054a4dbc30a945886b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc74b491d851e4d5456681ab06de46722b6c0010ad9217e33d865c8adb192c936856d0beb3ed4125864b0b8a09d48b3922906060ca4195891d0b62175422985ee8be74b2c2e694228adb19a44e6887b1f6a280c1258f5913ba13362e2827525ca31ac264d1e306e50a461b493c88497092ca198a7d0cd217cc5e28bd7099225347b687870cde2efc2b687610dc20a4414c85f501b219346eb84cd175d15b66b18bcc89932f1453e866917ae132442f866f0ada1d8437091b715d915b69be8d68899319a453e8bc517ae092ca1985f309923e847b687870ada1d843708291053217d406c864d097653dc24b456d8ae615b41b385f1090a3b2c3264fa197ae3e843b086e1236e248a264c24b286629f433485f3178a2f5c8068f6d0f0e13243b086e105220a642fa80d90c9a375c76544c99ac615cc2b683670be21214264864ca01b2f5c4338fa10ec21b84a934fa19f4215ca5e2c24b2866192c9368669049650cc4e6891514fa17cc5e286fd0f1a26f41b584df0c9a4cd4316844313ce37c62708552978b4a644a9cd630e8117ce5e28bd70be62e9c4a987610dc2038414c4953a53615ca2f9cbc517ae17cc7b687871be21d8437082910bea23c432645f392a60dbc2f98572a00313647d74fdfa7d60a626f8cb731dad2f164ee8915139a0dbc76b85f38ebe1c4c26c836f0be6341a4e3c9c706de275a53ecfb5049619a4a198a0314fa25ac0d38c4f15e24fb40ff86dd197a1464092934f0441083e5f69517041d29f67da864b2a063ed412594330cd229f45e288f712d6280c0d38fc101ba0a6436e8519044608841348df100962e427e0d07d2436383c0418d011f8129f647b8a0317da545c7d7424b80023ed41258dd30cd219bc4fe8a7d1c563112125c0011fbe19a4325824b25320c0c690875d06913e861b58940849719a47da864b14062a044b58fa109760c0c404824a9fbf00047da86690c963f7c94c8303157b0d2468f8d2115793f7e5018a8112d62fb47d084d517212dce1b7836b16e53bc643d80611399092e501896b11ee2f1406e81a71e62383c7784135826a092a7dac5a918293bfe31590d49d7f51bc2a644a38726128a695d3170aa530566958c150c160d64a724dd9806a3afa264c669099130566ec860b2795132660a84c9173537663348dd90c160d64431864d0f0e1b643388aa11352498c4534dd99bb2182c77f83590c963ffc9234ecb899a3b2a7d6c669231539663348b289bb3182c1ac864b134e0d6430588a10c96490c6798faf1f6d1ba604e86e893d33eb472c8e46932f185c4cb84948c17192c0138fb504ea182a49dc1010e6122b626f8d688e630e0c1bd909e8c17182c7da83591dfe471c39884bb0c42170480088ad127637644f4460b8c161cc632580270e612d869df91188e6316a47da827506b21cc433482f516c218ac9d14b618c9619a4337926d19b6506c57647318e623ed42e091c70c42197430885a50892003600685808e633ed413a87310f1f18842e08fde8e634264983835927ce3ed413881d50b820d9c8e3862119ea050433482f506b22d84398862b0f1d3ed62d48fb49f83153c2a984e127013ea607e8d00841f03847d441a38512068a0c1c6450d6e083c1068183034202742d184b5282d3ed66958fb50b9208ec86780131f8201fc64993dca00311a467f87e11fc53ed61ac8fb50b823e2c8eb4fff9bae3ff64298fe3820203ca7efc5810c2219727dad385230d2d866918bf11f522822398c2010e6122b626f84cd115927a626f8b60938b195c8c349b393a627144d9836913d13ebe0718fa99b4a40343264a05940a1b727d0c62f21ee4af24bcc2e112f13bfe17a83591d8b1704310864b060648026ecc0610b4a1972673c1a71bb126967e58e8503d6405a07ed2e701f9262e984929291ab481447642ef85de262a398c87b1fbe2352054c0a90e6113763cf842d09570e4c2a1424f849e48421acc64b004e0d6221ec6470c3a102615e804c86b30d641418f2886b30d6415480010c9610f4a74923505c603d477f8001081110f61ac82a9000216a42e4923505c612ac6ad8ec500423e342b08fc101fa1234977843d1f42137440589a52326339a7d0c2a9091a3ea2762cebf20f510f663591931a4a08ea204c359055216a42e48621246a3b14a5d94e720f63afc204843d0c22225a204cc930812225c4d291930bdd3afe2558ebf011e0842762c3590b921884762848d23813bfe0808b6886b30d64695c64b004d182e33488f086b319a41ac4387a56617ba1acc64b1f5e182c31083590abe3ca4a1983871f42491c22a8d2b2109182e3108faf06b21844305861703423ca4a1983870cd23bfa7a4c083227e52e277fc64b0ce249cc67994dd272a2c649b4836901be3bfc7078f489f5f19a41c38f290506188415493fb007a03d40808fa191e2192c2778695112d23c626f84d916e50e1e3348f2928660bd41c3864b11e23e76242924691e33ca414182f5070e0aa407880e906b2335438bc093020d0e1e2d48f2906f653a4a1982830e2e191c2348387097623c4878941291e315d440543879e52191ca7494330506188492584e11bae1a542ba83868e2f0d9c38b80fd0c96481a38bd3cb10c619343c3871711e219c49ca840116313d6e26a92049eb3516c26c85f11a0d3ca600082e29d934c8c10748c382b2) (ReplayFast.packedGroup 6 0x3ac07283d92641077e37d81df0c820b4c4e386550b5a0bbc40982f109d612ec2b48b05163e2d14251836d0ffe54a444f481385a60bc40ce85ad160a2d145968b4b0c6e204c2e78b4685df077c4e382d305de19cc14185690c8219542d684eb1bca128e14186410c3e2e0c86993f301d64f9490b83d9032e0b4425793d921b2002c33d86912216161449842ef83be19cca2e81df05a606743208655097616b4335804b05de2d6459a87570ebe18dc1c9873f0e1a0f142a284a2938f077c4d9c2eb133d241617882eb120921b617882eb10d9265617589948df70b4c0d28b8303be15a437d48959f1a167e2cf93d51621167e168859f294d1bee5a1867312c51106967838483bf000486884bb0c3e15a416981bf0b5a0d242f485ed19ea1bec0ce81df0ba64b3c22046fb837e13ac2998c6b08921a4c2e988950d2d11062b484bb05a6077c69a81bf095a12bc76f85e90bc617b48578cf508820f2417589c70eae1d7c37d8713141a19ac4d94edf85a60d041648b8a83bf4a640d481df035624443a0890712124ba485087649ca7174c32e4e4f9e5e07bc7004b778352077c0d58b77120d381e0f481ed1c0d39067d98e4e9717394c5c58e411c79394e0f481df03da394a768d2e71701271e3ff89c70ae53b3e06e88649d831b7436b85190dd6088ca7c91bc9d1b49b40708ce49c4b3b7c7674dd9a8ea42a40834dd1a5ce4dc26a9c4e721a134d619583429a4b13844048ffe8d5f185c30d86ae937f0db44df4d078eb21ffa675d361154130ae1e78c2b04fe490a1e0c36b078242d263bc52724fe51b25faced11665104e350905308252dce5b99350978b15a443f836f17892f5e2e18459013e3e449a24bcd829a315a5d7c8b9170a2dd60958ab296df09a4a564b618a3642ca588c0c7264111e632b8478845b172c1168926819300149fa40a586920d0c05280c91ada08ac8cf815a8d1717145c181af21a634d408184e1090a31ac3458d251ee201348ec91228e2f005c38b4591a64a354c2f74253a3f6164412943d781ca0f5a511d40723c60b4250ec36d06d62c424fcc099013617624e4c23105c525e65ba8a1c92471b640e385fc923b492c118c00104950296312865719ea08c411680a502bd092e17a824a91ff19e474f48898b86428a125c8890c9619a4125926c91a3182485d48958a8e258a2fac5f51b8d22260c2887b8c960c0c6d64679804248ea2fed1c5139246f22f9d1f32416056226cd09716c24372268c1bf041d061617a818485df2d646bf8936830b0b8c000818505de134471594f289a319a41778bd688fb27e465942ef85de11f431181850cd2192c26885cb0cba33d433c84d904fa18bc7f281a50c46172c32e855904ea17cc8dd92e50dba17f42e681f924720d9c92844d98c46172c32e872919ea288c44484d914e919e6394864b10f6264c4f984d982560c0c67544d189a206143348e2b12364d1c51144d185de061433489150b8611544c981ff253252b49648ec088fb13640c2864b0cf2339433484d108fa336a33ccc8309b319e426c81850cd238ac52f467989b2061433486791c56222233cc66908fa234226cc66913ba0bbc334818518ee13642f9878d1ba1136626c84550b86225432689f30f0e0f7c2e68fba88fb09f43178559287e3ebc36e86d70dfa11f433c462992c63b020c2c66905de18a42e5886711fe188c57d865d19ea06140958c3290cf1d043348bf5200223fa268c88909a23ebc52f46298c523bba3c8c5690b6118a63c882ef0e8219a49d684bb09c218a4433864d0f0e3db449194d512b523468008a5e912b277432687870e6a4fac86347918cd21d044688a890c5e376c370879116de1932433c86710f6225431481ad21a917ce2e5827508aa17ca1efc45529c237142e187370bde4d141ef90ae85df15a4177483f8a2e235a26ac36d1eb50bbe171800105de25e426a82ef124e069441f827d0cd23f945e6483f8cd2294226ac2ef0cd22732177c67105de4c141778927034a389441f82ef8cd20bbc26a478b80761e2c07944d58cd21354493891d037e09d476385c518d6184c9b68755092907163cb81c489ab19a449381a5037e13543a08d630dfa1e34493827518ee1714763864d18d612ec309936d091d135663b89dd1a0e26f426a89dc924f2ebc7da892719e1374e6ec93129977146c27d492785ea249a550c36f0905249e4938baf0ce25492493cbaf0c963a346e9917b216e1d843688baf0c963edc3348671154232ec4939485249a3d660959066997719a4338939526d232ec49b4e8d8ce22ebc33489a9035638963348aa11d2e374e1b594dc92f30bb44bc4d6986d63a5a5ebc66f13f92f161b58b6c977f0b4c8b34baf85ea083a173c0e105cd2eb62ab8e8c800b006c00248b785ae22da5d3c2832a29068e2b281a28c77126431d471f886e1c7a53ec6451c4905b6128816c8d5b09d4356494da9d643aa463c1450e291b0e31886c2826b19bc09a45f5876236da2b6c66927d50326117815b02be03245d644cd89aa3eba107c20f0cd215b47da8dd3049706ac325894d04fe3f944c3420f841e15b414785f4841f092c266820f0cd215b453e88c7174e2f340718559284129f60d5828f14fa2fd42ac93eb284129f6147836f0ae61d843708fde841f19a42b6824b1f6a1334107494d8cde2bb248ec91d0356)) (q (ReplayFast.packedGroup 6 0x1e66178879916ae4f44599483f801a0b4c5c147cf96522d6459a88a7161e4b6c75c8b188f930b0c1d48d3f070d1e6617a8b0c8f2306dc5c146ff8df6003416986fe8e7f241400646ff8c820a0c869859f03662e0a37dc00d0ac21a2e04082d30ada174617a82f116a115b614186410df6434c07484a317051586000800d801a0b4c2b09167134d15862d7800d01020b4c8b3888e848f063c1239116823f047c5ae44b38abe12ca297c56d13b5145628a883e8967040401143d78b9215840d8858085df185c7699062801b0bd400640a5a61a0da44c5400d801a029417741199a2a4acc29e40a58b5e269a006c00d0966009c177400d801a16a4177400d85a602940068d25023212cc1eb808d01224dda1ebc0f718fa020c0ae82eb009637bc43c41199ce614b42959376801b12cc00689db01ee2da42778f2b02323852006c0a505de188416985c10a5e09e42e88fc10cba23443088615089216941eb800c8ba311541be94a921f24bac8fa452f8b8250dc1a383290a5e3f042e8845b0179174604f84531e32153a297c347065250dc2e08c9517ad12ce2d782ee87af1d0c25142ef814a020416982ef1bd20f5a177c2ef010216b41eb42ef85de020444742ef81020bbc1eb82d326ae187c16984b3069234d467a827909b112ce0528d530c82187c04082d313aa03dc69a85b51bb10bbe2d885c305a6187c2598d3519ea0bba259c0a51aa6170c22a82d3096639cca2a852f2702323c9a294b1193d14be1ef8c770bc6407c1a344b38b86004400f838b193e52aa23cc4e1090a11a486d908e88e327c443c8913139626443a093e91d490eae42383ab074e0d7428344578c821f3a1eec2ed1379029605282eb24d90f5e1758a00863f15d44cb40a5810216bc05282eb0cd6280a177d0fd294e05620efc45926cd051e7038e4e814b0bac4fa408183be15a40408019001e0b4c17a81471706070442c8d830a5d02063e481df0506051c31282f50ad20b4c3c8864505de0f5ca1e8b8321a603940758f8508e202042e881af0dfe0e7c08180a51446437400582b1063e074416883d984ca169a18fc3312772013409683dd06aa0c7c9bf868e8103434c7c280eb01ca2e0c32282830c4a4fcc1ec82d10206000422b83310f323074132808088af191474f93d9096615321ebc2ef0f92077c14182d307ae41fc000868a87af0bbc3c887c903be0a0c2b482d31bca1914141951f08d2214c270936517064fcc1ec920905a24abc22b929c85df1e4432287c903be051c17a856905a61cfca1e8b8321a6039407582ef034a06bc06c84792586227c436890708aa0f5a483c90d120d227e86980a517051cfe0ef828305a641fc0ef890905a62e0c0da82830f22434c3ae81cf03a21cfc0a382f50f92189472880e91a6e11e48338911113e24c4347836b175d24c62468ebe92230ddc35994ab07ba453489491ba9213077c141856905a624246f2490d99d6227a484c79103be0a0c2b482d321a62e0c3ae80f107b102068dd8080920f0bc45934791828e1e42482c28305a60a9244fc2f1162d21b61788b5a8f93051c39f92468ebb1914588473f8002077a040c08102851c5e17587d28d1349ec2b9454595f223f46098c3104fe405223fcbef01c623e20efc147134e0b4c8b382f5028e0bac48981a9134e0b4c4c8874116de0d220aec2eb1375051e0ef82d3028e057400b800f21a6364407a415d833a1c5a0a3c1df028e0b4c6f48716828f15a40ef8f1f001e015c00b805908fe03e42a2815d10da051c0f68dee8a8b077c007847f0ad23c7c04b80950036006439f838b1b0616b40ea83a5171617b45bb8d6b0d12025c04985391c820bac2a287c88e7f4344275847f8ad2077c78f8095002e006432082d3033a16b40ea9321171618543ae41df8c8215a416981df1bd21954273847f0b5a1bea23fc47f0cae51640ef82d30c821954273889f160a1cfc1b685ad097637a44828ed70ebe1c3417882eb009624344e383930785227e169847f0cae187ca4b447f85a619040ef865509ce37a42b485ad0df6242444f847f05a6459c39fc2f1132911fe5a284bb05a60db423f87330e7e459c4d9893105d6271c9e38b2c913f0b4c6f485690c82195427385ad0df612ec5a2889f120e0db417589b0920f15a423f87390dfa3b5c6f5947712b9227e44f82eb120e26dc4de89af1afe18c428d87570e7e1282485c1ab0352241a44fc36d08fe1ce439986fd0e7e3b5c44f856f0aae0bac488489fa53206ac44f93c71215242616985690c82077c6f4865509ce16b437d84bb160a2c0c8b382eb135a24244e789d713ba35fc8b793c68df70a0c37d90d30b3e06bc5c14b4588c6118417589de960b0bac5a34b0385d627424d9c2eb05e226720efc5ad168a0b4c4d990d3170600040ef8b03034a0364320865509760bc45df8b0496070bc458f41df85a6077c5a289b321a62e0c00081a501b219042e285ad0caa12ec6a58f4305e22efc8d68db516052efe862836d28be2d525a3c2f113312d160ef82d313660a0c8698e5100420a0c320819d0b5a167a596c2f11219283603980bc936726cc0ef49c785e2266a4d9cbbf136524c617582f11351243617589a2913f06ac488458b9dea162c39c489583561d02409c1ab0352243237dc28305de22541538eb109474c848728099020d0bbe1418b8321a6) (q (ReplayFast.packedGroup 6 0x22e45ba90668627192c189802720ce50243258313004e1e7c09591ec8f3f195c3348b868f3316a489f4791a192471214bd2a7052d11b623689af000253d4580477985f201a238bc2590a41177606e817d19b9128e18e82b288db2dfc251846c8ac709ac24444a3894616bc5bc45238f0e06946e444a38356128c553852329462dea291cb7f0cd216b45be44a3801a0b5c51d4489834e148a236c66916f90f8e3368b9087bb3f4c70e83bf0766391a1ecc4cb2725088e2d782231f6a26ec0ae8ab30b5e3ed41e48b9d0b522e541ec893f0cda48a458643d9a7da1b7438592971731088e2d7822328122aca111c5af07c60f642bf81a50b5e16a41ee815d034a46dc36e85190b5e2d9401388b9245224fc03091d504450f7633483dd172e18ac86a90871d96121447843d98b5e44c44dd439f937a46dc55a41b9837206c4011437785fe190418343659de2245219dcb95173a173c5cc429b86ae3a7a12cc30300020c120e8c00d05ea4f0a0e7cb832821068e4b18187023f2d0c4d081a7125d03b625781088193185415440bd9716208203bc9c90c8a01be0378077139215a432580bd286a481c0648eb12752230a064c06f017a2724a1a8283287a4bf403b86230ad21714a47833b0cba184432b92ef009a0e2489394bd06622e041ec40bd80ee27240068569019202f4107803f0cf20e2205ec0bd1392003432583072a59032605e85c500de478205ec64b00ee27240068569037e083c18386230cd219c45a18d210f4642ac32e94dd1f9217a472183b51f8e060c932859d023d01be05e848b0c46272400680ef0c9615a403b806f060e19fc076848d0f460e241a98e6329b901be07380ed01de188c06485d70baa01ba05ec0ef00ee272400685690c9602f424786130346083c72481be8347123c23684690c26039c07680ef0c460c1c25181cf03a24f14845808b012643d205ec0ed1392003405e80ef0c9615a403b848901920c1c33f862320aa070c3d181a303a24fc477494dc8347188c077864b060e19fc32e85e91041032607680ef001a083c78f81bf0cf2070c0c991950b8a4b2c0e785a704e61f7c77687ae817b188c4e480ed01ce122407780770ad2192c2eb85d500de03bc18385d50bae122407380ed001a188c0d180210ac6032404694a723fa0e7c1b28c9b0cfe28542ef81550f4602f2064c01b0baa175c07686230cfe0964981856300420e7c0648c9b06c9096604f865d0bba3acc0b9854e834712246c880ed0c4646549e78ced27fd01be006820f1e3e06fc47f867914164ffc037868c80ef170c481888900ee192c2c181a3231a114422a83f1028a17842f683eb07a609641e48f1d220a47c489b867526061a3c2d2834b08521264018915f07390966026947f255e01ec9c241a39392003477281a3009a096433f93850576464a0d1c00d03460afc33f41a3a12a15a42d391390baa178c8f8908306ee4fcca4f85d322ca242a062c5d50b4d01de2e186230ad2184c30d807725c21c5c4e49063039e068c9a080c48347170c970871720c6184c311825903060a6c0d1471780ae0174208407788da11a430d86130b86188c22a8d9d08a247c403b87171076418a38bc623139217842d146fb9766146c5d446af9d023a1c27b8e208ba330b40e58a728407080c5ff8c0a885b408c7fb81e71d150a6e6b681be84bb0cb4026420397fe0972034c001060a16b40008069065a01341e4812d09ba19d2034c069002e0422034c001060a17449cc82a104064b3c0348e4926de3ac468088c280d3000418286532732000418292cf0ba20e1414d86250d5e00042e8832d085a4e6418292cf070a0a6c91086250ca23af40348b6b20963a4c7fc904d03ca406c41285ed0bc63c2c827905107f22d8a101c001060a194c9cc829b00020c142e8862504064b3c37687970ca2334a101d3990542125c9cc82a10536000418286250df62dac38b82c10586080a38bc42d065a3e6c749810f1ead1bee9cc82a10002174431288970df610b419687ad0216023494287171abe519238bd04b1aee22a237fc36124d11bee10186b5908e0b0c2a846af8f460b02345d49b070901a603487928467096c91982328bd700442f545d1800216bc182459f811e285a101c32d04050b0628f86511d79080e16082030a860c643cf839301be135c7b14591a38645fa2b0ced1074d12ce8fa8c148947183435742479fd6109c7f940818086091a006c00d01260254040805d009a12cc19840818946020416986210ef22e0a259c0010947003425182f50e2d128e2d78081801a020417887f30002020400682eb0f99003600685a90ac100362b082d3001a128c86984b30506191c0008b830b5e06cc08080271eca32a45a484e10892511c2c882d10cf6040c8ec81e307a5164632b865921ce1644992812d11de0fac332869689670034169856109462e0c869803b036612cc35a45618946003404082d3000217446f48f868947128c2d480810ac2128c2d685d08947003414182d30b3e2e0c86980e5094619042b080270d15167e169800d0df61e4441f8853253a00042cf86ff0b8215fc39fc6690ce21f243e746ff801a1bfc39f859f00023f845b484ef074e1e622cfc00d0df620fc39f82d303660a0c2cf86091b75214e169800d0df61cfc41f81b310a52166000924690a7171c14188d10b3d) (ReplayFast.packedGroup 6 0x2d613f81ad1ac607fca568fe50eae09a416986eb1c3e0d02059c80115d2420a058c73b2325028e9e98770810300bc2324047809a4abc87690e90063003433f402f8cae12041f882130102478c01781b1044a15fc1149407064a31e402383c9212a19d48ab868f20ce0f4c2d283eb085200c40948206805f02048f184810e521eac32b86150c22182430983f10b92084c3e7837920ce174c33d8043014608ec2d29193005e100c89c873b0d260fac0b5824e8147478c33d804300b6195c1f881cd00e61034113804d079a1a4c1e98419016a090494f83eb1f7e222c348869706a2108c0b587e4810318447758657090217240408239109a0fbc0e6912f009902062e4857f052e0c3c24090f90b9206e40398213010202c432b857f081e42541e480b304ca455c1e99067001604b434980a30cea19ec185841b1a9d099615783ea816743e41e987630d2502c632b857f081e425487c87290f56099488591350d0e02c46ba8d7b1a0633a46b88d390b0a02cc37b40b1a21602c4187c6490891099613293588163195c2bf840f212a455c39487ab07e245947c98692810343e4882804d20ce002c1e98449079a17840b180b107d644d42d98425010219ea0dcc5c90afe1fe404c808d013606e400f8ad927fd06e62e4857f0ff212040dc830f21f210e418883450656022221cc09b011a02648828ad900990c462bf90f90136023404c87f924be05dc56c906700160f4c09686970d26112419c9248861f15fc2e482978f4208da138d0f321bd0646077948e8247048c3b54153a2d619720a6c2d7287d048e57a81230b621724310814d02a6048c2d888f90b92188409590670cb9054e01385b0829b33d46164123979a06440918a830002281c13e815318924e74629814d08fe0a5a0a6cc530002054c624896d02462a0c503827d04e2303c9ad8c2d029a2bd2138cdd7239a121212fc7130bed054e62989c5185a048c5418001140e064447c896d15ea04ac74781530ddd0646392896d0322314c4b686ef061e2bd20c8c1231506054e36d92bc829b25b40ff8a0704fa11ac2ac939d0ae21bbc3b7847d1d1d048e3928c57029a00340a98af5238a1b7c340827f02462fbc0c88c2d04be4a94607425f82a60034a0784bb23be2e520c8c00d02a62bd40918bef1db2135c5ca412395ea048c6848a0704fe00340c88c49192e314a0c8c0270245054e5e6812301b250d47538bef0c46097c0a98c2d0cae11ac0c84153824605640928dd7181e119c0a984fc84bf0364a1a812315ea281c13f800d0e921d3c36d86f50bfa0c54979883a82a7146c62b412395ea23e40918bc70002281c13f827104be1b5c37586df0d52054c0958c2d024a003462b866b187e4a2460792a517de11ac90a871f0a1909c647c800101ba281a12fc25f12da2bd40008a0704fe0034979425f95ea0004503827f02462f1c47c800d01ba471436b86df0dd61aa40a98125025630b47638bef228e303c9448bcc82a70c440a9412395ea314c138896d11f2097c5038123001a07fc0d39107197a15640958c49185a195c232427184e248a2091cc530b9a10e44b68123259510e662b8af5001a07fc0d391b70dae1984353425f85ee1894138825f18a62bd4006852112da07fc429427186520cac12f8c5315ea003442585c308b209c44b681ff087217bc19f8d5710a7356444b4439a27e407c21c934484e30cac425832908b20c5447c8af5001a32dc97292cb013e0694445843904e24614503862505ee474c44b4271824a04ac2858c2c84bf314c57a800d109607e441f8a0704be0c54195832921fe209c22c86ef0de24b2c36d870b0b9a47149a680d908fe344c624425f8b8620fc50388f910a609c412f85ef0247115461f8b9502462bd2429d229041920fe17b9433032644cca03834682a7054c030883ba45225b2410ccc30cb91c960008a06861f09fc0ff8e91061e049418a87248fe703fca768a0a8e4b0d141a1815901b2056c02f82d304d209d44b681a7140a0a620c8c7251c6236449bb81910f4643023e7c6210b02196430e47cd80024e2a3d7c6390c622a2a363c00129b91a26802902103ca3aa2342c68510de037c4d64685aa46037445545418afe0e1229ccbdd176e0da45c244f981c61a2224fc4cb093d0d3e1a783f708460196342806487371234a084313874e0c3600f810884df004c564426384c609bc71c83b31c7509be1da83b71f4d098e7d18e37077e3e92102c88b00ae09ba0e9c4f50a65063e2798be51ea50626451839b206a16147f4416da9da06f20b0c143031206ac4894143831225a2044c01b00420c340b6867b028601341e69193065a43bc8c094070002002c554818f0cf24384044826515b10226109800b07d608142bf85af0d8e1a3c013808902c21ab20a1c67b0cae18443048015003e00841e4909507b619d48b284050bda17840a183eb0b4e04b42c283450a8505b632b865923c6075c2a08a7b03a6002c2c1812d009a0f4c7c5809904c6014c1e493f7226e0fac2f7867508aa011429c816d0d2d0c361898657003e00843cf86830b5a075c33d87af0f9a28fc5218a471482173c31883eb0bc6489c19283d321be002c0ee82b1061a16ec73c84f914791f3601081d70cf61ebc0e58b8d172e2e4c18e812d065a000471589b68f5f28440e58aae8f3f195c2d78b85004e)))) (q (q (ReplayFast.packedGroup 6 0x4f674481e520310476a148e8881f33d0c672811d01f2253c17d91668267356c05e411d94ae04744e982d704fa04f45f1932b22a62f8208eca57027a04747a18ce505fa37f4099413d8b5a3392099c2df000903e6672932b042603e44e9813314ae00342d68ac717c64fb46f092cc82674cac5f080f913a606a495e86dd0dfa16b43ff8be281f33dd40008b1e81db4c540b040cd828e3cc47a581eb1c1102ee5f980df11f902ae21f901e814714ec29940a189ea41c2049c42f2119019e2bd838480c73acc3c9402b8aea032a004c0f701e603342474005800a3e3a003c0c70735001672a810f02363d047f880c7000a001c25780ed020e1d7404d83a8800f001408d8ff101423fcc0878f41018e02ac7f5824700123ddc033800700c611ec24692151fd241dc015834d012603cc97380351df205241a7837107f23fb41f883e71fdd024e01581751fce3ddc0288167018e02ac02082a3034a024c87c946b22663be4109824902924952049c34d005601440b380ab00823f6c121816522ba1c048ac8375072e0e6424c849b093a04242dd82ad06120c82003c1750132024c1238ff302ce031c05580411a7634f40a280a3054603bc05d80f9094e12c414d800681f30424276864105a102ee0a28fe71eee014429f834302b645347ed83390f09028e0ba814501323fcc0b380c701560e6c83b800702120ab47bb8ff302b605140ba8fe70132059c055804108da04cc05d8193017a089ca354007a0ee3fa47f38f77048e3fac0208d3b1a7a126425384b101463be4518800680cf002408d8ff10142091c0028ff302ce043c7a080c70156010469d8d3d0372041c3238499094e4f640338ef900ae00d49ba8cd501f24cbc8d985b081f3015c7f58d3b1a7a0a8c0ca90cd0f2a08ac6698fd91fb63fa483b819f047d019e06381071eee02ac0a4934f00ce03e483f8ff3091a121483b88b081f33fac7f980c70736063407980f71fd200ec23d91b3069a0dc445c83f1124d019e90a8063a0fe03da004c11b1fe2028412380051fe6059c0878f41018e02ac0b7911b1df200240a2813c8013444425384990f5a3fac063802500123fb4031839b031a3fa4a1783f722bd018e24c864700b23fac69d8d3d0546065401d942d19a61e547f4907704261c1c4514009a222129c3d6864700b2031c69d8d3d06c23a7c151804f222212640b780c70082019c1cd818d1fd2228c384915922e645743dd823d227a3fba002c11b1fe202847f98167021e3d0406380ab0082019c69d8d3d0c36183c30c80091df2013c0128163055a0b1414482831fce0e6c7f4818d03123fac12381cd01f23ddc02c90fd18fa05bc8888c81028a001489e849900c63a7c7f78e650b4103e67f981670156052407c41cd813208f4a3a915d0932067e8ac88a281f304947f380251fe6010407c806302673f64124813280c7013c105832504263fd4031825123d5062625791111eee05241a78188831b031c1cd8fe9004a41dc1dd84af0d423fbc3ef91111fda4b9c7bb8145069d058e0048ef902363fc40508ff302ce043c7a080c7015606e466587ad288603b404c8f7709323fac1238149009603e67bb8fe701463fa401e848d01f20a7c7d5818d26863f62051cf771fce00940278ff300820d3c4518fed22b251c48ae8fd9048609447ed925d1fe9002630c860f02363fc40508ff302ce043c7a080c7015601040338d3b1a7a00d4051817502de3ddc0b1944301da002403f86b129de33dc24691b320ee1a0a004c2471fd612640288fe7006a015c69d8d3d028a001c0cf8023069600241cb915922ba090c1288fdb0bbe3fd2004cd3b1a7a37ec83b8c670f01001e7f580511fb2092441994712396002400391590d8a1d9c1cb82131bf61e0483b416382de3ddc02881751fce026401a80571fe6059c06382ad05120a0c9e9810301e603e41a58145142a123405d8fd904920c2c0998acf09ee3fb41ad8feb048e41dc34c413386160144191830b00a204cc19386a30a3902ee1058227045202f2051c03500ae186430780a1018e34ec69e81b928ea0b141448283014612642578fe7223603e41a58feb048e3ddc246805120ee0e5c8ac947122ba3f6412883251fe9019e7c78e55039a019c050cf8f01763952033c0a100ce3fbc7f985471f1d02867f981f11fd63e3c72a80671fde10740b180a1039e1cbc22641cf82c6019c7f7808d011634ec69e91590236043c0dc8ff11e82031ca5384990c8e129c55194911fd20d2c2468e9f039d081e27a913a83e339547c781f1021e3d020f8cf8f011a046c7f884af294d06263508fec82c7019c7f781631fe20efc72a416382c602440c48fe9095e32620c4c0671fde0eec72a41639bf6019e03385e11fe9019e72a8f8f02c63fc40338ff30177043c25694f11e81019e0b18ff100ce02ec7ed85cd1caa010405c8ef91f1e02342158167106245640c49077012202342578890831339547c7810f1e82529c24c84af03123faa0b1cf8f02363952033ce551f1e07340f88feb085202ec7ed82451caa010405c8ef9009e3e3c050816323ce45cc05e803f004a15fc10393f30426019c3da83f11e8212342a041639f1e059c0b18ff31b1a3dda103c38926e60fc43d98f4083e348342578e551f1e073608d8ff083733e3c72a810f22123d020b5c00d04964de2094c1f11afd) (q (ReplayFast.packedGroup 6 0x11cc52e40df81be14e41b483cf050e291206fc0df0ba229cc97486c30cda1d9475a86d9000205344f840df81be06f2058c16f0b5e046401385a9008e08a40ca8001197e06c40588bdd16e20f3c4ed80f7031902c60b785af0b52011c0918119004e08a40ca81b10b9e156c0588b8517762dd499f40b18b5e16a402381230232009c0b78229032a06c41b48001001a16bc01389db037a27c405884c115c106f61e784171a524a5a0d8c001001a30c45cc8bf30e820da407186a515f10656006819517322fcc5ad83690176135c02581b0832b048c3368eb5161a2cfc59392970ede1a7426b92b082df04642d7822902de00049c7416f808e08a42d78ba5176e118c2d4812302322f2c2e7855b0c62272c071816f149e072c13e877e82df16bc11489cb16ca011c5d28bb7001a135c76c8abe823316bc1148bcf0232011c2d7802717ee24041b4819500022d7c0f7816f037907be00681bda756012c06f81b182f64a8a0cac5af008e2fdc61a80271202283c16580e30d4a2bf20c6c04b1c2104662d78b9c814b4ce4671920480af003c02b80a50bda153a052c0a50b521b242d782290b8218842f78bc10496317400a802700fe093a052c00f0bc2153a02bc691230d011e2d4800f0b820f2c2a782c3008e1a446354047831a003c1e580472886003c1e581ee808f06342e081bd008e003c2a792b5006e0a6a023c00f0a9e4ad42e08239014a015c0238c6a814b08e40d2800d031a003c2a684bb0b52153c1e582c30b5e08a411f8495224a11bc0d981b11a2e009c0a080a510c619343c386d90eda04640fe88fb0726237c45f88d72622238a052c123032a07f4052423f801e153c95a85af0452170431080271d86093a11cc18d0b8206f62c0861118d50636007854f0b520f2c16185af045215fc7da818d024504fe15c8108825f23f447583cf11890466334839e81f700ec09740b197ba135c5c240aba2f649c41e7924c814b0cec14b408394a2246c5448a6d148e29d452f83cf0149003e0bb800f1742020c90f92cb0a7a02742d485c1012a0c842d7812304524c741248331009a2f4a041c083001e170408c8177012b2e8490f85ee810702542e086210156020c885865c810716bc04185a902460254114800f0b82009c7a480ab00020d0c1698511027e11c4133855b01620b14883894b12b232ec4af40b195aa2b8427d8abe8157003c5d085a913f1020e114931d0c96009c007938101060a6c7da400f801e08a498e85c10b5e14ac05885a9037a23cc64a80270002020c0558fb5061606943a1901f068e0b4c334857f0aee178424280fb0aa612ec9f5804919b20d942988bc921a902ae00780b1045216bc2d48123037a23cc01385c1192a020c00080950a2204fc238823905a6003416583470f5e0c54055866704ce1e6c2ad876d0b7216dc13d8f24847308e42f08d5c847308a428880950b5e003c05881bd11e6009c00085c108e204fc98e85a902463254041852d0a56027c2f7854904ce156c11c823f04f707fc4a5886512be04ac74e4267979630c457c88fd12de01840958edc8473156c2dc876f0eea1b6c39086f5047208fe4498f25124235447874239858a46dc8e2882725d2069406c8315039233fc7648266837b003c05885a9012a06f454783eb230d06f62e08229263a16a49eb8229263a14ac2e0862108b617842f68308816314ac29685c10cbe02c42d48c94816316bc295852d0cbe009c11485c10c4208fa007c229263a1704310805b00ae003c1278238801f08a498e85af001e02542e0827b0b5209141f580b0801f009c045805b0d5a015c0078019000206f4305882d101a21443e987a719ce1ef2058c6210f4617ba04ac29f012e022c2e68229263a170431083090b52025400d80190a22170431081d50162197214fc31106421704310865d0b9a08a498e85110b82013447481790b5e2bcc2d490af0246009c40d8001259614ac157829e864308a498e8fb5230e209402343118b9a0c2e31085c10bde2f042298229263a0c2632e85c10b5e17bc310947f009a009c0bc92af047e486a168c2d7150d0b2e00693a6858b30d44808973203a04ac73642af84fe0abc5e78c59182e30d4480874d12e50abe2e786610a890a7e3a085cf141d0a6e0239186847f054c6859506845316bc0138e7308aa1704310823f0b5233d432e88d10c26184430a802f0f9e1c6c114423f8b82188432e802f047d0a5e5598b99127e26ec132c55b220d093e023865c8497317483a835f0b01092612485110a7a4acc04091d10ab62fd41258bcf186a2bf42338c2a8497156c2e7924d197649c2124c6310c6e305a123c55f0b01091604a80970bb1077e44d8e7a811f0df42d8406d811e023403681de847f11542e1857f0b524d9c01b8c9e847b4a644b581a7140508a62e1841128164d12112c30705a1082e165812683e3073c00081d083df4c7c24a4137a88604da0f6c00d05e2289a0f4c00d05e228da0e7c00d05ea26220e6c0df01ba25ea0dcd2cf25ea0e120cfc1cb0009065647083931171064e79e8f4703c2385a0c6c5c10c42461c67a92ef0f3e1a441e683930da5052634a81491fae07440c4c5e90f2505be54582dd16bd058e17582df05e225d20a4c1d105a605bc0b181ef03da05247e1416fa90e48ca0b1c2d31cee07a47268149a90e48820a3d1b524e9) (ReplayFast.packedGroup 6 0x1b7437e8d63187a0a941cd81ab01aa0e6436e86fd1ac6521c3358c5487370d1ca438c3687330b5ca5043479aca43441a385ed20e615421a3d441068d0dc61f49300854b0004a438371054a275c32a860d13fe35941bcd0d128850dc6a43800106c22822152d4871aca0a9400089e0854b0004152436586de4ccc55042a5a1a23594a4386550c1a28241b88877130a1edc288851b109214244f640d586ca195430780d9054a521c1bc8d23290e035432a860f01b20a941b28371141103561bc83650caa183c06c82a5290e348c40480e101a90e5e3358c0086f303641bc43418682067a1bad48721a20dd21b2c3650caa45dc0cf437583960b5c0028341a2d248cc1a043658caa183c06c82a50c4e521c6b290d10b5e0d944be898512ee260c1c9837906ea25ea1bcc6550c1a12421b2c0d90caa183424886550c124b3c2d790d101c2296451c948714b635945298a49078203e4404836511010dd625f836d0b150dc6404836086cb195430780d9054a43440e643618cd6029a1a8c00f0b610d3e3368b308677069c4aa43398cd23b2a198d1c502810cae6e882ce864f144c47643239e7e25440f581e51e59067e16f819e864306dc1514129839604a2188c4692661079e4598e39077a3e7a0f1c1e31cde079c7ee41e383c652d2185c8c110ba23346ca8881175a233a184c5c5037d064697e819085db18fc312829d06ae4b3c96e42e584fa1dea168c66b02810b2e2ab88b70356378a094c26b035204a2162cdfd000900260048496855f003417d867e853f38347ae83bf1ebd097e0d582991aaa097c36f429ba82a3ed2015c03d25ce03cc01592dc852f139c30989ff0fc2424a14ac60d08d21de432a429185f215b2138c65704e10a1e172856284674884119427b801a5322133c00d218504fe068813e82d705aca724251801a4bea0e1c35b086a47fc3b4416d8c021ca432c940302da08ac8df81710cae21540e18081276d093e0e48f72849b136c148424b89ae4642124c03f200d08fe32b8089283908e63368a24826704cc0068a3f04720b5c4da42398266003451f800105ba2c1a099c1331559071e3a4846309a64afa099cb91026626d4000863482670a3c379861f038e28fc1f18b0705f604cc8b381bf1a42525a0e3c28f17220c741f18b0704921b5c8db81a5047e1b940e3882703f24b9411c423f847e2e42124c2ad0dc6092211fc23f0de509263798b91147e08fe25185ad171908e6a66893c8267069417d85ad034e24f413a813325c908a617d819c843b133407c4169998e029e2d680a7133e05a4868821d24424184972421d814e267c2d6816921a227dc4c081cb0c3e171442f41fda2d238bc72f811323e6380a0b4c99f1372029e05389f7190616b44fd40a7990627ec05385af13e9029e2b48741121e27f42e780a70281052e6bf87231ccd029e0ff8628806706b42ac827f03fe46dc65e935f0dba1b5c01985190e161bac403821d0b7216f441380a702960fdc128842502d2458a0f7c27f035a46dc36e86d70e161bac6dc8661250d06ce50f91b6831b06ac2b98de1052905be7a886531ecd05066d485af1b5205040b7818d15ca06cc4c781ab05f600348b381bf1a424b3a0ddc1ab04d63db435d414182de263c0a08a1915562b940d88ab8828305045758aab15ca2ae41b5816f131e00340d585730ebe1c342d68ae71ef2434417d84bb21c6012c07c83c3033a0e4c56841b186d606ac8cc88b682df06c40dd85ad02dd06c600081b0837700340008a9715560be40dd943d049a06f60258e3283770be45558ae5001a03e41b6804b1cfa065617c864105060034312867f1ede34bc153416f95ce16bc572816f032906ce0d98195832a263a0d9c9c915d616b40b78ae683632a5c3388aea832b00040c6ca970cda2bb20b7ca1927760b5c8a9414d8356341a0a0c66915d904be329867e82330a6497b800d144103d697690a481bf33dc7da40bb801a08c40e840b19a1208c2052cef5228642d202bc25b21da08d2023c00d05a21d02007c6210b8233d42d7800f22f6011c0528481001e00043a082ed10cd003e02b800f045202947da81a5008e16a405882f50cd202ec4e689bd132627cc4ee812b1f7102ee7d78bf11dfe2b3202bc481045202947da857f00ae0e4402385a90b8200040db8f490162537405d80591b4e07f205dc2290b52011c0528fb50aee120400082e3050617040db8f49036606ec31080b1017604043a880f50282330205dc229014a00047da81b7090216a4023857f0b823d2439f400f801e12ec2a640b1814a011c2d780271e4216bc0138229014a3ed42bf8057008e16a405887390e0a1c2c51780bb0cd222ec47683cf26723edc2008443076a000465f83f481770da445d88af262222d2058c0b1145e0da48f640b18cd24fe446a40a5808e16a42d7800f0452048c08c8027016223f446288b911a623ac0978369252e1dbc3b9869d0e1e0292058c5af0232009c02382290b52048c02b85c102de02c406f8c3117322fcc543836901763d244b7814d082e48141db90bd1bd9053639e86e1257a06348bd40bb8b5e046411485a9008e048c0b780b101be2fcc5cc83691862118c54380bb09061cf4370814c831b00043a0414da2f600048b3874105a6376a05dc5af045216a40238123023205bc05880df004e02ea06fc0df17ba))) (q (ReplayFast.packedGroup 6 0x184432b819d25de10f211fc2010b924bc40fd880b0af239ac49d42019b62138c23487e125e208047f19459033a08fc03d8676847f191c8a0420189c620f20fdc6151c91073645983bf03cd04fe5c289bb15662e242ee88b8822746dc0a040cd93aa06a442d40859d9e244a03eca6b0c76305a01bc5ad0b5e073403e8385022601f4016849921a200dc8f4810a806f044c0e6807d005a126404182fd21a2187c5b586951092510c09f8109019a396c160801d0022007c0fd80850d0a075c1d3803683fb126446c8517064d07ee07b8d2303ea26dc5b69363148107d602584cb1c2901f69d6802d093207345b5807c83b7096c9198234839b00b424c90d11ed5044e868802d09320b32066c1091cb60044a46407d8d2a4b3a024c0e106d2135c6d1402d8b5a00b201bc049037e00dc79d8f391e66111c79a403790ea036c0e581fa805b076c04182fd21a200b408980d9019a01f401b81cd0926348c34280b703960cd40fa8346839b15fc01f8a0b037d00de03e80d901060bf401b81cd0afe19e491141cd81060bf403e82a5019a036486884931a4602dc0e580d18cf61e4a05bc1cd11020384434407d80fa09d4146407d81a203340fe863f0106036417e90d10c3e02dc03e86cd19fe0044342823f15760d9425c40d181060a3406c80cd21a21eb410080ff0c7e0bf4169861f01a216bc43a85ed0ba60a5c91283571576041404d83a523660f74342429781b2124c691885b0d0a27549f58e95175a21f443481ef110d0a3606681fd81b20cec71640d18c36034414681fd2749044e868811303ae076400e9450822700b40ed829721a2020c17e863f022616d40c490d101060bf431f81130b6a0c8c3c982a58afa0c2214fc57f1a5d0a5e0ed808305fa434414b92e729810a5e016863f096a434404185b505fa187c14b81050136318c1d242978b6a187c00e801f01a218742d78566847f004400a81fda7b604120facc5d0b5e19e2089c31101ed00b6236802d03b6020c17e90d1009607d40fe81cb21a2513472f81131c5d07f64be80dd110507d6236804b005a076c04182fd21a207d40fe92e7074e09bc0eb823f0396220c53184db02fa38ea11fc26f01ee11b430f83471cbe19ec328918909b600ac71e8169282a44aa0fec04b0c3e38542da84db0ca2298c0e594531c0507d6016808305fa43440fa897d039611b402581fd06f2382c4c689e683eb11b4025802d03b6020c17e82d321a207d444181cb04fa463c0d581a711b621842e4823f01ee0a5c635423f9c2a16d426b8c6b119107d6236804b005a076c04182fd05a643440fa80f71c2a135c529863903960b945ec831d158507d6016808305a643440fa823f122e069c14c800f0dba4b1c532423f83b6020c17e82d321a229a414f82990dba1bf46b1823e853f076c04182fd21a206ac11fca65052e1b520fad0d1010611b4025802d05a6072c13e8ddf03fa463c36e81a50d7a07d4134829f28b2184c32c8611047e0134247823b19ee3a6214fc27d08da012c0e5918f001e0c2a016c46d005a020c17e89e121a2299c1a08baa805b020c17e81db21a2299c236804b053e278446e8ddf0dba1bf406e861f0ac20a94016848f06cb184c16c402d85fa278446e80dd05a60d9c1be8c07005a06ac8d185d32966255a152c08305fa278424b85b506ce0df4a598c0722ea255a14fc9e111ba037423680f717aa135c70a41db81060bf486882a50b5a076c4f08a67053e2eac23683418b5e0d0214fc5ad053d0d060d88c0683b716b414f85ad03b50cee7d88113064506361b285fb03190c2e0d5833a854b160c14f82a50b06076e30f85af0c7e020c86887ad0616543c082847501a2415c85481db0c390c2e19f8279047e018a16cc7a30a3d0a968688136853f434430f85c3259e33d483680890d2a076c23683a70d220ecc1d786930d1e17b42288403081a520ca6f41db810643443048f270be601320c9d22b1d9903563d68158819b43447254083a1a23594a4382a501060004066834112f9033600085af01060a9406a86550c12521c868819302d22024a2c81bf019a067c4bb80db07b103360eb826f0199064e335800101060a9406a94871aca43444de839309960c4ca218f62819b488491980cc81070b6432a860d1aca064c041848f16d5020e04181ab0b5e0b6414780d50caa18243068809091e516407b81bf05d63cc20c9c083035616bc16c828f01aa1954304860d290e35940c98809091e516407b81bf1e75064e0d5828f03260bac4bc8f531f961ee49158d1c83270bac2c882c31a89020e2d7813305b20a3c15280d50caa182430694871aca43441ba8809091e516407b81bf0732033442386c9074e0b0c1d481db04f24a8400a829f1a864a040c9807d06160fcc16b86fb01050dd62d78133054a521c6b290d106ea29945408a770726145c26582eb2076211c822437586ea0a9216cc5af05b204cc6b294872736434415286550c1251641ccc28f037e0e64532895505be4bfa1ccc28f07260e640df80db09963f4216cc6550c12516486882a50aae0b64147856901b60d9c2b780d50ec21b841cdc2eb05310b6616c827d054a155c1b380d522a10e6616c84cb20750d1e6fb9473077a0edc7fd41db874e0ea401081da854b16bc1a3948721a20a94542866b14f10a961a382a501aa521c1cd81ab0732) (q (ReplayFast.packedGroup 6 0x2946174219970e13949d98bfa8187520419686150186022491a838b1b3d085e19b924d08f615a40dc8b8706da085c5c382f10096194c33f84411cf9085e2d6883d185e29d42ab81cb05ba15bc3b086bf234d06e60dc89f2838f0cdc92641b983722e1c1b680e104bd06e600682d514e905563398c2082a3129c98f40f59dfa085c10c8fbc81d70d6c1b185a681cb30c447e8af92166304a033d0e10e860dc202ac1ab2945014e0068a7305ae27c2028c05f2121013e13a80b32595002e005867101d6002c0288053009e003433487d50cde20e40078055035632f43f4404f809e003c005866901c9013e0058067009d03ae000804e81cb19bc41c405580aa002a033c23100ab19a4422404f801619a43fd400b8016013c0728067009e002c07587b1001e16b43f8838f1a324d2c6bf404f81d603d4027805304d601540a8821e80ab05ec02a415180aa1b3c3548051009e054202ac00b00aa1e7433687a881d7019c02a81c728b1019e005806680ab002c02a80678fee19b442b40558016015403340e5a4b61fba033d25b0fde19b441c405580aa019ca2c406ba63249a423b850880cf43ec3d5405580aa013c02980670f5646bc6518d61220a51242a7406780161e4c2e180e500d61e4c03384e50ef20aac2be94ed18dd019e0358793129a03ac03381550c3e16b416c855327be005462e415582be0396072806b01de06e2072c793259e03940aa80eb046a17a41114235846a012c02785e71be908d602a804f00a649947808df90d6e079477d422380aa013c7828f091be60ec49328f0681d71fac336880281cb056c967806b01d6039468b9401298903d633687be801703d4000805500a601ac32b87ab00160f349208270838f1ca43d5406b80d61e4a07ac84f00021f4407a88410fea1dd437a8cf90fcd03d60078223046e08d4000823f038e096c035805500a203d42628ce1103a00dc271881481eb1d3c37a8cf9006e03d43ed84e30fb103d601b8055093203d427587d7055e31aa12dc03700a21f0c27187c50f82119c28991dd0e921c7424f85ad071d071e028805500a632943a5870b038e1d043fa87d50f9616fc2d541c780aa01440e38ca4847f00dc3e38083047e205c271880f01c21f746778cf8847f020c3e3805100a608fc40787fd0fba33e465e86ef0de2069436d87050e16471406c825b23ea20a43fa882284b701540278805088a0ff4035836723c108fe8a387dc846f088c41a881f046e2064233805100aa000428080a70e9e1bd467c8140846f00dc25d800109c6029c07c80e119bd088e11180010c3e01ac67a42358cd6215a111c8570cd620d200bc017003e394475840bb8ada20f4006867f01760a0c31293d881772e0c869803b001a190433f861728b239c2058c079052101de111864b24de192c05d80b10cd208d43378077188102c611a864b046e02c49234237990606b4687866f04fe050211ad24b000219a448e800d0c96320c0d68f6d0f0e133c0e742238c96491c0008222844f0ce4a0f8c04844719bc3348145030a31146e087610dc200340b493ed0281073e006864d113217c46f141638c4613cc5f28d9281ab0ca434640b78b8646e2041c083016e0b4c0b18343001a332a05bc00d01a9020e16f82eb039e0b4c0b18083001a21a4111827b0096089c27184e5016e05a40be8dfe844f51041a14223839e0b4c0b18083044603da0b1c00d02c5088e271800d2885079e1988168827f003c24284e1027e4d94950871b03cd04fe09f8f9d25be079e03c825d1c91016602c81591c92016403c865719960134a6c8b8e838701e423484990c46138c31f8db1005a4cc4100861500eb0cb40e1804c80b3016407780e700f201d417f819d03a254b202cc1e700b2007c03acec704ea531a02cc469092a36c402c8075004e0e2203ac469002601d4968907a80b3079c13a846919ae01ec2e5805900f2420c0fd8ca1004604ec4f192410099079e6d8813e839b073445983b903cd08064f186d520b107360e68e3483f747e411d41b78462540a03cc22300f211a4968822713c6188c11381fb08d233440db8eed040221642348623044e06dc32394cb00f1089e113823f001a01e423481b70cfe08d448c82bb10d6125211ac00d00f211a411381b7046a007c33f80210c22196432385a70bc60c946458237092a3a640c84235846a08fe3088647001a19fc15f80c4846b00348ff81010321089e2348227095e123a113c4af08d2191c0068101033101e601a8201001a01e40ee8acb0cfd077632c8275099208d203cc5c5006a080403c823504ea04fe6eb924680f339ac11181fb101611a4311859920aa0404a688079044e4c4a03cc22303f600d41548dd70402003411d803900ea01e46808927280e4c9c09f83450b3e0772111c1b7040216c201ac5c5006907762278bbc806b39ac0db820103f6191c00684690c46040401a848d007a06641ab8f4f011e0e220ccc65703220d5490441918cfe44040264035806a064410081dd0332077415f837318d507760068eda806b077400980352625077611181011cd606dc10081fb0c8e03cc5c185b1057e440490794d10cf601342e9909503ba169c2f183d284470ffc3dc41b78daa003433f8409005e195c2e483ed04da0d6c9779319281a06dc8b291f3044508060fd84690c464bc4100837d047e) (ReplayFast.packedGroup 6 0x134203bc00d09a101be456864b0cde0034334806f12ce01dca81864d0c564c2a037c0330cde0034334807901f2024c326800100de05a2049c07917cd00ce337800d0cd2089c19c800d006619a4326862d0002024c4f34033801e19a40198c0a818300cc59a40bb802e490c049c1ab039d01be0708da4806718b41ca400b801600ca035c00b02c9017600580ce807f002c1044023801619f200dc017003619a40d589bc8037005c33489bd001a2e6c7f2827f156900663228017001a00643c38669137a073c19c88f100de3ffa00cc7590db2254c6b191b71561005e00c82f9002d006600b85af0b5a02ea00bc00300024e2c363800380ba005c00c82f90006008c00d854f007e1214a78403f895a13ba001c6250006197401f80230afa000c31287a30b8a3ac4a00801a807f006417c803e8037005c00d851f00bb000c75b403f80022b2a001c01700361a443478003075e1a52001c6570c26008c00c82f9002e006c00091650d1e152434b8449000613bc24a82a101de024c22a892680071a4434b8427008a0034081810121be064415e82bf05624414035812d0b4a0fc400194688047006417c88588033005c006801b1dd219fc75b4017802e16a402e401780ba191400d8283000218940068017003219fc67e803d018e3dbc245861d04a63d3a00cc01b00ba005c17c82830c8a189415e82bf00460d5c00c80010b864b7456540198036017432282bd057e008c6b640178c8a005c15e82bf0032008e30880c510d5006632282830c4a0d5c0694017807e19141418625001a19fc1ab829f14fa005c2d180190045024e8ad817b2635017600d8001012603042bf85af001e009c1ac844f00b9034e01f81468127024c060c5b105f206540ce856c81270a0c8e4405d8892189465687a304c5007e739888b016d006601f8001003201748fd80c103820134a40401b80360d4c281828300021894049801f0202034c64c86a10c3a1ba402640938036024c2c7939a812712bc00d80930202040c8a2861106a6140c14180010c4a025c04e86e90742422c66981d5007a20f456587768127006c1a98503050618940098019003a024c308856519aa065c1d386c9074a317444687971992024403c85c32689024e00e801f86a6140c1418625001a007c25a84af0332187200fc2191931006e049801f0c4a0d7c00a8283003600841ad81ed009a1d441ae8f4f0752086604d810683db024c1af835d002a007c00d802105060004312800d057a19fc3a88f4f0dd20ea2049c093057a140c31281ed0d420e8c1d3804d0136163ca3a41ed895e07b404982f90002086404b83a10b620404013800f039a41bc1ac844e84330e949ff82830c4a12d42cc41ed812610bc75b82bd27fd024e0f687df001a19fc3128283096a024a0f6c50305061894006867f03da08647df8283000216c41d283210b820e1a10cc5ad107a12bc1d341ed8b32163c2ce828b0d5605d425a8106831b0dbc0d581490319076e91081da82930b7c0a441e99f12078e1b589be8377003c92341498106052400082668293020c0a481f08313139c14a848e829308dc0a48b8b03d2000410c82d31bd208d41248188829307a4000821905a637a411a8249046e052427381ed0c4a088c2d6823f03760eac0f1423f843208dc0a484e703d200041698de9046a092411185ad03da12ec006832d0c66146c12d83c9001e1acc11f842d09561b0212dc00104320b4c6f4823503d2146c230863318361d2438e84a08493003432b825d011206ec28d873a847f0da49f141e383c617a467a41e38432003c00681e305d20db41b48455149908de2d6800d05a637f20a4c001001a08641698de9046a132c0a44223849252042a041e983d2020a10cc083043207a600081e8843308643358222846b00341788a28844700341788a2c843f19ac01a41bb837608660008082838f19b401a41bb801a0bc416f8a2a830300d4335818082fb05f40bd8b3683732394339889c82ab194c75040b189ae4cb2052c08321c5023e273803680eb0674271803705fd00d65c38075014a30d405888110f0e1b6401a8c29037227cc0d58154806b029461a8075016220443c386d9006a023c0d281b905b627ca047c035014a30d403a80b110221e1c36c835913e612046ef88ec806b02c40528c3500ea29d42d481b913e606ec7da85c7038e23b47d78bdf01be12cc047829b0abe0b3c01a8217801e13c20e3c0a5004d06ee0dc89f3014a30d403a80b110221e1c36c81a502a906e60528c35000219c45a040b1814a30d400682e114e902962d6804b0b5e30a4617861f00ea02c453a82df039606e44f9800116820b14052806917be18fc32984690d2a50c472f41b9839605340d5923c816316bc61480b113e606ac05889f30b5e30a40dc86dd0dfa358c61941b9801a05568db8ae2816300340aa89610b5e30a405882f9032a329c5ef41558b5e30a461781a91afe1d8435f86e102aa29d400681f704d62d0400089f327da2b8a0aac2df2461030e7da83811ed2037a03ac4bb2766012c26f84db09962f7c61a8c2117fa00b403a800f185101d66f482d3168212146eb882f0ad2416403a82f900f227cc0dd896080eb11a431f862305fe0c44711807505d902960e38217034a0cdc0d481b912c2055496a8b8706da11ec2b480c317720e1410c8bfd0b5a))))) (q (q (q (ReplayFast.packedGroup 6 0xefc08f84ef1b8d047e06d861f0c463b8c2778db681db17b408f821301b6188430f86230c4a154c25e80ed1a61047e30f911501b7036c080c6250105036e09486030202058c08081290c06052c0b280db023e040408181290c42187c3118625074212dc00d82750a9a06fc2f690af17ca3b541278d4c82cb187c311816502d612dc2a68be5191105ae08081290c06052a0b2c1010252180c0b1c4af0297178c92c4101823e036c3108625057e04047e78d1e8203047c15f80db0252165c310861f0c4a069413a816302c204040a593ac823f187c31283030c42189405781bf0c3e059206dc16b015e3c4c312861f0602269c31081bf1a3e047c06d8333047a0c6c6c2416b8bfe181c30f862502d6095c12a822482d7003405792910c4218940df861f060e31d4a3c8d05023e046c0c38d9312c612b42a741659a3e0556019816082a7363c1da8d88829700343108625057e0b242568d1f1b3636146cb8665047904a6310861f0b6103463ad832d060a36146c38c668037006c094800101a216b40b541478c263c9c12e41298036051c30f8129006e020c097865c826718cc18e82b48253055409480d102c904a60688155172d034600d85af0266054c0a48001002e160c0a3801b02962c3c5238129039603444a0414b8266054c0a48001002e160c3368a25039606443ff87570dc6128c0a54191802e00040a3801b03522494068c1db01a1054e0998557003606440c98195137a054c1b04195826606ac0998195029249ac3b086e1236e0504335839e832b006c0c9803702661394273846d010649ac3af87610e261b846d591b71549064e0c98132832304cc0c88193a8c2064c587813325562ad20c9c1ab0cda1ffc3b086e1029246dc54641918266051c00d861f032206fc4858e528323006c01b8133028e09d46c18193032217342e785ef0e6e26f432984510596148406a8a468327006c09981470e820b2c52182af0f250646099814904ea051ca1186dd032226f40d5839e832309d40a3801b284a1e6c0a486310cd6064418a86670a2239cc05393530281064600d80370ca614820aec5d318d5052e0008a8c828f17140ae8191028e052c93c4147828e005c0ae8239148d06460aa815d02d72e5c0b2c66d1611052e0a4801b0b5e04cc0ae81291616051c00d801702aa16bc099815d161e28940a58b0882ab16b400d414782ba518400d8659028e05540b2815d161e25045cd8287156905960ae8155029219b4585892503de2a320a9c01b006e1394273815308d9057600d80370ca64d5a0aac01b0cb251620a9c01b006e12ec00089ab13de26b20a3d2f50265006e0a98133028e006c11894dc8037054c0a3801b0265051e0aa8147127d055655987cd137605740a98133173a07bc5cc4153801e421a0a3c1470d062acc00b89bb04fe00345cc8c970265051e009938a8227451c57740fb895a51d207acefd01ea085478140df9a2603ec2e3855d01be12cc1be832a820305ac26840ff92c603be089816881a73b8478f822d1cd5030606c80c080cf11ac870874300ce389c49640c18cde079a040c1a918a101fe0fe88d90a2a238a017c2771e29004e2e486211b0645e40698013010200bc06a8152805f172413a802f0f3217ba009c5c904ea00bc2f784810c4202440609507064a004c03f81fa805f120413a800f0b9203bc1eb802f0b3e03fc04882112a0d00be310802f0f4503fe13a800f0b92117491480b9224103be240857f192603fa069c5af019f09648b340c1805e197205dcc11069e304460683970002278406080370976139c5ea846d01c2431405d40c5829239840f940c1824619a460840bb801e301a03bc31f01bd01c67a1800f164202ec5938071035601dc4cc407181762c9c0608a2700321e1c3ac800f164201c43ff8b22818302ec593800f16420ab44e440bb829202ec2e2800f164201c45918aff00960314272863f0182005c51381cb245e069406786c901a6097401083532902075c50e8e56819f005c5d382a92662184c6b640c1817603142728aff0096003c59080711646187c0a489990356033c06080ef075e51dc3b086e1236e2a42077c69118cd030600786c901a619e41a980c081a7317419740cf8d2a319a062caff0096003c59080711646052458d93b5072603144cc81ab019e4e6c1d386c90cf2030635980c0819f055473f40c596460a440348a271bfa067a05dc149001e2c8449480bb133201c45918d7f0ec21b849f68a908183287472240bb801e24a4590807116462ca40a48d7f0eae1b8c00b8a2709462a4203bc017139101c62d68e59164d01be1bd8246806719a411e40198cd219c433780191696006400680330ce219a40604033803219c433480331142003c5a9800d00f2375c242893701b20d9c8d18017135100ce33886690032003c5a9864b01750066334803300de01c48b380791b06003c00682f700ee083c0c9801908b6114c06a92288033003c006820f00f219e4a3d81a50b8a4b2c9148329223e006413982050a9d006696582750b8a01e400793eb2a0e024480f85951c4a0064099407788aa09d46c19229141a007a038c06f001e00cc006866900ee138400b84d1047a06fc6e28455018a153c292852b0a5a23cc88c90b1016e01c410240c58b86174c07b93eb104101de037800f275a000403b40938002) (q (ReplayFast.packedGroup 6 0x2b840ff80b513e220fc17b8d58807f06b405240098036002403f924c801301fc1f281c7010e03b403f803f022e00242658b2b1ffa01d2004c03f04de01fc3f680a9017e020c0258e8506ee04a42478009007639340d581a716720bbc4954129804a1a5401f826f00fe00ac8c4837d1c9a06ac59c4117810e03b405f80dd015201fc6eb81f5165503b601f80f7017e0374054807f0096385426b8b1c815302fc043803f00fe12ec27380ed015205ec08ac071020302b42d78b388153021c27384bb017e00fc46580ad015103b601f8083010e139c07b80bf01da194c79140bf807e012c05f89df099601fc4ce887302f6020c80440bf807e040405f897e8203021c03f803f133a21cc0bd80830096003c4f58fff13a2231c1b684d7254502fe04384e50c7e01fc01f82ad25f1021e0c0807f80fe010405f407f807e01fc07b8115010e0bec006801b01da012c704407f822a040404382fb006e003411485af0b5a01fc299801b007e037408b8203009606ac70487551c85045e00d8f55091a15848198e87076240f203fc533003601fc0258e86822b040401f821f02d10406043801b006e139c17d800d007e03dc02587151c1103b606e80e1119502fe05f8013184e00fc4f881ab010e003457088eb01ba471436e86fd1ac630c206dc065184d02fe4af803f13e2021c006803515c2307c0078c2703de30c2057c4f9012b0db400d4087808202bc04a808714e6309c7158c30815f01040438064812b00fc043804113e1021e01f80370976006c04a84e709ca021c43989d113be231c78b80830e7a1a7c8ef4087806e025427284e7003612ec01f808714c2235c5e8827d010616bca82836d17f1021e0438037003612ec01f93630b5e29c4056c1ab0149021e01b809509ce006c25d803f119629544638086812b025401a40a98b5e239a04ac66b003600dc25d803f014e239453780dd010f020c6ef86df0d02477a01fc001007e493202ec1490352443a01fc00100d600d402e803f0002006c0e3889d00e2092c59e403f829200940008017003601ac2d680870ca601a43288295028e02a404a817d007e124c0e6829d243a0c4201fc653007e1242054c01700d2121401f8dd6810f16b40438017003601ac0ce80a90312139c35a8e6308aa17b43cb936f03ae02f2054c001003602540be81bc812b00040dc4087802e2b7c2e28017010e06bc04a8789011235b204ac087036a06bc8318491002e194c271830d24ed021e04382a30c2a278c15182851ba60aaa043c001002e194c0348651028e0802035c0410b5e01960078c1e80bb19b459c40418cd200d201fc2ed0ef100a61dc801a804b00fc00d802500ca0ef40208029096e20ac35c80af03ca3502020c05d004a006c03283b7077a0efc02084551b8500a6014865b0bde021c78d40658152009202ec129004b0094644803f0c46187c06d8c7f0036017463d83ad00ca321202ec025191200fc31086230bd647f2012c03f004a017406d882b1b6d0176012801b007e00a430f8623077601ac02e8d7d09521524274405d804a006c1dd805d00d700fc014865b0bde04c46ee405d807e009403584b700b901ae21d86051c5212a42a480a2804b006c01f86210c3e188c0128385017e01041dd83b1094a370c2a481348083006c3108623070a010405f4025803600fc30f8623004a02fc03583bb076201946e1406b803602fc3118041807e187c0328162804b00fc30f8623004a371c02080658a9213ca020c6230c3e13cc0148d730c46188400d80411b7e0d5493a81eb01d9010601f8d0d0a7e370c014865b1ae602b4310862307e201041e4841921024e44396872b069632c403583d51b4213d40bc84ad0129009631086230bd6006c01f83b523fa0fc401f80290c0a37746be8455080610340568dd51972009447784f5260210840a28064817f17d41de83b71b5d017635c81e51a9900fe01f80458096006a01fcc8d007e187c31180a9191213bc24c84af09e631fc2138045005231c4310861f0c4611541c28c6518f6059c1a685e1192201748ac8115073902a60148c710c3e188c32d8625022e317c063932f1a3a316c11d8c69043624e400d403f829600fc6668c88807f02a40a580290cb617bc31085ff0c3e188c30280411af204040b2801b076a0eec05f83850bd6021c1f884b902a6372c6b984f32202107429f8da1007e112a0b2cccd1bb904562c185b0817f36dc2578162807f1cac121803e8153052c014865b0bde187c31180bf0152006c30f862309de04520b1cdaf1b660ed463d414b8976152c094c61f0c462f9208fc3bf003503b68968d2c81b7187c311947c815f00a463883bd1add02a62778c88805302bc3108625037e00a430f814a805317b406d80290c42187c311865b0c4a02bc0df811f08260e140548155193902a6076801b01b6188430f86231286252c4a38949199e2512014c0ed0036036c310861f0c4618942f681631b8646941df83851b8e0fc427480af0bc614fc0df8dcf1a4e04a420f80290151058e2f6801b0c42187c31283b5015e06fc0aa8d2c81db18843128213037e03b20a5c15518d104a600d80db0c42188c32d811f196a0ed41dd8caf1956104c1c2411f8c42187c2d8811f1a5a04a42ce81e11a9104a600d80db0c3e188c6e183b709de377208fc01b01b6187c31183b50776) (ReplayFast.packedGroup 6 0x44c5f5404b81220024763804b12d102460b0828f01062bbc47a80dd238a1b7c35486d70e8a540c3218b5118a204ac901814f0cc642b4604404b84260584147808315de23d406e91c50dba14640a181bf00962f0c0308ad70441012ea818161051e006c048804b1c0105863218b5100022802090c00118720cdc0b38120827303643c8412196a228044b4808d14fe050c18192bd06920d0c13483151d822bba048ca010106006c06c804b0122050c0df82991c861b7c18183070d020cdc046813900124d9460484cb024104e627a88f515de359c0958e1a8123172c95b807f18d604c447a8aef20ce04ac004408d96a201fc0068b5112d2023403588d115de313456b809105ee28040a181bf0912346c13490ff0689024630a800d17463562046c65916a203fc0468aee80ff059c08a85c5245209d418a807f1e1a4fdc1e6408d812231344b481ff18a20264046809b0272083484b8f0d193605c40b9900b0cc6403a048cc4d1086058404882791b9a0d1415e937682c325a40ff8843212e136409281610a9e149c85880d5062a29fca2b86ef0db6000495e8a0082c3210c229937700020b4c5008161197905e62aa92b882d7038c90141678b8a04c2068c01701a105965438af9063a31620b1d033205a13dc7be4153835a0a620a6c51f0035021e04392dc8177052479b8153029a266c00b8a290b5a02ec0e58779058905360b1814d0b5a054a0b1c5af02a5057600b805282a742e4599414d965e06ac0a480bb02a62ccc687827d145200640a6878682a702ec59781ab0292054c03884e702ba036424b836728ee1d8437091b71525057659781ab02924b6405d4153817603ee2ab814901c23aea012c02501f500ae012802a829700941054147804a1bfa0a2c0251bb1049e0128126826f00940c14135804a3af2098c02519e904460128110825f00947a74129804a068208bc02528e904560128c668203009483440ff804a225a076c0251edd03ae012945281b7009470240cb804a419205fc025019502b601290548153009448f40a7804a1e8a043c02506ad01ae012865c80cb009430e4059941e09fc57e4055a94e041c237849480a70bd47948ec500690126325866f24da087466d403f96e6006a01ac2e30036137c3348231150218bc01f82f5006a2bc4024941b11ed0126000887a808319a4578403f8c9606da01ac00104624a3a004c0410b5e01640208055038e2ce401a80491456006c004807106da135c0358b13070a111459b8a95065a0c74825805309ca24ac032803e80d7006c02a81c700e20db401a80491456170c54a832d05020c74035899d010602c2035c12d1ad900fe00d84d700aa071c01f899c801301540e38b390092002202cc055038e2ce4024806b0013016409b800880d7006c0258055038e01c41b684d7078e1c443ac90b7167901960e380550036010400481490ef2522c0258ca700e1016602a81c70082002486581c325e236c44ce892b06ce036404191a280ab010402c8001006a0d84024805900aa006c10f8a6f00d606c460c405980820024024803709ca04da02ac041006e12ec000804900aa139c0328a4b13862e7c13e80e10106452434d80450241015602c806500aa2e7a032c0010106010401b812f259d015602085af176600044e180370976015202cc059001201042d78001259e170c309806519ae01ec5054065800206fc020803709c61e4c0ae80350a66204c4b192530d2d016610f8bb0809301042d780650082016415782fb002e006c967804913d6270c1b590b50ebe1c34389808713a242744ef8de9049a029a043c01b002e01244f580650082016415792cf138642d43b086e105f600346a9819d1c9203fc1e089de8093010402c804915b600d40438ac51aa60b42043c04100b200dc25d801700ab02b400d40498082016415792cf001a006c13f80551766021c0248bda810f009402c8041006a01942c182af05f600346a9819d215630642999253184a411a02ac065001a0152032c04100b20abc967804100d6005c006801b0b5a308c4f68add176a06ac6b44059838e005c4ce801b0082019459b84db022a006c0e38065166e136c0548087002e26743f6800d0082002405f92f100b236c427183671256036434a91a312762ce205fc1c70036012c59d804116560e4c32980b59d4202ce1d3939b2a3901960e3801b0096021c59d80410166139c0328b2b09960e4c75088470586499a032c025008202cc05481c7010e005c4ce87ed001a0024978846900b2375c1b3892b01b2468c59c84790a0a0c7c032837b287610f2059c041038e006c00b899d00e2135c08040a9838e006c02580871676005c4ce800d008202a459b84571bd201c459580e10726382491f83a71cfd02a629f8180810f16b4020406586f60e0c9e94053804a319c196812c809f136c00d40418082021c029804f00ca309c04381ab13e1013e04389f1009e2edc0328c2700360dac74b8ae0814b0dac00d4069802e01a2043c0350cda000459f404f81b6493401a8ae1009e29cc18e82810b8600248368c310ab201fc4af84330dde1c6400d800113e206b42b88cfb17b901fe01285c30cba01ec13a91230259013e01285690b860024926865d11a201fc4af807b009e09d489184510166321c02693ff01d616c203fc025249a30c42e1865d001a))) (q (ReplayFast.packedGroup 6 0x10c0178d330ebe1c3c0b583fb0886153a02bd24700360d9c1b688a480a33dec0894043834a06a40bc80430356490a021c5c5248e04c4004813f19e6118c00d836d005e4cec06c80c9055203fc142816b0156014483d40238a22152a00fc4450035004e13a8d830086004c0659229224601cc00f4013a452004c011838502da02342e28001003609d402b85ef01124b942d8922b0b2a48642978e24811309d42e285ef0b9a004c00181f924a200ba02bc0431b06114c22d80d5019d010e01185c509e62f9434a806a804702c40118079001a3b1c00082750b8a392402194b70cfd008e76380231c91010e02693f71f1637449ff4023805e1c5c044800904ea0cdc2e282132302015c8f883d30cf60f34120804307a245f41878022809704ec004402f805e45ea001c0030095034600180d080b3000c02c417d80064ca2040c0030101021600180848157000c055407d800601f208cc0030231048e001812282f7000ca02417980064e320b8c00317e905b60018dbc82d7000c938416780061d6a0b2c00327d10586001901c82bb000c406414f80061e92099c003106d04960018c028243000c4f2411380062a7a07ec003162d03be00188c481cb000c4c840df800628d2069c0031269030e00189728183000c5af40af80062f3a056c00315f9024e0018c1680ef000c623406d80062fda033c0031241014e0018a208093000c50740478006224a020c00312b100ce0018912805f000c01780010e822be40198009011a23f404180dd025613fc901403382ce00be029800315f225bc0008741005e012c0d68033130e011c0048049008246dc36e851911fa2f2c7e0909b251a3ea407e826901ba07147884053800600043a0896f005e012c0d68af9008246dc36e86fd0066261c023800900921ffc0919365182611ac32b86d70dc609fc62c885108aa0f841ef921329c2175c857813317ae2a1c2c68593015a4a2c090803d00d90126001896f00021d04017804b035a00cc47e80af17e5011e00180010e8225bc017804b035a2be402091b70dbe1aa436b87450066261c47e8c5909ea04ac8c2866301ca13f40a78a128083000c00080468067261c001804100021d044b7802f009606b457c885100fe46dc8c286dd1d82049437e8269009200cc5e54049868a429c00f4041800600043a0896f005e012c0d68af902ca00348db86dd0dfa06fc0198bcb006b174c07f4033a6fa006a017c003005e003c621402f800619ac62c401988d60022001c0030b520bd40298003009200cc0ae802f034a00d400c87870db201da019c0410006004c0ae80490126014c00c87870db200d400182f50066030425940338092366432b8053006a000c3a190e125a6019c84f80328127057401a805300321e1c36c800305ea024c7da81a500ed024e049804901be000a049c0410026000a024c15d000600d417a8481009101de33780ee8083192c9238035801e000a019c46b1a8e192c2784003800600cc37380410cd200d400c87870db2057417a8003047a549c50140418cd2000c01988f700ee2fb4001801b02ba01045014077800619a4019815d1406000c47b82f5006a01e460594d515e1010617a84cc8067000c02082f50186023404980c30066023403b8009006a00643c387470e6a4eb473984bb0a22276433480190f0e1b6417a800312d62fb49f68d091405030e0018cf080ef000c678865701fe045417a80928067192c0019502805f030c6cc80768007000c00689c8800727240ae802f035600643c3875900061d049d0801a805f000c00c87870eb202942b940038ce2000c017803301a65494058c0b11c91034e0178003006619c4a928ec70002034c3348ac081a700240c280190f0e1d1c001803300f200bc06989cd13822d8443840d3805e061449385230031000e4e4800300321e1c39a801b0226034c004411382ce00ca001c01b00321e1c36c802f0006083c0d290d703c646dc55b402f805e272400c87870db2386401781ab139200643c387591ac619a457d40d389aa4e5a017c15d139200643c3876d0eb21e3401985cb0e82254c2ac90b7034a0d9c9cf80d3248a09d4972802f284607e42e68cb30bde0f2422880a701aa0132069c0330ad2034a019c669006625c40ae8113046200cc00680190f0e3db43a04033822608c400c87870eb215a46b181a5286600ca0a1c507001104e690a8008824311ac6cc8d0126e2362c1b393d302f215aa089cfad02ba044c4e4800d1eda4912089c78700322722024c0490035038e1b4801a816307748b38657002617cc0269095003602c42028e9922c902c6058865903f6322c0af40b18456056c0af82a102d90236009808c8123195c98e804d067e00c4a5f408d8002020c046809104ea17cc1a24091869219fc117806a811b00043f9407f851e020a025c14915de3144a8186430096023453f831d16a201fc090816104fe248c372809117d604cc60494ff1be212143c091188123540c025864316a22bbc628808d14fe0c740b0807f0242002413f8463012242fc092815915ae04e2048d5030c86012c0468a7f16a20484004816115de14442a684bb295d012e0b08aef18a223d40258beb01c60244004812b08c605240b5866316cd0246a81804b17d62bbc0b0827f051e024460485250106006c0588e73094902460a481610096) (q (ReplayFast.packedGroup 6 0x5b41c280f71e6502c60568023002602c40df800f015a008c00980cd01624dac2978083031d03360118013016202b424081be816302b4058926d0162008c00980cd034e2592066c1491a4203fc0a480b1015a03347468f30819b0524011801301b22594672817f031a000c0138e0f2a1249ba058c0ad0046052400781db157902be773808c815b0004011402d8902000a011c0ad015e00b403880c118c2044c0118171248e1184319800f000602c4399942b0ab200ba058c023098605c2057c0ad00e2491c0078095000502b69238cf3015a00b4921802d001e055401182e702e102b6679802d01923dec13f825100464a940b840819cba0602016c02d00db0744068405f82ee5212016c02d02f219b4923826b001e000c0408f7b295a00ba016c02d01a601b40d48113005e02b402f92470b86115420a841106ce0f240588d32815b034c0d48071022607fc11086cb0e320254699406d819a02bc06080c300da02b413581bb000602047c1802e81d3044c0698433005d03360bc802302e219b40b5924719e6003c0178003275e06a46f3409780ae0332048d0091c72070471b4079810a01d635781b900b340f47bf84f7206d015e02b8e7d037240aa02bc1c3036a39fa011c023005b071c923401f803e00b46eb94ff221100b602b807501060164016801302aa000c00f8079005d01d6016805900ea000a047cf951cf6043c8848f4c811709646d64079a4da014c7f240758002008a02bc02d00b2015a02dd2dd091d016600f802d0b8207c412c8eda807b0b44056402d803e01d401684e3003e18fc6d8831125e22c9429b402da5e2138c00f863f1b620c441d0846901d203c4016832d10d62b7c9f7401f80b216bc047805900f204bc1be837b007a009c00f810302ee1ca4158819f0e4e02449c2401f80b6022c04b85a902660574122845d0246007c02280ee820724ec02c403d80b204bc1be8103002e01e46eb84e1007a53140738d910cee1cc2097c05908d201e400b8103025e1e3c3a1924e825f120402c410380b2040c23492d082070e0c3c740ef805e3ab473485cf02c103368178e83037a40e2047c1bb00b3005c066808f09c600b402c8f8681ab313c3368b4e80b303542ac874101aa17e402c80d9001a023c14986dd0dfa15649788367112a15ca06ac08f25e20d9c02c80d90276023c271802d133e033604784e30c8e37a48a0808f09c64bc4081802d0b864a8422a8af30f2614ac435408f80b2023c0738079019a121427081030796154c0c98781033a056a066c05900f203644b28003001a49b4054c043005d023e03c800300b21e2c01e848524da25940d6808f014a00d40bf408f815249b4001800d035a19ac74b80ac80b3023c6d88469092a0d9c0018dd7001a02a4936866b035a01649af802e8153000c006816929860502047cdb11bae01e44b2408d8a9a34ac636408583ba40fa025c6d725ed00e60ca81f10016003c0008259037e05546d68f3118fa04e407b4031835a378c0a9400b800200e4018800b0a5e020c01b8115001e03340df80ff13aa14bc1c28fc5012a07a405280dd117900e6018800b000214bc01b8653027d00c606c8159011a00e4018804b014e154c01c80d91b1a0562025c173001e437c8d794491d622aa2018c15902e636448578437008e013419f80312301011e2f4806a807303640ac808d02be153c9ef819b002200e4054910d009900e62a780d902be02340cd9385014d002e06c8047011e002c0f88013001e00040aa81bf008a390a005c08f06a2003c000808f002606fc0aa800301aa012c0528085007215cc3af87610e1e1b44047800f0006029400980d51f8200bc0058061252608842d98ef681ab00042e1808f0026003c0aa809f837e174c035404ba55a037407740479bae44440ac40398baa175c06c8dd7008e057c6c8815901aa153c06b8173092a027c63690b1007237340bb804b056e04ba06acd910bca116c22a834501aa060a023c001008e03740054047811e00bc2e6800f0006004c01980e5246e36e2005c001011e447404780132336053c0078003005e07c4005804683bb410c27b8f8082fb3c743a9412582fa04920c1c18323620d120edc003035603240aa41cf8cda02ea0e6c0190921024e218853480ef4b8c03b85130125071e007800280370f1400d41c5878e006a0e1c3ad003507061d9801a837b0ec400d41b9876a006a0dbc3b7003506d61dd801a83670ef400d41b189ae006a0d7c3af00350696265801a83430e4c00d419f89ea0fb20cec4f521b9002628480088333142c00441978a1e00220cac5290011064e292800882ef195c004402582ee009201ec03d1fc506460a48264831305240d9418582924d4a067c0cf22d1060e046909683030524159414b829207da016c499005904fe0a4867e82770bac6aa41318292077a067c2610295032e0a489a48193004c92140b19a22533a055c9a3169a2a6c9a98b5481133e5c3298fa480e724cc5aa8a9d24d637849f640578046000a029c27f04fa014a021c1ad254e054a011c043248e015c0178d330ebe1c3c0398009016205ac05593390886008c6f88cf28047015c0218d330ebe1c3c99c844301121d5c3a292470046306a058c02f00e6002404493ad248d022602b8043248e12ec270935d19e501ce32b80ff248e31cc1e4852500ae) (ReplayFast.packedGroup 6 0x8e011806d80da3a8c0e08eae80db047c0dc905c80cb144c28d8058808301940208fb0809f009c02740658d1227a40db8e74809f03a40818065029a012c027406580d2033403e869300ca019c14e801f002603b2032c07d00d20334349806d0026019430c8ee5010d019603480cd00fa1a4ca7180a905720192036c0d500da5042081c0a500d103a603480a50aa50356881829d01d902e606f809501d10226038809501c602e2027c045009e3aa2001c0890005024604880028003000406a4073800201ca055c001015503f600081a281f300043e440f788ae000a079d14b000503c60008b4281df499c00140e98002286a072c0010a85037e000831881bb000468a40db80024ed206bc0011465034e6f4800281a3359400140cd8ca2000a064c64f0005031e3208002818718fc00140c18c7a000a05fc001169d02ee00080ba80e3000403840b980022c52059c001134502c600089a0815b00044d440a980020bfa052c6530005027e32a8002813b0004497408f80022d4a045c4e7000502160008a9880fb000c03482d302de01f47b081b71c2501f6001808500d2194c709802700fa012c04e877d1e7207847a293f10b5e4cf2042c00300d20b4c0b78f5d0366384a03fc0011f0d01f6001806905a605bc0d981b71eba14dc7b0407b836202540e2405b8032016c0e640778016020a037c003000200740ea8ced277901b62ba80be809f06c402780f880d3002c0418f990016020c741811b021e41047a88007018e025c8fe84af0d424444a538085013604e491f83a2808f000c0a48046801f007c962800e80cf01a400540638dba1af4022814a80c3000c0d886950f25017e3398059800616bc61d805902d205040c28c4480b30004001800b002e00e43bc8317008a007c07c865300a706c47494051823e39fa025c01f016501260d2804f1809011e02290088087000400f81ce808307044f440378cda2fb2000c003006e194c000403d8292025412f40318062066201dc115037d00060008083069219fc02340358006056c05c8062806719fc05340318062058a005c0170292000c2d68039001639ec01a81d9000a00cc81181b5007500ce00580391cf600f4812803320ea409c08f84af205100f601a81d9000a00e40058e7b037200ee81385ed026100ce9cd82c30066408a01ac0350073000419640358132002c0474033836a409a005c001002e000c2d78003001616b42a1400b827e286c0a4800b003e0c6404a80450d1639f2005c5830292002c18b8035008a0b0c423949c8017005c005402f9cf640a40db81b3204a4e6c811400b8066002c09f802e8017000c0058003006637a42ed4035802e000426e8149008a39fa019c003002e37a4a218fcd054d00c635781bd00b100be2be806a804f16b40014023a0b6417c0db8eaa802716bc001400b827e5162001c003001606ea007c6a10059000e00592470046003c005828f03e2000c01d8023051e004c01381f1001e01eca5583670069009e00580510046000c01381ad03e209fc7f2802e8047008c01880c9006500c60118027001601b2011c023002600c410982f3003e01a2018c00b2485004e0f8800b00a2004c018800b004649cc02f8f591c91004e018800b0026000c064803d01fa00e4089403d80620324005801300063dec01dc16b0073029401ac00303b63a5a018c00b006205e2009c00b002605e400980318016000c0d4802f1ac61d8435f80310182011402e4031805e000c00581a91ac61d5c375866d0062005c07480de8063002c939802f0006490c06e8042804f002c0bc4013801e009c01880c90026000a018c00b002e0cb40969480804f002c0018167002e03240078013830a00ba007c0510017008c018801902ee00d400580270002004c01c82ad0c8a04a40078155037e000c01780451ac638fc3b0817b0dc2046201cc035004600c4009801f0072042a018c0130076119c01a8031018618cc000803300ce003c001800b000200bc2ac81552856012a018c0350062000400780030076119c005802f02aa00f402480e5223a146c0959387215900f600780030ab2008c00f803d001a01f40298783073500f60078043000500c600780030002002c0138083005e06fc0aa85590ba6022c09b803102ca011471f403b806a008c00f80130082008c00f80010242003c001800b00fe02a201ac027000216a4017800324da061401e4027802616c40008035004e1d0c01d848101e5009e2d8800f0046007c01384f12829009e2d88023004e007c2e0806f074e00d400781231c1e04940d0800112ca49b40d380611de500d601185b1001e007c01a84f1039900d601a8023003e16c400781d300ee131c0228eae806b008c00f82170b6100b600c8142804700d467280cd01c202b401a926d006a02c4672802302fe06340164023806a008c00980b1015a25940d385c30902027a058c0ad01ee02c2066c0ad006a49b2058c0ad006a2bdc01a84f3008a2f9470a406192ca49bc030817e806b003c0568023002606fc0aa8035019a008c00780ad002602c40df815500160344662815900d6179c2f4854f068a0c8c06b80db0b360442068c00f015a48fc1c6800f015a008c00981bf02aa05b40228e44819b003c0568023002606fc0aa800b019a170c07b8cc500d5033600780ad0046004c0df81550016)))) (q (q (ReplayFast.packedGroup 5 0x4c00d80010cda009200dc0130b9e005c3a080090c6217342e2866d017e01142ab81ab018a00740c485850dba1b5c13486fd0e0650ac2f7856f08be110c1b3802f091e036c00d40298cda00a4004801300ce0ab401c801f00e20ab42c181cb006202e402281b11d3600cc72f4031803e00c4038403b808a06c40048e92805300a42e7874080674cf40eb4031808a014a017c01f012a01c2014c28f055a0012001c149000500960a480728047052405540218292471200ec149236d004607780650045003600b803880171a5434980290d1d00160548004801302940024007834202d2002c005001a001c069802f004e19fc06391110022007400582c7026a025c2a48455028e0022005c011000a003433f8013001600ec05e401d800e001400980f700161f8c00e4011800e034c0028027002603dc00685ed0bd2004406e80f9020e17ac04b401d817a004c99e8385067a02da00ac09b022d001e013802f000e12bc00a8005001a19fc0538096802b001c0028013008a007c006800b0fc6390c00880fd1c650046002800d0cfe0452004c005001a00c2003c005000e00340194007800a00bc27580c7001a04fc0038009003a008414483a72642025c2438126800f04fc00280070ad2031c04c8144801300140ea8009005e13ac0379111000a0034083946f013604e41d4809707b601e2004c02f09d604fc0348005018e0034008801526420e9c30c809706fe44440838025027201d404d8206800f004c03f4005805e009c003800500ee04fc00480c301d617842f68051020a05d4013807c80a3001400480c30bda04fc01380eb0026002c91580bc80130014013801300160424a26922b0bda02f2002c00b010600bc0138005000f12bc1894005805e04fc03487ad22aa054401380130016015c00380c901d6001400480511d32062c2a78885008a5272004c06900ae055c0048e9900f1014603c8196805f01440688077010e00ba028c5ed00a1021e2a680f301a241ca028c0910016020c028806880fb0014098807d01c90146068805080fb001409e811d0b0a404a017c0870026009c04f8051018e01a4161807d005e47a4376810c805f021c013805100d20b0c03e809f0c1a114420180a3028600bc0328e87036e40f2017c02700a201a404382c300fa027c306867f081a031c009800b007602ec33f80bd1ab6033c11980f5005e245c18d895a810f021c048c0c1013d021e04385ed00a201a2043c09f018e400c91080ca80a30244043939b00a240ea048c0910052047c73e4091a06206d47424087838206e4742407d80fa39fc0d9902a80fb06bc0db8e7c8007024408f81b90005) (q (ReplayFast.packedGroup 4 0x1a007c0030016277404a8005122a011476b922d00b9002e3368005800a004c0584005804e02cc05680030aae01c404a800501e215cc3b086bf0ebe1c343ab86f90ad206fc31880010b0e16241c881c9008a01ec0a5844304d20024020400782ee0452002c0030b8a01c400480608007003c0028007002e0024008800b091e12443f080032126028400f94d9002a0234049817d0069005600f811523d202bc02640038012002c247801f000e124400780a1000a17b49c2801501ce51bc0014015818e005c015840b00d5002e0038613014d000e0028017002606fc00780030a9a002c4b181a500ca3f52008c01f2221001e003800f803e00240e694f1003200242478177005a0d548c1806b080e016a005c00300860162003c01f000a031c0038009091e0534005861b0202026c02a4007800e001400180590086019400f81d3018e002400886970096163c00a8c9880070024001800f0d2a029a007c53f003e003a001c53f003e000c007c66b0091000e00d801f0032073424780d9001e013c001854729e201b200dc027003e14fc0e9804b002202ec0c38046800b007c0338004800f022c2a94001805200042c1866d01ad000600485cf0b06000400d801f15a601140d280068037004c00b87410cda02fc07d80708003173c00b87410b06) (ReplayFast.packedGroup 3 0x960018bc48047000c43f40218006037a00fc0030709007600180708037000c5f4401980062fc200ac00314bd00460018bec801f000c566400b801600249d6400b8cda017a003c027004600060018005000e000400580710026023c0708631022a000c0388177010a02fc23180210ab650ac36b400b802600040038003022a002434a81b1006d00060018007000a0004009896b17da023c11e80e104d6018c1cd40018cda004c0038005013a00040428191017d001e001800700e219b40028007000601c49558acc800f03ec002c013000e4a5400240078006009c00589dd141202542ab800f0362360400189dd240a))) (q (ReplayFast.packedGroup 2 0x5c009801f000e000c02281b10033002474d40078002003401d40058002005c072800d000a004c022801b003e009474540058002005c072800d0026007c00280451d15001607180228003004c0138007000200143368018800b0014070803d0002312c33680068007000c05c402b80060222014c003007d) (q (ReplayFast.packedGroup 1 0x4c0008017000606c40228019003e001c07f4005804e002c002400780121a52002c005000e004c0008017004219b40088015001e00a404040078002) (ReplayFast.packedGroup 0 0x50002003400e8003025a004c0d880ff003e00ac004904a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37662 : (runProg 6 (evenMask 217) (s37662,get4 s37662 0) p37662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h75 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s37662 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4499 u100 100) u117 117),Z7613,(R u1 Z5 1)⟩,⟨Z1038,Z5406,Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),Z5797,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z6734 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,Z4956,Z296,Z296⟩,⟨(R u57 Z1248 57),(R Z5498 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6004 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,(R Z6842 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z535 75),(R Z5056 u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R Z1442 u84 84),(R Z5589 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6304 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3632,Z6976,Z3632,Z3632⟩⟩,⟨⟨Z774,Z5320,Z774,Z774⟩,⟨Z1757,(R Z5680 u100 100),Z1757,Z1757⟩,⟨Z2611,Z6524,Z2611,Z2611⟩,⟨Z3837,Z7357,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4624,Z7723,(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5429 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5822 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6769 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4985,Z334,Z334⟩,⟨Z1328,(R (R Z5520 u93 93) u127 127),Z1328,Z1328⟩,⟨(R Z2212 u11 11),Z6052,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3443,(R Z6865 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u12 (R Z570 u11 11) 12),(R Z5233 u93 93),(R u12 (R Z570 u11 11) 12),(R u12 (R Z570 u11 11) 12)⟩,⟨Z1574,Z5611,Z1574,Z1574⟩,⟨Z2426,Z6364,Z2426,Z2426⟩,⟨Z3672,(R Z7069 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z5710,Z1808,Z1808⟩,⟨Z2656,Z6574,Z2656,Z2656⟩,⟨(R Z4105 u117 117),(R Z7464 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4687,Z7759,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5449 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z5846 u127 127),Z2024,Z2024⟩,⟨(R u121 Z3048 121),(R Z6795 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R (R Z5541 u93 93) u127 127),Z1376,Z1376⟩,⟨Z2245,(R Z6112 u80 80),Z2245,Z2245⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5257 u100 100) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5631 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2459,Z6418,Z2459,Z2459⟩,⟨Z3718,Z7097,Z3718,Z3718⟩⟩,⟨⟨(R Z913 u84 84),Z5364,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u52 52),Z5738,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6632,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z4267 u100 100),Z7516,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨Z267,Z4928,Z267,Z267⟩,⟨(R u71 Z1172 71),Z5473,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5960 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3220 64),(R Z6817 u68 68),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z456 12),Z5027,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u20 Z1403 20),(R Z5564 u93 93),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2269,(R Z6236 u80 80),Z2269,Z2269⟩,⟨Z3570,(R Z6933 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z705,(R Z5291 u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5654 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,Z7153,Z3783,Z3783⟩⟩,⟨⟨(R u20 Z973 20),Z5385,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1902,Z5768,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6680,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R Z4399 u93 93),Z7582,(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4535,Z7637,(R u1 Z16 1)⟩,⟨Z1049,(R Z5411 u127 127),Z1049,Z1049⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z6738 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4965 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R (R Z5505 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z6014 u68 68),Z2166,Z2166⟩,⟨Z3375,(R Z6847 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z5198,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨Z1459,(R Z5593 u100 100),Z1459,Z1459⟩,⟨(R Z2344 u110 110),(R Z6316 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3644,Z6986,Z3644,Z3644⟩⟩,⟨⟨Z782,Z5325,Z782,Z782⟩,⟨(R Z1761 u100 100),(R Z5691 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2635 u52 52),Z6542,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,(R Z7400 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4635 u117 117),Z7737,(R u1 Z38 1)⟩,⟨Z1108,Z5434,Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5827 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),(R Z6774 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4991 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),(R (R Z5524 u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2220,Z6068,Z2220,Z2220⟩,⟨Z3456,(R Z6874 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z606,Z5237,Z606,Z606⟩,⟨Z1584,(R Z5616 u127 127),Z1584,Z1584⟩,⟨Z2431,Z6376,Z2431,Z2431⟩,⟨Z3679,(R Z7075 u80 80),Z3679,Z3679⟩⟩,⟨⟨(R u20 Z877 20),(R Z5351 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1816 u67 67) u100 100),Z5719,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6588,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R Z4119 u127 127),Z7490,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4703,Z7769,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1143 7),Z5454,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),Z5855,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3069 u127 127),(R Z6800 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z5012,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u75 Z1384 75),(R (R Z5547 u93 93) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2250,Z6124,Z2250,Z2250⟩,⟨Z3527,Z6897,Z3527,Z3527⟩⟩,⟨⟨Z654,(R Z5264 u117 117),Z654,Z654⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5636,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2485,Z6430,Z2485,Z2485⟩,⟨Z3737,Z7110,Z3737,Z3737⟩⟩,⟨⟨Z917,(R Z5369 u117 117),Z917,Z917⟩,⟨Z1871,(R Z5746 u127 127),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6640,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4288,Z7526,Z4288,Z4288⟩⟩⟩,⟨⟨⟨Z271,Z4937,Z271,Z271⟩,⟨Z1182,(R Z5477 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5974 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6824 u68 68),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z476,(R Z5032 u117 117),Z476,Z476⟩,⟨Z1407,(R (R Z5568 u93 93) u117 117),Z1407,Z1407⟩,⟨(R Z2289 u100 100),Z6252,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3579,(R Z6939 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5663 u100 100),Z1723,Z1723⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3789,(R Z7293 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u20 Z981 20),Z5390,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R Z1920 u117 117),Z5774,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6708,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4419 u93 93) u127 127),Z7589,(R (R Z4419 u93 93) u127 127),(R (R Z4419 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4563,Z7688,(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5419 u93 93) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),(R Z5810 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2958 121),(R Z6742 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4975 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5511 u93 93),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2185 u110 110),(R Z6026 u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3384,(R Z6851 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z558 12),Z5203,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5598,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,(R Z6328 u80 80),Z2401,Z2401⟩,⟨Z3653,Z7054,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R Z5338 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5697 u100 100) u127 127),Z1765,Z1765⟩,⟨(R u116 Z2643 116),Z6552,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3864,(R Z7417 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4651,Z7744,(R u1 Z42 1)⟩,⟨Z1121,Z5438,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z5833 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R (R Z6782 u68 68) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4995 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1359,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1359,Z1359⟩,⟨(R u75 Z2225 75),Z6076,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3472,Z6885,Z3472,Z3472⟩⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),Z5620,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2440,Z6386,Z2440,Z2440⟩,⟨Z3696,Z7085,Z3696,Z3696⟩⟩,⟨⟨Z897,(R Z5355 u100 100),Z897,Z897⟩,⟨Z1822,Z5725,Z1822,Z1822⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6604,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z4203,Z7497,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),Z7793,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5463 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2059 120),(R Z5862 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u116 Z3106 116),(R Z6806 u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5017 u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1389,(R Z5552 u93 93),Z1389,Z1389⟩,⟨Z2254,Z6136,Z2254,Z2254⟩,⟨Z3534,Z6919,Z3534,Z3534⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5275,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5641,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6440,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3754,Z7132,Z3754,Z3754⟩⟩,⟨⟨Z961,Z5374,Z961,Z961⟩,⟨Z1885,Z5753,Z1885,Z1885⟩,⟨Z2839,Z6652,Z2839,Z2839⟩,⟨Z4307,Z7548,Z4307,Z4307⟩⟩⟩,⟨⟨⟨Z288,Z4941,Z288,Z288⟩,⟨(R u120 Z1217 120),Z5482,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2121 121),(R Z5986 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6832 u68 68),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z486,Z5040,Z486,Z486⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z5576 u93 93) u127 127),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6268,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3594,Z6949,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5309 u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5670 u100 100),Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),Z6504,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3806,(R Z7299 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5395,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1924,(R Z5782 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z6717 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4447,Z7593,Z4447,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4595,Z7696,(R u65 Z29 65)⟩,⟨Z1082,(R Z5424 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R Z6764 u68 68) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4981,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5515 u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2189,Z6040,Z2189,Z2189⟩,⟨Z3390,(R Z6858 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z563 12),Z5216,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1557,(R Z5607 u127 127),Z1557,Z1557⟩,⟨Z2412,Z6352,Z2412,Z2412⟩,⟨Z3663,Z7060,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R (R Z5703 u100 100) u117 117),Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z6560,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3881,(R Z7448 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4671 u127 127),Z7749,(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R Z5444 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z6788 u68 68) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5000 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u75 Z1370 75),(R Z5535 u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2236,Z6086,Z2236,Z2236⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨Z629,(R Z5248 u100 100),Z629,Z629⟩,⟨Z1614,Z5626,Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z6408,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,Z7090,Z3712,Z3712⟩⟩,⟨⟨Z909,(R (R Z5359 u100 100) u117 117),Z909,Z909⟩,⟨Z1829,(R Z5731 u127 127),Z1829,Z1829⟩,⟨(R (R Z2741 u54 54) u61 61),Z6616,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4235,Z7507,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4732 u127 127),Z7823,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5467,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2072 120),(R (R Z5871 u117 117) u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3197 126),(R Z6811 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,Z5022,Z440,Z440⟩,⟨(R u12 Z1397 12),(R Z5559 u93 93),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2258 12),Z6150,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3564,Z6924,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5283,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5646 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6456,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7145,Z3776,Z3776⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5378 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1895,(R Z5760 u127 127),Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),Z6664,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4383 u93 93),Z7568,(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨Z292,Z4950,Z292,Z292⟩,⟨(R u120 Z1228 120),Z5489,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),(R Z5996 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6838 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z490 u76 76),Z5049,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,(R (R Z5582 u93 93) u117 117),Z1424,Z1424⟩,⟨Z2313,Z6284,Z2313,Z2313⟩,⟨Z3610,Z6961,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),Z5316,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z5674 u100 100),Z1744,Z1744⟩,⟨Z2596,Z6514,Z2596,Z2596⟩,⟨Z3824,Z7326,Z3824,Z3824⟩⟩,⟨⟨Z1023,(R Z5399 u117 117),Z1023,Z1023⟩,⟨Z1937,Z5790,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6725 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4464,Z7601,Z4464,Z4464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4511 u100 100) u127 127),Z7614,(R u1 Z6 1)⟩,⟨Z1044,(R Z5407 u127 127),Z1044,Z1044⟩,⟨Z1951,Z5800,Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6735 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,Z4957,Z297,Z297⟩,⟨(R u121 Z1265 121),Z5501,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6008 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z6843 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u75 Z538 75),Z5193,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5590 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2334,(R Z6308 u80 80),Z2334,Z2334⟩,⟨Z3633,Z6982,Z3633,Z3633⟩⟩,⟨⟨(R u12 Z775 12),Z5321,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1758,(R (R Z5683 u100 100) u117 117),Z1758,Z1758⟩,⟨Z2613,Z6532,Z2613,Z2613⟩,⟨Z3839,Z7366,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4627,Z7733,(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5430 u93 93) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6770 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4987 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1336 u94 94),(R (R Z5521 u93 93) u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2214 u11 11),Z6056,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3446,(R Z6866 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z5234 u93 93) u127 127),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1577,Z5612,Z1577,Z1577⟩,⟨Z2427,Z6368,Z2427,Z2427⟩,⟨Z3674,(R Z7072 u80 80),Z3674,Z3674⟩⟩,⟨⟨Z859,Z5347,Z859,Z859⟩,⟨(R (R Z1813 u67 67) u100 100),Z5712,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2657,Z6576,Z2657,Z2657⟩,⟨(R Z4108 u117 117),(R Z7469 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4688,Z7760,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5450 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5848 u117 117),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z6796 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5008 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u75 Z1377 75),(R Z5542 u93 93),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u12 Z2246 12),Z6114,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3522,Z6894,Z3522,Z3522⟩⟩,⟨⟨(R Z651 u93 93),Z5258,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5632,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2461,Z6420,Z2461,Z2461⟩,⟨Z3719,Z7101,Z3719,Z3719⟩⟩,⟨⟨(R Z914 u84 84),Z5365,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u52 52),Z5741,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6634,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z4275,Z7518,Z4275,Z4275⟩⟩⟩,⟨⟨⟨Z268,Z4931,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5474,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5968 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3221 64),(R Z6818 u68 68),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z459,(R Z5028 u127 127),Z459,Z459⟩,⟨(R u12 Z1404 12),(R (R Z5565 u93 93) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2271,Z6240,Z2271,Z2271⟩,⟨Z3572,(R Z6936 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),Z5292,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5658 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6476,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z7154,Z3784,Z3784⟩⟩,⟨⟨(R u20 Z975 20),(R Z5386 u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1908,Z5769,Z1908,Z1908⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6688,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z4404 u93 93),Z7584,(R Z4404 u93 93),(R Z4404 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4539 u117 117),Z7654,(R u1 Z17 1)⟩,⟨(R Z1072 u117 117),(R Z5413 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5806 u127 127),Z1962,Z1962⟩,⟨(R u121 Z2955 121),(R Z6739 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4966 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5508 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z6016 u68 68),Z2171,Z2171⟩,⟨Z3378,(R Z6848 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),Z5199,(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨Z1461,(R (R Z5594 u100 100) u117 117),Z1461,Z1461⟩,⟨(R Z2345 u110 110),(R Z6320 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3645,Z7005,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z5326 u127 127),Z811,Z811⟩,⟨(R Z1762 u100 100),(R (R Z5692 u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2637 u52 52),Z6544,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,(R Z7405 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4636 u117 117),Z7741,(R u1 Z39 1)⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5828 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z6776 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4992 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1340 u94 94),(R (R Z5525 u93 93) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2221,Z6070,Z2221,Z2221⟩,⟨Z3469,(R Z6875 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z609,Z5239,Z609,Z609⟩,⟨Z1585,Z5617,Z1585,Z1585⟩,⟨Z2432,Z6380,Z2432,Z2432⟩,⟨Z3689,(R Z7078 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z879 20),(R Z5352 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1817 u67 67),Z5720,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u116 Z2694 116),Z6592,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4191,Z7491,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4704,Z7772,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1145 7),Z5456,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),(R Z5856 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,(R Z6801 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z5013,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z5549 u93 93),Z1385,Z1385⟩,⟨(R u12 Z2251 12),Z6128,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3530,Z6898,Z3530,Z3530⟩⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨Z1659,(R Z5637 u127 127),Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),Z6432,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3738,Z7118,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z926 20),Z5371,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,(R Z5748 u117 117),Z1873,Z1873⟩,⟨(R u126 Z2818 126),Z6642,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4291,Z7527,Z4291,Z4291⟩⟩⟩,⟨⟨⟨Z284,(R Z4938 u93 93),Z284,Z284⟩,⟨(R u20 Z1193 20),Z5479,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2115 121),(R Z5976 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6826 u68 68),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z483,Z5034,Z483,Z483⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5570 u93 93),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6256,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3589,Z6946,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z5302 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5665 u100 100),Z1724,Z1724⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6496,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3801,(R Z7294 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z982 20),Z5391,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1921 u117 117),Z5777,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2920 120),(R Z6713 u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z4423 u100 100),Z7590,(R Z4423 u100 100),(R Z4423 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4571,Z7690,(R u65 Z22 65)⟩,⟨Z1076,(R Z5421 u93 93),Z1076,Z1076⟩,⟨(R Z1975 u110 110),(R Z5812 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),(R Z6743 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4977 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5512 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2186,(R Z6028 u68 68),Z2186,Z2186⟩,⟨Z3385,(R Z6852 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z559 12),Z5206,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5600,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R Z6332 u80 80),Z2402,Z2402⟩,⟨Z3656,Z7055,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5339 u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5698 u100 100) u117 117),Z1773,Z1773⟩,⟨(R u116 Z2644 116),Z6554,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3866,(R Z7428 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4655,Z7745,(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R Z5439 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),(R (R Z6783 u68 68) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4996 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1363,(R (R Z5530 u93 93) u100 100),Z1363,Z1363⟩,⟨(R u75 Z2228 75),Z6080,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3473,(R Z6886 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z623,(R Z5243 u117 117),Z623,Z623⟩,⟨(R Z1604 u127 127),Z5623,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2448 u127 127),Z6392,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3707,Z7087,Z3707,Z3707⟩⟩,⟨⟨Z899,(R Z5356 u100 100),Z899,Z899⟩,⟨Z1823,Z5726,Z1823,Z1823⟩,⟨Z2735,Z6610,Z2735,Z2735⟩,⟨Z4211,Z7498,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4717 u117 117) u127 127),Z7798,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2064 120),(R Z5864 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3117 116),(R Z6807 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5019,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1394,(R (R Z5555 u93 93) u117 117),Z1394,Z1394⟩,⟨(R u12 Z2255 12),Z6140,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5276 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5642 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z6448,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3756,Z7133,Z3756,Z3756⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5375,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1888,Z5754,Z1888,Z1888⟩,⟨(R Z2850 u56 56),Z6656,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4308,Z7557,Z4308,Z4308⟩⟩⟩,⟨⟨⟨Z289,Z4944,Z289,Z289⟩,⟨Z1222,Z5486,Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R Z5988 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6833 u68 68),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5041 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u20 Z1412 20),(R (R Z5577 u93 93) u117 117),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6272,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3595,Z6952,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z746 71),(R Z5312 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R (R Z5671 u100 100) u127 127),Z1735,Z1735⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3808,(R Z7300 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z5396 u127 127),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1925,(R Z5784 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z6720 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4448,Z7594,Z4448,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4603,Z7701,(R u65 Z30 65)⟩,⟨Z1088,(R Z5425 u93 93),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6765 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4982,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1316,(R Z5516 u93 93),Z1316,Z1316⟩,⟨Z2200,(R Z6044 u80 80),Z2200,Z2200⟩,⟨Z3433,(R Z6859 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z564 12),(R Z5221 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1560,Z5608,Z1560,Z1560⟩,⟨Z2413,Z6356,Z2413,Z2413⟩,⟨Z3666,Z7061,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),Z5343,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1790,Z1790⟩,⟨(R u116 Z2648 116),Z6566,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3882,(R Z7457 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4672 u127 127),Z7750,(R u65 Z69 65)⟩,⟨(R Z1128 u94 94),(R Z5445 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5842 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R Z6789 u68 68) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5001 u100 100) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z5537 u93 93),Z1372,Z1372⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3509,Z6890,Z3509,Z3509⟩⟩,⟨⟨Z632,(R Z5249 u100 100),Z632,Z632⟩,⟨(R u64 Z1615 64),Z5627,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2452 u127 127),Z6410,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,Z7091,Z3713,Z3713⟩⟩,⟨⟨Z910,(R Z5361 u100 100),Z910,Z910⟩,⟨Z1831,Z5732,Z1831,Z1831⟩,⟨(R (R Z2743 u54 54) u61 61),Z6620,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4239 u117 117),Z7509,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4921,Z7824,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5468,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2076 120),(R Z5954 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3204 126),(R Z6812 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z443 12),Z5023,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1398,(R Z5560 u93 93),Z1398,Z1398⟩,⟨(R u12 Z2260 12),Z6152,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3566,Z6925,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5284 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5648 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7146,Z3778,Z3778⟩⟩,⟨⟨(R Z969 u67 67),Z5380,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1897,Z5762,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6672,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R Z4387 u93 93),Z7578,(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩,⟨⟨⟨Z293,(R Z4951 u127 127),Z293,Z293⟩,⟨(R Z1229 u84 84),(R Z5490 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R Z5998 u68 68),Z2136,Z2136⟩,⟨Z3322,(R Z6839 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z491,(R Z5050 u127 127),Z491,Z491⟩,⟨Z1427,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6292,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3611,Z6965,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z770 12),Z5317,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,(R Z5675 u100 100),Z1746,Z1746⟩,⟨(R u116 Z2598 116),Z6516,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3830,Z7332,Z3830,Z3830⟩⟩,⟨⟨Z1024,Z5401,Z1024,Z1024⟩,⟨(R (R Z1945 u46 46) u54 54),Z5794,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6726 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4467 u127 127),Z7605,(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4523,Z7623,(R u1 Z7 1)⟩,⟨Z1046,(R Z5408 u117 117),Z1046,Z1046⟩,⟨Z1954,(R Z5801 u127 127),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z6736 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,Z4959,Z298,Z298⟩,⟨(R u121 Z1270 121),(R Z5502 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6010 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,(R Z6844 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),Z5195,(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5591 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2336,(R Z6310 u80 80),Z2336,Z2336⟩,⟨Z3641,Z6984,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z776 12),Z5322,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1759 u100 100),(R Z5685 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2632,Z6534,Z2632,Z2632⟩,⟨Z3854,(R Z7398 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4631,Z7734,(R u1 Z36 1)⟩,⟨Z1103,(R Z5431 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5824 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6772 u68 68),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4989,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1337 u94 94),(R (R Z5522 u93 93) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2216,Z6060,Z2216,Z2216⟩,⟨Z3451,(R Z6869 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z5235 u100 100),Z599,Z599⟩,⟨Z1578,(R Z5613 u117 117),Z1578,Z1578⟩,⟨Z2428,Z6370,Z2428,Z2428⟩,⟨Z3675,(R Z7073 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z864,(R Z5348 u117 117),Z864,Z864⟩,⟨(R (R Z1814 u67 67) u100 100),Z5715,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,⟨Z4113,(R Z7470 u80 80),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4691 u127 127),Z7763,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5452 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R (R Z5849 u117 117) u127 127),Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z6798 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),Z5010,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u75 Z1379 75),(R Z5543 u93 93),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2247,Z6116,Z2247,Z2247⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨Z652,Z5259,Z652,Z652⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5633,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u64 Z2462 64),Z6424,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3733,Z7102,Z3733,Z3733⟩⟩,⟨⟨Z915,Z5366,Z915,Z915⟩,⟨(R Z1843 u52 52),(R Z5742 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6636,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z4279,Z7523,Z4279,Z4279⟩⟩⟩,⟨⟨⟨Z269,Z4935,Z269,Z269⟩,⟨(R u71 Z1175 71),Z5475,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R (R Z5970 u68 68) u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3231,(R Z6819 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z472,Z5029,Z472,Z472⟩,⟨(R u20 Z1405 20),(R Z5566 u93 93),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2274,Z6244,Z2274,Z2274⟩,⟨Z3574,(R Z6937 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5661 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6480,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,Z7158,Z3786,Z3786⟩⟩,⟨⟨(R u20 Z976 20),Z5388,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1918 u117 117),Z5772,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u120 Z2914 120),Z6692,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R (R Z4408 u93 93) u117 117),Z7587,(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4548,Z7673,(R u1 Z18 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5414 u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,(R Z5807 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2956 121),(R Z6740 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4967 u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1282 u93 93),(R (R Z5509 u93 93) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2177,(R Z6018 u68 68),Z2177,Z2177⟩,⟨Z3380,(R Z6849 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5200,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1464,(R Z5596 u100 100),Z1464,Z1464⟩,⟨(R Z2346 u110 110),(R Z6322 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3649,Z7009,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R Z5331 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5693 u100 100),Z1763,Z1763⟩,⟨(R u116 Z2640 116),Z6548,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3862,(R Z7412 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4644,Z7742,(R u1 Z40 1)⟩,⟨Z1115,Z5436,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z5830,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R (R Z6779 u68 68) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4993 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5526 u93 93) u100 100),Z1341,Z1341⟩,⟨(R u75 Z2222 75),Z6072,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3470,(R Z6877 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z615,Z5240,Z615,Z615⟩,⟨(R (R Z1601 u93 93) u127 127),Z5618,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,Z6382,Z2434,Z2434⟩,⟨Z3690,Z7082,Z3690,Z3690⟩⟩,⟨⟨Z882,(R Z5353 u100 100),Z882,Z882⟩,⟨Z1819,Z5723,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6600,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R Z4199 u93 93),Z7494,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R Z4707 u127 127),Z7778,Z194⟩,⟨(R u7 Z1146 7),Z5458,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R Z5858 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6802 u68 68),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z5015,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1386 75),(R (R Z5550 u93 93) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u12 Z2252 12),Z6130,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3531,Z6900,Z3531,Z3531⟩⟩,⟨⟨Z663,(R Z5267 u127 127),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5638,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z6434,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3739,Z7128,Z3739,Z3739⟩⟩,⟨⟨Z943,(R Z5372 u127 127),Z943,Z943⟩,⟨Z1876,(R (R Z5749 u117 117) u127 127),Z1876,Z1876⟩,⟨Z2825,Z6644,Z2825,Z2825⟩,⟨Z4292,Z7542,Z4292,Z4292⟩⟩⟩,⟨⟨⟨Z286,Z4939,Z286,Z286⟩,⟨(R Z1206 u56 56),(R Z5480 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2117 121),(R Z5980 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6829 u68 68),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z484,(R Z5035 u127 127),Z484,Z484⟩,⟨(R u20 Z1409 20),(R (R Z5571 u93 93) u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2291 u76 76),Z6260,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3591,Z6947,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z5305,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z5667 u100 100),Z1726,Z1726⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6500,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7297 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u20 Z984 20),Z5392,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1922 u117 117),(R Z5778 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6715 u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4440,Z7591,Z4440,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4587 u127 127),Z7691,(R u65 Z23 65)⟩,⟨Z1077,(R Z5422 u93 93),Z1077,Z1077⟩,⟨(R Z1976 u110 110),(R (R Z5813 u117 117) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2960 121),(R Z6744 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4978 u93 93) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u58 58),(R Z5513 u93 93),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2187 u110 110),Z6030,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3386,(R Z6856 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z560 12),(R Z5207 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨Z2404,(R Z6340 u80 80),Z2404,Z2404⟩,⟨Z3658,Z7058,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),(R Z5340 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5700 u100 100),Z1779,Z1779⟩,⟨(R u116 Z2645 116),Z6556,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3868,(R Z7444 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4667,Z7747,(R u65 Z66 65)⟩,⟨(R Z1124 u94 94),Z5441,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5837 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3031 57),(R (R Z6785 u68 68) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4997 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u11 11),(R (R (R Z5531 u93 93) u100 100) u127 127),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u75 Z2230 75),Z6082,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩,⟨⟨Z625,Z5245,Z625,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5624 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2449,Z6400,Z2449,Z2449⟩,⟨Z3708,Z7088,Z3708,Z3708⟩⟩,⟨⟨Z907,(R Z5357 u100 100),Z907,Z907⟩,⟨Z1825,Z5727,Z1825,Z1825⟩,⟨Z2738,Z6612,Z2738,Z2738⟩,⟨Z4227,Z7502,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4719 u117 117) u127 127),Z7799,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2070 120),(R (R Z5865 u117 117) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3120 u128 128),(R Z6808 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5020 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1395,(R Z5557 u93 93),Z1395,Z1395⟩,⟨Z2256,Z6144,Z2256,Z2256⟩,⟨Z3550,Z6922,Z3550,Z3550⟩⟩,⟨⟨Z683,Z5279,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5643 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,⟨Z3763,Z7134,Z3763,Z3763⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5376,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1893,Z5756,Z1893,Z1893⟩,⟨(R u120 Z2857 120),Z6658,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4311 u127 127),Z7561,(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨Z290,Z4946,Z290,Z290⟩,⟨(R u120 Z1223 120),(R Z5487 u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2125 121),(R Z5990 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z6834 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u76 76),Z5045,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5579 u93 93),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,⟨Z3596,Z6953,Z3596,Z3596⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5314,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1736,(R Z5672 u100 100),Z1736,Z1736⟩,⟨(R u116 Z2589 116),Z6508,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3809,Z7308,Z3809,Z3809⟩⟩,⟨⟨(R (R u20 Z995 20) u52 52),Z5397,(R (R u20 Z995 20) u52 52),(R (R u20 Z995 20) u52 52)⟩,⟨Z1928,(R (R Z5785 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z6723 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4451,Z7596,Z4451,Z4451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4619 u127 127),Z7707,(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5426 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5819 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),(R Z6766 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4983,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1317,(R (R Z5517 u93 93) u117 117),Z1317,Z1317⟩,⟨Z2206,Z6046,Z2206,Z2206⟩,⟨Z3437,(R Z6863 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z565 12),(R Z5222 u93 93),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1566,Z5609,Z1566,Z1566⟩,⟨Z2418,Z6360,Z2418,Z2418⟩,⟨Z3670,Z7063,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),Z5344,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5707 u100 100) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2649 116),Z6568,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4071,(R Z7461 u80 80),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4675,Z7751,(R u65 Z70 65)⟩,⟨Z1129,(R Z5446 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5843 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R Z6793 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5002,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R u75 Z1373 75),(R (R Z5538 u93 93) u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2243,Z6100,Z2243,Z2243⟩,⟨Z3512,Z6891,Z3512,Z3512⟩⟩,⟨⟨(R Z646 u93 93),(R Z5252 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u64 Z1616 64),(R Z5628 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2453 u127 127),Z6412,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3715,Z7092,Z3715,Z3715⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5362 u100 100) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1833,Z5736,Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z6628,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4248,Z7512,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4926,Z7827,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u100 100),(R Z5956 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6813 u68 68),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z5024,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u20 Z1399 20),(R Z5561 u93 93),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u12 Z2261 12),Z6160,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3568,Z6931,Z3568,Z3568⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5287,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z6464,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7147,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z971 20),(R Z5381 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1898,Z5766,Z1898,Z1898⟩,⟨(R u120 Z2907 120),Z6674,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨(R Z4391 u93 93),Z7580,(R Z4391 u93 93),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨Z294,(R Z4952 u93 93),Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z5493 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R Z6000 u68 68),Z2138,Z2138⟩,⟨Z3326,(R Z6840 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z492 u76 76),(R Z5052 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,(R (R Z5586 u93 93) u127 127),Z1433,Z1433⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6296 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,Z6972,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z771 12),Z5318,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,(R Z5678 u100 100),Z1755,Z1755⟩,⟨(R u116 Z2599 116),Z6518,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3833,Z7354,Z3833,Z3833⟩⟩,⟨⟨Z1025,(R Z5402 u127 127),Z1025,Z1025⟩,⟨(R Z1946 u46 46),(R Z5795 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6732 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4483 u100 100),Z7607,(R Z4483 u100 100),(R Z4483 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4531,Z7633,(R u1 Z15 1)⟩,⟨Z1047,Z5410,Z1047,Z1047⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨(R u121 Z2953 121),(R Z6737 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4962 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),(R Z5504 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,(R Z6012 u68 68),Z2164,Z2164⟩,⟨Z3373,(R Z6845 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z5196 u100 100),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5592 u100 100),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2342 u110 110),(R Z6312 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3642,Z6985,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z777 12),(R Z5323 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1760 u100 100),(R (R Z5686 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2634 u52 52),Z6536,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,(R Z7399 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4632,Z7736,(R u1 Z37 1)⟩,⟨Z1105,Z5433,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6773 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4990 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1338,(R (R Z5523 u93 93) u100 100),Z1338,Z1338⟩,⟨(R u75 Z2219 75),Z6062,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3454,(R Z6871 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z603,Z5236,Z603,Z603⟩,⟨Z1579,Z5615,Z1579,Z1579⟩,⟨Z2429,Z6374,Z2429,Z2429⟩,⟨Z3677,(R Z7074 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z875 20),Z5350,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5716 u127 127),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2665,Z6584,Z2665,Z2665⟩,⟨Z4116,(R Z7479 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4695 u117 117),Z7767,(R u20 Z157 20)⟩,⟨(R u7 Z1141 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z5852 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3060 121),(R Z6799 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5011 u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u75 Z1381 75),(R Z5544 u93 93),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u12 Z2249 12),Z6120,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3525,Z6896,Z3525,Z3525⟩⟩,⟨⟨Z653,Z5262,Z653,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5634 u117 117),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2463,Z6428,Z2463,Z2463⟩,⟨Z3735,Z7104,Z3735,Z3735⟩⟩,⟨⟨(R Z916 u84 84),Z5368,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1844 u52 52),Z5745,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2815 126),Z6638,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4283,Z7524,Z4283,Z4283⟩⟩⟩,⟨⟨⟨Z270,(R Z4936 u127 127),Z270,Z270⟩,⟨Z1177,Z5476,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5972 u68 68) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3237 u61 61),(R Z6823 u68 68),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z473,Z5030,Z473,Z473⟩,⟨(R u12 Z1406 12),(R Z5567 u93 93),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2280,Z6248,Z2280,Z2280⟩,⟨Z3575,(R Z6938 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R Z5297 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5662 u100 100) u127 127),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6484,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,Z7163,Z3787,Z3787⟩⟩,⟨⟨(R u20 Z978 20),(R Z5389 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1919,(R Z5773 u127 127),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6700,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R Z4415 u93 93),Z7588,(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4559,Z7675,(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5417 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1971 u110 110),Z5809,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2957 121),(R Z6741 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4972 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z5510 u93 93),Z1288,Z1288⟩,⟨(R Z2183 u110 110),(R Z6020 u68 68),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3382,(R Z6850 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z557 12),Z5201,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5597 u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,(R Z6324 u80 80),Z2347,Z2347⟩,⟨Z3651,Z7026,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z5333 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R Z5696 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2642 116),Z6550,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3863,(R Z7413 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4648 u127 127),Z7743,(R u1 Z41 1)⟩,⟨Z1118,Z5437,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5831 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R (R Z6780 u68 68) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4994 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R (R Z5527 u93 93) u100 100),Z1352,Z1352⟩,⟨(R u75 Z2224 75),Z6074,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3471,(R Z6878 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z620,Z5241,Z620,Z620⟩,⟨(R (R Z1602 u93 93) u127 127),Z5619,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2438,Z6384,Z2438,Z2438⟩,⟨Z3691,Z7084,Z3691,Z3691⟩⟩,⟨⟨Z895,(R Z5354 u100 100),Z895,Z895⟩,⟨Z1820,(R Z5724 u127 127),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6602,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z4200 u93 93),Z7496,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4715 u117 117),Z7787,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5462,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R (R Z5859 u117 117) u127 127),Z2058,Z2058⟩,⟨(R u116 Z3105 116),(R Z6803 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5016,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1387 75),(R Z5551 u93 93),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2253,Z6132,Z2253,Z2253⟩,⟨Z3533,Z6918,Z3533,Z3533⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5270,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5639 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z6436,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3741,Z7129,Z3741,Z3741⟩⟩,⟨⟨Z958,Z5373,Z958,Z958⟩,⟨Z1879,(R Z5752 u127 127),Z1879,Z1879⟩,⟨Z2836,Z6650,Z2836,Z2836⟩,⟨(R Z4299 u117 117),Z7547,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨Z287,(R Z4940 u100 100),Z287,Z287⟩,⟨(R u120 Z1212 120),Z5481,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2119 121),(R Z5984 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6831 u68 68),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z485,Z5037,Z485,Z485⟩,⟨(R u12 Z1410 12),(R Z5575 u93 93),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6264,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3593,Z6948,Z3593,Z3593⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5308 u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1729,(R (R Z5668 u100 100) u117 117),Z1729,Z1729⟩,⟨(R (R Z2584 u52 52) u58 58),Z6502,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3805,(R Z7298 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z987 20),(R Z5393 u117 117),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1923 u117 117),Z5781,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z6716 u68 68) u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z4443,Z7592,Z4443,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4591,Z7693,(R u65 Z28 65)⟩,⟨Z1079,(R Z5423 u93 93),Z1079,Z1079⟩,⟨Z1977,(R Z5816 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6745 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4979 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5514 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2188 u110 110),Z6032,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3388,(R Z6857 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z561 12),Z5213,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1554,Z5606,Z1554,Z1554⟩,⟨Z2407,(R Z6348 u80 80),Z2407,Z2407⟩,⟨Z3661,Z7059,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R (R Z5701 u100 100) u127 127),Z1787,Z1787⟩,⟨(R u116 Z2646 116),Z6558,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3875,(R Z7446 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,Z7748,(R u65 Z67 65)⟩,⟨(R Z1126 u94 94),(R Z5442 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z5838,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R (R Z6786 u68 68) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4998 u100 100) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R Z5532 u93 93),Z1368,Z1368⟩,⟨(R u75 Z2233 75),Z6084,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3501,Z6888,Z3501,Z3501⟩⟩,⟨⟨Z626,(R Z5246 u127 127),Z626,Z626⟩,⟨Z1606,Z5625,Z1606,Z1606⟩,⟨(R Z2450 u127 127),Z6404,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3710,Z7089,Z3710,Z3710⟩⟩,⟨⟨Z908,(R Z5358 u100 100),Z908,Z908⟩,⟨Z1827,Z5730,Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z6614,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4231,Z7506,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4731 u127 127),Z7808,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5466,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z5868 u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6810 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5021,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1396 20),(R (R Z5558 u93 93) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u12 Z2257 12),Z6148,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3563,Z6923,Z3563,Z3563⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5280,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),Z5645,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6454,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7141,Z3775,Z3775⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5377,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨(R u120 Z2858 120),Z6660,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4315 u93 93),Z7567,(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨Z291,Z4947,Z291,Z291⟩,⟨(R u120 Z1224 120),Z5488,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z5992 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6835 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u76 76),(R Z5046 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,(R (R Z5580 u93 93) u127 127),Z1421,Z1421⟩,⟨Z2310,Z6280,Z2310,Z2310⟩,⟨Z3608,Z6958,Z3608,Z3608⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5315 u100 100),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1743,(R Z5673 u100 100),Z1743,Z1743⟩,⟨(R u116 Z2590 116),Z6512,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3823,Z7322,Z3823,Z3823⟩⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5398,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1931,(R Z5788 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6724 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4463,Z7597,Z4463,Z4463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4623,Z7713,(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5427 u93 93) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6767 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4984,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1322,(R Z5519 u93 93),Z1322,Z1322⟩,⟨Z2210,Z6048,Z2210,Z2210⟩,⟨Z3439,(R Z6864 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5231 u93 93) u117 117),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1568,Z5610,Z1568,Z1568⟩,⟨Z2425,Z6362,Z2425,Z2425⟩,⟨Z3671,(R Z7068 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5709,Z1805,Z1805⟩,⟨Z2651,Z6572,Z2651,Z2651⟩,⟨Z4077,(R Z7463 u80 80),Z4077,Z4077⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4679 u117 117),Z7754,(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5448 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5845,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R Z6794 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,Z5003,Z387,Z387⟩,⟨(R u75 Z1375 75),(R Z5540 u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2244,Z6108,Z2244,Z2244⟩,⟨Z3515,Z6892,Z3515,Z3515⟩⟩,⟨⟨(R Z649 u93 93),(R Z5256 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,Z5630,Z1637,Z1637⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3716,Z7096,Z3716,Z3716⟩⟩,⟨⟨(R Z912 u84 84),Z5363,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,(R Z5737 u127 127),Z1836,Z1836⟩,⟨(R Z2745 u61 61),Z6630,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4251 u127 127),Z7515,(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨Z247,Z4927,Z7843,Z247⟩,⟨(R u71 Z1171 71),(R Z5472 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5958 u68 68),Z2083,Z2083⟩,⟨(R u64 Z3219 64),(R Z6814 u68 68),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5025 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5562 u93 93) u117 117),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u12 Z2262 12),Z6168,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3569,(R Z6932 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5290,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),(R Z5652 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,Z7148,Z3782,Z3782⟩⟩,⟨⟨(R u20 Z972 20),Z5382,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1899,(R Z5767 u127 127),Z1899,Z1899⟩,⟨(R u120 Z2908 120),Z6676,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4392 u93 93),Z7581,(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨Z295,Z4953,Z295,Z295⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6002 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,(R Z6841 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z5053 u117 117) u127 127),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5588 u100 100),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6300 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3620,Z6974,Z3620,Z3620⟩⟩,⟨⟨Z773,Z5319,Z773,Z773⟩,⟨Z1756,(R (R Z5679 u100 100) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2602 116),Z6520,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3835,Z7355,Z3835,Z3835⟩⟩,⟨⟨Z1032,(R Z5404 u117 117),Z1032,Z1032⟩,⟨(R (R Z1948 u46 46) u54 54),Z5796,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4495 u100 100),Z7608,(R Z4495 u100 100),(R Z4495 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37662 ok37662)
