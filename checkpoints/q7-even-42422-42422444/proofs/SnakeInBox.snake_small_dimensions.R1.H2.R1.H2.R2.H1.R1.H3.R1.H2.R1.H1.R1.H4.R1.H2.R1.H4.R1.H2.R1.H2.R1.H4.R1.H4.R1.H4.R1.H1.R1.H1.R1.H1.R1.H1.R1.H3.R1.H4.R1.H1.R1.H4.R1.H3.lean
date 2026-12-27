import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s22982 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807651368) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406084) (lf 7453277314084833198088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309863)) (node (node (lf 9887652997285959254020) (lf 8633941012189639344172) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91880723694654925561987088) (lf 1103469879568367636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967062686) (lf 7231844335302459260950) (lf 14967062686) (lf 14967062686)) (lf 3424613)) (node (node (lf 14563860617) (lf 1117021358502264884) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 1130525562998865952) (lf 1564735) (lf 1564735)) (node (lf 16040943847) (lf 8191246172719034187814) (lf 16040943847) (lf 16040943847)) (lf 1105972)) (node (node (lf 4228128799) (lf 128649974693960) (lf 4228128799) (lf 4228128799)) (node (lf 47833655337027) (lf 1130525566756962392) (lf 47833655337027) (lf 47833655337027)) (lf 1007725) (lf 94568469331996))) (node (node (node (lf 1335443) (lf 1053944574500093992) (lf 1335443) (lf 1335443)) (node (lf 12550774947) (lf 1103472077786349576) (lf 12550774947) (lf 12550774947)) (node (lf 53332287348809) (lf 8191246156226359771144) (lf 53332287348809) (lf 53332287348809)) (lf 3473723)) (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1130525562193559572) (lf 12282388627) (lf 12282388627)) (node (lf 7315693605) (lf 8191246163922941165590) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 972878685320429704) (lf 1026920777310273590) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 860289795624386718) (lf 138001058676774) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2056437) (lf 909834889216999492) (lf 2056437) (lf 2056437)) (lf 9060483144)) (node (node (lf 14966579351) (lf 116554675699796) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 6124985639985762959368) (lf 48933166964745) (lf 48933166964745)) (lf 3285391) (lf 837755298369716252))) (node (node (node (lf 11074084997) (lf 1026937269984591912) (lf 11074084997) (lf 11074084997)) (node (lf 1351139265060642852) (lf 1103500665089097736) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 104576584825608357357961242) (lf 891813890684928012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260741)) (node (node (lf 14161240211) (lf 1053947873035026484) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1103500666028621846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108016365720846534) (lf 891813892027105312) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85770967253020)) (node (node (lf 981886983952629915) (lf 9150539925943575281722) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 869299194305118384) (lf 1130525564072607792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 991349) (lf 8191246189211708604484) (lf 991349) (lf 991349)) (lf 126450683002891)) (node (node (lf 3422855203) (lf 125351037239382) (lf 3422855203) (lf 3422855203)) (node (lf 1810635) (lf 5903651732698609958920) (lf 1810635) (lf 1810635)) (lf 3293453) (lf 981870486714236956))) (node (node (node (lf 1630343) (lf 15301640232) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1130494775330652172) (lf 7449485359) (lf 7449485359)) (node (lf 6241820701) (lf 6494001592850987663380) (lf 6241820701) (lf 6241820701)) (lf 3359063)) (node (node (lf 10256777031044682629126) (lf 136347495612468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414197357364863026) (lf 1130514567479771162) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1925227) (lf 8191327236412815376420) (lf 1925227) (lf 1925227)) (lf 9060483112)) (node (node (lf 103914654638235) (lf 119859653066816) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235342531) (lf 1130525565012131902) (lf 15235342531) (lf 15235342531)) (lf 16577781943) (lf 15435874315)) (node (node (lf 94569074278532) (lf 128657491050586) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 828752500516749320) (lf 6107619411) (lf 6107619411)) (lf 3162395) (lf 8634112140179386712092)))) (node (node (node (node (lf 155655) (lf 426024) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 138003608412254) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 891813890416492552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244337)) (node (node (lf 253969) (lf 8043735273822407524396) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1103473178103300116) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401323098144) (lf 7305658333195195957270) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3441003)) (node (node (lf 14563942549) (lf 9150422830154240180278) (lf 14563942549) (lf 14563942549)) (node (lf 96111964126363120197550110) (lf 134702523777060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1958065) (lf 8781650069469870669862) (lf 1958065) (lf 1958065)) (lf 1035927978913873974)) (node (node (lf 6375596059) (lf 125351037239368) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 5903588682303826657288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056413) (lf 85767678754844))) (node (node (node (lf 1089541) (lf 981890277923356712) (lf 1089541) (lf 1089541)) (node (lf 15772115119) (lf 1130494775062216712) (lf 15772115119) (lf 15772115119)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (lf 3244351)) (node (node (lf 3288604689) (lf 128654404042796) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1103472078725873686) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134155788370084) (lf 7969714100451206758426) (lf 134155788370084) (lf 134155788370084)) (lf 3375485)) (node (node (lf 85231410240267290920763402) (lf 125356540198966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 1130512369261789222) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056439) (lf 972886383511928902) (lf 2056439) (lf 2056439)) (lf 1105992)) (node (node (lf 53328528793629) (lf 9150566961834990714964) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899512329) (lf 7305577260705321746440) (lf 4899512329) (lf 4899512329)) (lf 3449251) (lf 8633941003393546321948))) (node (node (node (lf 13221601413) (lf 14227767336) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 1103512759717183496) (lf 11879686285) (lf 11879686285)) (node (lf 122610245001371) (lf 7969885229540465754124) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 10182836931262867980292) (lf 125351037042740) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 1130534358420930582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108016365720617126) (lf 7453376406470775062560) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85770967449628)) (node (node (lf 18143888236565) (lf 119859250413626) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 134703329247300) (lf 1597507) (lf 1597507)) (node (lf 2040053) (lf 8191327255104513048646) (lf 2040053) (lf 2040053)) (lf 1117012563415990362)) (node (node (lf 15235063971) (lf 1117018059967332438) (lf 15235063971) (lf 15235063971)) (node (lf 1613965) (lf 7969687068957837836296) (lf 1613965) (lf 1613965)) (lf 3260687) (lf 10469687324))) (node (node (node (lf 9740205138888510980100) (lf 1117021358502264872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450159) (lf 1103486371706159116) (lf 1450159) (lf 1450159)) (node (lf 1810645) (lf 7969786154746709934100) (lf 1810645) (lf 1810645)) (lf 3277145)) (node (node (lf 10671546515) (lf 1117012562409111604) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 1103472079396962336) (lf 105016045559963) (lf 105016045559963)) (node (lf 13355992209000642732130) (lf 7969786164642314584102) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 136348502523944)) (node (node (lf 103914654638221) (lf 125357211287616) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734143692867) (lf 1103500669115629636) (lf 46734143692867) (lf 46734143692867)) (lf 136905708437720) (lf 85765396955164)) (node (node (lf 125355869642884) (lf 15301640288) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 6494001586253917896712) (lf 14698569923) (lf 14698569923)) (lf 3326235) (lf 837764092583575592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061329932328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1130484879457419272) (lf 3288670247) (lf 3288670247)) (node (lf 52232641470535) (lf 7231979435594699227144) (lf 52232641470535) (lf 52232641470535)) (lf 3391797)) (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 138001058529300) (lf 1466419) (lf 1466419)) (node (lf 15504023779) (lf 8191147084731138834454) (lf 15504023779) (lf 15504023779)) (lf 3309935)) (node (node (lf 12416458889) (lf 100061330079798) (lf 12416458889) (lf 12416458889)) (node (lf 106115691405487) (lf 1130514568150859812) (lf 106115691405487) (lf 106115691405487)) (node (lf 974899) (lf 7305793455477668479024) (lf 974899) (lf 974899)) (lf 1035930177937129530)) (node (node (lf 10805829787) (lf 786504) (lf 10805829787) (lf 10805829787)) (node (lf 13356253318) (lf 7231754255613330292744) (lf 13356253318) (lf 13356253318)) (lf 1810621) (lf 1035913683047710748))) (node (node (node (lf 4630585349) (lf 6443040808) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124076) (lf 1103486371437723656) (lf 128655344124076) (lf 128655344124076)) (node (lf 12691900407449987498056) (lf 7305604284502109274124) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3375425)) (node (node (lf 1812127763) (lf 1053942375476805684) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 134702523662358) (lf 1499191) (lf 1499191)) (node (lf 7449927751) (lf 7305793443383040573466) (lf 7449927751) (lf 7449927751)) (lf 3473789)) (node (node (lf 120407060603027) (lf 864793387868880954) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 1103512761730449446) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056419) (lf 999917876880851032) (lf 2056419) (lf 2056419)) (lf 1026937269984591883)) (node (node (lf 10625756950164884652048) (lf 1117009263874277460) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500754599946) (lf 5682272789415183171592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3227913) (lf 1026906483658915868))) (node (node (node (lf 1105927) (lf 1053962166686400552) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1103464381473275916) (lf 103915728511141) (lf 103915728511141)) (node (lf 9224371956933029609626) (lf 7305604288900155785236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 117108525670547) (lf 116554004594740) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1130494776270176282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040425) (lf 828753601907441700) (lf 6913040425) (lf 6913040425)) (lf 1116978478555529244)) (node (node (lf 51129505521685) (lf 125356808634426) (lf 51129505521685) (lf 51129505521685)) (node (lf 5570650179) (lf 134704671424600) (lf 5570650179) (lf 5570650179)) (lf 8121147495) (lf 128651921014880)) (node (node (lf 1351717) (lf 16643981398) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 7010483398720960593928) (lf 6375989323) (lf 6375989323)) (lf 3227925) (lf 1035913683048071196))) (node (node (node (lf 106507) (lf 94564442865708) (lf 106507) (lf 106507)) (node (lf 1564847) (lf 1130512367516958732) (lf 1564847) (lf 1564847)) (node (lf 53332690034775) (lf 7969849205141493235732) (lf 53332690034775) (lf 53332690034775)) (lf 3211615)) (node (node (lf 10805764245) (lf 128649974775860) (lf 10805764245) (lf 10805764245)) (node (lf 12550824091) (lf 134702523744288) (lf 12550824091) (lf 12550824091)) (node (lf 7315742821) (lf 909828290939273254) (lf 7315742821) (lf 7315742821)) (lf 100064618266676)) (node (node (lf 8117288054694580748428) (lf 116554004594760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543875) (lf 1130514570432561222) (lf 15369543875) (lf 15369543875)) (lf 136905573990584) (lf 1026906483658653724)) (node (node (lf 56628540153895) (lf 15704342624) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933972254741) (lf 7305658325498614562824) (lf 48933972254741) (lf 48933972254741)) (lf 3522845) (lf 1116987273641295912)))) (node (node (node (node (lf 1597573) (lf 12214255656) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 720650715021967368) (lf 2751766537) (lf 2751766537)) (node (lf 1777753) (lf 7453367386077380771848) (lf 1777753) (lf 1777753)) (lf 3522869)) (node (node (lf 1433735) (lf 1026915279752134700) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 1103490770289606676) (lf 3959873587) (lf 3959873587)) (node (lf 15772475619) (lf 8191210135125922136086) (lf 15772475619) (lf 15772475619)) (lf 3506547)) (node (node (lf 828750302433935496) (lf 100062001283126) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864796144299327662) (lf 1130500274633703462) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 811059) (lf 7969903263730184568880) (lf 811059) (lf 811059)) (lf 1035933476472012864)) (node (node (lf 10671579287) (lf 1117019159478976584) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 8190984947447971807240) (lf 48933166964805) (lf 48933166964805)) (lf 3195139) (lf 6863008536317934354460))) (node (node (node (lf 2483200005) (lf 589864) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1103490769484300296) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133398212635) (lf 7969714092754625363980) (lf 51133398212635) (lf 51133398212635)) (lf 3522881)) (node (node (lf 14161191059) (lf 1053944574500094004) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 1103489670912180246) (lf 34638307581975) (lf 34638307581975)) (node (lf 65428391780423) (lf 6494001599448057430048) (lf 65428391780423) (lf 65428391780423)) (lf 125353386082315)) (node (node (lf 120409073901723) (lf 1026922976333332538) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691323553) (lf 1130511270421233712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859763) (lf 8191246185913173721150) (lf 1859763) (lf 1859763)) (lf 14228185172)) (node (node (lf 12953329821) (lf 125358553464916) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 7305586267904576503816) (lf 15772377291) (lf 15772377291)) (lf 3178765) (lf 10469572636))) (node (node (node (lf 581639) (lf 786472) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 1130491476795719692) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241869909) (lf 7969714097152671875092) (lf 6241869909) (lf 6241869909)) (lf 3391829)) (node (node (lf 117108525670533) (lf 1117009263874179124) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 1130507970409906202) (lf 16711622839) (lf 16711622839)) (node (lf 8121000009) (lf 882806693040783396) (lf 8121000009) (lf 8121000009)) (lf 9060286504)) (node (node (lf 10478164980977407000588) (lf 105558888218688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161584323) (lf 1103489673596534846) (lf 14161584323) (lf 14161584323)) (lf 7986798647) (lf 15301927012)) (node (node (lf 55528894308389) (lf 14630518874) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (lf 3227927) (lf 8486529180390187106332))) (node (node (node (lf 80999653353768227677749252) (lf 11543150636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1130534357749841932) (lf 16040583343) (lf 16040583343)) (node (lf 1827034) (lf 7969885233938512265236) (lf 1827034) (lf 1827034)) (lf 3440993)) (node (node (lf 10805764233) (lf 1053967664244621364) (lf 10805764233) (lf 10805764233)) (node (lf 12685107357) (lf 1103490771094913056) (lf 12685107357) (lf 12685107357)) (node (lf 61030076833871) (lf 7305766428382346068006) (lf 61030076833871) (lf 61030076833871)) (lf 125353386082356)) (node (node (lf 8117414157133615890572) (lf 1117009263874179144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15369543813) (lf 1130534361642156102) (lf 15369543813) (lf 15369543813)) (lf 1007675) (lf 10469310492)) (node (node (lf 88859811084653856798556166) (lf 9150639028225121796196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400518164) (lf 828759097586614280) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277089) (lf 105557411659816))))) (node (node (node (node (node (lf 155653) (lf 6442876968) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 136355146301546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002018649834406036) (lf 7969786148149640167432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457325)) (node (node (lf 10537246853) (lf 105564659515436) (lf 10537246853) (lf 10537246853)) (node (lf 11215841098488869093392) (lf 1130491477332590612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690018337) (lf 7305631311597431685142) (lf 53332690018337) (lf 53332690018337)) (lf 3457381)) (node (node (lf 14564139159) (lf 15704342580) (lf 14564139159) (lf 14564139159)) (node (lf 35738356244535) (lf 1130534359092019232) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040943791) (lf 7969903258232626429990) (lf 16040943791) (lf 16040943791)) (lf 425995)) (node (node (lf 6375612447) (lf 136347495612488) (lf 6375612447) (lf 6375612447)) (node (lf 47834058006599) (lf 1130534363252768862) (lf 47834058006599) (lf 47834058006599)) (lf 1007709) (lf 819740897712701468))) (node (node (node (lf 1597587) (lf 1116994970222805032) (lf 1597587) (lf 1597587)) (node (lf 15772000419) (lf 1130493675550572552) (lf 15772000419) (lf 15772000419)) (node (lf 66526963769431) (lf 7969903241739952013320) (lf 66526963769431) (lf 66526963769431)) (lf 3506491)) (node (node (lf 3288473613) (lf 125355869110316) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1103512760522489876) (lf 12550824099) (lf 12550824099)) (node (lf 6778560549) (lf 8191327228716233981974) (lf 6778560549) (lf 6778560549)) (lf 3506553)) (node (node (lf 972878685320413320) (lf 1116992771199860790) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 1130507971215212582) (lf 1581121) (lf 1581121)) (node (lf 2007267) (lf 972885284000301124) (lf 2007267) (lf 2007267)) (lf 125353386082376)) (node (node (lf 14966841503) (lf 1026937269984608340) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 6493920521460625080328) (lf 4899528713) (lf 4899528713)) (lf 3293443) (lf 8633913981795782049820))) (node (node (node (lf 13221568645) (lf 1035944469373550632) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 1130522262853320712) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584816600607743361050) (lf 972878683977744396) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 12885426228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1103503964563554326) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108016365720846502) (lf 7305766425083811184672) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954848888546885643)) (node (node (lf 981886983818403986) (lf 116560715481146) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 869299194305118368) (lf 1130534360165761072) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 958565) (lf 8781541999571487998020) (lf 958565) (lf 958565)) (lf 136348502523990)) (node (node (lf 11208532131) (lf 126450683084886) (lf 11208532131) (lf 11208532131)) (node (lf 1663117) (lf 828747002958528520) (lf 1663117) (lf 1663117)) (lf 3162383) (lf 1026906483659030556))) (node (node (node (lf 1122313) (lf 1053968763756265512) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1130500272888872972) (lf 4228243495) (lf 4228243495)) (node (lf 14832853205) (lf 828753600833699860) (lf 14832853205) (lf 14832853205)) (lf 3424599)) (node (node (lf 10256777044238822162438) (lf 704564) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909018) (lf 1130522264061280282) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61030211084363) (lf 828759099599880230) (lf 61030211084363) (lf 61030211084363)) (lf 125353386082344)) (node (node (lf 86322065875085) (lf 1116998268757999680) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1130534361105285182) (lf 14161633475) (lf 14161633475)) (lf 2039929) (lf 15704580202)) (node (node (lf 125355869642914) (lf 136354072559706) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 7305649318299359805448) (lf 14698586323) (lf 14698586323)) (lf 3195163) (lf 126454307012636)))) (node (node (node (node (lf 286731) (lf 837769590141796392) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1103458883646619656) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775721031) (lf 909828288926007304) (lf 52232775721031) (lf 52232775721031)) (lf 3260721)) (node (node (lf 385041) (lf 954857685445673004) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1130494775867523092) (lf 12953460911) (lf 12953460911)) (node (lf 1859683) (lf 8191102048734865047574) (lf 1859683) (lf 1859683)) (lf 3457387)) (node (node (lf 12416360585) (lf 102266795671606) (lf 12416360585) (lf 12416360585)) (node (lf 11732417495893935505438) (lf 101166076616740) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1949872) (lf 972878686393663536) (lf 1949872) (lf 1949872)) (lf 12214919222)) (node (node (lf 4228112407) (lf 126450683084872) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 6124949611188743929864) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056381) (lf 981870486713958428))) (node (node (node (lf 872488965) (lf 1053947873035026472) (lf 872488965) (lf 872488965)) (node (lf 15772115107) (lf 1130500272620437512) (lf 15772115107) (lf 15772115107)) (node (lf 66526426865737) (lf 7305577262904345001996) (lf 66526426865737) (lf 66526426865737)) (lf 3277119)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 1130493676490096662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1099004218327990436) (lf 828753601236353050) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391869)) (node (node (lf 85232590831888008332066826) (lf 126456051843126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 1130514568285077542) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651)) (lf 116557292945492)) (node (node (lf 53328528777233) (lf 119860995244116) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286921) (lf 7453151213295266594824) (lf 5973286921) (lf 5973286921)) (lf 3383707) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 6443155496) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 1130534357481406472) (lf 12684992677) (lf 12684992677)) (node (lf 120410684874907) (lf 7305586274501646270484) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 10182981046450943836164) (lf 126450682888244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1130491477735243802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870067985174806694) (lf 7969885240535582031904) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026906486007955484)) (node (node (lf 18143888236557) (lf 1116994970223116346) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 134703463465030) (lf 4765294659) (lf 4765294659)) (node (lf 2007269) (lf 8781623065464292442182) (lf 2007269) (lf 2007269)) (lf 14630838362)) (node (node (lf 1368227) (lf 15301640278) (lf 1368227) (lf 1368227)) (node (lf 1810573) (lf 6125039683181291503624) (lf 1810573) (lf 1810573)) (lf 3293455) (lf 981870487116922908))) (node (node (node (lf 79791760605864921497911300) (lf 15704342568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 1130507969470382092) (lf 11879702695) (lf 11879702695)) (node (lf 14832803997) (lf 882806691967041556) (lf 14832803997) (lf 14832803997)) (lf 3359067)) (node (node (lf 12282159251) (lf 14630469684) (lf 12282159251) (lf 12282159251)) (node (lf 12685107379) (lf 1130493677161185312) (lf 12685107379) (lf 12685107379)) (node (lf 13355992207901063921738) (lf 855785095410728998) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 1105960)) (node (node (lf 103914386137229) (lf 126456722931776) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042054213) (lf 1130525565414785092) (lf 55531042054213) (lf 55531042054213)) (lf 136905708437688) (lf 85766739132444)) (node (node (lf 1368103) (lf 1117019159478976608) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 828753600028393480) (lf 14698569875) (lf 14698569875)) (lf 3375389) (lf 94562832187432)))) (node (node (node (node (lf 1106053) (lf 100062001020968) (lf 1106053) (lf 1106053)) (node (lf 2751782921) (lf 1103464381204840456) (lf 2751782921) (lf 2751782921)) (node (lf 52232641470487) (lf 7305766411889671651336) (lf 52232641470487) (lf 52232641470487)) (lf 3424565)) (node (node (lf 647215) (lf 1026915279752052780) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 1103486372243030036) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 891813891356016662) (lf 15772459235) (lf 15772459235)) (lf 3482023)) (node (node (lf 14563942537) (lf 100062001168438) (lf 14563942537) (lf 14563942537)) (node (lf 106115691405471) (lf 1103500666968145956) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 7969876242132420296752) (lf 1007699) (lf 1007699)) (lf 1053944574500093963)) (node (node (lf 10805829783) (lf 1035953265466703944) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 7305541231908302716936) (lf 126457193447558) (lf 126457193447558)) (lf 137455329837244) (lf 1053928081825628188))) (node (node (node (lf 1409392645) (lf 125351037042728) (lf 1409392645) (lf 1409392645)) (node (lf 128655344107682) (lf 1130507969201946632) (lf 128655344107682) (lf 128655344107682)) (node (lf 16711885013) (lf 7969687071156861091852) (lf 16711885013) (lf 16711885013)) (lf 3408193)) (node (node (lf 10134659219) (lf 12214255668) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 138001058545686) (lf 34638307680295) (lf 34638307680295)) (node (lf 7449927719) (lf 7969885237237047148570) (lf 7449927719) (lf 7449927719)) (lf 3506557)) (node (node (lf 120409073885339) (lf 8633941019886220738618) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421857) (lf 1130534359494672422) (lf 106115691421857) (lf 106115691421857)) (node (lf 2056403) (lf 7305793463174249873470) (lf 2056403) (lf 2056403)) (lf 1035944471588290644)) (node (node (lf 10625756967207516225552) (lf 14227865684) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175328513094792527882) (lf 5903633718300100444168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3260681) (lf 1035913683047874588))) (node (node (node (lf 73735) (lf 14630469672) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1130485979237498892) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224362949183415074970) (lf 7969687075554907602964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293515)) (node (node (lf 10537312389) (lf 116554675683380) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1130500273828397082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8121016393) (lf 7305658340891777351716) (lf 8121016393) (lf 8121016393)) (lf 10469212171)) (node (node (lf 51129505521677) (lf 126456320278586) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644392003) (lf 134705074077790) (lf 6644392003) (lf 6644392003)) (lf 8121147479) (lf 136348502524000)) (node (node (lf 29140078338083) (lf 1026940568519573594) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (lf 3277077) (lf 1053928081825988636))) (node (node (node (lf 221195) (lf 1026915279751774252) (lf 221195) (lf 221195)) (node (lf 1958063) (lf 1130514566540247052) (lf 1958063) (lf 1958063)) (node (lf 53332690001999) (lf 7305793440084505690132) (lf 53332690001999) (lf 53332690001999)) (lf 3277151)) (node (node (lf 10134659209) (lf 136347495694388) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 138001058627616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315742765) (lf 972878685722574886) (lf 7315742765) (lf 7315742765)) (lf 9060286516)) (node (node (lf 8117414157133615939732) (lf 116554675683400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377182403) (lf 1103500669249847366) (lf 125908377182403) (lf 125908377182403)) (lf 2056315) (lf 1035913683047612444)) (node (node (lf 30239724199971) (lf 16643981408) (lf 30239724199971) (lf 30239724199971)) (node (lf 102762974726248130400632900) (lf 7453232278088559411208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178785) (lf 11543085096)))) (node (node (node (node (lf 1204359) (lf 954865381221548072) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1103469878763061256) (lf 3288670217) (lf 3288670217)) (node (lf 53332287348821) (lf 7969876220142187741192) (lf 53332287348821) (lf 53332287348821)) (lf 3408183)) (node (node (lf 1433759) (lf 1116987273641721900) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 1103492969312894996) (lf 3691405347) (lf 3691405347)) (node (lf 15504007363) (lf 7305793441184017317910) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 972865490509791368) (lf 1116992771199778870) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 864796144299327646) (lf 101166210785318) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 679987) (lf 882809992917844030) (lf 679987) (lf 679987)) (lf 12885426187)) (node (node (lf 12819095707) (lf 15435874376) (lf 12819095707) (lf 12819095707)) (node (lf 4899528773) (lf 8781280757807751200776) (lf 4899528773) (lf 4899528773)) (lf 3219847) (lf 819740898920677404))) (node (node (node (lf 4630683653) (lf 116554004594728) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1130512367248523272) (lf 59926672416805) (lf 59926672416805)) (node (lf 52232909840411) (lf 6494001588452941152268) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 10403111059) (lf 105558888153140) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 1103490770423824406) (lf 65425170161687) (lf 65425170161687)) (node (lf 65428391780391) (lf 828753601639006240) (lf 65428391780391) (lf 65428391780391)) (lf 128651921014795)) (node (node (lf 120409073868947) (lf 12482838586) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 1130512369932877872) (lf 106115557171377) (lf 106115557171377)) (node (lf 1728691) (lf 7969903271426765963326) (lf 1728691) (lf 1728691)) (lf 119855827861590)) (node (node (lf 105563922088092) (lf 126458065109076) (lf 105563922088092) (lf 105563922088092)) (node (lf 129207314768067) (lf 7453160220494521352200) (lf 129207314768067) (lf 129207314768067)) (lf 3195149) (lf 954848888681562140))) (node (node (node (lf 1122439) (lf 1035953265466703912) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 1103472078054785036) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 828752501322055700) (lf 6241869853) (lf 6241869853)) (lf 3424597)) (node (node (lf 954848892909928580) (lf 14227767348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 1103489671180615706) (lf 16711688377) (lf 16711688377)) (node (lf 8120999977) (lf 891813892295540772) (lf 8120999977) (lf 8120999977)) (lf 116557292929064)) (node (node (lf 10478164982626875768844) (lf 12885491776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (lf 7986667575) (lf 15301640203)) (node (node (lf 55528894341157) (lf 9150612001129799385178) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 8781370829800298774536) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 8634103132980131954716))) (node (node (node (lf 9887580933094851559428) (lf 7822239236948668891180) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450033) (lf 1130485979774369812) (lf 1450033) (lf 1450033)) (node (lf 14967062686) (lf 8191246162823429537812) (lf 14967062686) (lf 14967062686)) (lf 3490145)) (node (node (lf 12416458903) (lf 1117018059967332404) (lf 12416458903) (lf 12416458903)) (node (lf 12953559213) (lf 1130512368859136032) (lf 12953559213) (lf 12953559213)) (node (lf 61030076833839) (lf 7969849215037097885734) (lf 61030076833839) (lf 61030076833839)) (lf 125351036878859)) (node (node (lf 1302559) (lf 14227767368) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1130525565817438282) (lf 125908377182341) (lf 125908377182341)) (lf 2056427) (lf 774704901304713244)) (node (node (lf 88859811120682653817520134) (lf 128658162139236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307530437) (lf 7010555456314998652936) (lf 119311307530437) (lf 119311307530437)) (lf 3162407) (lf 4832264232))))) (node (node (node (node (node (lf 286725) (lf 126450682724392) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 137999850315814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9002984002601856041108) (lf 855785093397463048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178801)) (node (node (lf 11611119757) (lf 1116987273641525292) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681342992) (lf 1103472078591655956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457348696) (lf 7305649325995941199894) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506533)) (node (node (lf 10805747849) (lf 16643981364) (lf 10805747849) (lf 10805747849)) (node (lf 35738356244527) (lf 1130494776941264932) (lf 35738356244527) (lf 35738356244527)) (node (lf 16040911023) (lf 8781559997477323096102) (lf 16040911023) (lf 16040911023)) (lf 100064618414134)) (node (node (lf 2080595991) (lf 704584) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 5534653800828964536328) (lf 56630687899719) (lf 56630687899719)) (lf 893021) (lf 837755296490618908))) (node (node (node (lf 1597603) (lf 12482723880) (lf 1597603) (lf 1597603)) (node (lf 15772115117) (lf 747672312786239496) (lf 15772115117) (lf 15772115117)) (node (lf 66526426882121) (lf 8191327221019652587528) (lf 66526426882121) (lf 66526426882121)) (lf 3522875)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1130488178931875862) (lf 12550824083) (lf 12550824083)) (node (lf 107598678076771388835266596) (lf 828750302701420570) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3187075)) (node (node (lf 1269787) (lf 12214599734) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1130511269750145062) (lf 35738356162593) (lf 35738356162593)) (node (lf 2007251) (lf 999906881764573252) (lf 2007251) (lf 2007251)) (lf 126452897726536)) (node (node (lf 8191210140627843104918) (lf 1117009263874195540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973286981) (lf 828743704423596040) (lf 5973286981) (lf 5973286981)) (lf 3318163) (lf 9150422815860589019164))) (node (node (node (lf 10000375941) (lf 1053958868151468072) (lf 10000375941) (lf 10000375941)) (node (lf 11879686309) (lf 1103503963624030216) (lf 11879686309) (lf 11879686309)) (node (lf 122610379350171) (lf 7305793435686459179020) (lf 122610379350171) (lf 122610379350171)) (lf 3211591)) (node (node (lf 1220629) (lf 5771952180) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1130525562327777302) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071983720075411622) (lf 7305793446681575456800) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85770967367708)) (node (node (lf 981886983952621714) (lf 1116994970223034426) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 869299194305052832) (lf 134702926594110) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 958549) (lf 8191327254005001420868) (lf 958549) (lf 958549)) (lf 1106006)) (node (node (lf 1351843) (lf 136347495694422) (lf 1351843) (lf 1351843)) (node (lf 13624713357) (lf 7305604282303086018568) (lf 13624713357) (lf 13624713357)) (lf 3211535) (lf 1053928081825906716))) (node (node (node (lf 40134926016521) (lf 1117019159478976552) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 134702523580428) (lf 7449468967) (lf 7449468967)) (node (lf 1810651) (lf 7305658332095684329492) (lf 1810651) (lf 1810651)) (lf 3490135)) (node (node (lf 10256777044239291965446) (lf 119853210615860) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414197357163462682) (lf 1130525562596212762) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 61030076801099) (lf 7010555472807673069606) (lf 61030076801099) (lf 61030076801099)) (lf 126452897726504)) (node (node (lf 103914386186389) (lf 12885688384) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 1103490773510832196) (lf 15235375299) (lf 15235375299)) (lf 1693419988264583256) (lf 15704342539)) (node (node (lf 125355399856260) (lf 1053967664244621408) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 7453223270889304653832) (lf 14295916739) (lf 14295916739)) (lf 3244315) (lf 128653330300956)))) (node (node (node (node (lf 286739) (lf 864791188308672552) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1130480481410842632) (lf 2751782949) (lf 2751782949)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (lf 3309873)) (node (node (lf 647185) (lf 8412670155297269645356) (lf 647185) (lf 647185)) (node (lf 12953460909) (lf 1130500273425743892) (lf 12953460909) (lf 12953460909)) (node (lf 7181475939) (lf 7010555464011580047382) (lf 7181475939) (lf 7181475939)) (lf 3162479)) (node (node (lf 14563844233) (lf 864791188845625398) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 138001058660388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 974947) (lf 7305766433879904206896) (lf 974947) (lf 974947)) (lf 954865381221548043)) (node (node (lf 6375596055) (lf 128649974775880) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 6493884492663606050824) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007261) (lf 85768349843484))) (node (node (node (lf 1409359877) (lf 12885426216) (lf 1409359877) (lf 1409359877)) (node (lf 102266259734690) (lf 134702523547656) (lf 102266259734690) (lf 102266259734690)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (lf 3309887)) (node (node (lf 1543675923) (lf 864791188308672564) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 1130494776001740822) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134155788124324) (lf 882806692369694746) (lf 134155788124324) (lf 134155788124324)) (lf 3416479)) (node (node (lf 120407194837147) (lf 128655075131446) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 1103500667102363686) (lf 175926222913568) (lf 175926222913568)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 116557293027412)) (node (node (lf 53330676293661) (lf 1026937269984690260) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 7969660047360073564168) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 954848888547246108))) (node (node (node (lf 13221666949) (lf 125351037157416) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 1103463281961631756) (lf 11611185293) (lf 11611185293)) (node (lf 9224371956933029675210) (lf 8191029990041315360788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 10537312403) (lf 136347495497780) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1103472078994309146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8121016421) (lf 8191246169420499304480) (lf 8121016421) (lf 8121016421)) (lf 1035913685262712860)) (node (node (lf 15944730714125) (lf 12483035194) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 138001998348358) (lf 5033730115) (lf 5033730115)) (node (lf 2007253) (lf 8781650087062056714310) (lf 2007253) (lf 2007253)) (lf 125353386082400)) (node (node (lf 1466531) (lf 15435874390) (lf 1466531) (lf 1466531)) (node (lf 120959836651660) (lf 6493974564656153624584) (lf 120959836651660) (lf 120959836651660)) (lf 3178773) (lf 9150566931048665137180))) (node (node (node (lf 9740205152082650513412) (lf 16643981352) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243183) (lf 1103489670241091596) (lf 12819243183) (lf 12819243183)) (node (lf 1810589) (lf 891813891221798932) (lf 1810589) (lf 1810589)) (lf 3391835)) (node (node (lf 12282224791) (lf 125351037239348) (lf 12282224791) (lf 12282224791)) (node (lf 12685107355) (lf 1130494776672829472) (lf 12685107355) (lf 12685107355)) (node (lf 16040943819) (lf 882806693175001126) (lf 16040943819) (lf 16040943819)) (lf 954857688062918700)) (node (node (lf 121506572181645) (lf 128655746220096) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868501719538221060) (lf 1103512763743715396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1121531563521802424) (lf 85767678656540)) (node (node (lf 30239321546787) (lf 15435874400) (lf 30239321546787) (lf 30239321546787)) (node (lf 981901281160872082) (lf 7010510420318724866056) (lf 981901281160872082) (lf 981901281160872082)) (lf 3440925) (lf 954857684640038952)))) (node (node (node (node (lf 1204357) (lf 1026920777309929512) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1130485978969063432) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232641372183) (lf 7969849198544423469064) (lf 52232641372183) (lf 52232641372183)) (lf 3473717)) (node (node (lf 81605370723245044590002182) (lf 11543429164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1130507970007253012) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 7305766419586253045782) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 14564139169) (lf 12214403126) (lf 14564139169) (lf 14564139169)) (node (lf 105015911309471) (lf 1130525563267301412) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007667) (lf 7969885249331675054128) (lf 1007667) (lf 1007667)) (lf 12482723851)) (node (node (lf 12819112095) (lf 1117018059967332424) (lf 12819112095) (lf 12819112095)) (node (lf 15436669062) (lf 7453115184498247565320) (lf 15436669062) (lf 15436669062)) (lf 3162371) (lf 1116978477548339228))) (node (node (node (lf 2483134469) (lf 126450682888232) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124066) (lf 1103489669972656136) (lf 128655344124066) (lf 128655344124066)) (node (lf 16644776148) (lf 828750301761896460) (lf 16644776148) (lf 16644776148)) (lf 3440961)) (node (node (lf 10403094675) (lf 864793387331960884) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680279) (lf 1103486372377247766) (lf 34638307680279) (lf 34638307680279)) (node (lf 6912794663) (lf 8191246166121964421146) (lf 6912794663) (lf 6912794663)) (lf 3539325)) (node (node (lf 102815008776339) (lf 105565599039546) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 138001058758704) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056371) (lf 7969876249829001691198) (lf 2056371) (lf 2056371)) (lf 1053958868151468043)) (node (node (lf 10805829789) (lf 8486529211176512684116) (lf 10805829789) (lf 10805829789)) (node (lf 14698504387) (lf 828744803935240200) (lf 14698504387) (lf 14698504387)) (lf 3293449) (lf 1053928081825792028))) (node (node (node (lf 188423) (lf 125351037239336) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 1130488178260787212) (lf 103915728511117) (lf 103915728511117)) (node (lf 1810525) (lf 828750302298767380) (lf 1810525) (lf 1810525)) (lf 3342667)) (node (node (lf 14295474325) (lf 1026937269984591924) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 134702523695130) (lf 12953526455) (lf 12953526455)) (node (lf 8121016361) (lf 828759099465662500) (lf 8121016361) (lf 8121016361)) (lf 9060122664)) (node (node (lf 10478164982626875818004) (lf 128655343566906) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13356277955) (lf 138003608961118) (lf 13356277955) (lf 13356277955)) (lf 8121147447) (lf 1106016)) (node (node (lf 29140078370853) (lf 1053962166686449754) (lf 29140078370853) (lf 29140078370853)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (lf 3162391) (lf 1116978477548699676))) (node (node (node (lf 614411) (lf 1053936877918650412) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1103500665357533196) (lf 12819226791) (lf 12819226791)) (node (lf 105784551419033653416149022) (lf 7969876226739257507860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163)) (node (node (lf 12416376981) (lf 786484) (lf 12416376981) (lf 12416376981)) (node (lf 12953559227) (lf 1130507970812559392) (lf 12953559227) (lf 12953559227)) (node (lf 7315693613) (lf 999900283486847014) (lf 7315693613) (lf 7315693613)) (lf 9060401204)) (node (node (lf 8117414157133615939724) (lf 1026937269984591944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369674949) (lf 1130525565549002822) (lf 15369674949) (lf 15369674949)) (lf 1007723) (lf 1053928081825529884)) (node (node (lf 56628540203047) (lf 9150621013826612281444) (lf 56628540203047) (lf 56628540203047)) (node (lf 102762974726248130400632852) (lf 7969741112153366380552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211553) (lf 100059182432296)))) (node (node (node (node (lf 1335431) (lf 102260353220648) (lf 1335431) (lf 1335431)) (node (lf 12550791341) (lf 720650715424620552) (lf 12550791341) (lf 12550791341)) (node (lf 48934106603593) (lf 8781532959386884407304) (lf 48934106603593) (lf 48934106603593)) (lf 3359035)) (node (node (lf 11678236806) (lf 11543511084) (lf 11678236806) (lf 11678236806)) (node (lf 12550856883) (lf 1103500665894404116) (lf 12550856883) (lf 12550856883)) (node (lf 15504007331) (lf 7969876227838769135638) (lf 15504007331) (lf 15504007331)) (lf 3408249)) (node (node (lf 972878685320429716) (lf 12214517814) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864796144299262110) (lf 134702523793446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 111830139851395718072385586) (lf 891817192172601406) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116557292929096)) (node (node (lf 14966579355) (lf 15704342600) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 5534689829625983565832) (lf 40136939708425) (lf 40136939708425)) (lf 3227907) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 981901273039798312) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 1103492968507588616) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033349713947) (lf 828753600296828940) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 14161207443) (lf 1026926274868150324) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1130512368188047382) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 7305658338692754096160) (lf 61029808136231) (lf 61029808136231)) (lf 85770966990876)) (node (node (lf 837756402579759250) (lf 8412670162993851039802) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557171361) (lf 1130514568956166192) (lf 106115557171361) (lf 106115557171361)) (node (lf 9224480056518695862450) (lf 8191327250706466537534) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060483158)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (node (lf 128657491845314) (lf 7969669054559328321544) (lf 128657491845314) (lf 128657491845314)) (lf 3244301) (lf 8486457122796149047324))) (node (node (node (lf 1237127) (lf 1053967664244621352) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 1130493675819008012) (lf 3288719399) (lf 3288719399)) (node (lf 6510321749) (lf 7305649324896429572116) (lf 6510321749) (lf 6510321749)) (lf 3490133)) (node (node (lf 1237015) (lf 119852807929908) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1130511268944838682) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778593321) (lf 7969885242734605287460) (lf 6778593321) (lf 6778593321)) (lf 9060401192)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 1130512370872401982) (lf 13624729795) (lf 13624729795)) (lf 16712130791) (lf 1117019160485757030)) (node (node (lf 125905692565667) (lf 125358956118106) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 6125057697579801018376) (lf 5839167571) (lf 5839167571)) (lf 3293463) (lf 9150611967044938924060))) (node (node (node (lf 9887652990688889487364) (lf 8412535047308448284716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 1103466581033435156) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967062686) (lf 8191327227616722354196) (lf 14967062686) (lf 14967062686)) (lf 3514795)) (node (node (lf 14563942551) (lf 15301640244) (lf 14563942551) (lf 14563942551)) (node (lf 12953559197) (lf 1130514567882424352) (lf 12953559197) (lf 12953559197)) (node (lf 13503516619794991923246) (lf 7305793449980110340134) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 126452897726516)) (node (node (lf 2214846491) (lf 6443155528) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1130534361910591562) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056411) (lf 8412490002516081475612)) (node (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (lf 3227943) (lf 116553870114856))))) (node (node (node (node (node (lf 548869) (lf 136347495333928) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 138001460928574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002017000365523092) (lf 882806691161735176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211569)) (node (node (lf 94568470126724) (lf 11543314476) (lf 94568470126724) (lf 94568470126724)) (node (lf 11215908654132681310224) (lf 738671711003901972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12986944728738600517664) (lf 828753600967917590) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3539301)) (node (node (lf 12416458901) (lf 837769592691966006) (lf 12416458901) (lf 12416458901)) (node (lf 35738356211759) (lf 1130500274499485732) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407344877742) (lf 8191327237512327004198) (lf 131407344877742) (lf 131407344877742)) (lf 954863185621057590)) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 5682227753418909384712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1711434936395595868) (lf 85766739230748))) (node (node (node (lf 873787397950718084) (lf 954868679756480552) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550791331) (lf 1103473177297993736) (lf 12550791331) (lf 12550791331)) (node (lf 53332287332425) (lf 8781623031379431981064) (lf 53332287332425) (lf 53332287332425)) (lf 3162431)) (node (node (lf 3288473609) (lf 9150638997438796218412) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 1130491477466808342) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155788370116) (lf 7305631313796454940698) (lf 134155788370116) (lf 134155788370116)) (lf 3219847)) (node (node (lf 50031738724379) (lf 8486529194683838267446) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 1103490771497566246) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2007219) (lf 909835988728627270) (lf 2007219) (lf 2007219)) (lf 136348502523976)) (node (node (lf 1318945) (lf 14227783764) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 7231790284410349322248) (lf 48933166948361) (lf 48933166948361)) (lf 3416479) (lf 8412580074508629049372))) (node (node (node (lf 11074117765) (lf 1117009263874179112) (lf 11074117765) (lf 11074117765)) (node (lf 12685025453) (lf 1130525561388253192) (lf 12685025453) (lf 12685025453)) (node (lf 122610245066955) (lf 7969876222341210996748) (lf 122610245066955) (lf 122610245066955)) (lf 3227975)) (node (node (lf 46732801187861) (lf 6443040820) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 1103512760656707606) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108012517094375590) (lf 7969876233336327274528) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 981870489734168604)) (node (node (lf 1286173) (lf 12482953274) (lf 1286173) (lf 1286173)) (node (lf 869298094524989600) (lf 138001461477438) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 958517) (lf 7969903275824812474438) (lf 958517) (lf 958517)) (lf 1026940570868416602)) (node (node (lf 12013838499) (lf 786518) (lf 12013838499) (lf 12013838499)) (node (lf 1810629) (lf 7453178234893030866952) (lf 1810629) (lf 1810629)) (lf 3244303) (lf 1116978477548617756))) (node (node (node (lf 9740061023700435124228) (lf 15435874344) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 138001058463756) (lf 7449600047) (lf 7449600047)) (node (lf 14832853149) (lf 7969741118750436147220) (lf 14832853149) (lf 14832853149)) (lf 3178841)) (node (node (lf 84023517546408279781031942) (lf 1053962166686400564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819341499) (lf 1130534358689366042) (lf 12819341499) (lf 12819341499)) (node (lf 109412288176133265261609034) (lf 7305703377987562766374) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 126450682626059)) (node (node (lf 103914386186381) (lf 8634103152771341254720) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1103492972534120516) (lf 1613893) (lf 1613893)) (lf 136905775325369) (lf 774704900767809564)) (node (node (lf 1026915284114751620) (lf 1117018059967332448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 8191093033839028895752) (lf 14295916691) (lf 14295916691)) (lf 3277083) (lf 136349911810076)))) (node (node (node (node (lf 548899) (lf 954863182198259752) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 1103463281693196296) (lf 26940786663433) (lf 26940786663433)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (lf 3375413)) (node (node (lf 385035) (lf 9150539918246993887276) (lf 385035) (lf 385035)) (node (lf 105564995961004) (lf 134702523645972) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181492323) (lf 7305703369191469744150) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 14564139157) (lf 105565330604086) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405495) (lf 1103489671851704356) (lf 106115691405495) (lf 106115691405495)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931)) (lf 102263641784378)) (node (node (lf 6375858207) (lf 136347495694408) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 828739306377019400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007229) (lf 1026906483658752028))) (node (node (node (lf 2483101701) (lf 116553870278696) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801314) (lf 138001058430984) (lf 128654538801314) (lf 128654538801314)) (node (lf 12691792317210438565960) (lf 828747003226963980) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3350935)) (node (node (lf 1812111379) (lf 1026920777309929524) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 1130500273559961622) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1892455) (lf 891813891624452122) (lf 1892455) (lf 1892455)) (lf 3441021)) (node (node (lf 102814874558611) (lf 136351656640566) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421881) (lf 1130525563401519142) (lf 106115691421881) (lf 106115691421881)) (node (lf 2023603) (lf 972888582535184458) (lf 2023603) (lf 2023603)) (lf 116554675683339)) (node (node (lf 10625612834976808796176) (lf 1053958868151566420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979639883) (lf 8191020976244990836744) (lf 58829979639883) (lf 58829979639883)) (lf 3211529) (lf 85768350007324))) (node (node (node (lf 13221798021) (lf 704552) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 1130484879725854732) (lf 12684992653) (lf 12684992653)) (node (lf 9224371956933029675162) (lf 828747003763834900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162443)) (node (node (lf 14295408787) (lf 589876) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 1130493676758532122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040457) (lf 6494001601647080685604) (lf 6913040457) (lf 6913040457)) (lf 1053928081825431563)) (node (node (lf 18143888187405) (lf 9150611983537613340730) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 138002266783818) (lf 5033746499) (lf 5033746499)) (lf 2023543) (lf 126452897726560)) (node (node (lf 1859747) (lf 15704342614) (lf 1859747) (lf 1859747)) (node (lf 5302214727) (lf 828750301493461000) (lf 5302214727) (lf 5302214727)) (lf 3195157) (lf 119857237147676))) (node (node (node (lf 9195012228) (lf 837764092583641132) (lf 9195012228) (lf 9195012228)) (node (lf 1433767) (lf 1103490769752735756) (lf 1433767) (lf 1433767)) (node (lf 1826911) (lf 999900282278887444) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 819742003734659206) (lf 126450683084852) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325083) (lf 1130500274231050272) (lf 12819325083) (lf 12819325083)) (node (lf 1126030764498763978) (lf 891813892429758502) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1035922481355735084)) (node (node (lf 6936696433977169445004) (lf 136352327729216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295802051) (lf 1130534361507938372) (lf 14295802051) (lf 14295802051)) (lf 1121531563521802424) (lf 85768349745180)) (node (node (lf 30239724216359) (lf 1117021358502264928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (lf 3490077) (lf 1053936877918584872)))) (node (node (node (node (lf 1335429) (lf 1035927976698888232) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1130488177992351752) (lf 3288670245) (lf 3288670245)) (node (lf 103367511432038939215151174) (lf 7305793433487435923464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3506485)) (node (node (lf 1302663) (lf 981879283209945132) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 1103489670777962516) (lf 3557187619) (lf 3557187619)) (node (lf 15369789603) (lf 7969849206241004863510) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 14564139145) (lf 116560447045686) (lf 14564139145) (lf 14564139145)) (node (lf 7084410014100092207262) (lf 1130534359360454692) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 811091) (lf 8191246178216592326704) (lf 811091) (lf 811091)) (lf 954868679756480523)) (node (node (lf 14966595743) (lf 15301640264) (lf 14966595743) (lf 14966595743)) (node (lf 126457193447558) (lf 7969624018563054534664) (lf 126457193447558) (lf 126457193447558)) (lf 3187075) (lf 10469408796))) (node (node (node (lf 4630618117) (lf 136347495497768) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1130511267736879112) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 12013707411) (lf 1026922976333217844) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1130507970141470742) (lf 30239992635415) (lf 30239992635415)) (node (lf 61029808365607) (lf 7305649331493499338784) (lf 61029808365607) (lf 61029808365607)) (lf 3383707)) (node (node (lf 120407194820755) (lf 102260353335354) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 1130507971886301232) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859795) (lf 7969885257028256448574) (lf 1859795) (lf 1859795)) (lf 1117009264881107028)) (node (node (lf 12953329823) (lf 9150611997831264501844) (lf 12953329823) (lf 12953329823)) (node (lf 15772246211) (lf 7231799291609604079624) (lf 15772246211) (lf 15772246211)) (lf 3326217) (lf 1116978477548503068))) (node (node (node (lf 319495) (lf 136347495694376) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 1103469879031496716) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510321755) (lf 7305631310497920057364) (lf 6510321755) (lf 6510321755)) (lf 3375445)) (node (node (lf 14295408773) (lf 1053958868151468084) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 138001058578458) (lf 136902151184567) (lf 136902151184567)) (node (lf 6912811049) (lf 7305703376888051138596) (lf 6912811049) (lf 6912811049)) (lf 100064618266664)) (node (node (lf 10478164982626875817996) (lf 136351925076026) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13624713411) (lf 138004682702958) (lf 13624713411) (lf 13624713411)) (lf 7986798679) (lf 1035953267681312868)) (node (node (lf 55528357437477) (lf 1117012562409160794) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731143) (lf 7453205256490795139080) (lf 7449731143) (lf 7449731143)) (lf 3211543) (lf 10469769244))) (node (node (node (lf 1155085) (lf 1116987273641361452) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1130525561656688652) (lf 16040452263) (lf 16040452263)) (node (lf 12913148743045081579550) (lf 7453376399873705295892) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408225)) (node (node (lf 14563860629) (lf 1035953265466703924) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 1103489671583268896) (lf 12685107373) (lf 12685107373)) (node (lf 1957999) (lf 1071957877524906022) (lf 1957999) (lf 1957999)) (lf 9060483124)) (node (node (lf 8117414155484147122316) (lf 1035944469373550664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295801989) (lf 1103512763877933126) (lf 14295801989) (lf 14295801989)) (lf 1007707) (lf 1116978477548240924)) (node (node (lf 88858040197222780681601030) (lf 126459138850916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726246480931749908) (lf 8781397851398063046664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244321) (lf 102258474123304)))) (node (node (node (node (lf 1597575) (lf 1026922976333217832) (lf 1597575) (lf 1597575)) (node (lf 15772016813) (lf 1130491476527284232) (lf 15772016813) (lf 15772016813)) (node (lf 66526426882133) (lf 7969885227341442498568) (lf 66526426882133) (lf 66526426882133)) (lf 3391803)) (node (node (lf 1140957193) (lf 8634103141776224976940) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1103503964429336596) (lf 12282388643) (lf 12282388643)) (node (lf 7315693637) (lf 7969885235038023893014) (lf 7315693637) (lf 7315693637)) (lf 3424633)) (node (node (lf 972878684649324680) (lf 119858981978166) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864796144030826654) (lf 101166210834470) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2023669) (lf 891820490707484740) (lf 2023669) (lf 2023669)) (lf 9060401224)) (node (node (lf 12819095703) (lf 16643981384) (lf 12819095703) (lf 12819095703)) (node (lf 5973286983) (lf 5682263782215928414216) (lf 5973286983) (lf 5973286983)) (lf 3252619) (lf 7084387479601361141788))) (node (node (node (lf 10000343173) (lf 116554675683368) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1130514566271811592) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961290) (lf 7305658327697637818380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195205)) (node (node (lf 12013756563) (lf 1035933474257109044) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1130514567211335702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805726941383) (lf 7305703374689027883040) (lf 135805726941383) (lf 135805726941383)) (lf 819740903148535836)) (node (node (lf 981871590655615122) (lf 8634031091878768312378) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115288670369) (lf 1130522265537675312) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007157) (lf 7969885260326791331908) (lf 2007157) (lf 2007157)) (lf 126452897726550)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (node (lf 1663173) (lf 8191029983444245594120) (lf 1663173) (lf 1663173)) (lf 3260685) (lf 116558702215196))) (node (node (node (lf 1368199) (lf 1117018059967332392) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1103473177566429196) (lf 4228259887) (lf 4228259887)) (node (lf 6510321693) (lf 7969732111551181389844) (lf 6510321693) (lf 6510321693)) (lf 3539285)) (node (node (lf 10256632915856606773254) (lf 128649974693940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1531963) (lf 1130512368456482842) (lf 1531963) (lf 1531963)) (node (lf 8120770601) (lf 8191246171619522560036) (lf 8120770601) (lf 8120770601)) (lf 119855827861544)) (node (node (lf 88521223397517) (lf 12885606464) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (lf 16712130743) (lf 15436144742)) (node (node (lf 125905692565637) (lf 126458467762266) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (lf 3326231) (lf 125354795368476))) (node (node (node (lf 9887652997286160605194) (lf 8412553061706957799468) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35737416605737) (lf 1130488178797658132) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826974) (lf 7305604289999667413014) (lf 1826974) (lf 1826974)) (lf 3391845)) (node (node (lf 12416376969) (lf 15435874356) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 1103500666699710496) (lf 12684992669) (lf 12684992669)) (node (lf 1648378493358686254) (lf 7969885243834116915238) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 128649974415371)) (node (node (lf 2214846487) (lf 125351037157448) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1103503968992739416) (lf 1630279) (lf 1630279)) (lf 2056379) (lf 8633850931400998748188)) (node (node (lf 819750800901554310) (lf 128658296356966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307415701) (lf 7305703361494888349704) (lf 119311307415701) (lf 119311307415701)) (lf 3260711) (lf 5771788328))))))
set_option maxRecDepth 524288 in
private def p22982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a733cad91b8a2ada732c57b10d5196635686589cc7151c14a82aa9cc30ef45af4e5b8646396c6b649338af615fc72d89329cbf015c72ec57b0afe38540fb4e5b8af618c4181896c8c6315ec4964329865218c430e4e59852a0aa272ac57b0afe395272bc19b0641395611982310042026c6d745a98b52161a729c1911bcd37160cc8dc49c9f15f42bf8e4e9ca315f42bf802b005a29ac54a8e4f816a058c0a145cf8b9e1a9c2d74d6b9ad6285a71cc3d507a238e2726c21516092a0e05a8dd8949f2a0c7268a4f02922952726c14f029629fa541ca831596053452c4e4b8afe0c8416a831c9c5738ac552817d154d3926538802b00cd37b6138857f0af608c411a8237037a37b2723ca71005601ea722c0a701462832721c209041e288a720c69b0b6138fe0a481ae9c7b15f42bd8a3f1b0228ea714c057041e38a271dc57d0af60f4c1eb8e399656360459440e780aa02546fd80e69c6f04445144e2f815602c47174e358afa10542408b2e9c671adc30e4e31814e028c1e18a0c9c5f37645684a718afa15ec6c083c314e138b605480a7143d38ae0bf8185159538a601680669bb715fc29a8529032a376c167832096e32cac25e8b709c4f1a9c2dd4dbd9b7a0a0a712c57d0af62b4457084bd1b022b7a6acc51d0b0e356434a4e23808e021a710c17d0296025403d8e1f8b861a942dc4e1d814608e41414e1b807a021a2d2c58b0b1200f401f81768b2f0f4c1eb8b70800f17ec30085970b4a16b432580068c8f171c04a459f812a170c2e385970b3e16b43238007800e01aa70cc69b0c8d385e02b8059165138560de82349c270d3c20a838e9c2315f42404e0f84e2008411a4e0d84e208d2705cde715dd38262be857b07a60f5c703cb3d1b022cea702cd8116e9380e6f281e89c032b7c6c08ae09bff019c00180de808301046b346078b761a9c30345a18b4202526fec69b0bb137ee2ec869b0b8d16862d085c89bf309d402f809c850b02542e582850c1b16943064007800e0e226fbc6a50ba9166e02a859a9beb015401780a51be7019c6ddc0951b7616b26f8c27500be0b0c0ff4deb84ea37aa2f3c68f0bcd37ae2bf857b1bd529e62bf857b14f209d46f5c1cb04692d5e19181ae94f337ac58b8a7916662d5c1058a4b1bdf016c6e1c03d00dd2d5e6f58b17166606fc02b81e9046e15fc5ab8089012205ec6e18b0306722d0c1388321063a373615883231b9936d618e83351b6a02725abc1e914f22d5c1248b428b4316842ed80de96af37ac58b8b33037e07a411b857f0af609c411a80211bb22b9c0398def1bda02a45818ddb16ad37be2bf82710af608d400e8db7013a068c5c14ded84ba015c2bf80951b7e171c191859f063217f415881f69bd729e412681e89ba337442fd4de9830a037a6f3c15f1bbd37361408d7f03ed178e35385e294f329e40f48de506722c0c0508dc304da01c411b857f0afa15ec1228235162e008401280351bb22b9c0a580790b72165c2f08dcd063a068c0cf83bd17062b245be80b1087604aa6e6c1e91b9a37962c5857f0af609641388de09bc709646f0c1c50469190e3528642867306542bf826d06720c726efc57f0afa05026eec32104da0d1a6dac5350a52017402f82cf1b69376e2bf8195066e0c722cdc0b1012a170c2e285c70b2e166c2cf85f30bc617640d8812b08e203826ecc19b1b5d375e2ed868f0bfd375606f80671ba717546e8c6a50b59373e35385ce9b9b0cd45ab41e98afe15ec0f44dcb8b4a18026e4c1111495371e30080950b4a172a6e2c57f0afa37020f4c2710461078e0f1801703d1370e0bd857f0afa05f40bf8ac915ce370605d81449b7f0a046dec0950c0a36ee35285c29b7301140434db78afa15ec1ea83d116f236045be4db58afe025c04c83209b67070c0ff4db18086359a354c6a90b0d36be2bf857d02890c6e0d1848086330c6c04d83188b5709e428345a785c6187430f85ab0b4e183c30d82a9041a0afa6cccd990c39184635686109b5b155c1c284169b57152416c856c9b53068c23f4da78abe152416b856c9b3b367424345698a9215a2318c5ab0c61369623585929b430be46d04da385f215246d0c57f1ab5367e23385929b3b196435686769b3703540b94d998d6e183a6bbc2ab0c27161c6bb86128acb15042b24d9788ca164a32dc6a10cb5188e337867d0c45365632b866b8d6e19aa330c4170cae1adc3304d938afe0bcc151822e9b231a843094d8f851602726aec5310a4635726c6c2fd0b25362e138822c9b1309bc11744a78a96129a6c3c545083a0f741f94d8585e60714138822e9b070714125822c9b030d741de4d7f8bf61a9430246278d4a189a6bec2fb0b2535ee3248d798d1e176a6bbc6a10d5d07260e381c90a7935d603083909ae702e41f64c4d98fa31342078c7a8adf15742b74d71812e06ea2b8c5490ae135be04d81ba9adb15ec2bf89549ad728fc21d8a469ad301841aa83929acf016c0374d51832e11f22d4c6af0b52184c35585a70d3a35426b2c5330a4a358e2368d6185fe164a6afc5330a4a357617e8d5b88da164a6acc6b70d51355e13982308cff1ab433f4d558a8215542b243e787ca0f9c0134d538a8235462b285110551353e2bc829906060b82103c1cb04de081a21fc4570aee11c41f0843e9223353c488842d1231353e21184251225) (ReplayFast.packedGroup 6 0x5ec04d80530af6082c0df800d1bfe099433a8ae70c0207ea2ffc17b1ce6393c05280531d1a175435285ad0bfe298c729802b0416019a739c0a5041e097400645ff80a605ec74685db0d1e17fc2ea86a50b5a029404d857b042600340338265000a00bc73981fb83f612bc2834ead813615ec2bf8e149d2f052c03c4e739d2a2c5a729c09b160d2a2e1918a8b0b1616240d3808f02ea393e029817b1c9e3a342ea86a50b5a394c105820f01362c1c04d8e9e9ca702940bd809b00a60034033825d005e3a7c5834e4f814a023c0bd809b1c9e003412e8e9f15a5393e047809b041e082c7398ad29517162c2c481a7011e05d40a380a501ba05ec0298ad100e602c474685db0bb21a3c34d85c90bca04a40958a8b07862caa545c07302f614d4294843b165e068c1698b231cb60c141d78094811f05ec04d857d0a6a14a42bd857f1b8a066c0ce8191011e3acc75f8e6505a6394c5918b2f15da3aec72a8235046e00840128143077a051c595807515160c947578b191d5a3a7c3478a610b7e01e2545cebb1ca606bc73c85f91d2e1a3c54585bf1c9e01e45304ec18a122d8a75fc08f033a3afc7328b2e9d7f023c0c8819b02f6026c029857d0af615fc7328e5316462bb471c8ebb1caa08d411b8021004a07140a183bd160a051c59580751d7e1a9c2dd807914c23a7c58c832504be08546df4ebf8b8a17d404a8307035d3af62848b189d7700ac0168a611c9e2a2a75cc05300620ea40344e398afa15ec71c4eb78a122c0a75ac325050d3ace0478dc51cca2ab2758ce9515553976107820b160d375604d8e5c801b014c6ff86750c0207dc00680051ba937fe02985b50bba37fa0f5c3d91b6d023e109808f1b8a066c29a852903d60b4c40c4eaf8afa247a57dcafd1b022bea756c5f90bb605ec029857d0afe037c07280ab08e2050c0a381b094f73a54575408f94f6084c0474a7b8322066c6e280530b162a9c55b80a504c629ec1a28b57041e0c9438d8dc503222a9c0cd8ab7064a06745628ea702f63aae04a85c30d4a18141434b358a122b2253dcdc5166a294c015819d158a3a9c0cd8ab704c6064455380a502f6014c04d8eab012a170c35285f30b7215f42bf8a7b0286051c0d78079064608dc1474a7b9b8a064455380b514f6053c03d4b359b8a06745628ea703362adc1318191154e02940bd805301363aac04a85c30d4a17cc2d68e4f14f600b4033820b15562cd47114eab80e23aa674f8a529d4f15f42bd83d107aa2afc6c08abc811f06440cd809b00a615f42bd857f0572394457a80a500ce16b42d786a50d4e170c2ea85bb1d4e023c12e8b371caa3a7c11a823714d6008403c814702853a9e0cd819115ea02940ce8b6102f6014c2be857b1d4e2a5405680e1082a2d746c08b5f00ea0f4404a4ea78336064457a80a5033a2d840bd80530afa15fc72780b514d6050c0388147012a0f441ea8e4716bd2d5e59b82b9155d2cd60a381911b8a05ec5558aa716ae2cd26f0c57f04da395a583c57b0afe378458342c5858a39c274ac1c51d293a961de8b3c9d4707140f2464d8c5e1932750c25b1d3f15ec2bf82490461387e70f80949d3b011c1268e9b838a078274cc5c50129394e052809f15da394c5304e97815e02b45688dc515593a562bd857f048a08ca749c147035d37c60e18df09d23014c04f807900d23a3e72085bc9d1b02c406f4e8b88ae0f8423884409d1311c44f44e878afe066c136831c9d0b36bc05a81789d0709fc1964e818b1616242be857f002a012c0238143028a06440bc4e7f846e395273ec2591cf709a411a4e658af615fc6d9461d9cca15ec2bf89551206151c14a861d04320aa230ec5730af615fc4aa8903052a183c35b861d05c9187e356861e9cf3014c052817f035e037c6fe85f69cef016c01f806e9ceb01841aa83909ce72b3c737c253051d388e1298e229cd70ce45694db3839609bc11a46318af615f44f089f108f236cc2388ae48b4f39942d386310b16396c4998301034e0d0c2bd82db1cde137c4ce4d6d84d607fa496c5870d3a1ab435546318b4e39d472d8933060239942c5857b0c6224b41a28acb1b8a2a9c15c8aed1ada2bac48181d5051a22a2496c92d0b4e39d47358a7f1b8a06446d78a7b00420ae4545826f03fd39ae2d38e5b126615f42bf8e6b0b4e24b472d893315ae1624290857b0a6606e43f281151206100c06389bc9703005401e8179028524b62d3857d0afe24b405a81431b5e05740ce8b809b6715ec4e74b818b16396c4998301068615f42bd80d505b6043c4f089bd1406273c4f8841f08e22e02496c5a71cb624cc180858b125a0d040838344925b169c1808e5b126639cc50b8db3154a24b473ac57b0ec524b62bd892d0b4e399415c8ad11ada08645674e738b16041408583429b67162c07a80f1068535b61358db28b4f169c6b64b358b16162404d8191166a0a3a738c57f066a0c622d3c57b0b4e24b259ac25302f119b6356866c8b4f0a6473285730af62cd450185410aaa169c4814b35853215ec48185470af639c44b68e650ae615fc171861d0d6e183c16d8b4715ae066c190827504da240c5908b3504120aa2738ce650a4214c42b9857b0afe0c8c18c8a070c620a64171861d0d6e183c48182a903a2076425489fa9cdf15ec5014e6d89ee142a735c1911cd306e40a0469f8d42)) (q (ReplayFast.packedGroup 6 0x27c7548aae856f025c25784bd072e2af213ec001011e2a940fd8ac50af615fc04d8235155a0714555820b1d4e3ab4039817b00a6141c25782b7057a097413e42bd9b8e07e215bc0a704fb142455741fb8002068455681fb041e082c7588aae83f700040d08aad03462adc0cb8aa70a6a14a416981fb064a396c0d98aaf166a3ab40478aa500e6098c052817b00a609f430086750b9616d404a83af07ae392455f427d84c615fc0fb8303104907ee00081a1155a3ab40478aa500e6068c55b8263032e2a9c05285350a520b4c0bd809b00a615f42bd81fb03f212bc15b8507155e2b2425e8abd1b022afc1e980950b861a942dc827c856f3ab40478aa500e62a9c0528ab702f6014c2c5827b068a24cc1938ac909f20e420fdc053000206840d18ab7011e2a945568197154e02940fd82630bf61a9430282b7050e2d5a15bc0010c0219d42e0827d811e06845528073032e2a9c052809b0af615fc1188e9f046e393c52941fb80e6098c0bd809b0afa15ec2bf8dd50c0217ec33a86a50b96181404a82350462009411b83bd05022afc55783d31669069674f8a5881bb05ec15e40018002069415b827d0572037429a852906020b4c0fd826302f6026c72f82bd8bfa1a6c314830c83f7082c10781fb0416083c15c809b160e0af419f890e857b3a54586427d834a084c047827d15b2000457a81a501ba026c15e85b1056e17545a383530bfe2d8c2bd809b0a0e15f429885290b46131a2ffc08f15b201cc75680dd02f6026c029826507b20e445ab85ff03f2180433a85cb012a027c74f8a6a8bff15f42bd84bd16ba168e6c08b5f087620a21c8c26500a6029c7554353811e2b640398ead02f6026c029857b0afe0cfc5ab80a704ba0c9c5b183d9169a36fa193c25d013615ec28384af03f235fc143427d8136037400082bd0b620adc0d2808f1bb62b2c13e85ff064e09745778351851a07a2193c08f159601cc0bd809b00a615ec2bf8af3066a2bbc05383271606141c25782870c121a6c2fe8e1503f10c9e57783d91bd90ade00080dd011e026c1c882bd056e2b646ed8aca857b065c0d18af4856f0694109809b01ba00041c885b1064606942ff85d5056e09741328ec116ad0ade2ea82bd056e3ab4058805306a207e430086750c960d4c5af83d1064d0d4e2be857b1b020ef45ae8349082a0f541c743518136025c2bd84af0a0e2d8c25e839516b90c9e503807302f6014c2b985cb0b4602540538a8b064e0044319835106a6182e35686970a391756756817b00a6182c2ea81f68c1709741328ec1166d17fe0d2800101ba026c2bf8ddb06320ac42ff825d04ca3adc57745ff80a605ec6ea85d58c0219d42ee8e8c8b632d846ed8b008723069406e85350a520c0415c82d30426206213ec20f041607ee53d8aee83df2b940cb8aca834b000406e808f013615f429a85290af615fc5688aed1bb6065c1698b23165e06940d9843b165607b61de8025046906ce2be857f1d5e0c0c4a441a580022bb40cb8b2f1c72026c06e8ddb1646023c568807302f6014c2be857b0afe08d41188025046e0ef4595843b00060a3458c80a704be0a12001c57d12c1000613e81a50002000c0d982b11ce22c820d9c00304fa06940008e2f011e2b4404d8e7902963a7c5304003834a068c13e8001165e38bc052817b00a62c6410d800300ce3ae40158b2507922982001c5ad0b621a9434d85d50bee03842ff81b28003068c052808f02f6014c2be857b03f60e445ad8a7f0bee17e434d868f0b3a16c42ec85c90c160004033820f03de07b45698b4100e602c404a801107a20d247524001814a05ec0298001000600ac0708a8d041e07bc5a08095082a0f445388b3c951b026c58380a5154129fe1c880a500a629fc2ea86a50b5a18141098067005600c45468aa184ba0a1a546ca6307922ce253fc17b014a06bc0d9857f03f60ac418c858b034e0e441a381a3011e29fc1078ad3168205242418a8d021e2cfa53fc17b014a06bc0d9857f03f60ac418c858b034e0e441a381a3011e014c53f80b102962a8407086090bfe1a6c53b85b100ce00c41e48b6a94ff2b9424185ff15c60384056810f14fd2d6e2bf8391014a023c0bd809b00a615ec1058dff0b5a16c4352869b0baa17dc30481b3035e2a84569825d05022d3611b82309543051c0d1817b016205240a580e10bfe2d0453b8aa104ba0a0411b8db88bff15f42388852872307ec15881a3014a023c0bd809700a639c456b8b5500e602c474a8b0d005e06fc6ff85ad0d4a16542ea801101c20d2420a8391169907ee047817b1ce607ec0bd8e73014a014c0588e8d1cf217540a3814b0d4a17fc2d68dff1ca60cd45ad4dff80a6082c017806696b7299c7118b0c960b0a341a2427d8afe0c8c13e82b106320692545c02b006229ac1e48b5a834b023c0d380dd034a15f423c427d8646029406e808f02f6026c0298a8b0bfe2b440398e8d0baa176c352868f0b7216b42e48dff012a09f4582802f00ce085458c828f1d4208dc74b8a6084fb0294029827d00ce00a40158a611d670934043427d811e2b440398323014a026c13e8b191c460a3c53082371c9f00ac74b4dff813615f429a85310a5215ec71d8e3916662cbc28381a305a62c8c7578e5b075e2cac6c084c68bff023c0bd8e730bfe07ee56981fb1d2a2b3a0fdc0a5011e) (q (ReplayFast.packedGroup 6 0x14a4298837f09961754039805306a602542e4868f0ce615f4143827d08ee2cba143c07f0b461754039805306a602542e3869b0bfa170c35286050d2e15ec2bf820f1b7a0a1c11b81b304660ac40de81f68bab061c0be85d514b91a5e00086970c1309c430446978e9601cc0298b37030e168c5a18267012a172c33a86910d2e2cec0308b371686099c53dc4ff095e0e5234bc74b0b4601fc732869694e715f42bd8e0694e338445a0469786fe14a429884cb0afa2c6434b8b4294c72d0420a8aae94bb061c0c48b6094b312045b04a5380c2281a504c14b05691d2e03f80010e9511de23b89df070a261a328c6a70ca11d2e2be874b140f09a404e494980a602542e186a50b5a01ac00282bc8d2f12f44ef4601856e09e4000857f063a15f42c58d511c960d1a2fdc0951bf603822eac57d1aa22bd225dc26d0ba912de2be857b077901fe13e807e801b0ae400642b384be098c58c428184e6182213ec57d0002120203fc5a300fe2e0c2bd857d056636045ba83d700e639945978265097a12dc1408b61030e09f225bc07f096d09f67328b2f0bf615ec2be8d8116ea12ec13e820f168117ee2bd857d1b022dd41ce83bf16d512ee00082690ba90ace03f82b3096f029c04f8b4114ee0e4e1348e9e8567168c03f8b8316f60f4c1598b61050301cc00080530af615fc732827103d22cbc11a8321063a08dc13281bd038a0ac41918b15041607dc30085fb0cea1a942e58605012a0a040be8b4106722c02159ce6500fe2cbc2d18b8307a601cc0c3805304ce025421c843d07262d041078267012a171c34d85fd141215cc2bd857f1b7a08dc11981bd038a0af40fb8b15097612dc159823b1ab10e4e2e186a50b7201fc039857b0afe09a474f823114ee08dc38d42b794f22d8a03fce65072615f42bd82b7077a009412d857f04d208cc03f83c30c5101fe11b85a30af615f41c98d81077a0d5c0f5818900e6014c2bf80950b861a942d68949078601fc4a68471128d01fe0398053012a170c35285b9024e01fc7238a61097a1a5a4a4c05316662de45a18b6f041e00c41ce806a856f15ec2be82b707251c6e015807c8727168c0f5807303120e4c12d8053087609a459e80a71cca2df404c8697095e0e545b84697812a172c33a869109fd0e4e2d1843b16fa07ac0c480730726029c04f8b3d1d3e29ca1c9c0530af615fc73282351656007401281bd038a0994588820b057a12bc1c98b708c53029c04f8a628bab15f42bd85d48c1315ec2bf85ff846a007404e45d5877a007c04e45a38af615fc2d1801d013208d22d8c2790139168e000859f84e602722cbc57f0af609cc11a80250afa0ef21c8c05301c10aee18181ae856b15f421d87ce80033994000427d80a6167a0fdc2bb056a35620d2c59716f20f3c5be408f8b860252000c08f02f6014c0fd827d033e064c1c8800115a22bb45918b2f1c7201cc05280950b861a9430281a51632086c75a41a58a120692000c09b0af6069413e819303f6014c2bf80010b622c0405282130a12168c5a045b18722026c2bd81a50a0e12bc13e8193011e05ec029857d0afe084c2d88acb014a175411a8025037a0ef415e807515c117562be857b07a20f5470045b184260e4404d857b034a141c257827d032605ec029857d00e616c475685d5057a0f441ea8afa8bab029c2848aee8b6301cc10980010722026c2bd81a50a0e12bc0bd80530afa14c4294857f014a131c6c08e15057a07e41e885fb0d4a14243028eb51679168e1928e15064d00061c8809b0af6069428384af04fa064c0cf81fb000205ec0298e6715ea3ab45b08073014a168c10982bc8b4715f42bd83d107aa2d7c6c08b5c8723069413e819f0722098c12e8509166d0e460d2827d033e2c8c12f8ebc834b09f40cf81a506a70d4c132826716450d4e599826316c506960d281fb011e05ec04d80530af615fc1a98b3315ce2e0c6db8073012a170c35285ad046a07146ff8b1686a706940fd835307222cba27cce0516f50e460478ae500e605ec04d809700a615f42bd857f046a00940de81c5077a2c545bd820b07a60af425784bd07262dd21a9c1a504fa064c0cf858b0afa13e41a285a306a60e445768b23165616c458c45c1864a25821c8c09b1d5a39741c845b1864a10ec4b0439187b205ec0298073012a171c34d85fd0b16067c0c98345057a07dc25e82b10b8216c41c88afd087606ca2e0c4af0136025c2bd857f16ba08d401283968b630e4419285b103650e4603983d90afa25841c885b188762cf22d1c58b04fa067c0c9834507b2023c0bd8ad115b22b2c569820f064a1c6c1c844f987b2069404784f915a2023c0bd809b012e014c2bd857f046a3a7c74a8025037a2954567807104160af425784bd07262b7a27cc3d9034a09f40c9817b00a601cc04a85c30d4a16b427c8aed1bfe29ea27cc3d9034a05ec0298073012a0d4c2e186a50b5a16e413e8193011e026c2bd857f09f2168c21d82311d3e08dc7278a728b47069413e8193011e026c2c585890afa3a7c74a81750f9e052c6ff8a5c89f3162c2c4857d165610ec74f817514c2052c3e74353813615f42bd82b78afe07b20d2c27d0326026c05280a7013e0694577427d83f60004047817b0136014c2bd857f154a2ab456280731d5a3a9c11a8025038a2aac105827d1592099415b82bd014e) (ReplayFast.packedGroup 6 0x2ab40fd890e8b47015c142435396662c5c02b82091b7d0c0629a852905a615fc58c8b571216000c09380850f390ad615c890e8503162c032834500020a041a98a2a81cf162c032834501ba0acc2be82b516562cf457e8057064a02a407382cb95fa061c039857d0afe07ac04a8961126a170c09386a50be606ba15ac0650b463844140c58b00ca0d141408def000215f450f8d6b0b810a062c583450b1205d418082810b1616240ba8301160210ec15a81ef0216293a140c32505960a0453b43018002287c1808a468b47162c1a2800114560b2c53843278b1615ec2bf8de304610b2e29a852905950a060a587aa81bb037414041b38b4628fa06ec58b00ca15ec139857f046208d40e28259064e06f400e82b30a6a14a40c9850705a612bc2e98dc3032e064c0008a291ad6390c50a8057036607e415c80dc864f01942bd82730afe08d40e281bd003a005c14085d300de00045148a1f1c5a390c02b8325064d174e00e8017000201bc51545a382222d3a240c11116a90d4e29a852916820b2e21d81ef000603fc16941ef8b1614d429482cb0682000a032c0010a6a14a42bd857f00ca026c0bd835315b22b8450b8ad100ea015c131850915ce3a541c9823107a62b3c52a8237006a00a405081ef1596064c08982d3154a2b8c15c840d12390d4e032809b000215ec2bf8353090228ca1a9c065013600042bd857f06a628fc240c2b704690d4e284835300ca026c2bd857f0902065c74a8393046a0adc03980011452292c50f8a23141a015c1e9803509f3028471044818a6a14a424082d300ca026c2bd857f046a0adc25dc0010afa28a450a8d6b0572247a240c065013615ec2bf81930342120425d8017046912ee04b806e890300042c58589148e287c1c981750603282450642b7803a005c03740658afe15ec13485fe8053387c03e4001856e00a4032800109f10ade014861d00cb00a4000857d0af615fc180806481231a3c2e940658ce60adc04480910052019400080530af615fc5688ad3041e07a41388235046e0c7419081bd1b990ade15b84bb09021a5c00082b7005212ec3008480897700a400085a3097618a2240c2b7000215f42bd857f09020adc339857b0afa360401480650a6214a45688adf15a6083c2cb8a7909960f5c25e86e71bd90ade01482b7000237e234bc001005213e613a84f88c3b0004300c57f04ea0c84161806515ad0ade01485350a520adc2d18dc50c5217f67438de1066a0b3a2d1c0a7014a00a40328e6b15950ade01480010afa15ec2bf82b70603383c0a242b78ce600a4180806515a62b8456882b707a20f4c3008ae4856f083c0328ae100ea37b4014c065000215f42bd857f00522b640a280231cc200a415b8e6516450ade03a80650052399c56c857d0afe00040a280b5152a377c0a386970c52394459b8e290b5e1a9c2dd82b702fe2bd46f3807b14d50ade34b8029166e019456c857d0afe00040a280b5152a18a471485ad0d4a170c12e807500a602541e88a58805339942be8065000220a434b82b30af615f40148d81075a019415b8a7315be2ca40538dc514f50ade34b80290af615f4000857f056e12060a2847780460ef215bc2b30b2e0eb4032805315ce2b4c5688e2507ae029c10784b706ae2b741ce8949000e002c0fc40299cca00a2073c48116f500a603280010afa20a434b85a301ce0d4c01486291b8a0adc53f8a72856f168c1a9869701ce00a4032861d0bfa11dc1e883d3075e0ada2fece55046e01d42be857f000205140558ddf028e18a46e28053012a170c2e386a50d3616e42d685d90bfa1d0475d807914c2019c1268e4c8e8301d453145fd80a62abc2fe8b18805301940008ae715a62b8456f8ad100ea0f4c52980a700a602542e186a50b5a181410780a70af615fc014802104660dfe11b82828053018403280531bfe019c567802900620714013835515b9039e73280e6834b0c940d740e794ba15f400084810b460d4c34b8a8b1b8a18a42be857f00020514055837f034a014c3a080950b8e1a6c2ec874b0b461a5c1a98a8b1b8a1d042be857f00020514055862906fe06940738e5514c708dc53147418a520dfc29884cb00ea2df455f8b7b16e210543a04a63841e014c6de40e7967a2d5c5578a6300ea039a545c37f0a5214c4265806515ce2b4425e806515a6083c4334a7b94f62af253fcb2b157e29ee107800c94bb01940008a538afa20a6240827c8c53000405280a71c1618a23a5caad1c6a038234bce650ce719cc000869700ca00045298ade8ce7142400086730d2f09a427c46738a5214c41bf84cb00ca00045738ad1097a09a43af809c89f315f42bf84f88c130ae42d045fd8572037a27cc145057b006c04e42878c8616b213ec18b031e2b146e28ae480ff03ec169406580fe15f4429827d00fe15f4032898684fb01fc3a5828704fa168c53c8deb08ee0af471d40038366000a13ec2870e9601fc2d181eb08ee0adc1eb83d304fa13e22e5c325000513e62be857b09f10ade2c5857d056e2e0c7328d5116660d14581820f064a20a223bce0916850a1e00086091cca0a1c2ea807300a6168c1a980950b9619d4348847716662ca40308a7a88ef1a5c03f82bd8afa083c42942878b460d4c2ea869700e6014c2bd857f050e2c8c15b820f097a0af40de8233046e36f2143c07f0b46)))) (q (q (ReplayFast.packedGroup 6 0x18ec0344683852a0b82340cd9905c119f601281e48cf7095c2c946758a92164a339c0e11bee1732337c3f1019519a600e81e08ccb11a42c9466382d2021a32ec279063d174e2e9851c8cab0f2c2c9464f816205f42de85b90b7e37f403785bb01be04a40d782b105be0c8c18b463f86aa0df231dc0cb083a038231cc5870be60caa1adc35b06b214f2318c0671ba614d2317c5af1c4e01ea316c46d05a305a42c942c9859214bc16844ff87b213fa2cdc1890b3500a60388028800f0164003462b82fe37d2314c3d11c2518960388e908c3b15fc6c2428582fe0a1230cc06101390e460bf83908c0b01c438d4001800235aa301c04b03c101ae029806a80cf014c033406d80a601b2034c05300d113ae2ba84ea89d315d427444e78aea139a252c543094904a6039812883ef015c0fb407d80e201f2040c071010104ae039812a871701641c5438980b20e2203cc07100f10ece03a83b2870f01641c3438f80b20e3a1c6c059071907e602b81f881c3015407040e380aa038a072c05501c9037e02a80de876301d41d8407b80e201ea156c54705590aae2a382aa855f151c15743f98a8a0fe21fbc54507ed0fd62a283f48553151c15442e18af20b82221c577088511062bb844085cb15e417242e38af20b8a1f9c54507e5180635086628bff1a84340459d8d5a1672008c69b0021174634d85d0811f1a94047456b8d4a15aa2fec6a50d1917e6352864e8be718ec31c45f18c7618922f7c63b0c31178631d85f08bb719f433d45d98cfa19ba2e9c67d0cc9172e33e865c8b9319f42f745c78d261a2a2e2c6930d0515be35b856e8b8719d434845c18d1e19a22ddc68f0bf115b6353856c8b4f1a9c31f45878d6a161a2d1c6b30b0d167635585868b331ac42c345958d5e161a28ec6990a3915be34a851c80231674008456d8b3200422b5c595002114d605880551bd10ace0be82b28a43017c6b644ef8a8e3962272c5771d1512ee2a4856e8953152c25441ff80be07fa101c05f0405080602f8200840b017c10242f38afe0bca201c54d0805113e2be844e88a315f422844538afa114a226c57d089903be02e80ee895b152c25644ab8a9612aa204c54d081110162a684048803153420044078a9a101a240c57b09dd10f62a4856a872b01841ca4065875a019221cc0011c790ebe2ae8568872f0d746ba420780be081a1c9c001148d0d4e0008a4286a3000451f4339800228ea19ac001146d0c960008a2a861b0004514430180022852165c00114210b160008a0c856f000450b42b5800228ca159c073015e0524094427d8c2a07be349860282e3029c714416f82e216440b741e9830e015c15c8e8c836701841cb40fb832e11fa04ac6750c59019600185350a5201946e285fc80cb000c2bf806506a20c62032c00304da14d4294857f00ca0b3c0cf8db480ff18bc32a406580060ce413680750afe0cd4162831d1c56068c0328e95072607a41408237002e359c0008a17143e35ac5118a0d016200d40a580a100f204ac2dc806f8d4a1782032c00100060b1450a82b70501000e15a8b4f00060ad45a340039cca019409285350a52371415a82cd0b4e01bc2c5834100060ebc0d981ef0afa15fc0c881450156379c03a852100fe03ec1598d51022609f42b68ab301be176c34785c9012a0b2c0518a6685972d0459f840d1222246a15ac06f00ca00040d98111147e28cc0f7c0750322377c0ae81471bce3714000857d145628547228a0d1422097c02a818b006639fc03c85bb0d4e171404a83d11aa2291a0d9ce6500ca00040f7806500020ad40d98a3e856b01940378dc50a6a14a4169858b068a06cc00181250b4e0ebc03a82b31b8a01fc000857d0afe28a45158e2d142a287c15c818b064a02542e185c70d4a1a6c2f985d9050a284405a8e9302850a1605680de80df3994032857d0afe01bc0c8814500420a062bd857f1cf503ee07d8ab283f70004517406f80ca01bc00081ef836628ca037c06500de06ce6b3803f0b1616242be857f170103ee15c8b2080ff015402b8aac80df00045148a3f143e015c13180750302142452583d31caa3a541c9823714462834050803500510196732806500de2b5c0008111142d01960378ad100ae2b8403a806515b20acc569858b068a2b2c0c080a901f62b9c1e980950b861a94302807e81f72b64568863101f60ebc2e540fb80ea02a40c08057064a15ec2bf8285046e355a03fceb50002285c1048041159d01be03f8065000228cc02d858b0af615fc020806f002e00f412c823281cf09cc283407f8afa039c6a8807e81bb10f421c8d5880ff039c03f8001036501fe06e80e700ca000403f8481148d01fe29a8529087607bc03f800281bb039c03280010b160d0406e8111147d0376032858b0682039c06e80011c6e07ec140832300ae03ec08880011ad615f44298e9d1c8503ee1e982810566061c03981111c8a02542e4868f0c560c3415880fb09750a060008111145507ee0008dc881cf037403282b30b1614d4294834501ce07ec5958b3d15fa015c19280a905962dec0d082d3056a2afa0fdc0e70136162c032834501ba14d4294857b0afe0a040d082d304620c9c12681fb15da2bbc5538aeb0572082440c41fb846e14d429482d3000610e421e82b3030e01cc2b98301064a02a449983af06a6139427185a3140a) (ReplayFast.packedGroup 6 0x1841d183ab0daa043c0838cca8dab043c05283a90756018402f8cff1a7e084c1e48c490056019c2d78e2700f618140a3801b0026036c11b8061002600741ba81e70daa33725abc3a309912d56028817f1be5132604b806108fe31ea262c4c90a5613125a1c06116862d3e1d18c6c96872d0c0848061168d2d3618f8b2a968f0eac1d18d289687017402d8121063e01845a0c43507fe2cfe1d483a31a3d2cf6030805f042633ba0b2c01b0026059406d4b3b87fe10d2035c14f00d52ce659c8ca7029a30da59cc14f029230c259bc593028e05a403d8c48966b11942204b3387721202597c255051d2cae21684210e8511ee1f1847a962f0c7c21a4657869e0ec2220c097003604fc58b8144860b0f7c1f986570cd638cc2208149056606bc18282e0965311f41c94b258d3a1844154468d8d1a2e240a68bc08d1b053c0a48b8680d701ec007c68d01950016007800500d51d6617d828d068d1d562af82d708791c7e1ee83f28e0b018402f805b17e2334c10a8ce68db31b64390841d0e791b6620d84270e3d0c7e391831e8c03018402d8c27097a307a20bc2fd0e150c7e59282db082e180402f8d0700ba328c3a28755164a026404b82d904261b5c15c831f1a79180620b87450eaa2c94030805f00ba1d646458ca107420b6436c8705075e18023b1c5a706d91d6659282db00be01843a2840f1a02105c3aa8b250132025c16c87590dae0ae418f8d388eb3017c03082131a011d56030805d00b630945df840f18411c8e04b847e8e1715f46cb46db8db634042588d088db712d42598d4c882f10642198b250ace0b6436d870b082e1d142ad806100be1b74263848b09321d5439c87010eb21d8c2a2845d07ba0a4c3914b25812e11fc592843d0aba1d1439483850ebd2c960308d2a94c70bfc04282588e4b0bfc531472389e215d46ac471d979608445e647098426086c65c46f39746084c63046e195ae398a33cc20f04163352300c1f10e49105e37087250e9e1ccc39f870908ba0f742ad84850cee19e432c860107e60e6c20b46e18dc2135c38f46e189ae1c8438e845d090a0f7433b86790c22196430083f31b5a0d9c38286f305260aa40e881d9095a1c8a36ec06100be174a36dc06100be1b8436e86d90db611741ee84850cee19e432c86011b0e36b41b586e50dc6174e24884c683f3155c2e98dac801709740054007800e07e2591c2f705e5194e1a58399070d170e00c801f004a0f9c20244fd876613f42e186529633021c58bc2f91ab5139e2cc85c709cd1b5636a86e303aa1be236ac1db03ae1b5256ec57f05ea164a287c50f0a222b7258ac19514ed29662498a5909012c461dc83cc848713d40eb827f0485184e2a38612961b2fac676839d19dd2c1e2ca8d9105512c0e2a0842d08be246a580c559091e356257ec55d08792bee0ed82ac95eb14742e583f295e714042854aef98aa313c0a58c2895db0a4c155415982b2161a575c1d50c27184c2774ae58a96164a571c3df07e92b761fa8ad985562b5e2f7865e8c43171c3104a05940a13a2559c57915652b4e14a8d76959f00ac0348e8f0c092b2e0dc83429447288c2ca4ac9948e0fca562c14d18712afe13781cb04012af61d48219094620ca55bceb91ba6037a11fc5470c22167411f82ae956713cc3548e3305c12abe0e681cf0a79121e21f842308e219b433b84868ad7015c0df856a955b0cfc147438d897a0e32555c07507a2023a553c0a301522e22552c19b05de04f2550c19501392a561348245038a08b2252c48d09492a3621d83b095170614058812894ff09b418b4a7b8bb6168a53cc09f005606ec0a3807a8cdf00ec3374a7784e202722e7c3a707e201a42e780ca8bf701542fd4a73809e009a24dc49b14e3158429e4a6b833202ec0774a6785de362a31acd910c69298e236808502f10c86136832094c30f7420d83f494bb0f8c2004a5984e6360a1aec35d036505662f0815894ab15246b04a538a62164a527c5690a5612a2525c65f052617bc1544a478b96168a521c46307c6100a51fc3e3080d28f62bd859294770dd42034a378b32171c2754a3386ea12aa515c467145528be33b8484945704cc2274a29892e009a511c65b07e9287e138831c82af117c0ab4a1788520fd40628179034e122250ac2890139284617b8592921f11644874a0d88321592504c0c702b128162e3859892c338cc2f54949821e05ca49ac493095124ce35482e5852a38cc172492d852a0b9248fc1c5045d246e496856482af01cc03881ad02ad244624684ea921f0f7c221464b84e20bbc72b400b80ae192c70c8dcb0c8e002c0fc490b80ea0f4c0474829802a07823d5c46508a50e2610d834f074601ae1c4828700d51d2e0cb809c8e8300cc02a80a100f20a146fb85b880f3053c03c471b8a960792373c49909011ade35b8d15074e344235bc39d0742344a35ac199017604f20e4c53d0392009c24a81e68d67062c15c80de8d6302d40c8815d02791abe51e859286c310dc23d41f786c20d7c29e41e9857207a46eb81f68d5b179c2df807a8d5711c40d846a7837e37fc6e881f68d4b01740cf809c8d430cec2c9469b8926129a34cc2550b251a5e189809c8d2b09b40d1809c8b63068c2d84693833e01742d84691836201ec71385f48d1f0d6c1be468d8ba216f2345c5bd00f518ee72085d11bfa)) (q (ReplayFast.packedGroup 6 0x18400d801d045a0bfc09e8b390d7906be0b2800b014a00b414186690b6616ec0d783230506031404c801d0e7619ec35e87250e0b0be4116467b8b22163c030805b067219ec382473b81322cba382cb5d00c21c141058cd68cd316442c7806100b60ce404c8067167a19ec33486a1165d19a65ae80610e7517360b2800b014a00b42fb8e4100ce17d4713806100b60ce42c785910b9a01e411b8b3d0e1e19a45ae873b8e0a37fc66b4669802619a2387c0990d420a3a2e6c06100be084c61f4283828e004c127808682cb016c030805d1772002c60481650b9a2f540bf80ad01c2177430685d700b601845ea870f050600cc01d8b930792305a141ce2700b601843398b930026021c11b805f00c2016c5f8873b04922f8c5ff820904ba02a41414673829e19ca39dc0131d651c3e02d806114720ce40628099003a1c942368b2b04591b660198673814201ea2e6c06100b6173408a8c1e8b9b1b6402d806100ba1064062809700361cfc2e68b930ce62f1409f815f023519ce02d8061018a1cfc2e68b9314720ce40098673010e1b141e5873b024e2844387467380b6018402e85cd17261064062811b00b6018451c83390c59173602d806100ba2ee405685cd178a061433986e88b9b00cc02d806100ba2ee4056805f17e2025c00d813f028a051c06585cd1bee1acc1778c128e7f1064521872a8dd300cc0a680ca8dc7032c2f2c5d10bc9058604b801b02c20ba409e4691829e1a4233dc013003a19ec0f046dd806611ee050806a82cb016c0308c0900ba2ee40b28c1f08f610d436e86e28dcb129c29b84068dc71ba426c84d30dc61b94375c37503e91b76030805b00be2fc426f84d704221d745ff8509098911ee030805b00ba2ee40b28c1f0ace10cc23d86dd0dd6135c3af447b80be018402d8bf1003e004c00e837d03ca305c5f1820d09461b8a0b2c40d0842109418f87528017018402d800b02ca11ec3a3873f00b60e6c0878ba68e8f11ec0b2806100b62d04604473f821e2ea236fc46f012e017402d801f003615f418084b71b5e1054000873a8daf11b4203447b875211ea314c23900f911ee03081650746347c005810f18e507d624884a682cb0594005810f08f607d40b2800b074618a2315c0990d421a64147462980b60f5404b805f00ba014400d8b9d17420f1c1df83c917560d3c25a86290c8a19441d8843708762e7c300813f022a05e2300c0970036051417c813e83eb002c23d846f02ca018408783bf18ee0f440fa8723078e0fec226843306ea18043a384d90e911806030805b067210ec2208c5083eb016c030810f17520f24615809f005601c400f801306fa10d42b386dd00b601845d4805f18ca084c02e8c4b022a0b6462b86e50dae07d45aa41658e4611ec030805b03f60f1c30083bf0c5631b40b2805b00c2302459e8d2708de32bc228843b0dbd1cde2f782ae8c5718041e3805b08f60e8c5d2805b077e302c391834f00b601745da805f17d60f540fd8051096a18a43228651076210ec5e1816582ca164a300c05b001601841ff8b4f1749002e00586010c560f1c030805b0e6e30241d38d1e8e6f0e841cc8c068c571804005806100b6303469483c7073a348a300c00b00ba016c1e3846908da18ac39b860102360b6c6b8473780c2016c5d68c79073a31d2315cb570015180636c87370e55002e300847b00160e8c1d5806100be01740288d15193e33fc5b180a7031a083c12e83bf0792351c6248aab005616b4033400b80c2016c5b7862b0c0211ec0058107073e018402e805b0e7d002e030805f00ba016c0288c03183e2ef45fa83d5031a0e6c25a821118360efc1e48c23172e18a4051800a968f018402d83390b252b8e1cf83a5182d18ae030805b15c51806030805b0c0218ac571cba9073e2eb2315c601074601841d58c788c0311ec57180610c022d1c00e8b61020e14241d1806100be01745b183bf075633746658c9f19fe352c6a383d904ca082c315460180c2017402d8b71020e14243008c1f0e7f2ee45ea840d09061cf2300c05f00c2131402e805b073e2ef45fa8601082a1cfa5b8c06100b62dbe604839f18192d8e1d483ab1a7d2b8e0308b630e462b8c1d18b6b96e60e9c5b24b638daa164a5b0c2510c051a9e10586a68e6f109420e873696bb09ec10787049687062c0064b3b85ee04f2571c06100b6290451c839914691c8e00f80130a9a152c1be46d580be016c00f84b700cb01941a844c988b22b8a23dc4c908f61b54391831f00b62cec0878b418736301a391c31f00c2043c5a046d588f60e8c04b805b0e4611fc612447b8daa0c7c3a9806100b62d0c23d872d08562c5c60f83a91a7d11ee5a184c900c211ec5ae810f167d2d76264847b00c2016c0878c0888f72d0c04b80610e463524234847b08012d0e36a831f0ea62d74396842b086a2d0a5aec6d5063e1d4c1ba84d90e992d3628882aa8e471b5418f8753084a1cf2264c4c907461c8a595c2f90b251c8e02d87228dab016c36a8b2b0e471c8c5d74757896a1d5c3ae4b2b969a1b54030805b165630240878c1e96570c7c5958b5c96bf0e6c60e4b5d96ba1b5402d810f0e4630925aec05b0daa303418f839b1676301a5adc49109511d5e26984d90ead2d5e00d801308d211b406d44f980e613e2315c0750c552d0e04b806108fe352236acb571686) (q (ReplayFast.packedGroup 6 0x13143a7826509fa1c640d684e10d9a0be411a4283877e093a049c5bd1c4e37f417480e101260e040b44255889204fa127c16502e201f408a800b015a003402f805b00a20954182824f053605fc1e1839b17de2ff45c8825d0152053c36c8e2705d1093e006817102ca0c1412a807d022a002c056805f00b601441278283079e0e6c5f78bd317fa304412e817f01521822141c05b07363062127c00d02e20594182825500fa045400580ad0132017c02d8051003a093c5eb8bf3183230040bf834b007602a412e82e90bc6389c2b681bf17ca0a0c533822d178e0b7c0a48a8a850708dc12680791729093e03e8351001a05c40b281150016026404b805b00a20f3c1a7831f065e0e44141856b062e0ac412785d7050a14d45e0424f8ca20ecc2708099003a093c117456b8b1e004c17b8b18872316441e6438382fe02a42fd437f83c212aa18fc00d00fa0d440b88165022a002c02d837f079a1634236846508d211043468383063e10543624383886a05c21bfc3cb0b260da62a6854908690d4604c80971c96000a182c05b003e01d418284b706a10c161b4830500ea016c1e583c30d5d0da6182807500e2016c50582c5172a0cf61e08592860b01cc0388099012e016c00d801d060a2e1c176822d05fe04f2182c07300ea016c14183c3178d0ba62eb8e990706038212ac16502e201f4006800b0daa0454030805f00b60c1428484c516be09542c8870b088211b41e5868d09621b3212ac05b060a142402f8061098a045436a80c50b260954219831f067a1054174870f0e4a031c36242558daa016c182870f012e016c00d82ff04aa0bdc09e868d0d7a137c3684305873628d214dc05b07362f4a033c67300d60f3c1a785bd0b7216fc6fe801100de17e404785bb00ce0a1414d83b10362115c182433f87ae0f3c682433d8e560e1439942e98dea0e1437e41f387da14f20d7c14f029230ca0b8c16502e20034207874482e3002c062805d00b6046c02d8a4100be2fd41a9807d001605c419b833d182a164c15c82d5037211a438386bf018e1bc20b8c05b012e06ec1748a4106a6026400e859305fe1c120b0c3530b2501f6006805b00fa05945a0407d8016016c02e8165176a02b402f8beb145a07ec006805107922e3c01983bf078e302c1e7834f02d22f3c03e85d70d6605c46028185178605842c9407d80e2017c02d8beb0132014400e86511c4e15b41d981bf09c22f841178237048a01f40518bf882e3059402d80510016017c5f5805d176a28b41e48b8f001a0efc60583cf069e05a45e780ad0d660384602840f082a3034607831f1aa210d41f187ab02c21c2a0b4c03300e202b40bf8673014216f42dc8dfd0022023c0f980de82cb0e8c0064067831a1054070400d80c205940b48b3f02ca002c030816900be33bc5a5800d005a025c00d8213078e0f24620809f00ce16bc713807b028e05346b88caf15ba04f20b4c00d02ca01840d7836902d20eac68a416986d205a4006800b02ca0f24030837f0756025c030805f19fe0cfc0b883370b5e389c53c437f875631221b4c115001905a6006816502d2002a184c36b083a34fa0b4c1af02d20cdc030805f00ba045435b80a7067e0e9c64d8cfd061234ca19fc0a700c2017c02e8c9f19fe34dc184c20f04ba2d0a0b4c1af005a018402f81150d6e029c5b5816919fe05c42d78e2700c2016c19c8d7105d22cda0b4c0a7005a018402d833900be0e9c67e81710b5e389c6b882e9028e164c03d8169188906be0d7833f05d2018402d8339012e164c0dd82ff01322ab2174c09708da06ea0d7c0610e460e42006c165001601840d78cc105d232fc006806115f2016c19c83cb0c550036030802d186e027c006868b00c230dc04f805f197a00b4720821300cd00360308c37013e017464180ad00be32f404c80970036051c59c813d05be0da4661818b04c60ae4359800d0bba082c04a8cb706120c8c122828e86d3006c55242e98016018402e81af190602b402f8cbd02ca006c0b885ad1bee1acc66182e9028e0da45528b3886d3002c0b281af00c20ba40a3805f197a05c42da860d04ba083c053801306fe021a174c06100ba320c056805f197a05c42d685af1b9e389c053802d01960ba4662836900f630dc74e8cb70ad601d41e18cc885d301841e4807b186d0a0e04b801b0026059c59d8086835f026404b806100ba06bc0bf817d0302324c63f8c9505060cbc174831c850706bc0bf805d00c205f463f805d00c22aec02d8339166a164a0d7c16500160294016809700c2006c0d782830b9a18ec5a3846d08ca0f1c09f8b390752026404b806100ba311464d8cb10ce602b432785bd1a6637f4359463b818a018402e854b0b1a1c8c55d8b6514de05e4056814f00d60dac36545cd80c20f241e58b47072315342a48b65074e10d45b9428382ca018402d83390016017c59382830caa30fa141c05d00c2017c64480ad164e0294016805b0672053c339806b0b7a16fc1f78dfd0c7616ec1c88cff036210d418f84710b261c2c23686c6835f05941d481af0b9a059400580a5005a018402f805d00a20a0c6448c3f015a053c339806b036216f422e8e410ba237f403380c907220a1410c829305522b5c6c34283835e059400580a5005a084c03385ad0b5e01bc713867300c20a0c16f82ed056630c2141c099012e) (ReplayFast.packedGroup 6 0xeb417883bf001a02fc28f852b0b26092c25588db0a8e26f40b4c5750c4a26e205fc57d02d21adc35986b50afa19ec362868d00af10d46b3811a801b0bc46d986b7077e1acc15e86b50786049423283b50afa08dc2a280bf0a3e14ac2a78d750b260bec123824b0d1a12ac14d800d0d5e10d402b86bd0fbe15ac0d440578a8a015a0d4c6290f4613f43d2400d8a9e15142af8601035206ac35e87df0ad618a43d187990f4215d424683dd001915ae27887e483571514213841b12fe26043398936835315142b580578d96031c62c8c6718fa31c46348c5f18f206ac0d4805704c608241ea8dbe8c03159c2cbcd67023115ae213841b12b10a6e2a785450ad61abc21a88c30b2e0ac414d8601035a1e3c1b587868c031804306806a8b2f18042a288fd0c1206b43c9868b0f2915ae30085450abe15742cb86050c1206b43c987850f1e1e243c1879109e215aa304c601091201ac33b861f0c111816213841b1189165e3028596817f15f405f81698a96164c12584ac817f36cc35b86b3057a1ad4225857d0cf61a3436286af02d2163c55782350132009c05f82d30d4105a66d9857d0b2635d421a8b69153a29d45b98b2d16fe2b0457f805906960f540b446cb8f4e1e7c33987a88d8f10d408d46c58a92164c5578247046a1afe139850a8cf70a3433d46bd818e06b462c467b85f619ea35bc017002a08d404d813c8d4310d435046b3816a036a357c4270852106c4c146a185ba0472346c191037519ee751825885e30f0c232857d046e0bdc09d82f105de164c334851f0026017402f80db05a60efc380873900c2017c02d80510d1a1a44063800b0cf51a4654f8a93152e2a2454c8a0f031e00dc13183d5013e00a2346c05f00ba29a45268a5114be031c15c86be8d1713c448d467b80be017402d84410d7e28c451382b91425193e47686010c9e23c2339c4f10c5119a610e8139013905663a687510dee1b2439684f10aea056215ec271154a066c15e465d91aa235c300864f8a86189231dc5750c4b13c4312462b87ea146c15546298af224ca312c48d146d05662a280c702b1183648184f111f9182630484f1116e353c45746099172353c4584605918213c445e46018af215d445c45cd85ba2d422dac427085223322d0c5751205165e2a288c1116a22ec45f88ad0aea15ae14c83dd160113f62ba891a8997108c48d44bd835a01aa1c4c3cf0711019e050806683d3098c0f444a5815e1ba201ac0350c5111ee1d18b6287af1194588438d87ae0e32136c26d154101e60198078888300ac312426588c609920b2c19d02c909560ce8254872300cc339438b89e212921c1c1a30cb90e0622e8a6086c3065c0dd4351813e1812197c0730af615f403a8ae11b022b7c7328ad10b2e2b9c2988529065d0ce62be857f0286008c2bd8141077a066c0014097812e016c03083390afa1b7c594433f80e624b2197c4bd09961d82132c13304c90c7e0e181fe862f14b42b4426b84d60812182c021002a0792003c34b0715001600280068603012c06d42e99aa61e5a0d7c1af158a32a214dcc75198e32743a08c46850b158424884c0850723244ba80c70f6109961f1844e849f14f41ad849d004d05c60e58d8882cb112423e407d80fa05943bd81d90ef905960ea81d70f1d01f63b3877103b61da2008c0110e5a108c39540118852107c39e400d85263562005c00d0022002c1d1805d00b60e7c5de400b80ba016c008807d001a0a0c0058165022a2eca0b2c39d02ca017408a83c71901002e00683a3001505961ce8165049d002e005801100ba016c1428b85029e00cc50982830602003404c801d0ce616e403785f902e20f1c23283c1176e11045dd834b17620f3c1d980af02fa04a4270826482e3016c02e8a1302e10a5e2368178850b0044141805b00ba284c1808654850700341cd807d022a017402d8011001a002c04c801d07462ecc5db83c9077e2e145dd8033029e0f3c1a786730b7201bc2fc83b1076610dc2708601176202bc0be812904cb0b7c11a424f80ba016c0b8c3010b25059602e87231571024e22c83df07e501de32c86770911019e0198690802305c4005807d001a0594127828306a20454008801f00260df421982850026007c1be83ef015a017c02d803300ce11ec5e5406780ee025c02d805101262f5c1e7806704ca2f3455382e9031a11fc5ec426580c2017c28484c50ead019e12e8265179a14245ed401185360d443918367022a1064030805f00b601441e3837500ce14242c984c50022024c50e8a1917ae2f6c1e7834f096a0994399874f09fa1174271806b94f61222008c05f00c213140198071015a016c0288a2517962fcc19f8bf702fe053c0508673069e12c434886cd00d616f42dc82ff05f2117400885f9011e1bbc37e8711052e0ecc1338ab280cf00cc0388419015a017c02d8051060a2f2c5f9817f029e0284033430580ee016c0288093179a2f5c553825d079e0ba40c68b1685d30144049803300ee01c4056805b0036168417482b91c4e2f4403d8147154a1a32049c03300e202b40bf80a1012619ca14dc351022a0a16056809700be016c02883c9172a2e245c58075079e0d3c0bf8285171a02a412e838305d210543288b9906c20ec2142c34f079e0f1c02d805f07922e2c08a8b890e460264030801d0d4214242c984b51736))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc2e2864f07160dac3db879b0dff157c35c46fd8f0e13743b446fb8afe1f7c17c867513f9055e0ab8d548deb18ec232862b08ca1bd437bc4d909b61daa37ac7df0c5715fc31546bb88ba1f5a31dc54f0d7618ec4fd88a903b613d406382af018e11842a2833f06d6267231ac89f13ca06b442e81d51d0618d4157463b8a9e1aec2308545075a18ec37a43f7855e0aac0ec851b0fd60dac1fb46f5875a228c378c5750a8a118427985951b22031c369c2ab0a3213f235dc9030d7623f2367c8c3120a1b162a48adc8d87151423084f10b0e17cc27b850b04f60cb40d688f48d7711841d685450c7501ae213806a8d730b6421e46878a8a1f8c3eb85510d891a160ed864f85260aa231cc7370b0d0f6e1ed8125089d0d96012801906c918ae17c8133089e183629285928c030bd414e830f05e50d961b2835706fd143e21480c70a1d17ae2f5860d136517ae22e84610fad153e00686010a9e17ac306c45f0f7d17ae4d9854f801a118422e86010fad144e0d68638891b1a1434385ef0b961234156450f8a1e18aa273c1d10959123628d83f688ef0fac09d844e87270764306433f8c2e17bc2e585870a260fda19ec54712350cbe2bf829d09350b1647d81ab120107b62a586de83d7002c390415785262c9204cc575091a13c4273400d801a055c04c864f0ad607b423b8145065e0e4a04cc09902af0cf40ab81eb02ae003419e86b9075a0b142a74157801a0cf42be84650c9e152c6be87030bd61c5c397870d0d860cfc4b081568bd71b4c0398071141217ac719833f0e291ae603980710dfe1b3c39a87131412258419f464f801a0eb43b2854f0c9e151c31d87308c9f151431d875a8a9f06ac37d433d85ee15fc19e854f077a00641e183c1077e0bdc2bf800d00e2193c12285931ace29b452d8abd1415193e11082f70c9e09622a7c2f70afe1194572854f001a0eb433486b903561aea377c4df09a6216a374c4690a9a1b7e2bf8a10890f272c24389dc8db30d5c36ac43308011b2e2a0854311f519b60d588fc8cb315f4234854d1421132e0058728856f002c393429b8aa6132a0f6c09b03d909363368a2e803f0494496400d801a007c15b416983720d1200fc00d003e0a6c2b586590d961b542a383ad02d2021417f83ad07be151c31d89e9085209342b2855313951b5617f846d0afe19d41d686cc8da313c448846cd8a8e18ec4fe46cb8ad6151c1d6863b13b9196600f856b0cb21a8e4fd84db10d5196617f846d0afe188e33a8a028bab06d404e429b853615ae23682ff0afe2b921c9c54b1ac50936236869d0d4619642ed8a16803f003400f82c504990b2e2bc854715a50b162a383ad03d60b2c31d89b903d60b2c1d685470c7627743ef83ad0a8e18ec1628950859726f44f087e5075a2554162c127121e188c49642b7856e142c13481ec856f09cc0f6424d803e00342b581eb8a9636cc6c0823703da026c12d827104d209cc0a083bd004600641b2835701b6359c255824d04960f042c982b705960e4c70b8325058a38c40f585d5006600a232ec1cf038a12a22b5c3ad0ad61972364c2cd0177066405d813e8d8b10a448d462b8aca1a7430886590c551af656b83f48d6f10fc6ca83808d67124431446a1835a056a348ca4707ed1a2e354866b087e273a339c96d0fca26f403b89ce8c531574260460d9b220aba216c423085a25c202bc8c300ae23d2304c4711a91015e475879711c618a4482401f801a015c33983c1003d0a6e1d6829b0ad71824481401f877a007c50a80230032036c2b582f7043a15fc33a85930a4e359c5918315162a1a943064057801a0ef4011801901b60bdc2bf813f0332064402b83c10ce919ce006822105ee15fc1e182590c9e0cf62a5833c8c9f18941de4629835a121a312c01903c9183616e81188ad70bdc10e828d077a007c011856b078215fc04e8d7d0626149c591456b85de04fc0c88344801b003404cc08505fe0ed41d686010ad60494098812d0c52183411a809904d209640e881df0c9e0a6c31285470c7624f2327c8d70c4a24fa2b5c4650ad518a61da8601010a0bfc232857d075a0494098812d0c1a08d404c826904b207440ef8d610a9218a432786088c5318a4481464f8a8a18ec312894f103e137c49c462992aa18964968d9909dd183600e81c5142a0962300c465026615ae6b2844e801b1194006844f0a4a14dc2b588db137a151c2be8465075a164c125860102d115ae006854f08ca113c1f585370a4a15ac30683b50c4a06a404c81c50c0118962be84651afa0eb42a2863b12d2272c3ef807713d11836232857d075a164c12586010c13151431d88fc8c0b031c1c0456b801a119422789030a4a11942be859305f615ac4b64601877e12aa2b5c9cf13e21f9403bc41b018e06b403b8380813308d404c80268a9f119422785250afa284229fc65f0bde2bb20d4c37902b3077c255405b9b220aaa028c5410a8a2362006c00d08ca15f4028805b0a96164c12583bf0959016e1d6864f13e206a44f44051801a11942be83ad05ee164c29f854b00a226b431d89ae80a30bbc0068237077e19a42a581250026014402d805f00c21bdc36481590d66031c34844fd8aea28da225c42708522652178c0c7057b0fe456b82ae8537235446b81ab8a8618ea0d4c5470c7502fe0d68154801b0f0c22584650afa) (ReplayFast.packedGroup 6 0x121a00ec45b08be2762005c00d0a9a118c56e800b120a00341f18463089e002c00e805b056e19a202dc05b04ca25bc3f3846306ea0f8c2038547018a113c092857513e602fc2f0858709e622aa02dc26513e6117c3f3400b803a00341f18463089e099402d84fd0016118c1ba83e3080e0314200841903ea09940a8845f03d61a74121856483d71844157878103aa1de20a8c1f503d61a740a8856483d71844157889d03aa2162005c66903d6117c005405b803a00342ba855100b615d42a085950d3e0dd40fa83e308c607bc200405b801a0f8c2318375080e031420084190a82185419e85950a22016a30ac00d06ea07d41f18463080e0314132844f0a8204942d185c90c2a02fc3c384d30f21185647784d3118d1546006801d06ea07d432c84f3058b221c26988a4848715443f141ef92d6154450641518aa227b200ec00d003a054413287e682a3003432c801d04ca0b14336867308be226c0a8896282a70e5c262415183b619dc319845f02a23a0c42b415183b6117c0a88153055e18540f7824310ad19ce13287dd08be279a336c00d04ca196400e82c50cda19cc3db84dd0eed19ce4b7846307c6113c092867f1136076c278854708c60f8c2ba85951b2217fc339467f89e2151c2ba85a30b9202fc0628403083212f2336c01d13f90b161d6866d058900760068265003a1bdc13287de803b007422f867f09b2264233bc46307c619da33fc67f00391a160ea88548cff117c4f446778cfe1844339c38b0ce60aba27ec2650f2e117c47a401d8cb2003400e83ad0cee15041f184630d0a0314201841909f91a162ba85951b221b4a27ec5750a8213f233bc4f10b8f13cc45144779aa6076c3c0406b83b6227200ec00d04ca1e5c32c806b001a230c47a85410aea168c2e485950d3e0f8c231844f024a11dc2a680bf018a100c203841906ee35542e3857f0df2232445784d3053a007447b467386ce0314203466d91e6117c3ca400b80161b0232cc6590019093e21187c8803b1584127400d801a00744de40999112115c445401d803a026431ac54b078216a61de86df06c90fde269897a8133003404c801d07ee26ac1d685a908ae26ca2d4c4f10aea26cc2a385a30bb210fc4d343f7801a26e20d5c3e11349026646d800d801a06ac04c85490b5106ae0068099003a0fdc0d5854b0b5336843f241ab93f606ac2a289e1120622a450189f10aee13d40ed84290b5106ae22c845d13a900360d58099003a00342a785490ac636843ef86fd0f021c0422c845d0f9500360d585490dbe115400645a1809e0df20d5c01d035616842a7461d8aa20cf22d0c1ab013200742d0800d08b215ac3e545a188ba0032286c1b902e506ae1fb801d075a16840f386cd03ce06ac2ba8545114627a4279842909fb0cf428684fc8b43079c33643f7803a00340f3c45908ba276204cc01d03ce153c04c8461003a079c48180c707ed122631a896687ef15144f089fb115215dc0ed84f50c71079e230800c81331184006801d0a9e118400685a1018e007430e80c70aea11840a385451b0215fc1d684f1013216546c8865b077a0094011801906c6036c0f383f703b6122454282ad18ba0dac14882930962245424d899a87ef031c23083f68c3b0eb44ee89e90d6e272a2d0c461003a1684006861d06460f04367462b8a3e148c260461d8a9e23f41d684610aea151404c86c3118516862d085c789b2233a2d0c461003a003447e854f86ca0ef2290c547160d13ae0ea8840891b2b641fc4489818e1184246838a862b07643f942e9802e1482035c4f109e621ca00ec01d00d6119431587be80d70074232806b0a962b742a7847705d225742d0841911b6151c18a89bd136615d4279845f09790c561da86ed09ce074444581ad08be168420c83bf0912129c33b852b0c2210f432782d910f50ba600e854f075a0c5417444e7895a12a41bc8a28862b151c4de8891136626fc4bd857509e6117c2cc8b030b8e143427542e9803a236a035c01d08ca153c035407788462342035c8db137a22444dc89b30a8e15d427881db08be16642e2838b00d626fc2a48add12f625741d284bc80d7136c424401d80ee153c18a801d00d6139c17445a18ad214ac1df84a689cf15143c087d70fca13cc22e85750b0e168c2f785cb0fae11743dc87c90dfe361c3ce836709ce193a174c54f062a007403585450f021f5c3dc87e70fca1174213857509e6161c2ca86870bde1a7c5ad81d105d101de2a78315003a01ac3cb401d85f21194099844f0a6e14ec30e82f3095609c41e2822f02ea007458a406b8a9e119418a854b15ba01ac06380770b4114fe29f83808b4311842a2896d110625942ba84f30b46172c1c0895e80ef01ac2a78465062a0eb403b43db87ba055635e8aec80ef152c56e807713e21bc444e407780ee0554213841b130905560d680c702aa11840a3867282ab11842a2857509e6161c2d185e10b9605541ed83f480ef2254230807680d7119418a854b15ba230c2a785a108c2151443c88f51206233c0d684f300d518ee20f842b12f9188e2a28ac8862b1bd431d84650afe0c543f282f90c450c5637a863b08ca153c2bf83ad0df61aec17c81330cea113c29d86d105e61a241388d91045e007453b8315120a06ac22e89230d0a226a35dc6fd0f021aec380c1db09e215d42a285870b32)) (q (ReplayFast.packedGroup 6 0x152c6d080830a960bf40b9846b0b2637bc0fd8233066e366c299846b02c628ea119c54b05fa11ac2c983c3000505ce041837f08da0bf46f7854b0b2614c40fd84ab078a000c19b82330a1a05ca119c57b02360214119437f81060bf46f7854b06fe05b42c981fb0a1b043c216835286ff020c236804705fa152c2c9837f010a07821bfc2fd0a1a046e01280211bb212dc001408381060f2408d8e9d08d6152c52984aa83df0f8c0f7411b810611ac1e4816b080e14dc35e40518a8e0142075c09b08fd020e74e846d0a960f2425585310106021424b837f1bde164c0b58663086a046c07580268d7b3a74255437f810a0f241bf46a38736307a08dc05d0235034635180d105f204bc06180fd02e51aee296835c8d731584104853c8d6f233c0ab89148d5f00b4034461d92f626744cd8991119e11742ba84f30c3a267a354c99b09aa20e233cc819104a0c0c41640b981722f8433c8cd08cef075427741e78cee079a162c2c51155109e281822c853f124c74d84a884130a7c3544123910a226c213888e81d7048c16e80eb023502e610480b88d530a8401346a788fe085604d8506841308541048bea8713310c6858d2f19e634a460680a3096a00ac1c446a388d60f9c01380d108051a5e26987fa8d1705e40bb81b5028910a62158429132102e6671867917f102de05b80b90a790c461888ce304262fe231dc175021205da2e3c46d07991716233844c8b330a5414989068a83152c17f857b1ab50e2e42b81f113d50cf61f5844e8623084410d8bea85370c4434b42658266114a0d5c5cb0e3d015e1ef81aa801b015c2e2829b04ca00344d68459067a274a006c5c5053609940068da313ce27042128988801b1714132829b13ca15d444c84f31b46279c476800d13810a6e13285c513f61714132829b08ae0e2c34589dc871711742e2826513710a6e1c585750b8a09942e389cb0a820a6a2a1c5430c750cf62cc833c8b8b015c2e2438b80ae0e2a345c3e3067917161c584d909b620e21c5c38b1b4609944fe438b9b460e2c4f945998a4a36821c5cda31156368c5018da30d161a7c2a1855108ba16642e2890503b60e2c1b5899e8d3f13d427888a68d17368c4df46898bf216e228ec55b052614720f3c1e713651a1e04182968cff119c33f431583b60c5233fc2f90afe19d233bc45d08ae26aa18ac31510f119ce16d8aca8cdb157435c466b88da19d2334c45d0131196606a843308050cf609982f914560cf423f463b83b62c1a31ac1f703651856253804f03c117fe6e786448b6b01240bb45a9822a25222a8c5751405153e13b81fe89fb0a4c24e44c78a96124453843f787ee25dc26f8842897b117422c89d680ef01dc46688f3084e236203bc4bd0b6a01da25ec8c70856234a216c4c70d5e10b425e44c789fa18ec263451188ae26a227ec9a1136210944b944e59aea1312126c4570499131e4c7841d138912f64d2842112f10dfe0128019092a0dfa126c4e508e20932152c2f305470a8c152802684c7098c353449d8a8e35da244c3bd0799121e134822e88ef10cc221c2db0ae110fe238824d087d0fee29683fb0ad10e4e0ea82a886bb35d4263433d8136068c6c942658a963682127c1250885056e319832c80b706b422d815a803b08e4157400d8aa60cf2005c01d001600342a683ad08d2093c02d826511ce23c447c86cb06ba1b7c43a435d88ae15dc27a86a90cd610fc46f426584ca1ba4006426580b6002c00e8547075a27844f8849d0aee115c345415181aa102202dc00d003a11a42a685a8803b002c4818151001a118c132800b0a9a1b7c00e805b0fa61f6c3bf81db08661ed41d7835d0fc21f140f18421070a337202dc05b08c60f8c227854d0dbe04944f88477091213d42438881017e17b41c987ee8913121c244449d915213d44fd447788be151c4b688a913f6076c2438477017d121e0628433148511de2f685e11b22161c28a82ac88b7151c2f685e11b22161c28a82aa817f117c05f4151801600340a886a3140505461ba81f51406267426989fe8017002c0068151049f11a41de83630db10546006800b077e0542121c55f086636aa0a8c46307c61b5200ec46307c60dd436a400b801a11a42a686df003a0544479800b0aea21dc27988e908ae0eb42a786cb0d5219ac21f88e082a300342a68da102a107ae2b0849d0a790546006801d0016054437481eb0486151c27885750b2a17fc127836707160ade0ed81d90fe1093e02d84690802106412185750d5219ac1d6896f13e612f43e6843f0f8d054600686e902a1090e12189d708b61f52121c45708be1f320a8c547003a002c2ba83ad0a9e276c4f388a108ae13cc354866b087e272202bc54d1b410076006800b003a11a41df83bd06c607ba00ec01d00160eb4006805b00ae05443c6845b11c9054622b845f0f150076006801d00b715342348adc803b016c006800b003a15346d0800d0dd205442ba84f10a82165434f8d9108ee093c3eb41518fae115c3e7405b801a1ba4005805b0a8215d41d6863513d2277445184f30d5219ac21f89ca80b7016c22b815083df035420341518c6a277202dc63513d10076006805b00160074278857508d207ac1df815083d70f941de41518a8216546c88401080e10640628b4d0679016e005800d0a9a11a436f801d075a153c4b489e9035a) (q (ReplayFast.packedGroup 6 0x128e2a5830514420054011854d06fa28d425189968c7f152416e8a2c87a7107c47943518a3e149c07682d280571c1c4174029851a1c24014802b0a46147c293850909820d445b2839f07462da451a811702021c721a8c0291b6215242a684350a9215342168b7307462902015c54905ba2d2c5a483a31b6228b2014c7090a46147c2a48289051a142401482dd169218fc6b480170e5d00a612486f50e1200a473a8a3480530ac43848e75072e29b45b3802907560a2430c87090d4a066c37983511cea14d456d4029851214243848237005239d45b640298056027c029861902f60f4c01482671cea2d62384c3a90a920a341cd870905ba2d2c37a8a2c8e130e941cd85230a3e149c3848a3916e6142408b810109821c7655f82ce8e130e942a4854d0dea10d452046f386d22b021a8c3ab0a92153411b83510e121bcc21a8b6886a3175c71383508e130da453a46f3809218fa222c445042608345f0444599a208645f5424b84962e341088b8a8497084c10d8c3a848f15ec2a482470496164a19dc19d088a050219bc7090e39085e08b82168497119423c4247866e091c280824b126a20e443382bb899e2182123c2bb087a091c2854337857610f419b82470a16140416c8206866f0aec2b4843d022e1bcc123c33b08fe091c19b46f3842e092e125829f03c51bc6379873104222e8210bc2170e5a1bc410b872d17bd1cd648b894306062572399c947123a0c0c4af4217842e08641068be88de308445ee42bb8a5a11e423f819d0cc504a62bc893a816302c42de85b90b7e37f403785bb0a6a0aec0944447818e111a0d7c1af0de11cc6109821b18c11cbe0ff84c28a27117c289472d8426086c10c8cce8e57027c56746718e0619c2394c14b03611a8e3d586a3089905661bd815883bb125c0ee8a328e4f350c1d28d4a8e27152c38947238492386a390c0fd05991c662248d5081c702b407147178a9215342164715936e07644234685900623b40eb88708cfb013c33e837c80d701ac34288988e27094c0f14667829e01f2321c6430ccd1c462a5854d135a20fc0ec88d2850f0a1c2e3470f9c4e0e42386c18b02e5112e2a4854d12f2233406387b682471f5406389b0802315242a6809d00221d0a03bc5490a9a01dc2a5812303b626dc22589e68c7f152c2a6863e8e17031c3b747078ff6031c3b547058a0a0272381c6510761167601d859c888f118424e43bd8a9a0bfc6d2436386c6111c1de470188d20dd420041c7833a071a15fc1f1057d1bf62a6857d08c6164a376c87f10de07643f446618e3e0f7433046e98dfa1ba437646e78a021b9a37ec14f0dd91bee68e84b519d51be613982348653353c18183288def1bdc10b820d19c51bde66a821119a11bd66ba80191acd1bc66168c5302963162376cc35029230ba374c14d19491b6642f880703b61fc236ac1d503ae23ea369c02f00d11b4605880e08d9f02c409546cd85fa05d2365c3bf0899001610984b500091aee01580688d47067409e41cb839609be13781fe8cc70ee43d5465984ee0812329c57b0ce918ee17d8b048c6710ec655461f83220272068c02d015e0524052812b01a201a22f1c18d081a05ca2e7c3d50ca5171e1e7834f070d08c6057817d0255073e118822d039e12022d4c02d0b9d0cce19985928b3b0d2c1cc83f106d90b8e17186328b37398c2b5cad707010bce099853b05e51546233813305f216a227fc2f905e50b8e30f82e2897f031c57642e3852a0b8a15fc299057d10fe23083f8871315e414a856e867b0a3428542a3810a171a132c46704c9028e2358658806b028c01a4079814201e2150c467067908fe2318a5c847b099c27f407380e6166a0f6c17f02e5007600e815b8b0208f411f815a803b16742ca86331b2200741964169818e398a0a8c47b0d46306a06ac49506e6129a068c5e30b5d025e15180d08107054417f8083012e0dd406a81ed02d201040fd82ff08d62b9206ac46b01aa05e408a840881a311ac1f380d1004d07be24b81dd095107b623581ec8393197411a41618a02141411a41458542051204bc151010607bc04b854b008211b417f8435085a058204bc46d05fe152c0b481c906f2359c73e80210b2615f404b836583f6041c34541ef8ad605420f5c027025e0a920b4c25909560a2424b8493046905460b4841908da10b41ba815082d305a4236808306ca07bc0f54365892607bc25342c588ae10fa0f7c37502d107ae1e6836503de12220e4c57b15c905a60b48051053e00342a88a03120a22ac4df89f310da255c279845d15d5071e0d182f282d3198c23681690106152c26582c503ea2d6c248837106f20d5c0e381e103861b2c6d884e50c761aec0f081c306ae07240f584bf086a0b741c4463b8b16000c1a98dd90c751b2e1df81f4858b0a7c162461d88ba2122162c2c50c3a1b0e26f84d310cd0cf6098833c8d8309a411846bd8b263a140ba466382d21856134828e8c072a545ad429f892612a414f850d809e129a1e2c4d510610cde04d828e82d30bf4041854b066e11b42c983c5051a37940b443c583720bf40ba81790236180a0e3c539038e18521bfc19b02890d5e0108828841f340c611820f1a310cde17e80830a9611b42c98531095606e404bc09702ea05e408d80b515060134001823386ae009a0b9c0ad01c1058e14682588107) (ReplayFast.packedGroup 6 0x74424584a88a7301ac34242d385a6031c15645359a1e103c6864523881e103468b451f8a3e10542068d368a3f34e42078d3c8a2315f429e84e987d60fa401343fd87fa35ca261c57912ad13062388984897b153433244a399b2083467641d7862a20240eb81d910f111d66bd81848897102c2068c9488830214244443f8d3e228427989f887c3074427742e3824a0b8a0fcc42107c211c40fc403584be00d43038e1c8847108c46584df100910be3d984d50ed50b8e171832a8847135434b441f8046006406d44079296117c3d243f98a8a151c3fe42ad95ae0ab206bc55b125d033e06780d7004d0c7e0be831e81a305f4068424189e609021f6c3cf0cad0c76291831c87b3027c35d42318816173a0aec149046104fe0ae813e87a706646e0438d8a8a2bd20f5c2f903d50cfe2a2833e82c70bec0b1438789b21bba1a8c35506be101a18fc0a10e5106160c286d0863b14ac29c85310c6909d613a820485e311a436f42e99aca028a15fc559057d0b8616d8afc84ef157435985d316b609dc18f426d85fa09b20f4c2fb03d10b4e063843e859f11941da837107990b362348400858f151451141438af20a6430540f581ea0f5c0238eb2827b04f40a1819d08990ae6026868e85071184178426d85aa2b2a131c3d50906102c1c38643085d023632285af070e023403442558606256a124c3d1090611d211ec0af0b5108661e88a8c8417012c0238176840313a431082e083230bec37e413f816a064409f412b9072136c4cb4037806e02840a586ad025507fe281809c83ef0bd41a14145853a05120f4c28d068106fe23080c70dc20fe20cac4bd0a2226c20c4c279154105ee711846d1b1a39ba07ac493095503b60c18aaa81d308d4591822e81cb2c8c0b840e1814a01a2047c19f01dd017e02f82c70a7a0d6c05e83e707d901860fb8d7480bb0d6c539402f85d2359a015c2f9052d00a63748aee803725ac4a983031255004e494896906062542008c0110026006c50d8029022a00ba014c011145a006e009801b0222045c38b8afe8037004c578871702262d42009c011051a006c158863f1cee0a3400d82b10a920b740d3858d0b1e2a3c0098179005200aa009c28d00360ac4008801280370da400d8011005f1c5c520401b8036148c28f85090dea130455f401b8022006c513802f0e2e2cb2017c1171639006e00d802f00ba0a34008863f01da2852017c01b020203fc38b8b50803708dc124801b005e018408b8ab10e82043408b8a8e80c3045c532402f8036092414682370e2e147c2938423005e042c167401b80360924008851f0a4e0a3411b863f142628e450582cf02fe1d04507810f1482103c07285df0c9a1424014838d1491006e12480110a3e149c2a4828d046e006c16e82d3011e284c5058741141e043c52080610a46147c28486950986292452284b3081a120c4e1408f8a3e148c28484c300db359c00c81b2805f29d456087411539006e008851f0a4e0a3411b82cf0c7e299455887411cee2a3a009cdef0c7d0046124802901c2006c2a68289051a08dc03680110026036c026872b0a962af45364013805e16342c78549028e05d42208a57014a01a42d68df7002629a40c08a6505ba043c07a82b114ea29441e980e48027066c177831c8023042408380f1011e06540098147088229d41e980108027153406d80131629023e28f8527059a072c5588a65168a2c7404f82b904c501b6014805300360a3411b806d149a1424038809f08821aec55181470b5a03a45408361153e0f643468a7d0312023c1338a93032a06ea074c14700e2052c53e8aa515260604133808f12160f6454d8255153d01b6014858f0b1a08dc074806d02f200aa036c28d0a920b7428485230a3e0a240bd861909822afc036417b8a12148c28f85270322065459183511b662afc352848081d329942208147005503861228249046e296c04f8029159d030e02280da8057152c2a6844b0506136c01540b3809a036a036c54b0a921bcc4cc883509b6264a00dc54b0a920a340558305083e01b405980b500360b7408382b101862aa45668ae9030a14d40528d790b6600a435d8ab714b60f2458740c3804600542a5854d06fa107c017828d0a92006c16e82b100da041c05a80b30a960c1406180e904320382061c0a5018503a620f854b1579038656d86311571030e2a58ae9157a2bda00dc01b142a01b405980b515aa152c1828b09083e008414480c303462d4c20f801b0512008403680b30a960c1458480b515aa030c1368af1014a2ac405580e90b6603840a5824914c903a601486d281c306146bc85e70b760384355812a81872ac428f8527059a2d140ff8b1d041606fc0f4406d883e018c2a583050156149c2a48525051a128c0bd80e90186064408c82dd056201b45428aa915d200b406f80a51af216cc014806880db0a2401084a30a4e149407480c30336147c1468549083e018c0c8811905ba0b4c10084af05620674055802f0a1200a411e85ad043201b211ec17b1bee17f406f8ac7156a08f456144a380362852211c5490b99107e00a8d6709450f4e2a4854d083e0f4c20d842311b10f4e20f854907a61c4220fc54b0a921c1c388841f13ce076442b47078a9615242a6841b08461c52379c6f3096612d45bb46f3966212c459344a38052128a352c3970981)))) (q (q (ReplayFast.packedGroup 6 0x302c607843b1785139e27389ca82a306cc0a845358a8e18e2002c0a704ba0012291c5231922102c64744c98a6a3232225c44b0bf90ad62bf831900060eb415a85cf0871005600a84c8862f0c5c20243d599de0f5467a437389da141a067c40106e6033a1bcc1ef004e077c10441598a6e05641bc468783aa0ab218ec31d1ad2129a342c46d0d79198e3ef88fd018e26e22dac85708be1dda164c2c90ac21a1206cc46b01b216d436b43b793e611744df42a3876e0a8a321c41d071907de14e830f0e4207da281c2fd0372190a1c6c3dd0aae0e32096cb330cc6140c096809c8c3b187442c4669913a1174448466591ea117446d437f822a043c392426588da15ec17c860d04c90a5e17e82970d9a03341bf46579bba0d0a321c0d30d0d09961dc82648c4b00943124137802a04da1f2c3e50cad03d62bd80f483f315dc0fc415b8b0a056a156c461055900de0be803682f71c4c0bd461385260a544054607838e11fa18ac315119d0f5e17a83d705360d02127c2ff049d0b263008abf01760b222efc54b14a612a22e9c5791049173e3998255070a006a2e2c59104b116961ee876c81732afc05c4581842633a2220c115022e13521adc46d088107ce1ad81f2873f34cc1cf8d348acb0e6c68d45558aaa30441d18d328aab0ea41cd8c128aa70e6c69b451b89d2113a287c57d1b3d12064a689650606249223dc47b13d9109e213848089cf3a244ee447b93be11c44e6415182a211ec57144d58c0e1bc2269c29b1c191326011837c82a714040a986e6896312c425984b51a5912c667784b119ed08b6139822c898313044c8424f8afa119c57240938992024c062824e899737bc5f543778f761ef41c287ac83bb07741bb87008713151c1c444978afe19921fec2ff0c8504a609485de81af154c06b435986b20ff2025c495009500f62d280150672162c2c4857f0afa00f401f868a803b151c00e41878aea2812058c187016100161d180048493060c1244217842e1bda215c5790c251096212842b134d10be4f8845d1379108e4dc845d13d1093e1b3824e8643068c19043f782720a94228853b038d0a9609c8452826b0bdc0118015054a087409a809c878b002c228433f8af215d441042859b6212b20abc96508ba2572095c15701aa04aa0abc3c5067e055c142433f867e0f162b1808302550cfe0ab842302ae0fdc0ab804f09be134c21588170aaa159434e8611097e1dca142c42307ee0cfc217850f078a0a12214c39f1825055e09586eb02562d6c0e8842902ae25ec26f84ca885310a40958b5b03a2013c24b84df0d6d125e02784971031055e02788db02ae245a265c425107509ee13d8e6c826f13a409b87aa892f055c40440998cd2026422c889680970dc42534047808e012c0bc435d8b0205e21aac4910ba60d541ae42d386e60b4a204c375094d0fce2e286b486f7026c48f43538aea21aa169c49106f6102208fc435023d0b0e1f983df07ba237428d83df07ba0b4c3e0428593161ecc4bb850f11950826256837109cd07f623889ec80bf1d6419e818903d1013e027805e81ab03541ba85cf094e125c067405f8d861aa2027c12b03ea0dc46ba82850a021584248835d03fa2d6c02780270412158c1ba842d086a01041a984c70182152c05b84cb00be047c16181e116461be21c3c2fb078e2b92094c38702520e1c26a88328d23047473b81208bab1c2c41f406580ca380a204c54d06f217521b7c46906ee100c200836f019d0dde23483e506f2033c1bb840889b311fc0ce8452825704ac26f84d910c11a3e0d1809c8d0b0a7418786c90c0107de18781f6855b0f7406382ad07e90cfe19f87ad067e117c4b9466b8a6612f2329c2ff0c3f0214236817482a7072c0a9424f88da093a12ac511121a144412a89308a2324ec181891484030c0c10044d589aa264a265c4cb0a2113a626584e8819f132c06741ff899607fa02ec4cb00b9062626581888bab132c35c45b189961c122cfc4cb0b3d160e265861e83d7132c0f545818996175204bc4cb012d08ce26582328537132c14d420989960822152c4cb0549139e26584e689ff132c50344db899629da266c4cb0e950f9e26585b087af132c6c7409d89960272013c4cb004d0de626583e6867f118422e87ae85e70bf4335424f85fe02141518177075a093a0edc2fd08da194a094c4db099a20d2022c5770ae615d40948987133a011407ac54b06f214b407a40458aea26742bb8987025201141f18378808b132c4cb8575133a15dc4c3812912f613fc29285370a762ccc112822b110e13a4022813903fd01162bb89870aea26741dc846502521604179833f0f720d9c46783d7018e076c0228047150d16061738a3c89ff15d44ce8577130e04a41bcc4cb0cc604e4114809c867f04a42c185150b0213fc59188cf0f72031c443833f15f50bce17c82f304c903d626586650926365c1bc80f48ccb0be46cf437986f208ac17585108caf0dbc166464389960214531828908da1c9430f81768c7f0d2c1b6463187ba0b1a310c3dd0719182e2318a3e8c0f0cdc0a7824a8bfb147c64c4089811201a22f3c51f192d16d602685b48bbf177c2f389f509ba26622f3c4d709a226522efc83710be133c43245cf86ea11a437242ab867e0aac28a851b0d2117362198a4e8387125c0e184a88b530a5430884ef0c16) (q (ReplayFast.packedGroup 6 0x182038c105077e001c0898071072e2c32038c04d000e0efc6318071195605340898beb19da00ec030407180e2001c0268c6301fa321c056871919ea06342c1825b072e33bc1ea84150bf6027c066410d815e052437182b2800f04140038cbb024233d40868165195504360038cbb024233d40268c63029e33cc09f81a1021a17440be410d8bee0432003ccf3009a318c0038beb013e05b4655814d047a052a0b6c007075a05b438c8cf4800f0e5c0a58cef19e603e46438399000d063e07c8c86800f33bc1a5804d18c6103c0bf8cf5032e063c003859f0961063e1f880330ec619120bfc5e31af608c2090c04d18c633cc0508183029e120c0d883bf0bee33b470c8231024105b65f5809f02da33c2068c04d18c6064c0cc80d1197505b66798beb009a318c0168b1d16420f0c1e083bf187a33b41d3806900c216b40a3814f029a189c6fb8cbb1956178c2c1868d190e096c19183330d6a33ac16f818f061502c603d8cd10472338c1348237163a2c840588db117d60e8c6778d6916b601f2058c46d0b260be41df81ce80f705b4037405580aa0134631803300f613e4058825b0d1e33aa0b6c04d18c600cc030402b817600ac1e940cb809a318c0a78033190e02b40bf813102da1744065839100ce16e420d85f9049a0fb40d2c6f519dd05b60268c630b7a0e42098c04d18c607b438785d6806f0eb41df83c302da33b461e85bd0b7e389c03880a11bfa16ec01b8cab072e069201bc04d18c61064057831f006e0b140c28130834b05940d241b583da321a0d2ccef00b201346318cf507aa060c0788e9902e6096c6438199013905f60268c63029202bc679866f029505b60268c63078605ae1c88c3c821b043427f8ce2821b05f404e810d04e233aa0a5c3bf19d904fe0d3804d08320472090c39719dd043605481a4821308c42ff866e81e3102c20a813119e503360898bea806300c4070406f9b622faa030c3d9013e18ba026c0cd009a042465d404d81e203340868beb014a0134676803100c2107c07b8c8702fe35d46778b0d00d226142d6841500de17e467a847f08f2067421b8cab0d9e0fb40a58cf1020b0f0c61e40f181e20334590810d17d60294082816b02da19d2082c04d19da03340868beb0062051c61e807b0b7a390475c40f1819a018421a40cd99e60184216813f19ea158c679804d19da033465d848304660ebc1ca8cee819b04140788beb190e0e9c2068984809b013473a8cef024233cc0da8cf5081603320dac121027f11fc07d81a10d2104860308435077e048421e852d027d048607b8c87021a2fac73a812119dd04fe23c847f033a1eaa090ccf5082a0e8c4c240f3877e1eaa066c9850742359c5f54061836a03346778e75163a2c84166852d0a760182066c1b507ca33cc0668ced047e070a066c13f197606d467983ef077e33c41a7812101e62fac1d08263019a33d20f3c3a103cd048609f81b51b62048209fc1b519e604fc1e483bf187a33c408280f117d6321c1d0840f03cf0a1c1ec413f99e633b411f8d51027e03c467a8cab190e103423a8230836b0ffc676810d17d60fbc0848cbb075206d20e1cd7519de0e644c2840f0816321c67a81a108f906d6052803100d216bc2d3863f06da33bc1a48d74832b39d467740d181a232aa0bbc17f02630404643412d8386153a04cc0990bd608dc098800d0259055e14c848f065209ec10041318af6026411b85eb08aa04c417c812f025619d40ca4131813208dc09881e70772108c249865d084d04c60f383b90dce04c4268861c826327b422e89ba825b04b404c842f02ae18743328241129a11744a1412d83ce17ac6af8d5d025a17ac0f38099046e04bc09886c10a1504c62f581e7013208dc0978d56803f007c0bb4099813204ac1db412f84ca0032066c1a108fd02662a480cd013217ac22a8a550afa079a04cc5eb0a1e0262066c5eb05fe19a2032c531035212a425383c91ace0efc00180651be207ea05ac54b05fe021406687250c3e02d40978da11ac61a1408d809b046904be09784930352088c013412f86e20a8a066c541056e0de415b8083036a07ac042846d05fe03340bb812f0262287c1ad83bf000619d215bc08508da0bfc2a5802306e2125416784ab0082164c2bf8364855702140b141eb88da0bfc2ef804b05fe0de40f58725016a187a0f5c0850096077c0f7854108da09140f58273067907ae2a5832703920ccc0f5428185fe28f213fc16905ca183a13ec30304fa0314731860f1c661a0a13ec46d010a0bfc3928177034e0b8a13bc5450555061e2a38575030e146424e426d8896179a119c40b073208c432485c1086108a621b847882730c3c13682290c0208cc09c809c84670c3c16a82c883c308cc36c4047808e0782119c2330daa0adc43b426f852a0a643fa423390be1b544504025803200942bf857b1ace09bc1198e0d000508ce00c8023004a0eb4119843907360cd2137c0191ace0094137830d050200646b38325042220e20fbc55f05ae07dc6d341f583ea39d413b424184fe0902100c4f3040109060ea824104fa19da26ac8cf09de24ea007c33709aa1bc41258033001e01e2109c213043608445f8421397fe084c67345238a463452345ccff081a3222323c6470436084c672464797f608445f6463980b201d41e7864689d7223427588d48bfb) (ReplayFast.packedGroup 6 0x10d40d787e6808700e411381cd01ce142c0e382f5051d00e611784870d7d00de01884650afa00dc24b859315ba0bac17382ed08a21eac29683e307d201341e6836105720df400b8043007101362328031006e125c2be859305da11443d583eb07c60b9c1758add1c36030c043801706c200e601c82730b3e08bc0d082470d8d00e63d5853708ca114459980eb01d100de2928465089a0a9423f4031806e119417b83f708fe00c201bc03105ee11942be84490b260bdc29381c709b62c8a018c225001611942be82f70c1a1132016c1f1000d00ae1ef8092803f11b417f8085003d008e03283868013215c4b189ef1136252c12088f2800f002465d8023000e00aa011c03119da00b41d48bea800f008c6ba8019009a318c0168beb001232ec58e8b21000e1abc1ec80a7187a338c1e5862d0d32021a003c00719e20f440188ced069a16b42fc84c1076100c673a8022805b002465d81131b62002465d818f005a01346318cf319da0fc40038cf1069a00ec0048cbb074a37bc61e836d0c7a19046fb80910bc6129467a8cab032e0d841eb833b079900b6003800919762c74590846d05a20f32011c031001232ec011800719e233bc1a7804d18c603e45f580fd005a33cc0f383a1187a02341e485a70b3a33b2018c0091976008c0c98cef006233cc205847f19e900c60048cbb01fa008e67780091976321c0118031081e044c67940318046321c677803719ea002465d804d18c6044c679817f006100de0048cbb032e167c677800719e20d3c1e78c87009e0e3c01b85d70ca20ecc24783ed0bba0254011804d18c602b402c807516362c7c67b84fb0972138c0208cd1007215b40e0805301ba32aa029c059000e33c403a804d18c602b41a780390ada06f40048cbb032e0f3c32883b309c20fb421b805319d6062c02a81bb009a318c01c8dcf1c4e002465d814702be032461e81d301010156191830b05be39a2029c2ef1c1900de643804d006e318a027c04d18c619246bc803781c6061438682b11956192c6754023990e33bc0038cf1009a318c5f5802d006e013c01185c6809f2fac1d18cee806f321c677800919761054015c0fb19e9008e324864d1af216dc0448172801300ac02a80090306001c678804d18c601bc0118c3d01420e4403385bd0b7211c46fe80ed03da014c01b8c86804700ac02a804f0012060c0038cf1009a318c0118cef013e18e40348dfd00c62c32011c02300f501a602a804d18c6013c676803b0012060c0038cf1013e18e470c8e4100d101be03d800719e2013c676834d009a318c00483d100e230f40118cef0e0601fa034c0690b8e01bc5f54023800e2c74590802280e30d341c886890761008e6ba835f0032008c1e5859302ce01c203fc055000e33c400483d1030601d402c809f1d3101ee0038cf1009e33b41a68009009a318c655843b02ba17a403f821880e304f436f808680c7040407881b48057001c678804f19da00240d3804d18c62c745908cf300c632ac03d843700e202ec1e982f90caa00aa03dccf3009a318c0038cf10012013c676806319560f441a6807100f619c4124407b833211bc0038b1d1642102c5358cef1aea0e541af849b065e0fcc0a24063815e052421d866f0bca057202ac05500c62fac0d2806f81e20022031c04f19da0ea4031825b009a00240d3809d0232001c67881990c66034202ac04f19da01545f583a91309015602a8c8704b6013c676804d18c601bc0578cab0332186467789850732022a037c055190e01bc671825b009e33b4004804d18c6142467b826719d6067c30c8cef00f60424045c10119e501ee0268c63028e053c3918c3c80df097c1308ceb0d2633da02ac04d18c607b402a8beb0262032a02acd790b66022c0278eb919d9013e02a8db117d60e8c0ca403782022faa004ccf5006e001c6788009079e33bc0378cf3009a318c73a8ced07e201c40d083951aea12ec01185c312f2013c0774071809a069c08e406f99e639d41d28cec806336c46764009801233dc01b8cf5034e01342cf81a10239002603d8ceb0302001c6788075009a318c133800919da00c461e8033014201c40378053014901c60048ced006e33cc058807117d502c60188c3d009a318c0a780a1001233b403d8ceb04ce13dc0c0800719e201d473a8cef00b23a647138041016201e2052cdbb01c100c600483c919d9002603d8ceb04ce060401b8cf3000e33c403a804d18c60fc40188beb014a002436e80ca814b001c6788075006e33cc03d8ceb0302099c0188beb009a318c6f78c3d01421c3c74c403180a60e9c0528dbb006101ee6d48cf480e30e840ca4055809a318c1e48c3d029e01ea01bc07119ea00dc6778055073633b2065cdef1879015667a8071000e33c401b8cef079e013463183c9187a02840a780cb0202015464340cb87462faa038ccf5009a318c03880cb17d600b405280690b5e389c1e4816a819736c4038c071013f028405284cb187901c60038cf1006e33bc1e7834f19da01c42fa85d70b5e0134631803b00b201d40348beb02ee3a6412d8101190e02b406f809d0d1e06746758cab060e38fa02ac055019501c6328800719e208a41d84037809a00da030c4d908f100de6ba839508f211941a88afd0869001e1cb83c3187a01c465d804d18c6053c1df8ced0076001c01b8beb161a))) (q (ReplayFast.packedGroup 6 0x1d545358477000a0b6c21e852b09520d5c253852900960bcc059800f051605ec05c81f50366081c0038029006602940458790809b00d423b800505b610f429584a906ae129c29482f30166003c033828b023206dc04e4035801e001430a403380fe1f22007c0050a161bfc0fa829f01cd00160028493016202f4002c1ef0952129c02a80b700ca164417f8251009a001400784e90d95003e28584a9077e050452c86ff013607d42834005809a12a403282510a16129c6d88e7504ae0bfc2c8858b016e008c1b3805500b207bc11b851b001e1bfc096803301760012019c50b09520744096840903ea10642a58099006a0c4403d82130496159c08a810f06ee14f419b86f105860a44153803300f2197c05585bd0bde174415480c8801f36c42858367095207442a5852d0a760fec1ac8569087a07cc04c86ff083200d408a80ab025a003c03d833704961bc416180790066197c2de85ef0ba20324277864f0f310136032824700c1001618c8db11cea11e41df80ad0e662614026800480cb129c1e380650ce902b618c80ad0c8e001420d8848815b19e439a841b015a083c0578c2508762f2202cc0b70dfe016205ec49300b902de112805c80c3164405b84a9095a14dc1df8060816f094428580b709221a9a05bc591094e0efc03081df03de13a423c405d8046033425484a700ba030c1aa855d0ac20b74095824510da36c4188405d957e072c2548041094e15fc0f7854b053a158426382d300ba02dc06080bd01ca37c457e811e81a3022c47f40cd8922030e073854b0dbe142c12283c7095900d620c80c3019a0a0c01a876c819b033447a40cf9bde058a046c27306e5022e045808c806b00d43b740cd806a1ffa065c28f0a15030e4d98035107502ee0ac80cf080502e62a4843d00be105c296852b0952129c1ab800b08ca0efc35140b183de072437c82890a1502be4c38853015e137c4f140af816219b40fa80af13b902c64ef84d710a502be4c384dd10a502b610d8580814f15ac15740a5896a34aa00fc0c5003d020e04181e28103020447a40a1838a096204fc221004d02565478a910b25024e06b89d080ff01fc3eb406b83aa076403586ed0b362232044c4690cd6100a024c37d00920962043c1d9010d00b6044802c81230bf4339408d939a24ac4dd87e313360f74230841d02a9022e3f180c7137501a603487d0811309d41358340810f075444940819cc6253203fc4710f9d013e16b81fa806b1bfc2198099009e07d401a8839063a01fc40484a70a5610f408b810307f2122c34d84191032022404080868113129c245869b011212b40e882930ab6193c30786170ade176c242841308220ea45dc407f907207d420c836700fe24d42548537091614ac21e83f9010e022404087f5100a1ff42ad83850c861984137846f08e21fdc5158800810302240fa85490116205c40780810c85022e04484190ab60a4c0458621108607e441e8551049e206c0ab87ec8117218c1c68844811315dc2ba833f0cfe2142043c3f90ff2209c406882b07ba1c7c2ba808680ff0d9c20c81d100fd021e2e5851c81033684309407f903221244048a4b0e3d00d62198099009e21243bc882d006a2022027c75508322064404829305b610cc21e88490a5214ac25481d1055a0bcc3bc4035835a031c1c0865f0be617842f7832d06561a8401a82ae808f0ce42c585890236011c740804f03c901ee087844080eb117c11c823b00b501c614681631bde02e202cc1f513da008c47a807105ba0e5403a8059010202644d9807b0aae156448c407b929a01ec1ca8599010e0c6404485790a8e122c28b84a9094e16a40e883670c3613bc03f82bf0c2e10640d5884a8113022426b884a811315e41ee864307120d9c30783e10959021e4a6807b09ae204a040c02300e20b7421981dc80ff0b0415f851f109501ee2bc8547122620c44c2898b0ab20afc30d861100f616a203ac94d00b2008c47a807105ba151c1238075122620c44c2898b131a156415f848f0c3618440a1807b89de0f740e885cd136501d6011807500b2019c23c81ef0aaa0efc23f804b026e0de203ac383034629fc285405980ea1a6c02c84ac80eb008c47a807105ba0d9c2a584810dbe115403a84a9126a173424589b313da01ec40984d7122501ee14989f11322271c2ba864280eb1204112805880e307bc1018007025601c421e852b0952129c03a805981ce016203ac225063212046b486fb13d901c61c5892280470cf40f7807500960de401180710d3604d437c4075867a141404e833d00ea18ec0f7831302c101d60db85b080e30cf413c85070af60e1c34d406f8dce140424c83970c5100c6112803080d3031c4d9406780820a12002cd3b1a1e305469b8cfb079e0012031c0c704ed0166122850a80ab143425440538042121a027c25100ca2b92026c3ab0851010e093827e8063180c579400b806211942be800b03c62b9407a804305da0f12021c00b0062078c07a837b08fd00e60e280388017002c021813b0411010e00584a9095a14dc079403783ae218445181d511f9002e01b83b9008611240054043806204bc01b83b908ca0ed400583630072089c0e681710afa0f0c1df809d099a071c2c78aaf00861574272812b09ee142421f804d0802182c10b80c50b6a201c0c38868809b008400b80db085a) (q (ReplayFast.packedGroup 6 0x2aa01fc4ef00ce0aba013c02700860152013c493035205a4021860f00d238cc111892d024a0104036803f004d02e66958caf0876349a054c1fd1399024e0608c6a80af024c02b8d58813f13f4064409d80d201b204bc0a90185018600c82cb01ca0182033c0b9018e02f2020c04100ce01b202ec2f908d6017404a806d04560364033809680e711b410e82f900ba194c10584cd013a01cc020809e81cf012407640cf80320b2a060cba5006a31b2054c0bb018e02b2047c0a9011e1574219856881530dd4007408f811e0dd4094408f815202bc0478866815f001443040a9800a017c03c89f6805f0254017840281430284047805f1029028640b8079124d00d61ce8034811b0e8401a4085874600d203dc421006901ce22780ae80db114c0574069877202ba033c3bb015d017609980ae80830fa4057403f87d602ba01dc467015d00be23180ae805715f4057401b88b200aa00cc0cb08be02b2005c03f005e00fc37f805d0cb21424002800b022e00d402086f70575002e002800b006a135c267884c8017002c009c3850069002e0028db10dfe00fc036801900ba19642b880ff0216002c00d85090026019c1368523063216ac0c482df03fe066c01d8d4919fe31e46658c9f19660974054814900e611cc42c403b83c600ec2068c851906120c29c403b98f633346a08cb507e200ec086406787ce021200dc50900360f9c264821119f1002e005805f89ae00d200dc52304221a2c680400b8dfe006433c8569007e01b4002805f001602bc01a838500361084304405f8a5e14b423f84790c0e08540ce859109da114a02ec01900261854285403f875e045c57e402f90ce00d426e800513ed006600986ff1b62110c08b80351ace010457e801700da080c00c8007045a12c443384a3041a0e6c66d401b899e215200cc443022e044c17a829b0685004e009805f022e110a009c01305ee1bfc6d88019022e01046f78afd04b201b41038509001611e4258847b006a34ac1cd8d248033004c17b857f0dfe36c400283af0ad215c403682070a5a14bc085840500ce002c3038035044a03fc073801b003211ec626802f084235241cd8d44805f01a447a401b939a1b6c26784e680331b6c1c2872709661a2a009c6ff1b6200146b380411bde005c00c803f1aea0174284802f00360c5c009401b898a0c6408b807b0962006a009c02f098a0c640098085806a0e7c1d2855280f700d408b85651a39017628585c502c202341e64013806a1ccc2e787350612004a02cc29505260302011c22500ba003e01a80ed09ba0372001c04701120bec011800f019e000c0b1862500b20f0403d86e7010901ee17d8089051a000c05084d30c7606dc2cf833c80b30164032857d0911000e17d83c3079601942be8339000602bc18d8000801f01ec17d828d0046003c00c83c90cf5033e03d843481130104067407b851a0bec0c8807b011202bc18d84bd067237941e18def000102260f4863b05f6041c08a8088803b06b400e40f18256048a076c12b13f9018e095806280c304ac03040938256024a004c12b001103ae0958a0081d304ac0f040e58256130a02bc12b00ad038e095894481c304ac3bb40df8256236206ec12b10d9036e09588aa81af04ac4b740d38256255a066c12b13a1032e09589f2819304ac49740c3825626fa060c12b121102f60958940817704ac48240b982561e92058c12b104502b609587e6815704ac42340a58256280a047c4cf0069014e029808e813b0a84057409587c602ba045c7c3018e268a03ec4eb018e01f2042c151006901fe4fd88a312a201fc4b44047808e019a03fc24111f901ee02383bc80b70bfc03240478556162417e81b9008e06e42c4857d0afe0bf402d8344808f094c023817480b7021414b401d80ea007402d40758b0a056c35085ed0b92364431b82af00ea0cb203cc4dd006901de6928d21087632b200fc01f1cc50046008863480cf00446b140658022164a031c905052a255a030c909080e13f202cc0111479015623280ae809f004456e403d809e00f46b3404d80223682025c4f50a8501261b58034808b1b7c008c05500961064026858f008a00446f7805504b20124025c04500820114008858d0a96163c6f78d6704b200fc03081170222012c5898a7500b22bfa030c0110b1e0964022858d0a962d44584809514ca044c578805982f2199a025c045022e012a02ac0410089012e0858a9c808b15242a6804b006a0da4022842d07462dca022c369006a012c73a83ab0089013638b8b12809715242a68369085a2902024c0350a9a109403b40118a12152c2a481290092152c2a4862b0dea04ac00881e303c22882024c54d0a9200d40248e75075610d402240498a96152409485090c5501161d48b68806b012401a82d90096266c57e8048806b012402682e112b624544c8804d0092152402288cf0a8e0a4c002806f132e267427880350f72117c28984470a4214444bd82f1062900d60248005132e24544678293064615246d08255127609f43408034809b012c4cd402d895e00b2025c049000a265c2688838809304ac4cf4035862a1352019c46d05fe0214140821f0022298c050835d01a61c6a014c46100c5003e2d08048800b1bfc014800f048e00140fa847f01360854065402985b6003c05c8478801f00d4221804d01fa) (ReplayFast.packedGroup 6 0x2400580110006005c003800d00020012003c011001e001c00540118032005c4fb400b802a1f7c0058011002a004c01680c708c2006400d8929097e185c2e583f507ba272a00dc419001e27da00ac0150022006400580d0802b004400980110132003c20c8003005a012403c801b0eea031c00a8028803700440248099001e1064016857509e200a42d286228033017c002401780f20012008c01108d2006c296808f0801001e1bf800b0056005c00e8021020200bc07b8011072a002400280070082007c01d805b03c61112003c0050056005c00e8021000e29ac07e80f7020200441ca8009045200640b7801f18de009c050401987860f2401140178056005c236803d03f6016c0268207003200240f1803d088a00c41ca8c05010a347200bc01d0022002404c802b002e00140508013003a106401a8293006e14fc0128032806f017c4e6403591fe134447e40178056031400b8005003f001c00f80131166031c3ce401f83e2034200bc2050406007c00b8596806724841ed89c08003000403f400380de000a018c0010cf100be00082b4803f00046b7401d8ae2000a00dc569000500660008318802b128401940118866000a002c0151092006c0028779002215dc00c85d28023000c0028779002a212400880950145006602e800c8023000c00a88490866213c42c84710452115c00d87f3101201ec69882d910320a4c02580ae800b000c00d80151092213c42c843308d20074062802f080608a4238852d0a6614ec00283af006e078c0088018803b000400a8849105a2164404801b0fe611a40d6845f00ea007422d857706a602fc04a81250139006e00d80151092000c219822306dd006e00180151092006c174877880370004001886b000a21842788353002a2124404854710b220b42348513008a090c33c40158006202400a80c700622164002884f0b36029c4128045006d00564278779006221641ee841b001200542b985d305f2019200ac03110c2005442c845d1012151c1638595018a364400d803709de0134412401b90b2202422e85470b0e17c42ca8d910b4617642e5801f00360ff40398824806300c4000803510b21174404882d035a213c20d8d9d0c0900d6427885908e20152018c46d0ef1005600184f509e21fcc435857b14a9004e0018849000a01e44dc400b8dfe000a000c00305b6002c427800b007221240018013001600e404c8001002a001401a4015802a002c000802d0cbe17bc25f87788027000c00a800b0072026401684430832010c00940158006002c01c80990886106400a803f008626cc40983dd03ee00c201fc01500162064001803f001607dc000802d008e1de40b48824808f002c01c8848807f000400580390132185c2e58009109200d6001802d0886106401f40158006002c01c8001005a110c20c876d107620440fb881d037e0124004884c80270f6c4d9400b800600140018079005600040168443083200e4028804f00a6002c1b38d69002a336c0598c5b008e004c3ec82831369002e00180510056002c01a4053800600b401c81d50a72021c27580530a7e01ac0fb887c80a700b401c807c80a300ac01c800103c60c1433e862501120c040d98663012500d61ca8034809f00ac0384047805a00e40454043800200b401c85d480832e940428c6c807f1c7c30280490ee100f60058002806b336c66c803517c10096024848c8003000c17e846d03b6011c179803d012206e4281834700060b6c0128d6700a6000408c402d800600b400288fc805b01e4404402b95fa000a000c00306621b1433a8321005a00ac25b8000807311dc0014023804601da019c49f05790086102820301360084077402d83361ac432b402783e202a2011c5fd006a02e200cc00319be3384046800b17cd003e1d7800280130014001c00f01aa008c00482fd005a02ec011804d0032002416a805901ca02640288003004e16546c882a903a203a4254848b00ad00b6015803b00c9008e04b800900320b5406680230012009c030804f00aa15dc016402381320024001802701be008c47a402d8132009c04f40238702106c32f86310bde145405d80db0726037200cc033013202ec01181d100a2009c00c80090006008c06e803900120bd409c80c9005a054c0754033804600240018082804702ec06e80090006008c0ea80da8047008c5858099004e025c29a40238132009c026842b01a5006607285870bde00fa004c0bb003200240618099004e01442bc85a30b96033438f841b0195006600c804d01a500660048027018600a4056400981ae030c05d8019001202d4073400980320d9c013802301ce013434d800880470134072845d06ce008c03185208047074425680e88033009c00c80230186032c05d80db012e00cc29a801d03aa0382019c515019a0374056841b0d0d008e061802301ca014405d8019004e00cc2ca865b0082019c1c080e28083009c00c80bb012e0b2a019c0230176009c4a68097019d009e01380ed09ea036c01180d3019a030c01380ed09e2029402080330159010605d80c70b36032a013c027014a13cc02080b501b5010606180cb008602ec06685850836030c1ee8041015a031c2cd80d28087009c05284f30046036a013c027053d0106078803187ea2b5c0404027806202dc07580bb00be02d405880e1004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22982 : (runProg 6 (evenMask 217) (s22982,get4 s22982 0) p22982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s22982 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5080 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5868 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2183,Z6833,Z2183,Z2183⟩,Z3505⟩,⟨⟨(R Z272 u38 38),Z5243,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1203,Z6110,Z1203,Z1203⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7194,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3778⟩,⟨⟨(R u76 Z581 76),(R Z5413 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1553,Z6340,Z1553,Z1553⟩,⟨(R u120 Z2852 120),Z7615,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5676 u100 100) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1767,Z6692,Z1767,Z1767⟩,(R u62 Z3181 62),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5111 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1054 85),Z5974,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z2247,Z6866,Z2247,Z2247⟩,Z3594⟩,⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z6160,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u52 Z2573 52),Z7275,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3861⟩,⟨⟨(R u76 Z597 76),(R Z5488 u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1605 u127 127),(R Z6412 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2950 121),(R Z7742 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z5754 u107 107) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z6735,Z1827,Z1827⟩,Z3324,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5151 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1098 u21 21) u30 30),Z6014,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨Z2318,(R Z6994 u28 28),Z2318,Z2318⟩,Z3637⟩,⟨⟨(R u65 Z431 65),(R Z5348 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),Z6218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2660 u116 116),(R Z7446 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4074 u100 100)⟩,⟨⟨(R Z649 u69 69),Z5549,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1654 u128 128),Z6524,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7800,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4603 u107 107)⟩,⟨⟨(R u1 Z819 1),(R (R Z5796 u107 107) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6764,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3378,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z6052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2367 62),Z7096,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3716⟩,⟨⟨(R Z515 u12 12),(R (R Z5388 u90 90) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1469 u21 21) u30 30),Z6272,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2719,Z7561,Z2719,Z2719⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z681,(R (R Z5631 u63 63) u127 127),Z681,Z681⟩,⟨(R u65 Z1701 65),Z6592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3059 121),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5834 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z6796 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z5942,Z971,Z971⟩,⟨Z2188,(R Z6841 u28 28),Z2188,Z2188⟩,Z3547⟩,⟨⟨(R u7 Z304 7),Z5269,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),Z6118,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7220,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3805⟩,⟨⟨(R u76 Z585 76),Z5429,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1574,(R Z6362 u28 28),Z1574,Z1574⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7631,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4350⟩,⟨⟨(R u7 Z720 7),(R (R Z5687 u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6716,Z1788,Z1788⟩,(R u126 Z3198 126),(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5119 u84 84),Z35,Z35⟩,⟨(R u85 Z1064 85),Z5980,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,Z3609⟩,⟨⟨(R u7 Z342 7),(R (R Z5309 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6178,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7303,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3873⟩,⟨⟨Z620,(R (R Z5498 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6424,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2954 121),(R Z7750 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨Z762,Z5766,Z762,Z762⟩,⟨(R u52 Z1834 52),Z6741,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z3333,Z4987⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1105 85),Z6026,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2336,Z7018,Z2336,Z2336⟩,Z3647⟩,⟨⟨(R Z461 u12 12),(R (R Z5357 u90 90) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1388,Z6232,Z1388,Z1388⟩,⟨(R Z2664 u116 116),Z7468,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4094 u112 112)⟩,⟨⟨Z653,(R (R Z5565 u63 63) u127 127),Z653,Z653⟩,⟨Z1659,(R Z6538 u28 28),Z1659,Z1659⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7827,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4642⟩,⟨⟨(R u65 Z847 65),(R Z5805 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6775,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3386,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5188 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6066,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7124,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3729⟩,⟨⟨(R u76 Z520 76),(R Z5395 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1476,Z6294,Z1476,Z1476⟩,⟨(R Z2741 u21 21),Z7584,(R Z2741 u21 21),(R Z2741 u21 21)⟩,(R Z4182 u84 84)⟩,⟨⟨Z692,(R (R Z5642 u63 63) u127 127),Z692,Z692⟩,⟨Z1714,Z6614,Z1714,Z1714⟩,(R (R Z3118 u116 116) u128 128),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5842 u63 63) u112 112) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3449,(R Z5059 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5093 u84 84) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u52 Z977 52),Z5960,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2200,Z6848,Z2200,Z2200⟩,Z3564⟩,⟨⟨(R u7 Z314 7),(R (R Z5276 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R Z6132 u28 28),Z1235,Z1235⟩,⟨(R u121 Z2535 121),Z7245,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3824⟩,⟨⟨(R u76 Z589 76),(R (R Z5445 u100 100) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1581,Z6380,Z1581,Z1581⟩,⟨(R u57 Z2941 57),Z7705,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4402⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6723,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R u126 Z3209 126),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5994,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z2267 u12 12),Z6925,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3614⟩,⟨⟨(R u1 Z398 1),(R Z5323 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z6194 u28 28),Z1341,Z1341⟩,⟨(R u52 Z2619 52),Z7370,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3877⟩,⟨⟨Z632,(R Z5509 u100 100),Z632,Z632⟩,⟨Z1634,Z6446,Z1634,Z1634⟩,⟨(R u121 Z2958 121),(R Z7763 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4567⟩,⟨⟨(R Z780 u12 12),(R Z5772 u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1893 u38 38),Z6748,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3353,(R Z4996 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5168 u84 84),Z88,Z88⟩,⟨Z1113,Z6034,Z1113,Z1113⟩,⟨Z2345,Z7061,Z2345,Z2345⟩,Z3663⟩,⟨⟨Z473,(R (R Z5373 u90 90) u107 107),Z473,Z473⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨(R u52 Z2670 52),(R Z7491 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4114⟩,⟨⟨Z665,(R (R Z5576 u63 63) u127 127),Z665,Z665⟩,⟨(R u1 Z1677 1),(R Z6554 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z3020 57),(R Z4658 u112 112)⟩,⟨⟨Z864,(R (R (R Z5816 u63 63) u107 107) u127 127),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5201 u90 90) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6076,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2402,Z7141,Z2402,Z2402⟩,Z3752⟩,⟨⟨(R u76 Z573 76),(R (R Z5399 u90 90) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u85 Z1490 85),(R Z6310 u28 28),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u62 Z2777 62),(R Z7591 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4254 u90 90)⟩,⟨⟨Z700,(R (R Z5663 u100 100) u107 107),Z700,Z700⟩,⟨(R u102 Z1744 102),Z6632,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R Z3123 u116 116) u128 128),(R Z4915 u84 84)⟩,⟨⟨Z926,(R (R (R Z5849 u63 63) u112 112) u127 127),Z926,Z926⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,Z3458,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z986 52),Z5969,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2242,Z6857,Z2242,Z2242⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R Z5292 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2544 121),Z7262,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3840⟩,⟨⟨(R u76 Z593 76),(R (R Z5474 u107 107) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1601 u127 127),Z6408,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2946 57),Z7719,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4450⟩,⟨⟨(R u71 Z742 71),(R Z5700 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6728,Z1820,Z1820⟩,Z3319,Z4952⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z6002,Z1088,Z1088⟩,⟨Z2304,Z6942,Z2304,Z2304⟩,Z3619⟩,⟨⟨(R u65 Z422 65),(R Z5336 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨Z2630,Z7412,Z2630,Z2630⟩,Z3951⟩,⟨⟨Z641,(R Z5526 u100 100),Z641,Z641⟩,⟨Z1640,Z6504,Z1640,Z1640⟩,⟨(R u121 Z2962 121),Z7779,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u76 Z796 76),(R (R Z5778 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1905 102),Z6757,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3372,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),Z6044,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u62 Z2354 62),Z7078,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3708⟩,⟨⟨Z484,(R Z5380 u90 90),Z484,Z484⟩,⟨(R u76 Z1430 76),Z6260,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u52 Z2680 52),(R Z7523 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z677 u30 30),(R (R Z5589 u100 100) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1694 65),Z6570,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3033 57),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z879,(R (R (R Z5822 u63 63) u112 112) u127 127),Z879,Z879⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3425,Z5042⟩⟩,⟨⟨⟨Z268,(R (R (R Z5207 u63 63) u90 90) u127 127),Z268,Z268⟩,⟨(R u71 Z1175 71),Z6100,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7154,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3760⟩,⟨⟨(R u76 Z577 76),(R Z5404 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u126 Z1536 126),Z6322,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2837,Z7598,Z2837,Z2837⟩,(R Z4290 u90 90)⟩,⟨⟨Z704,(R Z5670 u100 100),Z704,Z704⟩,⟨(R u102 Z1757 102),Z6652,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z940,Z5858,Z940,Z940⟩,⟨Z2162,(R Z6829 u28 28),Z2162,Z2162⟩,Z3472,(R (R Z5075 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z5871 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2185,Z6835,Z2185,Z2185⟩,Z3531⟩,⟨⟨(R u102 Z291 102),(R (R Z5246 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1205 u56 56),Z6112,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2461,Z7195,Z2461,Z2461⟩,Z3780⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1554,Z6348,Z1554,Z1554⟩,⟨(R u120 Z2855 120),Z7619,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z5678 u100 100) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1770,Z6708,Z1770,Z1770⟩,(R u62 Z3182 62),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5113 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1056 85),Z5976,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2248,Z6870,Z2248,Z2248⟩,Z3595⟩,⟨⟨(R u7 Z337 7),(R (R Z5302 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6166,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u52 Z2576 52),Z7287,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3863⟩,⟨⟨(R u76 Z598 76),(R Z5492 u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,⟨(R u121 Z2951 121),(R Z7744 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5755 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1828 52),Z6737,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z3325,Z4975⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5152 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),Z6016,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2320,(R Z6997 u28 28),Z2320,Z2320⟩,Z3642⟩,⟨⟨Z436,(R (R (R Z5351 u63 63) u90 90) u127 127),Z436,Z436⟩,⟨Z1372,Z6222,Z1372,Z1372⟩,⟨(R Z2661 u116 116),Z7454,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4083⟩,⟨⟨(R Z650 u69 69),(R (R Z5550 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1655 u128 128),Z6532,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7802,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5797 u107 107) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6769 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3382,(R Z5023 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5183 u84 84),Z141,Z141⟩,⟨(R u7 Z1146 7),Z6060,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2380 126),(R Z7097 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3719⟩,⟨⟨(R Z517 u12 12),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1470 u30 30),Z6280,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2722,(R Z7578 u28 28),Z2722,Z2722⟩,(R Z4166 u84 84)⟩,⟨⟨Z683,(R Z5636 u112 112),Z683,Z683⟩,⟨(R u65 Z1703 65),Z6600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3071,(R (R Z4718 u63 63) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5837 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6799,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3443,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5088 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,Z5954,Z973,Z973⟩,⟨Z2194,(R Z6842 u28 28),Z2194,Z2194⟩,Z3548⟩,⟨⟨(R u7 Z305 7),(R Z5270 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),Z6120,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2507,Z7224,Z2507,Z2507⟩,Z3806⟩,⟨⟨(R u76 Z586 76),(R (R Z5430 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1577 u63 63),(R Z6363 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7693 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z5688 u100 100) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z6718,Z1789,Z1789⟩,(R u126 Z3199 126),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5123 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1067 85),Z5988,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z2256,Z6894,Z2256,Z2256⟩,Z3610⟩,⟨⟨Z387,(R (R Z5312 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z6180,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2611 u118 118),(R Z7322 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3874⟩,⟨⟨Z621,(R (R Z5502 u63 63) u127 127),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6428,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4554 u107 107)⟩,⟨⟨Z773,(R (R Z5767 u63 63) u127 127),Z773,Z773⟩,⟨(R u52 Z1838 52),Z6742,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3341,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1107 85),Z6028,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z2339,Z7046,Z2339,Z2339⟩,Z3649⟩,⟨⟨(R Z462 u12 12),(R (R Z5358 u90 90) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1389,Z6236,Z1389,Z1389⟩,⟨Z2665,Z7470,Z2665,Z2665⟩,Z4098⟩,⟨⟨Z654,(R Z5570 u112 112),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z6542 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7829,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6780,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3388,(R Z5029 u112 112)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5189 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨(R u71 Z1161 71),Z6068,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2393 126),(R Z7129 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3733⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u85 Z1478 85),Z6296,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R Z2744 u21 21),(R Z7588 u28 28),(R Z2744 u21 21),(R Z2744 u21 21)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨Z695,(R (R Z5646 u63 63) u127 127),Z695,Z695⟩,⟨Z1726,Z6620,Z1726,Z1726⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4909 u84 84) u100 100)⟩,⟨⟨Z917,(R Z5845 u112 112),Z917,Z917⟩,⟨(R u121 Z2128 121),(R Z6808 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3451,(R (R Z5061 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5095 u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z980 52),Z5962,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2202,Z6849,Z2202,Z2202⟩,Z3566⟩,⟨⟨(R u7 Z316 7),(R Z5279 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z6134,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),(R Z7250 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3830⟩,⟨⟨(R u76 Z590 76),(R (R Z5447 u100 100) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1582,Z6386,Z1582,Z1582⟩,⟨(R u57 Z2943 57),Z7708,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4407⟩,⟨⟨(R u71 Z736 71),(R Z5693 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6724,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4948 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5132 u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5996,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u76 Z2284 76),Z6928,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3615⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z6196 u28 28),Z1352,Z1352⟩,⟨(R u52 Z2620 52),Z7379,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3878⟩,⟨⟨Z635,Z5517,Z635,Z635⟩,⟨Z1635,Z6448,Z1635,Z1635⟩,⟨(R u121 Z2959 121),Z7769,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4570⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5773 u63 63) u112 112) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1894 u38 38),Z6749,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3355,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z6036,Z1114,Z1114⟩,⟨Z2346,Z7064,Z2346,Z2346⟩,Z3668⟩,⟨⟨(R u76 Z477 76),(R (R Z5375 u90 90) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,Z6252,Z1393,Z1393⟩,⟨(R u52 Z2674 52),Z7494,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z667,(R (R Z5580 u63 63) u127 127),Z667,Z667⟩,⟨(R u1 Z1678 1),(R Z6558 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z3021 57),(R Z4666 u112 112)⟩,⟨⟨Z869,(R Z5817 u112 112),Z869,Z869⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3417,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5202 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z6080,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2406,Z7145,Z2406,Z2406⟩,Z3754⟩,⟨⟨(R u76 Z574 76),(R (R Z5401 u90 90) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1496,(R Z6312 u28 28),Z1496,Z1496⟩,⟨(R u62 Z2781 62),(R Z7593 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z701,(R (R Z5665 u100 100) u112 112),Z701,Z701⟩,⟨Z1746,Z6638,Z1746,Z1746⟩,Z3124,(R Z4916 u84 84)⟩,⟨⟨Z928,(R (R (R Z5852 u63 63) u112 112) u127 127),Z928,Z928⟩,⟨Z2157,Z6812,Z2157,Z2157⟩,Z3469,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5105 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z989 52),Z5970,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2243,Z6859,Z2243,Z2243⟩,Z3574⟩,⟨⟨(R u71 Z330 71),(R Z5296 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),Z6146,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2547 121),Z7265,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨(R u76 Z594 76),(R Z5479 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1602 u127 127),(R Z6409 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2947 57),(R Z7733 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1821 52),Z6730,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z3320,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5148 u84 84) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z6004,Z1089,Z1089⟩,⟨Z2310,Z6960,Z2310,Z2310⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R (R Z5343 u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1360,Z6206,Z1360,Z1360⟩,⟨Z2631,(R Z7413 u28 28),Z2631,Z2631⟩,Z3959⟩,⟨⟨Z644,(R (R (R Z5531 u63 63) u100 100) u127 127),Z644,Z644⟩,⟨Z1643,Z6508,Z1643,Z1643⟩,⟨(R u121 Z2963 121),Z7783,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4590 u107 107)⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5782 u63 63) u127 127),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1914,Z6758,Z1914,Z1914⟩,Z3373,(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5178 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z6046,Z1129,Z1129⟩,⟨(R u62 Z2358 62),(R Z7085 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3710⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),Z6262,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u52 Z2681 52),(R Z7524 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3034 57),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z882,Z5826,Z882,Z882⟩,⟨Z2083,Z6792,Z2083,Z2083⟩,Z3427,Z5043⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5212,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1182,Z6104,Z1182,Z1182⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7155,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3762⟩,⟨⟨(R u76 Z578 76),(R Z5406 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1541 126),Z6324,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2838,Z7601,Z2838,Z2838⟩,(R Z4291 u90 90)⟩,⟨⟨Z705,(R (R (R Z5671 u63 63) u100 100) u127 127),Z705,Z705⟩,⟨Z1758,Z6664,Z1758,Z1758⟩,(R u126 (R u121 Z3155 121) 126),(R Z4921 u90 90)⟩,⟨⟨Z941,(R (R Z5859 u63 63) u127 127),Z941,Z941⟩,⟨Z2164,Z6830,Z2164,Z2164⟩,Z3498,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5083 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),Z5902,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2186,(R Z6839 u28 28),Z2186,Z2186⟩,Z3545⟩,⟨⟨(R u102 Z293 102),(R Z5256 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1206 u56 56),Z6114,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7208,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3782⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1555,Z6352,Z1555,Z1555⟩,⟨(R u120 Z2858 120),Z7622,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z6714,Z1773,Z1773⟩,(R u62 Z3191 62),(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1058 85),Z5977,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2250,Z6878,Z2250,Z2250⟩,Z3596⟩,⟨⟨(R u7 Z339 7),(R (R Z5306 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z6172,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2585,(R Z7297 u28 28),Z2585,Z2585⟩,Z3866⟩,⟨⟨Z599,(R (R (R Z5493 u63 63) u112 112) u127 127),Z599,Z599⟩,⟨Z1614,Z6420,Z1614,Z1614⟩,⟨(R u121 Z2952 121),(R Z7745 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4494 u100 100)⟩,⟨⟨Z754,(R Z5759 u107 107),Z754,Z754⟩,⟨(R u52 Z1832 52),(R Z6738 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z3326,Z4977⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5153 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1103 85),Z6018,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2325,Z7009,Z2325,Z2325⟩,Z3644⟩,⟨⟨Z440,(R (R (R Z5354 u90 90) u100 100) u107 107),Z440,Z440⟩,⟨Z1373,Z6224,Z1373,Z1373⟩,⟨(R Z2662 u116 116),Z7461,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4086 u107 107)⟩,⟨⟨(R Z651 u69 69),(R Z5557 u107 107),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1656 u128 128),(R Z6534 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7812,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5800 u107 107) u112 112),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u102 Z1957 102),Z6772,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3384,(R Z5025 u107 107)⟩⟩,⟨⟨⟨Z160,(R Z5185 u84 84),Z160,Z160⟩,⟨(R u7 Z1148 7),(R Z6062 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7100,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3722⟩,⟨⟨(R Z518 u12 12),(R (R Z5390 u90 90) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1472 u21 21) u30 30),Z6284,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2731,Z7579,Z2731,Z2731⟩,(R Z4170 u84 84)⟩,⟨⟨Z684,(R (R (R Z5637 u63 63) u112 112) u127 127),Z684,Z684⟩,⟨(R u65 Z1704 65),Z6602,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5839 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6800,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3445,(R (R Z5053 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5089 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z974 52),Z5956,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,Z3550⟩,⟨⟨(R u7 Z306 7),Z5271,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1223 120),Z6128,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2512 57),Z7239,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3818⟩,⟨⟨(R u76 Z587 76),(R Z5431 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1578 u63 63),(R Z6364 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2939 57),Z7698,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4383⟩,⟨⟨(R u7 Z723 7),(R (R Z5689 u100 100) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z6720,Z1790,Z1790⟩,(R u126 Z3205 126),(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5990 u28 28),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,Z3611⟩,⟨⟨(R u1 Z389 1),(R Z5314 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),Z6184,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7354 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3875⟩,⟨⟨Z629,(R (R Z5505 u63 63) u127 127),Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6434,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4562 u112 112)⟩,⟨⟨Z774,(R Z5768 u112 112),Z774,Z774⟩,⟨Z1871,Z6744,Z1871,Z1871⟩,Z3351,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5159 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1108 85),Z6030,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2342,Z7050,Z2342,Z2342⟩,Z3651⟩,⟨⟨(R u76 Z467 76),(R (R Z5361 u90 90) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1390,Z6238,Z1390,Z1390⟩,⟨(R u52 Z2668 52),Z7471,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4102⟩,⟨⟨Z657,(R (R (R Z5571 u63 63) u112 112) u127 127),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z6544 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7831,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4650 u112 112)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6782,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3412,Z5034⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1163 71),Z6070,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7130 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3735⟩,⟨⟨(R u76 Z525 76),(R (R Z5397 u90 90) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u85 Z1481 85),Z6300,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u85 Z2761 85),(R Z7589 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z4214⟩,⟨⟨Z696,(R (R Z5649 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1734 u38 38),Z6626,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z3120 u128 128),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z919,(R (R (R Z5846 u63 63) u112 112) u127 127),Z919,Z919⟩,⟨(R Z2131 u107 107),Z6809,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3454,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5096 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5964,Z982,Z982⟩,⟨Z2207,Z6852,Z2207,Z2207⟩,Z3568⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z6136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),Z7258,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1591,Z6392,Z1591,Z1591⟩,⟨(R u57 Z2944 57),Z7714,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z5696 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6725,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,Z3317,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5133 u84 84) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5998,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z6936 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3616⟩,⟨⟨(R u65 Z418 65),(R Z5327 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1353,Z6198,Z1353,Z1353⟩,⟨(R u52 Z2623 52),Z7380,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3879⟩,⟨⟨Z637,(R (R Z5520 u63 63) u127 127),Z637,Z637⟩,⟨Z1637,(R Z6496 u28 28),Z1637,Z1637⟩,⟨(R u121 Z2960 121),Z7772,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4575⟩,⟨⟨(R u76 Z785 76),Z5774,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1902 102),(R Z6754 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3357,(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5172 u84 84) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1116,Z6040,Z1116,Z1116⟩,⟨Z2348,(R Z7072 u28 28),Z2348,Z2348⟩,Z3670⟩,⟨⟨(R u76 Z479 76),(R Z5376 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R Z6254 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u52 Z2675 52),(R Z7512 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z675 u30 30),(R (R Z5583 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1689 65),(R Z6560 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3022 57),(R (R (R Z4670 u63 63) u112 112) u127 127)⟩,⟨⟨Z875,(R Z5819 u112 112),Z875,Z875⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3422,(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5204 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z6086,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2423,Z7148,Z2423,Z2423⟩,Z3756⟩,⟨⟨(R u76 Z575 76),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),Z6316,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2790 62),(R Z7594 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z702,(R Z5666 u100 100),Z702,Z702⟩,⟨(R u102 Z1755 102),Z6644,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4917 u84 84)⟩,⟨⟨Z935,Z5855,Z935,Z935⟩,⟨Z2159,Z6814,Z2159,Z2159⟩,Z3470,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5106 u84 84) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1051 85),Z5971,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z2244,Z6862,Z2244,Z2244⟩,Z3589⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u103 103),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u103 103)⟩,⟨(R u121 Z1274 121),Z6154,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2548 121),Z7268,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1603 u127 127),(R Z6410 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2948 57),(R Z7734 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z6731,Z1822,Z1822⟩,Z3321,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5149 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1092,Z6006,Z1092,Z1092⟩,⟨Z2313,(R Z6961 u28 28),Z2313,Z2313⟩,Z3632⟩,⟨⟨(R u65 Z428 65),(R Z5346 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,Z6208,Z1361,Z1361⟩,⟨Z2632,Z7416,Z2632,Z2632⟩,(R Z4050 u84 84)⟩,⟨⟨(R Z646 u69 69),Z5545,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1644,Z6512,Z1644,Z1644⟩,⟨(R u121 Z2964 121),Z7791,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨Z811,(R (R Z5785 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1923 u69 69) u103 103),Z6760,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z3375,Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5179 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z6048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2360 62),Z7088,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3713⟩,⟨⟨Z493,(R (R Z5382 u90 90) u107 107),Z493,Z493⟩,⟨(R (R Z1442 u84 84) u90 90),Z6264,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u52 Z2682 52),Z7548,(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z679,(R (R Z5616 u63 63) u127 127),Z679,Z679⟩,⟨(R u65 Z1698 65),Z6576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3046 121),Z4702⟩,⟨⟨Z897,(R (R Z5827 u63 63) u127 127),Z897,Z897⟩,⟨(R u57 Z2086 57),Z6793,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3428,Z5045⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5216,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1187,Z6106,Z1187,Z1187⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7167,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3763⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1542 126),Z6328,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2848 u56 56),Z7605,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z6672,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u121 Z3156 121) 126),Z4931⟩,⟨⟨Z958,(R (R Z5862 u63 63) u127 127),Z958,Z958⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,Z3501,(R (R Z5078 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5086 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5918,Z969,Z969⟩,⟨Z2187,(R Z6840 u28 28),Z2187,Z2187⟩,Z3546⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1207 u56 56),Z6115,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2477 u64 64),(R Z7217 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3783⟩,⟨⟨(R u76 Z584 76),(R Z5424 u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1558,Z6360,Z1558,Z1558⟩,⟨(R (R Z2877 u103 103) u127 127),Z7627,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4330⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z6715,Z1787,Z1787⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5117 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1060 85),Z5978,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z2253,Z6880,Z2253,Z2253⟩,Z3606⟩,⟨⟨(R u7 Z340 7),Z5308,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),Z6176,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7300,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3868⟩,⟨⟨Z609,Z5494,Z609,Z609⟩,⟨(R (R Z1627 u28 28) u30 30),Z6422,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u121 Z2953 121),(R Z7748 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4506 u100 100)⟩,⟨⟨Z758,(R (R (R Z5760 u63 63) u107 107) u127 127),Z758,Z758⟩,⟨Z1833,Z6740,Z1833,Z1833⟩,Z3331,Z4985⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5155 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1104 85),Z6020,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z2332,Z7012,Z2332,Z2332⟩,Z3645⟩,⟨⟨Z459,(R (R (R Z5356 u90 90) u100 100) u112 112),Z459,Z459⟩,⟨Z1381,Z6230,Z1381,Z1381⟩,⟨(R Z2663 u116 116),Z7464,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4090⟩,⟨⟨Z652,(R (R (R Z5558 u63 63) u107 107) u127 127),Z652,Z652⟩,⟨(R Z1658 u128 128),(R Z6536 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7819,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4626⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6773,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3385,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R Z6064 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2384 126),Z7103,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3725⟩,⟨⟨Z519,(R Z5393 u90 90),Z519,Z519⟩,⟨(R u85 Z1475 85),Z6292,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2740,Z7581,Z2740,Z2740⟩,(R Z4171 u84 84)⟩,⟨⟨Z686,Z5639,Z686,Z686⟩,⟨Z1712,Z6606,Z1712,Z1712⟩,Z3107,(R Z4904 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z5841 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2119 121),Z6803,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3446,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5092 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z5958,Z976,Z976⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,Z3563⟩,⟨⟨(R u7 Z309 7),Z5275,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z6130 u28 28),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2518 57),Z7241,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R u76 Z588 76),(R (R Z5442 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1580,Z6370,Z1580,Z1580⟩,⟨(R u57 Z2940 57),Z7701,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4386 u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z5691 u100 100) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z6721 u28 28),Z1791,Z1791⟩,(R u126 Z3206 126),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5128 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5992 u28 28),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z2264 u12 12),(R Z6922 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3613⟩,⟨⟨(R u1 Z392 1),(R Z5321 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6192,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2613,(R Z7355 u28 28),Z2613,Z2613⟩,Z3876⟩,⟨⟨Z631,(R (R Z5508 u63 63) u127 127),Z631,Z631⟩,⟨Z1633,Z6440,Z1633,Z1633⟩,⟨(R u121 Z2957 121),(R Z7755 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4563 u112 112)⟩,⟨⟨(R Z779 u12 12),(R Z5770 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1885,Z6745,Z1885,Z1885⟩,Z3352,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1110 85),Z6032,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z2344,(R Z7058 u28 28),Z2344,Z2344⟩,Z3661⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,Z6240,Z1391,Z1391⟩,⟨(R u52 Z2669 52),Z7490,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4107⟩,⟨⟨Z663,Z5575,Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z6548 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018,(R Z4654 u112 112)⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u7 Z1990 7),(R Z6783 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3413,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z5194 u90 90),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6074,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2401,(R Z7134 u28 28),Z2401,Z2401⟩,Z3739⟩,⟨⟨(R Z545 u107 107),(R (R Z5398 u90 90) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u85 Z1487 85),Z6308,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2766 u118 118),(R Z7590 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4234⟩,⟨⟨Z699,(R (R Z5652 u63 63) u127 127),Z699,Z699⟩,⟨(R u102 Z1743 102),Z6628,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z3121 u116 116),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z922,(R Z5848 u112 112),Z922,Z922⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,Z3456,(R Z5069 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5097 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z983 52),Z5968,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2210,Z6856,Z2210,Z2210⟩,Z3569⟩,⟨⟨(R u71 Z327 71),(R Z5285 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),Z6138,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2542 121),Z7261,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨(R u76 Z592 76),(R (R Z5472 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1600,Z6400,Z1600,Z1600⟩,⟨(R u57 Z2945 57),Z7715,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4431⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6727,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z3318,(R (R (R Z4951 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5136 u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z6000,Z1076,Z1076⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,Z3618⟩,⟨⟨(R u65 Z421 65),(R Z5334 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1355,Z6200,Z1355,Z1355⟩,⟨Z2626,Z7404,Z2626,Z2626⟩,Z3881⟩,⟨⟨Z638,(R (R Z5523 u100 100) u107 107),Z638,Z638⟩,⟨Z1638,Z6500,Z1638,Z1638⟩,⟨(R u121 Z2961 121),Z7778,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4582⟩,⟨⟨(R u76 Z790 76),Z5777,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1903 102),Z6756,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3359,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5176 u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z6042,Z1119,Z1119⟩,⟨(R u62 Z2351 62),Z7075,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3707⟩,⟨⟨(R u76 Z481 76),(R Z5378 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1427,(R Z6256 u28 28),Z1427,Z1427⟩,⟨(R u52 Z2676 52),Z7515,(R u52 Z2676 52),(R u52 Z2676 52)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z676 u30 30),(R (R Z5586 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1692 65),(R Z6568 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3032 57),Z4674⟩,⟨⟨Z877,(R Z5821 u112 112),Z877,Z877⟩,⟨(R u7 Z1996 7),Z6787,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3424,(R (R (R Z5041 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5206 u90 90),Z247,Z247⟩,⟨(R u71 Z1174 71),Z6092,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2427 u63 63),Z7152,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3759⟩,⟨⟨(R u76 Z576 76),(R Z5403 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),Z6318,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2825,(R Z7596 u28 28),Z2825,Z2825⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z703,(R Z5667 u100 100),Z703,Z703⟩,⟨(R u102 Z1756 102),Z6650,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4919 u84 84)⟩,⟨⟨Z938,(R (R Z5856 u63 63) u127 127),Z938,Z938⟩,⟨Z2161,Z6817,Z2161,Z2161⟩,Z3471,(R (R Z5074 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5109 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1053 85),Z5972,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2245,Z6865,Z2245,Z2245⟩,Z3591⟩,⟨⟨(R u7 Z335 7),Z5299,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6158,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u52 Z2572 52),Z7274,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3860⟩,⟨⟨(R u76 Z596 76),(R (R Z5487 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1604 u127 127),(R Z6411 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2949 121),(R Z7741 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1826 52),Z6732,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z3322,Z4966⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5150 u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z6008,Z1095,Z1095⟩,⟨Z2316,Z6964,Z2316,Z2316⟩,Z3633⟩,⟨⟨(R u65 Z430 65),(R Z5347 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),Z6212,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2656,Z7437,Z2656,Z2656⟩,Z4062⟩,⟨⟨(R Z647 u69 69),Z5547,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1649,Z6520,Z1649,Z1649⟩,⟨Z2965,Z7799,Z2965,Z2965⟩,(R Z4602 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5788 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6761,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3376,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z6050,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2364 62),Z7091,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3715⟩,⟨⟨(R Z514 u12 12),(R (R Z5386 u90 90) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1447,Z6268,Z1447,Z1447⟩,⟨(R u52 Z2686 52),Z7549,(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4158 u84 84)⟩,⟨⟨Z680,(R (R (R Z5624 u63 63) u107 107) u127 127),Z680,Z680⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3048 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z909,(R (R Z5831 u63 63) u127 127),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3430,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5229,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1193,Z6108,Z1193,Z1193⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7181,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3776⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),Z6334,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7614,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4299 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R Z5674 u100 100) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6690,Z1765,Z1765⟩,(R u126 (R u121 Z3157 121) 126),Z4933⟩,⟨⟨(R Z964 u84 84),(R (R Z5865 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2177,Z6832,Z2177,Z2177⟩,Z3503,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22982 ok22982)
