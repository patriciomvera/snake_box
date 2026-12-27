import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29099 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033663627) (lf 90117) (lf 90117)) (node (lf 123708011454623) (lf 9150449850652492824628) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 1130488178931875862) (lf 13624713411) (lf 13624713411)) (lf 1126030764498763978)) (node (node (lf 9887652990688889487364) (lf 9150359763266782461976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503646887) (lf 9150666024534118629430) (lf 15503646887) (lf 15503646887)) (node (lf 14027415749) (lf 1130525563267301412) (lf 14027415749) (lf 14027415749)) (lf 2023543)) (node (node (lf 14161207443) (lf 864790094971142196) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (node (lf 729109) (lf 16846028880) (lf 729109) (lf 729109)) (lf 3244303)) (node (node (lf 119307280490633) (lf 8486313016404165951532) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388631) (lf 1103463281693196296) (lf 12282388631) (lf 12282388631)) (node (lf 141302345490649) (lf 111061815083046) (lf 141302345490649) (lf 141302345490649)) (lf 3440961))) (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (node (lf 15369576645) (lf 1103512760656707606) (lf 15369576645) (lf 15369576645)) (lf 132507192090831)) (node (node (lf 385035) (lf 1035911484024504344) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 1117010363385823290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1130522264866586662) (lf 14027448523) (lf 14027448523)) (lf 206716307161176)) (node (node (lf 702645114753925252) (lf 1116992773615976502) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91882494649641645491191824) (lf 1026943874704900182) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16577716439) (lf 7231979435594699227144) (lf 16577716439) (lf 16577716439)) (lf 3211553)) (node (node (lf 711654513434574986) (lf 1053936877918699564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581209) (lf 1130517864806744072) (lf 1581209) (lf 1581209)) (node (lf 6778806339) (lf 114361960628286) (lf 6778806339) (lf 6778806339)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 123159664746582) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 981890284097372214) (lf 55528894341157) (lf 55528894341157)) (node (lf 126458200178888) (lf 16442933274) (lf 126458200178888) (lf 126458200178888)) (lf 202317723467824)) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 1080990361923141690) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 16845717546) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17248952513)) (node (node (lf 100615582834835) (lf 1080969474155085888) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686353) (lf 1080990369036763238) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509721) (lf 82473304375316) (lf 123709622509721) (lf 123709622509721)) (lf 3260715)) (node (node (lf 846764701413179532) (lf 1053962171115716652) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564735) (lf 1130500272888872972) (lf 1564735) (lf 1564735)) (lf 55531981545509) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 85772107989016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 1026940574022533174) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 16442982432) (lf 114912455598217) (lf 114912455598217)) (lf 2007251)) (node (node (lf 11879587985) (lf 126454038577176) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580074636) (lf 1117012567241195584) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8855446076609906933904) (lf 1130522266477199422) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3514795)) (node (node (lf 48930482233367) (lf 126458870857830) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347856932) (lf 8855473108646722584676) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126020317460381850) (lf 6493992588950267789338) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522869)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 1103475377126588436) (lf 1581121) (lf 1581121)) (lf 16040911075) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 1277963) (lf 286727) (lf 286727)) (node (lf 106113677893777) (lf 109963242962996) (lf 106113677893777) (lf 106113677893777)) (node (lf 1728707) (lf 1130494776001740822) (lf 1728707) (lf 1728707)) (lf 9224444022773874507946)) (node (node (lf 9731940485) (lf 8633886957998994522136) (lf 9731940485) (lf 9731940485)) (node (lf 1450151) (lf 119859652853818) (lf 1450151) (lf 1450151)) (node (lf 13960298692) (lf 1130534359360454692) (lf 13960298692) (lf 13960298692)) (lf 7986798679)) (node (node (lf 1220629) (lf 1035926880811532340) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 9150548940839411433544) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1103512765085892696) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 14563942553) (lf 819749694074175532) (lf 14563942553) (lf 14563942553)) (node (lf 16577388695) (lf 1130488177992351752) (lf 16577388695) (lf 16577388695)) (node (lf 141302345441489) (lf 104465013653546) (lf 141302345441489) (lf 141302345441489)) (lf 3457353))) (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 9150666023434607001652) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 1130493676758532122) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131407411994831)) (node (node (lf 1187979) (lf 7896071238244798824472) (lf 1187979) (lf 1187979)) (node (lf 129204227498147) (lf 131956025983034) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 16845684774) (lf 1695947) (lf 1695947)) (lf 2056427)) (node (node (lf 810733705035423876) (lf 15033663546) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751783085) (lf 8486529212276024311894) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401673) (lf 107761266884616) (lf 5973401673) (lf 5973401673)) (lf 3195173)) (node (node (lf 88521223397525) (lf 7896071249239915102252) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576050203) (lf 16845438984) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 8781650082664010203198) (lf 7181459491) (lf 7181459491)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 1785863) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 8855301946572114755638) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 1130493677161185312) (lf 44535120437257) (lf 44535120437257)) (lf 132507124760752)) (node (node (lf 2214731785) (lf 8855401009271242670104) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 16107044922) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 1103496269726875696) (lf 123709085573321) (lf 123709085573321)) (lf 3187075)) (node (node (lf 118209782145171) (lf 1117002669220626504) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 1117024663613931632) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 7674701299961603538964) (lf 136904298930329) (lf 136904298930329)) (lf 3457325)) (node (node (lf 4228128799) (lf 1035951071141085228) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211759) (lf 1130517865075179532) (lf 35738356211759) (lf 35738356211759)) (lf 195719848296484) (lf 3359091))) (node (node (node (lf 13490069641) (lf 1053928084913078296) (lf 13490069641) (lf 13490069641)) (node (lf 1368103) (lf 1053965470321688630) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1130494776941264932) (lf 1663051) (lf 1663051)) (lf 2023635)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 1053965470992777280) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 1103512763341062206) (lf 5839151171) (lf 5839151171)) (lf 3211529)) (node (node (lf 48930482233353) (lf 15302099044) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058227) (lf 9150666049822886068324) (lf 12685058227) (lf 12685058227)) (node (lf 123710025195735) (lf 7674701306558673305632) (lf 123710025195735) (lf 123710025195735)) (lf 3522871)) (node (node (lf 14966579351) (lf 8855256909476329340980) (lf 14966579351) (lf 14966579351)) (node (lf 175926222913568) (lf 1103486372243030036) (lf 175926222913568) (lf 175926222913568)) (lf 135805726941351) (lf 774702701744422923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 123159933517876) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (lf 62129856929839)) (node (node (lf 95118293049477) (lf 9150404799263056248856) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351817) (lf 1053947873035026490) (lf 1351817) (lf 1351817)) (node (lf 13960249484) (lf 1103486373450989606) (lf 13960249484) (lf 13960249484)) (lf 16712130775)) (node (node (lf 10182836929063844724740) (lf 100066027585590) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 62126769446959) (lf 15034024008) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564384979) (lf 1130534363252768862) (lf 14564384979) (lf 14564384979)) (lf 3293463)) (node (node (lf 10404224882845061103626) (lf 8412535047308448284716) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1581239) (lf 1130493675550572552) (lf 1581239) (lf 1581239)) (node (lf 1153045214564909264) (lf 7969876242132420296752) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 136347495383051) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 963870381587251254) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 1130500273828397082) (lf 15503843529) (lf 15503843529)) (lf 8855513644349823500462)) (node (node (lf 1302667) (lf 8486367048604578218008) (lf 1302667) (lf 1302667)) (node (lf 1053937981860438154) (lf 128657893703738) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1958095) (lf 1130500274902138922) (lf 1958095) (lf 1958095)) (lf 2105589)) (node (node (lf 47832447000599) (lf 136349911810106) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 128657222615126) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 6051225687487578062860) (lf 48934106505241) (lf 48934106505241)) (lf 3211559)) (node (node (lf 103914386186381) (lf 109962706092076) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414162721943142426) (lf 1130491476795719692) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 118760409858116) (lf 15369789603) (lf 15369789603)) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 1117018059967332363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 109963377180726) (lf 15369281699) (lf 15369281699)) (node (lf 1477229061188648968) (lf 1130500274231050272) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 974899)) (node (node (lf 5436088337) (lf 1035951069798907928) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059277) (lf 109964048269376) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 1130525564072607792) (lf 14027399313) (lf 14027399313)) (lf 3252619)) (node (node (lf 963870386017198226) (lf 1026938373254447190) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3959873587) (lf 15436873830) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962432152) (lf 107762072190996) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3244337)) (node (node (lf 6375596059) (lf 8634103141776224976940) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 1103464382010146836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1099004218327990436) (lf 3375481))) (node (node (node (lf 221195) (lf 6715389545532692463640) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 8486529194683838267446) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 1130500274499485732) (lf 14698537163) (lf 14698537163)) (lf 2056371)) (node (node (lf 3422740499) (lf 900814493943660588) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 8486529200181396406336) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1130517869235929162) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 10268893333) (lf 1080992563899269226) (lf 10268893333) (lf 10268893333)) (node (lf 12148056213) (lf 128658296356966) (lf 12148056213) (lf 12148056213)) (node (lf 122610245099727) (lf 93469494558756) (lf 122610245099727) (lf 122610245099727)) (lf 3473723)) (node (node (lf 35736342700049) (lf 123157382381620) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557105825) (lf 1103496267847827476) (lf 106115557105825) (lf 106115557105825)) (lf 1925227) (lf 1026904284635267083)))) (node (node (node (node (lf 1597573) (lf 1116987274916986924) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1035951071677956148) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6778560517) (lf 1130522263792844822) (lf 6778560517) (lf 6778560517)) (lf 61030076833839)) (node (node (lf 6346382602072256233604) (lf 963853888912834584) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 13422362682) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1130514568285077542) (lf 7449747535) (lf 7449747535)) (lf 16577650871)) (node (node (lf 86321931657349) (lf 123157517402166) (lf 86321931657349) (lf 86321931657349)) (node (lf 62126769446929) (lf 131954818023496) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577667287) (lf 81372987424776) (lf 16577667287) (lf 16577667287)) (lf 3244315)) (node (node (lf 87421711769747) (lf 100067101294636) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581237) (lf 1103486371437723656) (lf 1581237) (lf 1581237)) (node (lf 1153045214162190496) (lf 8781532989073698357310) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3473749))) (node (node (node (lf 2483200005) (lf 963875882702389312) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1080963973643714614) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503909071) (lf 1130514567479771162) (lf 15503909071) (lf 15503909071)) (lf 1974385)) (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 1035953265466703930) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 1103500667370799146) (lf 62127843385361) (lf 62127843385361)) (lf 17249018097)) (node (node (lf 84023517546408279848181778) (lf 123158188490816) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 132504104607917) (lf 136354476015736) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901657) (lf 93467883945996) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 720662262378037388) (lf 8855401020266358947884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 15772442819) (lf 130856380121176) (lf 15772442819) (lf 15772442819)) (lf 3457387))) (node (node (node (lf 1122313) (lf 1117021359777448042) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 8855401025763917086774) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 1130517866417356832) (lf 13490495625) (lf 13490495625)) (lf 1666396739890462770)) (node (node (lf 11879456909) (lf 8486529178191163850776) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123812) (lf 8855401031261475225664) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 132506252353737) (lf 1130511271360757822) (lf 132506252353737) (lf 132506252353737)) (lf 3318163)) (node (node (lf 18143619768341) (lf 128657491460202) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388643) (lf 1117024664016584816) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 107762206408726) (lf 122610245001371) (lf 122610245001371)) (lf 3391797)) (node (node (lf 10805829787) (lf 8634112148975479734316) (lf 10805829787) (lf 10805829787)) (node (lf 105565935550622) (lf 1130491477332590612) (lf 105565935550622) (lf 105565935550622)) (lf 65428391780391) (lf 3473785))) (node (node (node (lf 1269899) (lf 1008900884731887640) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 125356540198966) (lf 12282290339) (lf 12282290339)) (node (lf 15772377291) (lf 1103492970386636836) (lf 15772377291) (lf 15772377291)) (lf 9224480056518695862450)) (node (node (lf 12013707411) (lf 1116987276057837612) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 8634112159970596012096) (lf 11879702699) (lf 11879702699)) (node (lf 5973368901) (lf 1130534361910591562) (lf 5973368901) (lf 5973368901)) (lf 3260685)) (node (node (lf 14563877015) (lf 6715425585324827770924) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 118758262374436) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309887)) (node (node (lf 88521357631641) (lf 7896071253637961613364) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933595480224) (lf 16442884116) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1630363545429098538) (lf 98966516621364))))) (node (node (node (node (node (lf 155653) (lf 136349911810059) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 105565196386356) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161584323) (lf 1130491477466808342) (lf 14161584323) (lf 14161584323)) (lf 1126030764498763946)) (node (node (lf 1206973497100812292) (lf 94568200896536) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1035927981531652258) (lf 131953610063926) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027415693) (lf 16443015204) (lf 14027415693) (lf 14027415693)) (lf 8121147495)) (node (node (lf 12013756563) (lf 900818891990171700) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (node (lf 5973254165) (lf 1130534362313244752) (lf 5973254165) (lf 5973254165)) (lf 3260687)) (node (node (lf 14563877013) (lf 8855247897879028072492) (lf 14563877013) (lf 14563877013)) (node (lf 12819292327) (lf 1130484879457419272) (lf 12819292327) (lf 12819292327)) (node (lf 123710025179297) (lf 118758396592166) (lf 123710025179297) (lf 123710025179297)) (lf 3473729))) (node (node (node (lf 1597587) (lf 12080021515) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 8634112153373526245428) (lf 3422855203) (lf 3422855203)) (node (lf 13490495621) (lf 1130534358420930582) (lf 13490495621) (lf 13490495621)) (lf 132507192090799)) (node (node (lf 647175) (lf 1053925882802421784) (lf 647175) (lf 647175)) (node (lf 90068884532267569981440010) (lf 14362001466) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712335) (lf 1103503965637296166) (lf 1712335) (lf 1712335)) (lf 25233924184)) (node (node (lf 810733705035423890) (lf 12215091254) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11216124835161333678096) (lf 1080987070233444438) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038103) (lf 7969849198544423469064) (lf 14967038103) (lf 14967038103)) (lf 3244321)) (node (node (lf 981871590655615114) (lf 1080958476085575724) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2040001) (lf 1130522262853320712) (lf 2040001) (lf 2040001)) (node (lf 6778806307) (lf 8781587032269226901566) (lf 6778806307) (lf 6778806307)) (lf 3277151))) (node (node (node (lf 13221568645) (lf 128657491050503) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 1008911881861595190) (lf 55528357404677) (lf 55528357404677)) (node (lf 126458200178882) (lf 16845586458) (lf 126458200178882) (lf 126458200178882)) (lf 132507191877809)) (node (node (lf 2214731789) (lf 1008923974476415000) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 15435874362) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448521) (lf 1130534359763107882) (lf 14027448521) (lf 14027448521)) (lf 17248821441)) (node (node (lf 118207768879251) (lf 1116998271174115392) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607889) (lf 15436824678) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441666201) (lf 87970862596116) (lf 119311441666201) (lf 119311441666201)) (lf 3309867)) (node (node (lf 1302559) (lf 1080983768879988780) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1103486371706159116) (lf 35738356244535) (lf 35738356244535)) (lf 195719848542276) (lf 3408241))) (node (node (node (lf 9740205143287027277830) (lf 900805697582202904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 14631223350) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502109321) (lf 16845635616) (lf 119310502109321) (lf 119310502109321)) (lf 2007219)) (node (node (lf 14027071633) (lf 8855491081263790243864) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 14631305280) (lf 1433647) (lf 1433647)) (node (lf 712787) (lf 1130525565012131902) (lf 712787) (lf 712787)) (lf 3547567)) (node (node (lf 48929945346057) (lf 136354475507832) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347856916) (lf 126459138850916) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 118757591285786) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 12819095707) (lf 7084369478396991160372) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 1130496974890811412) (lf 35738356162593) (lf 35738356162593)) (lf 131407143526567) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1278091) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 1008923976355463220) (lf 123705863938193) (lf 123705863938193)) (node (lf 1859779) (lf 1130496975025029142) (lf 1859779) (lf 1859779)) (lf 1957999)) (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368201) (lf 123158187737146) (lf 1368201) (lf 1368201)) (node (lf 114362766885004) (lf 1103475378334548006) (lf 114362766885004) (lf 114362766885004)) (lf 7986798647)) (node (node (lf 3556941843) (lf 1053941279321047092) (lf 3556941843) (lf 3556941843)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1130534362850115672) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 14563877001) (lf 7896026213243641315372) (lf 14563877001) (lf 14563877001)) (node (lf 9076653868811560468630) (lf 1103469878763061256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622460577) (lf 118758665027626) (lf 123709622460577) (lf 123709622460577)) (lf 3162443))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 11476967587) (lf 131953475846196) (lf 11476967587) (lf 11476967587)) (node (lf 14430052547) (lf 1103473178505953306) (lf 14430052547) (lf 14430052547)) (lf 131407411994799)) (node (node (lf 1302673) (lf 981890282084106264) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 1785914) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972619) (lf 1103512761730449446) (lf 14966972619) (lf 14966972619)) (lf 2056411)) (node (node (lf 1237015) (lf 125354795368506) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 8855464093750886432854) (lf 12953460911) (lf 12953460911)) (node (lf 8120901719) (lf 114358336749576) (lf 8120901719) (lf 8120901719)) (lf 3227941)) (node (node (lf 88521223397517) (lf 8486367059599694495788) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414164371814629418) (lf 1103464381473275916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 130854635290686) (lf 15504023779) (lf 15504023779)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 1785995) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 9150449851752004452406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 1103473178908606496) (lf 48933166948361) (lf 48933166948361)) (lf 1153054011731607728)) (node (node (lf 3288473609) (lf 9150548914451132366872) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511147) (lf 16643981370) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595529) (lf 1130517867491098672) (lf 132505178595529) (lf 132505178595529)) (lf 3195139)) (node (node (lf 118209782210711) (lf 13423050824) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 16107913328) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454570696) (lf 7969849205141493235732) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522861)) (node (node (lf 6375612447) (lf 1080987067414872108) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211743) (lf 16442818572) (lf 35738356211743) (lf 35738356211743)) (lf 125909316706469) (lf 3391859))) (node (node (node (lf 13490135177) (lf 1080949682677350424) (lf 13490135177) (lf 13490135177)) (node (lf 56628540137507) (lf 1080987068085960758) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486230763019452426) (lf 1103475378200330276) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2023603)) (node (node (lf 1543675923) (lf 136349643374616) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1080987068757049408) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1130534361105285182) (lf 14698602707) (lf 14698602707)) (lf 3227913)) (node (node (lf 10330573011789929414664) (lf 1053968767111741542) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170917) (lf 131956697071716) (lf 12148170917) (lf 12148170917)) (node (lf 123710025195727) (lf 104464342564896) (lf 123710025195727) (lf 123710025195727)) (lf 3359035)) (node (node (lf 14966841503) (lf 9150404814656219037748) (lf 14966841503) (lf 14966841503)) (node (lf 12953575601) (lf 1130507970007253012) (lf 12953575601) (lf 12953575601)) (lf 16040911015) (lf 774702708119928856)))) (node (node (node (node (lf 1138821) (lf 1053936877918584843) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 1080983769416859700) (lf 123708011454609) (lf 123708011454609)) (node (lf 4899512387) (lf 1130514567211335702) (lf 4899512387) (lf 4899512387)) (lf 62129856897103)) (node (node (lf 10537246853) (lf 100065759117336) (lf 10537246853) (lf 10537246853)) (node (lf 1450121) (lf 1080969471201902650) (lf 1450121) (lf 1450121)) (node (lf 1695823) (lf 1130507971215212582) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 86321931657363) (lf 864791194482769974) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737416605713) (lf 125357748158536) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748119) (lf 16443621486) (lf 119311441748119) (lf 119311441748119)) (lf 3490073)) (node (node (lf 1270031589404983306) (lf 8486322023603420708908) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953510041) (lf 1130494775062216712) (lf 12953510041) (lf 12953510041)) (node (lf 1013431976446263456) (lf 107763951239216) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 136348770959418) (lf 1409392645) (lf 1409392645)) (node (lf 12013854883) (lf 119858981716022) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 1103486372645683226) (lf 15503909065) (lf 15503909065)) (lf 1080995317913600174)) (node (node (lf 1433739) (lf 8633941001194523066392) (lf 1433739) (lf 1433739)) (node (lf 1053936882281627786) (lf 131956428636218) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040845519) (lf 1130507971483648042) (lf 16040845519) (lf 16040845519)) (lf 2105533)) (node (node (lf 47832447049751) (lf 1278010) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 9150666042126304673878) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 6493947545257412608012) (lf 66526426882073) (lf 66526426882073)) (lf 3227943)) (node (node (lf 88521223348365) (lf 1008923975818592300) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559221) (lf 1103472078054785036) (lf 12953559221) (lf 12953559221)) (node (lf 15772475619) (lf 8781623064364780814404) (lf 15772475619) (lf 15772475619)) (lf 3359083))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 1008923976489680950) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039078920) (lf 1130507970812559392) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 811091)) (node (node (lf 5436219409) (lf 1080987066072694808) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511141) (lf 1008923977160769600) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079633) (lf 16443113520) (lf 16175079633) (lf 16175079633)) (lf 3260675)) (node (node (lf 963870386419859607) (lf 1035945572509204566) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3959840787) (lf 1080992568462671978) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867454455960) (lf 118757188632596) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3260721)) (node (node (lf 4228112407) (lf 8855464070661142249516) (lf 4228112407) (lf 4228112407)) (node (lf 11732412989545260630046) (lf 1130485979774369812) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 134155788124324) (lf 3408249))) (node (node (node (lf 352267) (lf 774702702684110872) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 8634103147273783115830) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 1103486373316771876) (lf 15772278987) (lf 15772278987)) (lf 1859795)) (node (node (lf 5570224147) (lf 963864888726962220) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 8855464081656258527296) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 1130525565817438282) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 88520954929289) (lf 15704752234) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 131956831289446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245099679) (lf 7010555471708161441828) (lf 122610245099679) (lf 122610245099679)) (lf 3522875)) (node (node (lf 10625612834976808763408) (lf 1035926877187293236) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953460897) (lf 1130517865612050452) (lf 12953460897) (lf 12953460897)) (lf 61030076801067) (lf 1035911486507892760)))) (node (node (node (node (lf 1204363) (lf 11543085063) (lf 1204363) (lf 1204363)) (node (lf 8265006124671490523280) (lf 1080987067951743028) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490495683) (lf 1130525562327777302) (lf 13490495683) (lf 13490495683)) (lf 110620845065368920025317422)) (node (node (lf 253969) (lf 119856968450072) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 1026938369496236090) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1103496269055787046) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 99516339658901) (lf 1026920781068402742) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564384919) (lf 82472499068936) (lf 14564384919) (lf 14564384919)) (lf 3277083)) (node (node (lf 120407194837147) (lf 963864884029112364) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953493657) (lf 1130507969201946632) (lf 12953493657) (lf 12953493657)) (node (lf 1859683) (lf 7969903271426765963326) (lf 1859683) (lf 1859683)) (lf 3490133))) (node (node (node (lf 4630683653) (lf 12885426187) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 12214288438) (lf 1351717) (lf 1351717)) (node (lf 117661570236610) (lf 1130517866014703642) (lf 117661570236610) (lf 117661570236610)) (lf 62129856716849)) (node (node (lf 1695919) (lf 7896107267041817853976) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 1053967664244621370) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252492816) (lf 1130522265135022122) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 17249018081)) (node (node (lf 84023517546408279848181766) (lf 1026926278626541632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 1835226) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 7010555458514021908492) (lf 66526426767385) (lf 66526426767385)) (lf 3162411)) (node (node (lf 846764701413228692) (lf 9150548925446248644652) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058205) (lf 1103475376589717516) (lf 12685058205) (lf 12685058205)) (lf 15772442787) (lf 3539307))) (node (node (node (lf 40133852274697) (lf 16643981323) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056197) (lf 9150548930943806783542) (lf 12148056197) (lf 12148056197)) (node (lf 14564335817) (lf 1103500666699710496) (lf 14564335817) (lf 14564335817)) (lf 2023669)) (node (node (lf 14026940557) (lf 8855464059666025971736) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 9150548936441364922432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 1130514569895690302) (lf 123709085524113) (lf 123709085524113)) (lf 3326211)) (node (node (lf 13745439023113) (lf 136354072854648) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282388627) (lf 16107962480) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868874) (lf 114359276273686) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424565)) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (node (lf 105565935485086) (lf 1103472078591655956) (lf 105565935485086) (lf 105565935485086)) (lf 1612353545167495266) (lf 3506553))) (node (node (node (lf 1400971) (lf 8412490000317058220056) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 8855473083357955145782) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 1130514568150859812) (lf 129207314800843) (lf 129207314800843)) (lf 2040053)) (node (node (lf 14161191059) (lf 11544002604) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (node (lf 680005) (lf 1103500669920936016) (lf 680005) (lf 680005)) (lf 3293453)) (node (node (lf 88520954912905) (lf 7379508371979579588652) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578662) (lf 136355548954736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926440472734) (lf 93469628776486) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3350935)) (node (node (lf 106113677910173) (lf 1008911881727377460) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 16845537300) (lf 1597507) (lf 1597507)) (lf 1630361895557480490) (lf 100066027552775))))) (node (node (node (node (node (lf 286725) (lf 136349911965816) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 981894682009731124) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235326147) (lf 1130493676490096662) (lf 15235326147) (lf 15235326147)) (lf 1126030764498567338)) (node (node (lf 9887652990688889487364) (lf 810731499703140376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637157) (lf 136351656640566) (lf 11879637157) (lf 11879637157)) (node (lf 13624713357) (lf 16845668388) (lf 13624713357) (lf 13624713357)) (lf 8121147479)) (node (node (lf 14161240211) (lf 123157383184436) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 565269) (lf 1130525566756962392) (lf 565269) (lf 565269)) (lf 3293455)) (node (node (lf 10805780617) (lf 9150395803058917769260) (lf 10805780617) (lf 10805780617)) (node (lf 12819292311) (lf 1103464381204840456) (lf 12819292311) (lf 12819292311)) (node (lf 141302345490641) (lf 96768432144426) (lf 141302345490641) (lf 141302345490641)) (lf 3522881))) (node (node (node (lf 1597603) (lf 1080963973643681799) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1130491477735243802) (lf 125907571875973) (lf 125907571875973)) (lf 132507192058063)) (node (node (lf 647215) (lf 1080947480969297944) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 15034171450) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966989007) (lf 1130525563401519142) (lf 14966989007) (lf 14966989007)) (lf 17249018073)) (node (node (lf 810731505810817156) (lf 117658213859386) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124835161333661712) (lf 1117015867252473942) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9076798002144061571222) (lf 104462731952136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277089)) (node (node (lf 981870491076804746) (lf 1116987273641410604) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 2039961) (lf 1130525561388253192) (lf 2039961) (lf 2039961)) (node (lf 7181492323) (lf 118760007204926) (lf 7181492323) (lf 7181492323)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 128657491320938) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 8412580088802280210486) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 1130534358689366042) (lf 1646665) (lf 1646665)) (lf 140753663541456)) (node (node (lf 3288473613) (lf 8412679151501408124952) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 1080992560946430010) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206735) (lf 1130507971886301232) (lf 15101206735) (lf 15101206735)) (lf 1157561459784024256)) (node (node (lf 118208171548823) (lf 12886179904) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 1080992568060018794) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930377) (lf 96766955749396) (lf 136904298930377) (lf 136904298930377)) (lf 3391789)) (node (node (lf 2214846491) (lf 14631141420) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 1130507969470382092) (lf 35738356244527) (lf 35738356244527)) (lf 195719848542244) (lf 3457393))) (node (node (node (lf 13490004101) (lf 1026906487148806168) (lf 13490004101) (lf 13490004101)) (node (lf 125906229436549) (lf 1026943872557416502) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013001) (lf 1130534359092019232) (lf 119311039013001) (lf 119311039013001)) (lf 2056439)) (node (node (lf 14027202705) (lf 128653061865496) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 1026943873228505152) (lf 3288719403) (lf 3288719403)) (node (lf 680003) (lf 16443228222) (lf 680003) (lf 680003)) (lf 3383707)) (node (node (lf 18143619751945) (lf 1835164) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 8855491123045232099428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 192420910841886) (lf 7010555469509138186272) (lf 192420910841886) (lf 192420910841886)) (lf 3408183)) (node (node (lf 14966579355) (lf 7896026217641687826484) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 1103478675661520916) (lf 175926223028272) (lf 175926223028272)) (lf 15504007335) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 810742500255236140) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 8855401024664405458996) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 1130500273559961622) (lf 14161633475) (lf 14161633475)) (lf 62129856929895)) (node (node (lf 10537279629) (lf 7084369463003828371480) (lf 10537279629) (lf 10537279629)) (node (lf 1450149) (lf 1026926274868150330) (lf 1450149) (lf 1450149)) (node (lf 13960298636) (lf 1130496976098770982) (lf 13960298636) (lf 13960298636)) (lf 7986667575)) (node (node (lf 3556974613) (lf 1116991674104348724) (lf 3556974613) (lf 3556974613)) (node (lf 8781505959783715651750) (lf 14631370824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856315822162) (lf 16443490398) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227927)) (node (node (lf 7969714099905612644488) (lf 981884785868062764) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499317) (lf 1130491476527284232) (lf 1499317) (lf 1499317)) (node (lf 141302345441441) (lf 7969849220534656024624) (lf 141302345441441) (lf 141302345441441)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 14630871098) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 136351522422836) (lf 12013838499) (lf 12013838499)) (node (lf 15503794371) (lf 1130494776270176282) (lf 15503794371) (lf 15503794371)) (lf 1080995317913796814)) (node (node (lf 1433745) (lf 1008911879848329240) (lf 1433745) (lf 1433745)) (node (lf 783720904639398026) (lf 125359358771258) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1130534359494672422) (lf 16040714443) (lf 16040714443)) (lf 2105595)) (node (node (lf 47830433718291) (lf 128653330300986) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686383) (lf 125358687682646) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 118756383326216) (lf 5973401625) (lf 5973401625)) (lf 3309861)) (node (node (lf 103914654638235) (lf 9150449846254446313516) (lf 103914654638235) (lf 103914654638235)) (node (lf 1414164371814629402) (lf 1130485979237498892) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 7969930296323065118788) (lf 15772459235) (lf 15772459235)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 128657893974122) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 105565330604086) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 1130494776672829472) (lf 48933703852041) (lf 48933703852041)) (lf 140753663295664)) (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 7896107289032050409536) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 1103500667773452336) (lf 15101206729) (lf 15101206729)) (lf 3219847)) (node (node (lf 819742003801809042) (lf 119861130002518) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3557187619) (lf 16644784248) (lf 3557187619) (lf 3557187619)) (node (lf 1008925627905540248) (lf 104463537258516) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178801)) (node (node (lf 2080595991) (lf 1117015864433901612) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 16845471756) (lf 34638576148527) (lf 34638576148527)) (lf 134155788370116) (lf 3539315))) (node (node (node (lf 900803498022609028) (lf 1116978479696379928) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 56628540203047) (lf 1117015865104990262) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156383641610) (lf 1130496975964553252) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2056419)) (node (node (lf 1812111379) (lf 810742501396086828) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1117015865776078912) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 16443277380) (lf 14430134467) (lf 14430134467)) (lf 3260681)) (node (node (lf 88520954929301) (lf 1080990364876013670) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170901) (lf 136354743648356) (lf 12148170901) (lf 12148170901)) (node (lf 123710025195679) (lf 8781505950983259668512) (lf 123710025195679) (lf 123710025195679)) (lf 3391803)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 1103489670777962516) (lf 12953575585) (lf 12953575585)) (lf 16577781927) (lf 83566776221707)))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 14631206964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6778560579) (lf 1130517865746268182) (lf 6778560579) (lf 6778560579)) (lf 62129856897071)) (node (node (lf 11610988677) (lf 864774695634288664) (lf 11610988677) (lf 11610988677)) (node (lf 96768164659336) (lf 1116998268757737530) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 1103489671985922086) (lf 5436465227) (lf 5436465227)) (lf 16577781975)) (node (node (lf 99516071190675) (lf 900819991501799478) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 126457259802696) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054551) (lf 16846274670) (lf 14967054551) (lf 14967054551)) (lf 3162395)) (node (node (lf 1270046982769172490) (lf 8855256905078282829868) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 1499289) (lf 1130496974085505032) (lf 1499289) (lf 1499289)) (node (lf 1153045214564909216) (lf 118759067680816) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 475143) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 123157516599350) (lf 12013887651) (lf 12013887651)) (node (lf 14430101699) (lf 1130507970409906202) (lf 14430101699) (lf 14430101699)) (lf 1080995317645164718)) (node (node (lf 1695883) (lf 8855301930079440338968) (lf 1695883) (lf 1695883)) (node (lf 1053937981793255562) (lf 136354475212858) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 1130514568553513002) (lf 1712209) (lf 1712209)) (lf 2007229)) (node (node (lf 84022336846697872777953286) (lf 963875883843240000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 131955757547606) (lf 16174686381) (lf 16174686381)) (node (lf 8120901705) (lf 7010501415318493364236) (lf 8120901705) (lf 8120901705)) (lf 3260711)) (node (node (lf 103914654638229) (lf 8412679162496524402732) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559213) (lf 1130493675819008012) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 118760812511306) (lf 15504007363) (lf 15504007363)) (lf 3391851))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 8412679167994082541622) (lf 12148121765) (lf 12148121765)) (node (lf 14027399365) (lf 1103489671583268896) (lf 14027399365) (lf 14027399365)) (lf 811059)) (node (node (lf 9731940489) (lf 1117015863091724312) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 8412679173491640680512) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 16845766704) (lf 15101206673) (lf 15101206673)) (lf 3285391)) (node (node (lf 963870386419851410) (lf 1080981568782991446) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12148170915) (lf 1117021365481701482) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 87970996813846) (lf 122610245066955) (lf 122610245066955)) (lf 3309873)) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 1130488178797658132) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3424633))) (node (node (node (lf 614411) (lf 7084324427007554584600) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 8855464076158700388406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 1130507971080994852) (lf 14698504387) (lf 14698504387)) (lf 1859763)) (node (node (lf 10134659219) (lf 123156846313516) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 9150611986836148224064) (lf 7449468967) (lf 7449468967)) (node (lf 981902380672499858) (lf 16443326538) (lf 981902380672499858) (lf 981902380672499858)) (lf 3195149)) (node (node (lf 10805780631) (lf 16107405424) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 136354877866086) (lf 1499191) (lf 1499191)) (node (lf 1008928926708973774) (lf 7969849213937586257956) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244351)) (node (node (lf 1297054836638023696) (lf 1080962874132086836) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17248559265) (lf 1103500665894404116) (lf 17248559265) (lf 17248559265)) (lf 61030076604459) (lf 1080947480969019403)))) (node (node (node (node (lf 1335435) (lf 1116991671687872523) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1117015864970772532) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 16442900502) (lf 125907571876035) (lf 125907571876035)) (lf 13503516619794991923246)) (node (node (lf 385041) (lf 123155503333400) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 1035945568885194810) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1130517866820010022) (lf 7449731147) (lf 7449731147)) (lf 206716307161176)) (node (node (lf 99516339626117) (lf 1035927980323160118) (lf 99516339626117) (lf 99516339626117)) (node (lf 11216124835161333678124) (lf 1080983771698561110) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967038163) (lf 87970057289736) (lf 14967038163) (lf 14967038163)) (lf 3293467)) (node (node (lf 120407060603027) (lf 119858310627372) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482905) (lf 1103489669972656136) (lf 1482905) (lf 1482905)) (node (lf 6913040483) (lf 111063425695806) (lf 6913040483) (lf 6913040483)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404707) (lf 7379562420672666271798) (lf 55528357404707) (lf 55528357404707)) (node (lf 126457663258818) (lf 1130522264061280282) (lf 126457663258818) (lf 126457663258818)) (lf 202317723713616)) (node (node (lf 927837191354318986) (lf 1008916277894905880) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 24741897609229) (lf 1080989262411497530) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 1130525563669954602) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018049)) (node (node (lf 84023517546408279781031942) (lf 1035933477881299008) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 15302606948) (lf 12953460881) (lf 12953460881)) (node (lf 123709622509769) (lf 104463000387596) (lf 123709622509769) (lf 123709622509769)) (lf 3195179)) (node (node (lf 846764701413228684) (lf 117659287601196) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 1130496974353940492) (lf 12684992669) (lf 12684992669)) (lf 8634112179769926238370) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 16644137080) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 117659958689846) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 1130522264463933472) (lf 14027399305) (lf 14027399305)) (lf 2056437)) (node (node (lf 10805715081) (lf 9150611964845915668504) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123788) (lf 117660629778496) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 132505178546321) (lf 1130517868430622782) (lf 132505178546321) (lf 132505178546321)) (lf 3449251)) (node (node (lf 48929945346069) (lf 1786012) (lf 48929945346069) (lf 48929945346069)) (node (lf 819754100241744018) (lf 16644833400) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126021967331868826) (lf 118757322850326) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473717)) (node (node (lf 12819112095) (lf 128654404042796) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 1103473178103300116) (lf 864796144030826654) (lf 864796144030826654)) (lf 13208400242012121219110) (lf 3539321))) (node (node (node (lf 1663115) (lf 8486276976612030644248) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 126456051843126) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768067) (lf 1103500666968145956) (lf 129207314768067) (lf 129207314768067)) (lf 2007269)) (node (node (lf 10403111059) (lf 819754098697355316) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8855491103254022799424) (lf 12819243183) (lf 12819243183)) (node (lf 679957) (lf 1130525566220091472) (lf 679957) (lf 679957)) (lf 3162383)) (node (node (lf 10805780629) (lf 7896017206044386557996) (lf 10805780629) (lf 10805780629)) (node (lf 11437512784544503578646) (lf 1103458883646619656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1004422578034032798) (lf 7969849215037097885734) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375425)) (node (node (lf 123705863954589) (lf 8412580087702768582708) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730115) (lf 1103512760522489876) (lf 5033730115) (lf 5033730115)) (lf 131407411962027) (lf 100066027552779))))) (node (node (node (node (node (lf 548869) (lf 1277959) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 1008916279773954100) (lf 123705863938201) (lf 123705863938201)) (node (lf 1663171) (lf 1103473178237517846) (lf 1663171) (lf 1663171)) (lf 1126029114627145898)) (node (node (lf 1206988890263601156) (lf 7896017195049270280216) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368229) (lf 900825483422728250) (lf 1368229) (lf 1368229)) (node (lf 14027366541) (lf 1103512761596231716) (lf 14027366541) (lf 14027366541)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 1026919681556774964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 8412679177889687191624) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257321074708) (lf 16443441240) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3326223)) (node (node (lf 119307817394313) (lf 98967589650476) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282290327) (lf 1130485978969063432) (lf 12282290327) (lf 12282290327)) (node (lf 123710025113761) (lf 7969849217236121141290) (lf 123710025113761) (lf 123710025113761)) (lf 3547567))) (node (node (node (lf 873787397950750852) (lf 1116992771199516683) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3422904355) (lf 128654940913716) (lf 3422904355) (lf 3422904355)) (node (lf 15369543813) (lf 1103472078994309146) (lf 15369543813) (lf 15369543813)) (lf 132507192058031)) (node (node (lf 81605370723245044590002182) (lf 10201022488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361732267) (lf 128657491050554) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 16443031590) (lf 16040730831) (lf 16040730831)) (lf 1153058410315284696)) (node (node (lf 810733704834072708) (lf 14631010362) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879702701) (lf 15034138710) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 8781505937789120135176) (lf 1777753) (lf 1777753)) (lf 3178789)) (node (node (lf 981871590588432522) (lf 11543199788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1116998272919437464) (lf 16442785800) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 7181459523) (lf 8781623061066245931070) (lf 7181459523) (lf 7181459523)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 136354072559627) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 8486367065097252634678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 1103472079396962336) (lf 48933703852101) (lf 48933703852101)) (lf 140753663541424)) (node (node (lf 5435957261) (lf 8634040080386325397528) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510409228) (lf 15704342586) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948559) (lf 1130514568956166192) (lf 16174948559) (lf 16174948559)) (lf 3162371)) (node (node (lf 118209782161559) (lf 119860190478408) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 15705260138) (lf 1466419) (lf 1466419)) (node (lf 123709622395033) (lf 7231979442191768993812) (lf 123709622395033) (lf 123709622395033)) (lf 3440941)) (node (node (lf 2214846487) (lf 1026943871886327852) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 1130514566540247052) (lf 35738356244511) (lf 35738356244511)) (lf 1603336999258325028) (lf 3482023))) (node (node (node (lf 10268844169) (lf 1035913686403563544) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 1035951071812173878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882211803272) (lf 1103473179177041956) (lf 972891882211803272) (lf 972891882211803272)) (lf 2023651)) (node (node (lf 7674638256168252833928) (lf 9150666008041444212760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 1035951072483262528) (lf 3288719399) (lf 3288719399)) (node (lf 679955) (lf 16845881406) (lf 679955) (lf 679955)) (lf 3178761)) (node (node (lf 48929945329673) (lf 1117018062383415396) (lf 48929945329673) (lf 48929945329673)) (node (lf 169328347742228) (lf 128658162139236) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576312102153994270) (lf 7231979448788838760480) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3424567)) (node (node (lf 12819095703) (lf 1008906384169156660) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 1130500273425743892) (lf 175926223028256) (lf 175926223028256)) (lf 16577847527) (lf 85772108652568)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 123705863905425) (lf 117659824472116) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 1103486372377247766) (lf 15235375299) (lf 15235375299)) (lf 62129856929871)) (node (node (lf 11611021453) (lf 7896026202248525037592) (lf 11611021453) (lf 11611021453)) (node (lf 11879620745) (lf 1035933474257109050) (lf 11879620745) (lf 11879620745)) (node (lf 13557596300) (lf 1130500274633703462) (lf 13557596300) (lf 13557596300)) (lf 16712130791)) (node (node (lf 3556941829) (lf 12080873524) (lf 3556941829) (lf 3556941829)) (node (lf 1450033) (lf 1117015866312949832) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 1103512765488545886) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3277079)) (node (node (lf 1269787) (lf 1008906383632285740) (lf 1269787) (lf 1269787)) (node (lf 12282405017) (lf 1103472077786349576) (lf 12282405017) (lf 12282405017)) (node (lf 141302345375905) (lf 104465416306736) (lf 141302345375905) (lf 141302345375905)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 15033524282) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 864791188308705334) (lf 15235063971) (lf 15235063971)) (node (lf 14430101705) (lf 1130496975293464602) (lf 14430101705) (lf 14430101705)) (lf 1080995317913796782)) (node (node (lf 1695889) (lf 8412580072309605793816) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 126458870415418) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1827023) (lf 1103478677137915946) (lf 1827023) (lf 1827023)) (lf 2056381)) (node (node (lf 47830836387863) (lf 131951865233466) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 126458199326806) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882121) (lf 81373255860236) (lf 66526426882121) (lf 66526426882121)) (lf 3162407)) (node (node (lf 86322065875085) (lf 105564659515436) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814563866) (lf 1130488178260787212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 114362363281476) (lf 15369789635) (lf 15369789635)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 136354475368568) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 1008916279908171830) (lf 12148056227) (lf 12148056227)) (node (lf 1477229061658452036) (lf 1130496975696117792) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 974947)) (node (node (lf 3288604689) (lf 14630977560) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 1008916280579260480) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 1130522265537675312) (lf 16174948553) (lf 16174948553)) (lf 3227907)) (node (node (lf 963857191877664914) (lf 123159664885846) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3557187603) (lf 15302656100) (lf 3557187603) (lf 3557187603)) (node (lf 1117015867454570648) (lf 8781505944386189901844) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211569)) (node (node (lf 4228112411) (lf 15033794604) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 1130534357749841932) (lf 34638576148511) (lf 34638576148511)) (lf 134155788370084) (lf 3252619))) (node (node (node (lf 106507) (lf 10470227992) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 15033876534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 1103478676735262756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056403)) (node (node (lf 1812127763) (lf 819749700650844204) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 15033958464) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 1130534361507938372) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 84122774184073) (lf 15436316774) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058197) (lf 8855491124144743727206) (lf 12685058197) (lf 12685058197)) (node (lf 123710025162911) (lf 118757993938976) (lf 123710025162911) (lf 123710025162911)) (lf 3440955)) (node (node (lf 1318945) (lf 864790088797077556) (lf 1318945) (lf 1318945)) (node (lf 12953559201) (lf 1130514567077117972) (lf 12953559201) (lf 12953559201)) (lf 1108016365720846502) (lf 864774695634010123)))) (node (node (node (node (lf 1335429) (lf 1116987273641295883) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773784) (lf 1026943872423198772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6778593349) (lf 1103500666028621846) (lf 6778593349) (lf 6778593349)) (lf 61030076833871)) (node (node (lf 11611119757) (lf 900803493190123544) (lf 11611119757) (lf 11611119757)) (node (lf 1400875) (lf 12885426234) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1103492970520854566) (lf 6376005711) (lf 6376005711)) (lf 16577781943)) (node (node (lf 99516339626131) (lf 963870386285101110) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672337) (lf 128656283091016) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 7010429355525432049672) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 10404224882845061103626) (lf 9150404810258172526636) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 2039991) (lf 1130500272620437512) (lf 2039991) (lf 2039991)) (node (lf 1153045214564843680) (lf 107764890763326) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 475147) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1026920777309962294) (lf 15235113123) (lf 15235113123)) (node (lf 15503909059) (lf 1130511268944838682) (lf 15503909059) (lf 15503909059)) (lf 1076488969238724782)) (node (node (lf 1433759) (lf 9150449835259330035736) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 1835066) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 1130517867088445482) (lf 62127843434569) (lf 62127843434569)) (lf 140754267570364)) (node (node (lf 84023517438318590189256710) (lf 119859653607488) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766673) (lf 128657894621290) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973286937) (lf 7010528436916257636364) (lf 5973286937) (lf 5973286937)) (lf 3309863)) (node (node (lf 103914654638221) (lf 8486466138791496826924) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559197) (lf 1103473177566429196) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 118761215164496) (lf 15504007331) (lf 15504007331)) (lf 3441003))) (node (node (node (lf 319495) (lf 1117021358502264843) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 8486466144289054965814) (lf 11611185285) (lf 11611185285)) (node (lf 14564270277) (lf 1130514567882424352) (lf 14564270277) (lf 14564270277)) (lf 679987)) (node (node (lf 10805715085) (lf 15033630744) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 8486466149786613104704) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948497) (lf 1130534360165761072) (lf 16174948497) (lf 16174948497)) (lf 3293443)) (node (node (lf 1253401) (lf 14362574934) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 15705309290) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 104463671476246) (lf 122610245066907) (lf 122610245066907)) (lf 3375413)) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 105565935550638) (lf 1103469879568367636) (lf 105565935550638) (lf 105565935550638)) (lf 61029808365607) (lf 3449251))) (node (node (node (lf 1155211) (lf 7895981166252251250712) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 9150611981338590085174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772246211) (lf 1103489671851704356) (lf 15772246211) (lf 15772246211)) (lf 1728691)) (node (node (lf 10403094675) (lf 1080958479038808108) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 125357211287616) (lf 7449600047) (lf 7449600047)) (node (lf 729171) (lf 16845979722) (lf 729171) (lf 729171)) (lf 3244301)) (node (node (lf 10268893321) (lf 16644276344) (lf 10268893321) (lf 10268893321)) (node (lf 30239992635415) (lf 131957099724906) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008928926708973726) (lf 104464611000356) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277119)) (node (node (lf 10625612834976808763408) (lf 12080070708) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 141300197630113) (lf 1130525562193559572) (lf 141300197630113) (lf 141300197630113)) (lf 1630363545429098570) (lf 1116976278524854283)))) (node (node (node (node (lf 1597579) (lf 1116991672963498036) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 15033860148) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 16845553686) (lf 15369543875) (lf 15369543875)) (lf 132507192090855)) (node (node (lf 253963) (lf 1026904284635545624) (lf 253963) (lf 253963)) (node (lf 90067113590792198824411146) (lf 1080981565829988410) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1103500667102363686) (lf 7449862223) (lf 7449862223)) (lf 25233924214)) (node (node (lf 6641530511650192507012) (lf 1080963976596946998) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124826914795126800) (lf 14631485526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134423) (lf 96766150443016) (lf 14430134423) (lf 14430134423)) (lf 3178785)) (node (node (lf 120407194820755) (lf 1035922479140782124) (lf 120407194820755) (lf 120407194820755)) (node (lf 2039989) (lf 1130514566271811592) (lf 2039989) (lf 2039989)) (node (lf 7181475939) (lf 7969930293024530235454) (lf 7181475939) (lf 7181475939)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 13422362635) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 7896071254737473241142) (lf 55528894275619) (lf 55528894275619)) (node (lf 126458200129730) (lf 1130525562596212762) (lf 126458200129730) (lf 126458200129730)) (lf 202317723713584)) (node (node (lf 1187857) (lf 9150485864056349065240) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 15301640250) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099088) (lf 16443064362) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 17248952545)) (node (node (lf 87421443301523) (lf 1053947876390813760) (lf 87421443301523) (lf 87421443301523)) (node (lf 16174817457) (lf 1053968771272491110) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930391) (lf 118756651761676) (lf 136904298930391) (lf 136904298930391)) (lf 3244331)) (node (node (lf 846763051944411276) (lf 123159933452332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 1103478675124649996) (lf 864795044384964764) (lf 864795044384964764)) (lf 1876069) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 774704908015599640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369281669) (lf 123159933534262) (lf 15369281669) (lf 15369281669)) (node (lf 14564270217) (lf 1130525562998865952) (lf 14564270217) (lf 14564270217)) (lf 2007267)) (node (node (lf 14026940553) (lf 125354526933016) (lf 14026940553) (lf 14026940553)) (node (lf 846771849111306380) (lf 123159933616192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132506252353681) (lf 1103500668712976446) (lf 132506252353681) (lf 132506252353681)) (lf 3482023)) (node (node (lf 18143619768329) (lf 125359359230052) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 8634112179761805312100) (lf 1482805) (lf 1482805)) (node (lf 1126021967331803290) (lf 6272631660065350516762) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3506485)) (node (node (lf 14966595743) (lf 131952938975276) (lf 14966595743) (lf 14966595743)) (node (lf 105015575691422) (lf 1130494775867523092) (lf 105015575691422) (lf 105015575691422)) (lf 1612353544697692198) (lf 3187075))) (node (node (node (lf 1155085) (lf 8633850929201975492632) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 128655075131446) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 1103503965503078436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007221)) (node (node (lf 12013723795) (lf 98966515957812) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 9150639008433912496192) (lf 16040468655) (lf 16040468655)) (node (lf 729157) (lf 16443375696) (lf 729157) (lf 729157)) (lf 3211535)) (node (node (lf 10268876937) (lf 1008905284120641580) (lf 10268876937) (lf 10268876937)) (node (lf 11437512780695877238806) (lf 1130480481410842632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179345) (lf 104464745218086) (lf 123710025179345) (lf 123710025179345)) (lf 3408193)) (node (node (lf 123705863954585) (lf 8855301945472603127860) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 1130534358286712852) (lf 1614019) (lf 1614019)) (lf 131407411765419) (lf 10470121530))))))
set_option maxRecDepth 524288 in
private def p29099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c05f80d30196031465b8b95177a3ac422e8eae9d6f01d402b86ff0e021b34368878d0e6609c45a2c00f08d52cfe0398057044a3a8c15088438e621f8439e461b9a2a002466a81e70c36210c2fa86ab0d5219b433285ef167d210e03981e71d3e1aa43558e07060e30e464c8cf303a2089424f8e77017e033c06980cb018a315c6788b9f178e05ce0b987bd807e1174036461b80e63a7c35486ab1c0e0c1c175861b062e1ef461c8c9919e6074402b8ea3093e39223aac7550e651ef635586a90bea210c24e85f50f7a1b443998ea319511ef63de861c8c37186c2fa8b449d6b015c7514b458d5a191c35586a91689186e15d82b700e63a7c35486ab1c0e0c1c1758bc71872326467980571d46127c0e887310e661b3436887170e021ef4053861b01a60a7475a8cf09d3f12bc74f4eb58d521aac703830718720bac06d84a31d3e33cc24f81d1014e064406780ed18ae31245f74eb38dfa1f7c3794eb180ee00fc04c4eaf8d5e3abc036817302de06ea757c6af1d5b00fc02081be9d571c040534ea983ce0c0c753c38507bd3a9610e82b49d4708941384ea18bea11b274fc6ab1d313a7601082b49d3739cc6284e998a4615f271ec6ab0d5212747038cc6860f01e471e4009860e002473ec1c313830f6c051c39107bd002668a8e9913820c1c73082f100e639b47288307050e0e0c14583d707be0f840f581e7014639f40048bb1175a2ed47408b7e9cfb31446388b971d023032004c0730576031400440a38d561aa4051849d1c0e39f274cc9c11cda3a5e7288cc09d2b1c3409a4e938d56126424f8cb71bbe32f2748ce0718713a3e02e800302690c8619080a69d1b1bd4745c7e10e9d3a2603e84a10179270614389c09d0f3a0c0534e858f9e1c32741c70d0eab1f3c38043218e0a0c8436cc6d90ea9002617586ab0d520c6c71d874d001201543648c0b0e76381c15085f5182538ce0388073185d270618389c107060f7a624c077036638ca5c8c7df0e15270618380771cf634540e181eb03ce0774660807305e227046388c0518923204067849f1d06057c1458b909383345418380771cf63304178807303ba079c0f581c3138231446068cd1093e3a041458b969d07015472f4e8180aa00bc064815f1cff017471bc0a71c6e1b9a4e0cd15060e01dc73d8cc104420bc403981dd03ce07ac0e186af05b21aac35482b913820e0c1eb83e106361d3470386c90e760a842fa8c1300aa39f24e0c0cf01a6270462c848318ad1c6e3df871a93831aac35485f5138139f61788073198e31ec62b8cf30572033c24f8e3a9cf71aa411882b49cf30fac1c183d69cef0b9c02b80a71c761c041f086d107ae1ccc1ba826e9cab38fc1f0837507ad391672a872e9c6b1aac71a8e3b1a0633e47224e75839a04d2739c1ab1ccd39c63ef872e9cdf1f8438b4e6d8d5e1aa416e82e100f60c0c735c22b056939a63f086fe9c9b39343824e678d56399603c81a29cc71b24373805c9cc307741f683da9cbf029c37e86c90e3e07d272ec1e31c61390e07a814c8dab033c721805703e61c7c39187250d921b4436a86fd0e5e1bac3a980a704e2018c02e83230baa12dc0188d031bc233ba72dc70f0f7e1cd272cc13500ba395e3858e558fbe1b9a729c7e50f9139463548e4780f6391a6fbc07d1bed393e38882251c9b09bc36c87369c9708342cb47b58fc61ed2724c737014e1b643824e3d8d5638f2723c303056139166ef8d109c87070c35581c5038e31146118e4180f238f271fc22504dd38f607e81a69c770c6c71cc0a70e9a38de3ef86fc9c6b1aac35480d306361d3436486fd014e12543e24e33808a026267cc6ab0d52126c3e2ce0719f11b7e36f87c49c631aac717c079034d0f66266864487af0f6405b83d68ed31aa4185863701720f6a371c6e30ed1386e70d876a8dc31b843ed4e2d811a1242715c6830d39385670a876a9c530d2c713c6a11c4b0d8c3cfc7d30eb31f8c3ac46dd8faa1b743c083e48dcb1e7c37287d10d41388e1dd86b69c431a242864e1f8cf61ae4353422d845a009a3bec6e50ef938761f3837d0efa1d8e3f287629c371f943ab4e1986920d8a70bc13106f91c4e37087129c2b1f943e84e138cf61a9a708c20d0b311d6e3f2879e86871f5c3ad432f86860cbc05e4e0f811a082c0de4e0d8cda197c6e841f1863207c41f44e0b86020aba704c4790911381e03e84a9080e11fa702c31f1c071cbc3ef874c9c030ed435b4dff887a1a5421d417b81ba05ec0364dfd8f7e1c3a117c0b5004d08b6116822f0cf137ee34a84a9087937e6254843a9bef12ac23f4df58d2215d26f9c1890aa5061e071818708ca01b26f8c6450c9a0bfc6f7c4b3017913d607d84f4897f199c33985248437125425f4217843602ac10b4ded8d522b1a6f5c0e1068937a617f86348b1f163c35b4de78b0a1ada6f2c67f04ba174a6f1c6c30d6d378625184550aef0ffc21e45758aee02e42ba4dd78946375a6efc1df0b0e12942bc4ddd8946117421e4ddb81be11840364dd98946117421d4dd788ba13826eac3bd0d6d374e33786611ba30edc35b4dcf860a0ac26e6c2310559372e34f85c51b931f4c3d5c7e30f55371e07d81050375371626484db017914ce34285330d412c8e2958b229b871a1c3504dc1862a19026dfc35107860eaa6dec23106020a0a6ddc3150581) (ReplayFast.packedGroup 6 0x71c0f981351dd73a143914ee982ca300a761c07701b20b540234e7b8faa1e02485c23106020ad2434c90b021a21a2736ce6d180605a45c34e6d82c605845c64c5d983231740af8ba2990b190c31946e18dc21e6a40ac3eb07ad1f563eb87d48e0b1c140534797986a0c1c60847698fc61e5a14cc34b06c5068e14c8ec30ed2310c0d18ce68e9f331435786ab0d5a1aa41f083f903b2069c739802101ee2f145f5806f018a00cc04086f50fc21d3c18d82e305ca1ef615a8cb283470c1c35786ad1cda1ef440a8c8507f2076473981a305c11ef63de86af0ce219941c5827d1cf60a1c16c88149cdb1ef435786710cca2054736838b04fa3baa736c3e11c0b3ba46f64c858d523ba454848158d5227723dec6af0d5201ec03b82dd10291da676182990d523b8c0b98c8518621ef4616805705ce39b41eb83db0ed20dd405c81dd0baa18cc61282750c72033c7024e6d9d860a646428c310f7a0f8461682e700ae3b8c35586a9138239840e181eb184a30fc0678e07187201d424d8e3a8f7b1ef473680771dc61abc775ce7b050e0b62761c2991d863b8c35489dd06620f6c0f18c429d87310c6f686710cca1aa418382890716339c7618ee98d523ba41e18b009dd31aa453f477d87ca1dae3be876a9d870cc44ee4299853237b2753c79f06c1321677181e313810a6614c8ee3056e394435489c11d86398475381e3184a30046178eeb1712057c4724299853232147778c3491130d2c1b04299990a3bb43b587e50eae0adc1ba835111123bd47798cb305323ba46498ef9850e0a2463a82b919893ba61ba8ef5056e3bcc6598073060e304477482b9057a33145e2829317363be40e181e503b2338c6298e811df7126c18bc31719b53be606c8307182201e435586a9034e39cc0118c53038e3a0424980bd08fe0bfc77bccdb093a33aa779c0790d523bca774c079056e1aa463a836105220a345cd8cc51dd22f1415d8cb304560aca774c0cb1dce0c1c6088ee517d603ac0ad8ea90e123ba277acee303c60f7a444c35106ea3214776876b0fca1d5c15b86a9186a394477183d707be30bc0f381dd18023094761839907d63bac6188b890572057c1b088889de70acc1588021016e38c2776cc851dd93bbe1838eee990b310c1e0865d0cda1aa477983c31602068c1cc8a270b9e2d9c1208c84834701e435786ab0d5a1aa414683f903b2068c1068b569de70c1c1e08eee9de307647394eef8cba19c433686650d5229fc1c58397071a0a1c1408b79144e173c5b8868316ce09042ce8dca9ddb1aa41d68351069629fc1c68a269dd70a4c1488c31057230a2183c1e1060d3ba6772811117d53b9603c86ab1dc93b9e03c86ab005600b45e28beb1dcb03dc0d781a49dc70c2c17e81729893035c62447098e121f843744ee1985e17d461c4edf8c9a18ca76ec4a701793b6e17282e719191ef6728830f0d521ef40b9830b1cc23a9c4e080b90386078c0f586370c6638cc31c85eb0d561aa46048c8d189a329402a82e5019e381c71c849b19313ac624d8eba9d4f079c7534e7d81aa3ac273bc0f71cb91ef67618edb1cfa3b641858e611ca2270473b80ab018a034c0678bb10f7a316276dce7d1db20c2c7308e51062639de18582e700ae1aa44e080b903d618cc31c81e31c6639dc71c8ed7093632f2765c1e71d9539de18582e700ae1aa41128e77092618dc31985d50c7238147514e7d9db20c2c73e4ed9861e05ca765c38502992ed67658bb517793b5e35586a91c0e32d276ac02b01053b4e3e787329da3302c5f18b951d9f056c09a4ecd819603145bf4ecb857e0aec6364ec98e463b1e3e786ea9d53015c7544ec58d561aa424e8ebb9c0e326275bc055014e3a0c09e4e9781a6029a72ac7e50ed52bf614e8cc08d9b038c364c58b04311766200849082e705cc75b43178d561aa47034313819e032c5c6417399aa05cc067831307da318a189c1731d763a5c1128d150bea015c03a8cd505d61ab435483d706ea38fc39886cd0e7a0a8418983170c8e2bf20b9cd151d2e17d40b98ebb093a01d466a82eb0bb2070c0e381cd0d920aec6318bcd1ce6310a39dc6a916011b26112805705421cec39e86c90d9a1d343988e5506353b0e1d086d1872a0f5a2ecc22500ae0bac3548e77014e0ae438086d10e663a8c71f85d906ea0ddc1eb83a30732289c5bc83611d831e7c34f4e979d2e33047368077056e05cc75d8d15093a01d466a86a906060ad47308021043a39747608e77019e318a760c1c7039a30920b9c173183d3afe39e8e8b063d2ed615c8bb482f701040bd4ea9805a0172712ce250d3d05ce75481729d7b1f8437a4e399c720c7a75dc009195105ce0b98eb78d561aa47038cf682e734540b985f51ca71aac3548b468f533a7c67e461b8cb2394c3d4417383ce0c1c719861b1a2a335417580090d561aa46468c2f00ae381c74f8173196a32f424e81d1014e1bf437f87010d921b34368874d0f1a1ccc75b826f06ea0f5c1f083231d7318345a34eb78d521aac7038cb5093a2d12023c0470131186e0f383071a2a335417580090d561aa47038e9f0c363aa46468cbd185e32d424f807502e6015c0f38e9f197a074475b80a71c761c041f086d107ae1ccc1ba827482e702fc06780d3019603146278cb7172a05cc5de4eb783ce3a7c65e81d100ea015c18382b71d6e)) (q (ReplayFast.packedGroup 6 0x4422283fb08751c66017828d18e90a6e1f0829b1db61c6277fc45708753ba637587cf0e4607d23dec0b701621aa410e82250f793b6e050837507ae0de461a80ef03de04ac0f6815f0192070c05c80530d5607d439187cf0dd61c3476a8137088a14242ba8ee919ba15fc670844b1db53ba622280b908923b6e66c83ff08753b560af8e9581921cd602980628e330f8414d837507ae057c06480a1038630b4649807101de0f0c0c8c1910e2e1f8439081f48537057c064812b0142070c029871904e630b40388eff0e161c3c3ef87bf0dce1c0c14d80a70e6a31a45ecc02f00b91cd606480ab0162014c02e802900562ee47618099191e0b3c76d429b8ce219947588ca503d63c7a139c15f019202840e18e87053630c41398c291e0a2f64617427382be032405081c3017202dc02986a9043e396474782f50f4a311439b82728537070c743829b02be03240298eff0e161f7c3738735178200ac02e4e8782be03241738e588e6b014c0af81c31dfe1c3c3df87350e161f7c37380c9017202dc3548e871cb2017417a8005005e3224139c2730baa18da644ccc31e0a3222743c15f038603245ecc2ed1cb11c6611486af03de02840de829b80a6057c0e1829b1dfe1c2c3ef86e70e1e1efc39a815f0192070c05c80b700a61aa472c805d05ce0bb417a8005005e39ac1398f110baa18dc661429b82be032405081c3016e396417382ed18623c4461742298142057c0e18053185a01c40778eff0e1a1f3c38c8192814319c4332830703c6028478f80b9016e1aa4784822917b23cd414d4bd980e601d476b429b9e12028479481d903c6070c029829b1966313c064815f1d0e029c3808bd90f9e000c74a4e879e1202e405b86a905ee3cb46614bd99e5207647848c4f02be0324731429b9e5207640f183070386014c76a829b1dd2057c6298bd905de00ac05386fd0fbe1bcc04082bb1e610a6e76a80a11e52078c0e180530536000c773813505de3a1a76ac1d900b2032418980c11daa314214dc1d900b20a6c79381e305363b940e18ef180a639fa772c2ef05ca331214dc1e3038602e405b80530d520a6c76a8e63014e0bbc1788f2d19d5398e0298e6297b32ec47728bd89dab063c0d181d9017202dc35480c9019a31645d884831e5e315a14dc18f0346070c02980c11daa0a6c73f4ed58182028479481e3038602e402980811e061bdc37a84450f9e1f8438686ff0276029c28482ef05e233ac2f5844084533c2479481d903ca078c0e1805319c6317c65e80c900e60bbc11480a70dfa1f7c38f8ed507c60a24668422983ca1aac3548ef081433ca405081d903ca078c0e186ab0d5208a46528ce318be3c2465e807305de0a1c6408e811de33bc479cce0719e53bc605c80b70d5212747968d1084533ca405081d903c6070c05c80b70162014c35586a904523bc46498c4d02be3ac479b8f39191a3bcc15a82b7004a11fc64c80751e761f8437a808117723c4464783e305d238ea79dc6ff0e42029c1e481f29e73028479b8eb11e520764626815f03c6324c77881c300a601cc1778e7e9e6f00ac0168bb91dca2f7a758c6ab0d523ac2114c0b9016e1aa41148f35893e3cb467c4f3385ee330a798c28918a13cbe2fa8c8518c931b61f18322845308a463682870d561aa47038c7a98db078c11483171e1231b46604f2b9c0e336a636c0731e5207640e182ef1d02318a114cf091e52063c0d181d903c6070c03a82290bea32cc62782f7050e3a04636422986ea3cac11485eb050e3222114c0b9016e1aa4141863704523222795c0751e123ca40ec81e3038602e405b86a91e563cb62f586369e5733ac6328cc305de3a02794c307183d3c9e064831318a13c9605b80b10d5238fc1378ea59d4a313a72cc0531d1e1e9439b826f0016001472c4f239d4a32f2747c0530dde1c447474f21893e33e23aac75504e90286050830703c619c433282691e3f0e2c78ec6ab14c53c667038c568eef029c1e887030f7e1dda76ac1c302be07ca050c0a1031e068c0ec81e3060e014c35786ad1806304406482f31daa0fe478b83e310760c1c0ec8c0303c630441f181e518363c640e18e3b056e3bcc605829d152d3b5618381e518363c640f18c1105e6076460180c9038602dc0298f1d014e1bf43ef86f31e3e3b545d64e639cc61bf278fc30703ca306c78c81e318220bcc0ec8c030192070c02980b71e3a029c37e87df0dce3b945e9802d02ca017278ec07300de302c7888bac9e331aac354849b1c0e304a050c1d903c602dc02983791dce314c064815f00ba1b9c37487df0fc21bf437a8f1901420b9c1768cc519663bcc7888f1b856e02045e24f1983c6076462980c903ca338c0e180530d561aa47038cdb00ea126c0534f17998a0de46064e698022029c73486ca8e871e943a14e6b8d5231c4658807b1cd53c5617f86369e273c4c6224f0584563c12789c3a919853c4603b86a9059a0ac2787ceb3014d3c3637f80a68e130bfc3224111805a014c064805f0e120442778c0c9018231347788bb89e1732c41d48cc49e1301ec4854f079cf60fa2782c6a900f60b241594ee982b63ba2764cec903e531767368c5c9e07014c060808100be3c0676386f69dff03bc09a4efd85fa0f6a14fc073053d3bd60b3816317a53bbe17c82b492171aa4485476d8fc61db2776c0530192) (ReplayFast.packedGroup 6 0x1c8c5dc829b09363c625dcc0cb019a31443218c588e4702dc05886a9043a089439147bd80e200043e580b9016e1aa409586370baa18cc0e180b100a61aac0648e070f7a08740058225056a3b5c24d80a70dfe1f8438b81928f7b18e414d8271092e126c3978cf10fbe190c3a68c6d198d00063e580b9016e1aa409586370baa0c840ed81e7000600040e180530f2e314c3de8ce300e2032477d829a8f9702e435480b7025618cc19081e701621f2c17982e705da32cc3ba8cc48f9702e435480b7025618cc19081e70162324c17782e9191a323c3bac335056104ae19081e702560a8e15182f505ee324a151ccad05e633aa095cd150eea0c840f3800301421aac354812b194a338c61f87cb197a0ea41518aa7893a3ce2151c7cb197a08940508c3f00e2070c02986ab0d52029c37f87e10e7a0a8c2fa8f388f97028461f8071038602e405b80b100a61aac35482b5004a0874115847f190233cc017849d177104ae3ba832103b6079c35786ab0d5a2a9c1fc812b0f96318c6268c9318d2323a631cc630d5a1abc0f381db07f202dc05886ab0d52087410f87bd056a39ac701cc4f18d30f8c5714c63893e070c0298071014e1c0c3df87a30e021f3c39986ad0d5e079c0ed83f9053609bc1ba883b0baa127c0e180b9016e02c43548cb3056a00942218bd98a12159a41dc04703211f2e35686af0642079c0ed83f9093e02840e180b701621aa46168c35184a30c461783e3056a20ec10e87ca82571ab4357832103ce076c55383f9093e02840e18073025630b461a8c25186208941f187ca954f127c3ba80a10d561aa455381a3185a2f647038ee097b302840e180b9016e02c402986a9056a3c44012821d175e01bc0158bb9814e1bae14d86fd0baa1f7c37386ea954f127c3ba81c300a601c405387030f7e1e8c0e18564902b17bc220412b893e1dd40e1805300e2029c37f87e10f1a1c5c19081e70d561aa47038071093e070c3bb8cdb0bea04aa3bbc6ab00c50f3635586a9079a314a3bac32103b6079c05080b70d561aa406480cb018203346128c5318ca31445d88c591e22120c62783cd98ae0ea42fa8aa68643000460f429b9c9209c2095c46f001a064a001c00103d2307a000c6710cca04ac000800305360f341e0838b06421dd21e8c1c307a11dd61bc8bb905e60f0409580a10386014c3bb81ed102a087c13783d18e661f3c3ba83d08eef077c63146f98d561aa424e8f1886430004001829b079a0de409586710cca0f041c58bb905e6014c18780cb0df20c845ec87771a212f661e086af0d5a077c1fc81908eef01c41798777197a0ea451d4777838602e405b80b10d561aa415a82b1004a0adc23f8e3b093a33ca190c05305e60de406586f9177201c405081c3016e02c41908a3b17b2127c3bb4bd98d5238d478982b705611be605c80b70d5218dc31985d50c721be413a4bb98142310a40ac0b714760ea473583f314990f361e68ce68f970bd402980cb014e1bf438087df0f9e1d34399832304e2183439d475385ce02e405b86a90c6e18cc2ea863904e21be67018322879b02dc000829b0006028405c86a91cc230941e686f905ce0bb417a8c51189e319472883390c651be605c80b70162014c35483eb18a2032c37c8c650c6e18cc2ea863906461d443e7873304e23a8c7524723856a313a37cc60b02e50a6e00080a1016e0a6c37c8c351cc2309238cc1df03d6314a37cc29b07c20f3467346eb887a111403046d58fc61f2c32c43cd8006000405c80b70d5239841eb837506420b9c17682f518a2313c6328e51066a18ca190c05301de01c40e18f250e6e1e9438e81928537000c09586710cca0f041bc8f1e84e730fc0ef8c248007000409580b70ce219946268e610716324c00180478d563c741e18aaa8007000462681df194a3ac405b8e61192602846168071038602e405880530d52000c65686330c72011c64682b1056e064419c8c8f01960ba419041918d562b8a023c001189a02dc7308c93014230b41d48a97016e00046268e6119260bbc05c86a9000632b4319863903be329475881fb008e0fcc6474047814230b403881c3015602c402980cb06420adc15d82b91772011c63440038002313405b8e611926028461686ab00063234031c3a91555000e0008c4d03be329405b8e6119260bdc75880a1185a01c40e180b100a61aac35482b1056e2b8c1f98c8f019638ea000c191053632a40af80c900a609cc1e686f90e461c943e787bf0dd61c3439987030ea601740af81c300a6000c09b850902be032405c80b700a6018c22280011cd60bb475185d50881000600280010192070c05c80b700a61aa41738323014e09c431c86130c661b5237cc15f0192070c0fb43cd82be03240e18ec9045109ce1398375102908a60298bd883230a6c0af80a1032208a41e68c348453070c0c8822902be03241798e588453064411443cd81de3bb20c8c29b0e32324c37c8bb9014230b414d815f0192070c05b80b10d5207cc0c88725079a0ea43df8c8d0ea60ac478882b70636323a37cc0a1185a01c414d815f0192070c05b80b10d5207cc0c8872507521efc64686f91db70ac415b8c75805602020c8c0ef00e2064238cc1ef0142057c06481c30172014c35786ad06f230d43de807101de3b6c0f983f90e461f3c36786eb0e1a04dc284871900be))) (q (q (ReplayFast.packedGroup 6 0x1c347918ca11c0e3a7c28a8e931c92166475b80e1105b01ec17c80bc879b1aac35482ff1c0e3c441e683a9105938ce25780089a0b3c7c2354009801e0024673400f8d561aa424b8e348013073c682807100a63a8415180a70e061efc3d18f510d521aac7038071039e014c0538e330012018c37f87e10f1a01c47a44009888a01c40e7805307f6003c004843c9c671aac7a680630d521aac70386ff0fc21e340e78071191238cc17c846b0dd53a8635586a905fe18dc70385d51d4232a40e7807100a60bcc05386ff0fc21e342358cf69d433a84654433b8d5201ec158833b01793a8600781cf00e2014c179829a9a0b01c402986ab0d5202d405d84931a0a338c0e88e070962336c1518d15014e1bf437f87df0fc21bcc3c6846b000e3c6c7508cb29e371aa473c8f1b05613416249807100a61aac35481cf09620a8c05386ff0fc21e347038d0500c63d2625a846b1e963b5a682c0530962124c03881cf0546029c00086ff0fc21c5c38187bf0f463d4c7a7844d088a1c043e7873307f6003c6828509087e17541384d05839e124c74985671836341428d8f489ea7073c2498f518aca32927a7c6a90d5612d43568f4d1e9e2d1c5868431168618343228b4a9e9f1bfc3f0878d092601c423587c49e9b1bf43ef86e71e3d3d2e73c848c9e933d240bc814e9e93073c03880e903253d1e38f81f69e8b00047354ef79c0e3bda7a1c30b00022702735c2fd1cd53d0674f85151822338407781cd02c6029c74181369dbf1ab4354830b1dbd3cfe25a86ab00021aa417f8e071e223cf603b848c9e771aac66e8ddf18a53cd635586a91e6701f423f4f3185f602f25e4cbc91cf232da5e7ccc31cf22f3a797c6ad0d5212d424c87c51e5b0c2476f472386121c8a794c4d30c993c9e17f8f109e471aac00084af0afa14240298f230a2a03bc09b81631a151ea63d48c149e4b014c0044f239d3e308a749c1cf00e23a4a050c0530d52028278fc053000e018278cc4a50966340a650c00100a61aac74f84af181215f407785090a2a04dc0b18ca09e27014c78b8ccf181a058c09d4f118d561ab4257857d0af202f428a80e501c2166275bc2f700e2073c00086ab191a3a7c2578c0b0afa03bc1bc85091d6d322638087cf0e661bf43ef86e7198601ec4858cad07820a8c00080530d52322417c821f04520ad4137815700420dd41bc814d184532ee00186ab000212cc2be81cf079a3bb474f85151d4a323465d8c0b1df7058c77cc3791cb13bb617482f3191d3a9635686a9060a18cc095864c879b1aac259857d0a1215e40e780710d5a1aa418782ff0c66190c74f85150b32038405e807b196a32341e68c0b05e61254749c0ef06f23ada73cc2f91e2139ae1f583da9ca301f47284e53880203642484e518942039405e4e4d8c1a25ba375c0530d5201ec48582b51932009410e822b05ea31ec053802f0dd531a6763873e98b3032c0608bc082571abc354807b05620ad405e822b02552ee672680a68257036c17040a18c6e00262ea829a80031aa405b80b90142002406580c1019a00046188baf1876120c6428c6880031aac555800103ba04ac1d48ce69763033468043cd9962190c65b40018012032c064800118a239e400480c901822ec40668c59090600047848c4f17720f346324bb98012032405c80b70d522ee43194e499822304c18b846e9c6711ac76b47078e0e029a67ccc23093a304a3e2c6ab0d521f12675c0b9015602c435586a901320064024847f0911320605386fd0fbe1b9c030400980020a240044c6980023c240508afd83463b84622446f8bea11ba544c6ab12b91cee1778f328e3303bc09b4317875200340cb400999aa000405c80b70d523cb40008f0900120c8439d80a11c66070c02983170e3231146328f1303b6077c6118d1101de33e43e5c0a70dfe1f8438b81968e33014c05080010e7600247848321062e1aac3548e530e3217d43bb8e908e3338cc0e18c4f185e3a4c0ed80a718161bfc3f0871701de064a18bcf091c66070c38c8ceb1966338c77d80a70dfe1f843c68ea1062d1cee00080b9016e1aa43e5863300121cec1f18ce68e771f2c00080b90d5202dc31980090d5a1abc0f783f918d21cec784832101421aac6408afd1e262a2257ec0a100023c2471981c300a62bf2640c0a100023c2471981c300a633ac57ece3b0d52183c580473b862a1cec18a8a9700023c2457e4c698d5a1abc0f7800101721aa405b87cb0c6600241fc8c6916063c241f18ef9196531a60008f0901721aa405b87cb0c66002419086ad0d5e07bc1fc8b0307c633ac634849d062d31a605080011e1238cc0e180531c711f2e35687cb0c8d317e37e80a68f97000405c80b70e471aa479643219dca0ba4659412b8002000e7848cc0800332a43e580b9016e1aa409586370baa0c840ed8003014202c402980010e4630fc62f8071019232047248cd107c61d4c10e822518d1392605c86a9016e18cc355864319fa38d6703849519e532060e180a70e021f3c39980b701621aa414d8ea31e4531a615a8cbc8e471f2c05c80b70d5204ac31b85d50642076c05081c30162014c3558723184a03243de8c63056a009410e847f053601d461c4c639c6630bc112829a8f7b1aac354849b1d211c8e3e580b9016e1aa409586370baa18cc19081db0386014c35580710f7a) (ReplayFast.packedGroup 6 0x30ec095c0791cce069c07b809d825602f2007c6a901421aac7038f3d0d521aac0508bb10962381c17f8633013a0bbc03980030002014c7938007001e029c37e87df0f2233dc31c80a11762086a19dc02d032b056c02e412b81b203840e040a1894e0282004c00300021aac3548c35196601e4004409d85fe000435484b10c660cec660409b8006000435586a9187232d4004ce9d034d001e0e981d718360c1c61f4003800e03240658003001231440b9800d86163982004cf450007334400380cb19aa000c00380c100122f3c00080bf0d5619b433286a9001a2d1c42580bd065a3172006c0070196030406684a30d56332c66e80631791002600380cd019602fc00086ab0012129c050812b18b2331403b83a9017a0c24647800d107628cc78b83a102a6226c0a6851b01ea333c0b38be6801b000400484a70142001c06680cb025633141d480bf18b201dc05e8309191e026c04e807100a60dd471f81950e6d00265d880078012001c0b98f43000f1aac0068063000e328435586a91ded06563d2871d0329003600380090d5e1aac35686a908de3c842b2800d1a2a12742b38ddf07f21be47038cdb03230f8c0c845678d561aa479c400d800e003435586a91a0612747038cf08acb38f466b446f800e002400083fd19663b5c234849b197632f21fec4931d4904ae6658cb1060a04aa003c009000e05cc7a18007801a159c03880530aca00240038f090642029c37f87e10e2e000c673807107520652003c00d0ace01c402986ab0d52328415180a70dfe1c043f087cf0f1a1ccc003877719ba324c68a8e0719b63a8c23785d507fa378466c4007801a159c038805319420a8c05386ff0fc21e3435586a9000e33746498e0719b620546f08cd907fa11aa40ac0a70dfe1f843c685d5168a0a6a003cca100121ab40038c891959001e006856700e2014c65082a30aca002435586ad0d52340440a890b19fa02ec2ea8007168e18343238b4a800f01c402980a70dfa1f7c37387c5000e37840308cef088a112c2208c111a1520566508565001a002400086af0d561ab41868815109602f407183f91c05340635586ad0d5232dc3258d0319fa3ae45534cfd80f6029c37e87df0e9a1aa41e6829b06ea087402382b3056e0c6a485c07b0aca1aa44854cf985660adc71c490b856a242c1584ca1994233463bb8ce6994312c40048cf91981159e0e781c51e76159a485c21d056e242a644c6470d561aa45a3866d0cca31765a5860d0bde2d0a2b2c00919a9003600486ad096a00342498499092a1f147978edf0c9a126424a87c5001e124c00086ab0ce219943548633060a3b5c7038e9f19b632641c58c1307520de4519400d801200340b9800d0aca12d400486ad0c963222608c5090a363a4c611400780e2014c05386ff0fc21e34003846a921701c402980a70e021f3c3998e3b04de0dd40234565896a0024356800d0c9601c40298cc519ae31740e782f700f6242c0538c8f0e021f3c3868c11194215946684ca180021aac2be85230a1214547894565839e01c402982f7014e1c0c3df87a30ac93046004807b1216323c17b81cf00e2014c35586a901760ad410e829b168e18345a5400d896a003400484b11dbd003625a8009001a12c4642400d80021aac258800d039e07342b38e991821003625a8ca109620024038800100a61aac354800d1926381c75282e719b632cc05382250dfe3c943f0862d0e2e1e3431c8e3908da0a740ca400d896a0024356864d001933e60008ea4801b01c402984b519420ba405386ff0fc21e3438b84b10d561aa43168cf90752065c006800b1e4a11ac75d4cf989621aa4319830519813286004807100021ab43548cc5039e12c475287231962323c77682251e4a19343164c899a2a18ec5534c858d5a1aa47964c5d8d563c2c5554aa78d562d2a40ac8150eee128c66e4815894632da3aac07700fa12320fbceeb03ed159e0e781d119c5002614480011cd600221e6c755014d0c5e1768e3e81431aa417f8c848013339c00480010d5619c433286a9039e028424983170afa0f347038e9f0a2a0e2c67c80470ace3b14375c37914c5159e02c86ab1a063c8c6858ddf0e1639b463287df1e8d0c5e35586a9062e3c845538d10862f124c35586a905fe18cc703864319fa126c67840a1839e01c4000805301420f3415180a70e021f3c3868ca10142002425781cf00e2014c00083cd0546029c37e87df0e3e1aac2bc857d0a12158c02c86710cca3a4c3d48ddf0afe3a7c1c58c0318ba011c0fb40a1839e01c402980091a02028415180a70e061efc3d186ff0fc21e3437e87df0dce1aac18b80630d521aac70381cf00e2000440a85671dae0be4375481599fa32f4072882c8acf01c40e780a10cda19942b385091912111440a4c8980e2341218bc1cf00e2014c05386ff0fc21e3438b8c89062e1f12050c0010d520bfc31986430676327465b82f3044a0282680c1cf001201c402986ab0d5202d405d8d010546029c37e87df0de6128c55583a9196e3b6c5e44317862e11aa680c009094e3402004c0091c66126424a8f3f0f8938ce719800900e2000402986ab095e15f479f850905463d02719c009000238cc24c8495079a1f12719c1cf001212d4038800100a61aac35686a91c6615f42bc8509079a0a8c05386ff0e021f843e787170f1a)) (q (ReplayFast.packedGroup 6 0x2600482ef05da324a004c09d1965001e1498b88800700041498b9a8003000c00081731e860002001cf4500031aac35480071e56000c0038797186a1aac03c8001034e03dc5f5815b001204ac77381a300ea003c6498f091966026c2fa8d1500b23bc40ea81c719c6314c2598ddf190901662498722801f01d400180070f2e30d435580790002069c07b8beb02b600240958ee71d521ba43f086f5001e071c6298e7301062f12007c009000e33140018797186a1aac03c8001034e03dc5f5815b02563aa437387df0e161bf4173807501d2014c05381370926126c284857d19c5001e35586a91c0e000c0d1800f000e3c243c683070aca003c0038f090f1a1aac03c8001034e03dc004812b060e000c0d1809f0e76014c02c86af0d5a04f43e28c1317de32d4016815b00e6398c05384931e5e3c846788cf31bbe15f41fc86f90a2a0f8c0c688b8827b003c0038f090f1a1aac03c8001034e03dc004812b060e000c0d1809f0e76014c02c86af0d5a01d409e8195014e124c24d849d092a2ffc6888d0302b615f46ef851507f231940c683e31155065600181a31e1204f402986fd0fbe1b9c0ca85f506762f8a0cac6fd0fbe1b9c029833b17fd001e00780090006000435582a306420c1c0ca81d30392001c6018ddf1ce612320cac009001e0a8c19086ab00f200040d380f702560c1c2b3800f05460024190846f032a127468a41959de601d435580790002069c07b80e902560c1c02980a70dfa1c043ef87cf0dce1c3438b821b08fe3cdc604819517bd11fe03a8053014e1c043e787330dfa1f7c3a686f3056e000c0d1831f0c1a0a6c13a8005043e0de40428c05059e2eb210dc053181a2f9c10d8c8e88df1aac03c8001034e03dc0748307168a2f22190c003000231143c68c31187230b403a849d0642074c0038e9f18010c86065807b0006068c02986a9014e1bf438087030fbe1f3c3df86e70e9a1ccc3d1832118020de41e6826f0c1a087467c4321819601ec00180010d520c8401080f505660ad45ea82b7015a3aa418f831b02ae05940b3863b07c2309461e86c918750c8603d800300a60c84114805d185200a4018822b004e0ffc61b43218006000474f8c3f02ae2f640a7413d88de308a04fccc7196217d466b400f89621c8c258800900060004355852300f20c1c73381a701ee1c74182800f013e074c0eb81c9000e30345e98c0b180615f428a802d1ce6377c60c8bad0f523bd415d844d1e05003e00484b10a4601e418380011cce04ac35581a701ee1c7418280e91dda014c23f857d0a1204f46468c0917be3264039815b026e1c2c38787df0f7e1b9c381800f014d04f625886ab000211fc2bc80090a4601e40d380230d5a1aa409e862d087a1364326413d89621aac000847f0afa1424004852300f20c1c733812b034e03dc38e830501d23bb402985d506423a8c03982250e6e3c943d286ef0e22003c60983790279003e33886650716002435786ab0d5a1254007883b1bbe0fe223fc0090962148c03c83070002399c09586ab034e03dc38e83051dda014c23f8c8d1e6e30245ef8ca500e6056c7588e7e88ff0024258852300f20c1c0008e6702561aac0d380f70e3a0c140118eed0642242c3de847e92171aa431686650d5a19bc21e84430a4a116c32647bd844a01cc02985d51e4a3a8c24d873718362fdc3d2837902b63a3a38ec0010d5a1aa431980bd0c9a1abc38e432197c60c8460545239dda000c00086ab186230e461680cb0f7a15f42918515180230f40e98efa8f7b000c0008ea5185e08940d180751862032c02986ab0d52001c61f87bd1e4a18b431c8e39053a2aaa38ec0e301b607022b3cc9908ff304c5f7832186f2056c72c412b800203240658e9b18b1026e77283211961003e5d88c9d182a2fcc0ad8ea88013000c0d186ab0d52003c04d8d15001217d479540098136002417c8cb28137003c00086ab0d52026c38e8f0905f604ac2b3878d096a01f423f8e531e611c7635586a91c0e003c151809b0006068c00086ab121601e418381a7025603a407b82f917921c741838cb51816074c5a24bc980a6308c6618cad03a60de47278716968b1aac03c8001034e03dc07483070006068c0298075093a17d46468be31816056c1bc81350e1e1efc38180a7019203046278e731779242e00086a90f1a01ec17c82b1102b0ccc05e412b8d5e1aac095478d80062bf204dc2890135159e00181a3000230ec6228e511dc1026e00185670f1a001c05d80b5001e000435586a90546205418381a7004203a407b82b51c0e026c2518bb0902b128c61d478d817602d400181a300021aac35484a51e3212ac61d8cf1034e17d401082b5196d159e14485668e3b17d467b4567800612bc003800f0546033405d80b500021aac3548567060e069c01080e901ee0ad4703809b8926000c0d18053013601cc05387010f9e1c3438b85f51932304c10d8bee8e2f014c6118bff043632b204dc493017602d4029805901363234605807506f2029c7418ed08acf033424980bb016a000c0d180530d561aa46228e071dc230e47828e79056201d46148baf056e029c0178eb3010915960e98c23182611be2fa8c0a84370de4767409d85e63232007c2ff0006000435786ab001e30d403c8e67034e03dc258809c801f028417f800300021abc35584b1001e) (ReplayFast.packedGroup 6 0x1f1c3d846eb8f8e1e2236dc7c70f591ab63f286ac8daf1f943d946d38ef61e52367c7a50f811b2e3d2872c8d931efc39246098fc21822363c7e10e5119663e686588d5b1f2432c40118db60042353c6d7002119be36980108ccb1b3c00846098d960042303c6c700210c86064805306410c5e02b83168c0b03bc02a8e748c073b8c4e0460180f6382a2e9c0df1bad173e33e85ce86e719fc1b945d18d52180a15ac07b05690ab603d82ac855f01ec15742b180f60ac22e6c07b1b990ace03d82b28abb1aac2ae45678d52181a2afc6ab0abd158635585608ab71aac2ad409980ee02622b2c67d0b99148e33e85d28a1719f42e8447f8d521812237c6a90c110ff63548600834301e40d041a580f2069210ec07b04390f463478e1e879b101c6fc400180022e8a19dc001172d0ce60008b9a8627076c18943219d920172189c175029905b60ed816d1c850c1e2dc802685df0b14151c75d05371f1c3a4428f8d7e193213bc3f50d6d09ce1dc82d8834f0ba406783e30635068e745873c83231b0c70041878af215ec2758560814f1e943bc40598ef61e3a004c7df0e29000e10d8003060e00040048b9f19b6331c609828b05223bb402a8c9918f60de410f826f0e6e1e9437d805903b239cc5e3806380de031415f803501010166001821b001200045cf828b19320a4463d821f19b63bb41838c1300aa0de4137872f0fbe1d3433886650716331c0c781a30d5e1ab41fc8c57019e0f8c517831b053a0adc7798cb480130c1c03c86af0cba1aac338866500b20a2c148838b030e018c0ec8e7301ba061473381a705c206a400a8ef306e601b40048c1f014e2ed40c883e1041a1d3c03a86ab03a609cc71d8493093615e46528379131909ce0628bcc8323197433286ad04320e9c2a286a6814f00240c38075191e2f9c5e08c7119623c5c01c82bd043e09bc39b87a50df6021a031cce70d5a1abc1fc83070ce21994031405980021abc3568b9b172e01641fc81911719016603a81d91cce06a4739830700021aac5cb8b871d9a2dfc5c182e900aa074c019827301021bd43f086ff00b2029c5d0849b1bbe2e92139c001056e0aec7798b9484e303ac0ac8134843b1aa4777421b852604e20c3c05500ae30220b9c1db017904f61ff84288007000c145813980022ea2050c07b1b9d000e0018c42810b010c6ed40038006339a003c3050c6d000e00180071a2a19b433286ad0c8e17bc35586a9154e2d1c3068b42808f015c138400780061abc354800700f60c1415882b504560b8404280d70256000c354800700f60c1415a8085043a009400b8eed0ce21994356866f0172076c0ef86370c660e2c2ea80470c9a061c2928dd8808f076c0008b93170e015c023827106f20f42042c007060a1aa403d82b5043a0ac415b80031dda073c03880851932331c62b805707c6033c71d875307f9021635680030d52001c03d830505620ad410e8025002e0adc7768085015602e431b86330baa18e405081e9027204f4326845d1bb201b428481571952073c02b82710e6e1cbc3d287df0e221d3418e83e30e32300a09ec00117262e34189805707c61d4a09cc5d5043a009400b8eed039e00043568b97191e303478b805701de09dc326873708ba37643d2806d0a121c440ab8138814302ac35686af07f2009400b8eed039e01c40f6813d0142193422e8dd9028a01b2050c001174a126c050413d804a00043568b970c9a20ec0a58dd8810b1abc354807b060a0ac415a822b05c20adc77681cf00e200041fe8085096602f406a80a1172d021677681cf00e2021405080d5025712c405e40a180022e4c5c6831300ae0f8c71d408580021aac3568b9701aa02f425385971675018e1c5883a80b3125474b40078eee3302001c0010ce21994354866f000e02c405b81c3000630d461c8b89185a01d402b82f300b22bf46228f051cf20ac415a849d18522ebc15b8017006a021406380c3187609cc612856303b6061c1c58c01187a14941bc850b14b9016661682f300ae30e403a81c3017202dc05886a9014218dc61d85d5092a016473c82b5175e087403140599872028461d8495016e02e435486370baa30b40008b89038602ac05886710cda19bc02c80c701a22ebc612803f0256076c09e405985e6015c631400380b2000a09ec1f9036601b41478107085a08e4013412b81721aa405b863301420a8a031c0c705350166338866502560e2c0318007016e02c433686a900b239e415a8025091a04f42f78ddc827b00043558b930dd62e1a02cc77700b104ae00380ab03b604ac09e845d1d5e2a2209ec0010d5e1ddc5ca8e79037a2a22095c00703d204aa031ccf7000e02e435480b70c6602c43ba86710cca04f41c58007016e02e435486370baa028403881c3001205cc0ef821b0752018c6048c9d189a0154077849501a21f2a151c33519d5018e000806306f20a4c5c3421b83be01c40e18cb7189e3234605849501a2015c1bc83cc832b151c2cc41738ce2199409e838b0142001c0f6848d107602e435480b70c6602840fd833919d504f600381e9014204ae0ed86ad0b2e03a63558b3a800f001c03d82f91cf2123404fc0e5013b128c05e409b894a02f2042cf0f0109018e3558a3280b3323460583791e39003e19680bc800f0004003800f0526000435580631735003e00082931729)))) (q (q (q (ReplayFast.packedGroup 6 0x32d6046848c8daf1b5c3ab4213842613542cb4cb388d217da658c907021a21925eac6bf09a616623ccc7d30f56170a329c6990cf1171e20b87990a0e194c32b85c7105e0d8a3ccc7990f3a1b6c3808bd4995b105c654c59f0b85329623c848e994316ac2b24bc5978a0d8a64ec4730919323e30685a50bed32361de809705b9107620e8425004d1e8e03e807b0f4532262cf85c5179b2f343d74c7180ee01ec13082de98cb095416d480f80fa01e42af480d80fa01ec3c78077003e004c638480584ba173a3f5c5430a490ea63e98759053109de1d1880504ee0ea4632880f073220341d087eb06a21a1c63ac539021a389a638c48f091a1334214484d8b8a20be36d875c901701dc03c81be84ef09dc1d447f9876e01dc03c87f88fff02d4058807d00f231742bd855e87531ffc1db8c4f041a20ba13bcc7510160e641db8c4f07e60fb410683a900ee01ec13b8d39057e361213bc399076e313c1f983ed041a0ea403d8d71056e004c00e82670cfa0edc13b8c4e87530adc03e8077002601ec00e829d18e20ea4647884d191131c614e82b700fa004c03d801d191a31c4426c2670f1e213264cc3431111324e69e82bd1aed323e15e82b91a75323603b8079057a0ae46994c899a6a0aec6b94c8580fa01dc269848c98f7167c2e24c75816602c403e83df00051fe610681bc8fcf1f9c08687f898371a3470b4805900a0edc03b801b002601e41d08399183531c603b807b00f234c46af82bb1ac1318e1dc8c6298cb0ed403b807b18c931b614e83b10bf231a637c87708dc70df4371869e98cb0cc416e4c6384aa0b7a62fc76d0ec91b8e37187dc876719fc1d94c5d80fa01e462cc4eb0ac1315e33f8e2298a701dc03c8207037931462668598989f01dc03c81bc989b08d411b8678988b01d424d870e9887078c0d04c3f81c230f60ee80bc987703840ef80bc987312c42204c3785f20b2461ac22b055930c62e48c2f9b921a7a616c4ed0a42102c33c4c298b3e171a612c04f0805308e3db85f8981b1b7c3ec40598d223032008c05900211d2e31d85f50e950a0e2f58282983704940df4c0d8a7e3032601c035180530667808080982b01ec18180bc87ab0bf41ea4c13820638ba608c6090dd1303635d8e1298171a5c33c4c09815e02b431941a385ca0c6c0d1829e980b0b9411082b90541300e15f80811d1a0c7a0aac1e101fa0552600c51517ff12bc2204be389522f8a5fbc1e306060f523c0c3430f012fce04b81c097df0bf41ef4beb8b3a171235ec6bd0d6d2f9e275855c825303dc0d04123825200540914be3880e10f25efc09705c12f6635c86b697ab0d945e9c6550b8d2f3e70986670b9d2f363808360979311e43f14bc58caa170a5e0c06f00e60b0a5dcc26106e52ed6360833f0c8d2ec6070859103be37c25d7c6bf0d6d2eb635f84d90b310ece1d986b6975313347044ba588f215825d1c2070b252e863b7834305312e7e047848c973716b41fe4b9788f2156a5cac5b1004d2e4e0358466971b0c0c1ed4b898fa61a825c3c67d0d6d2e0e36086b696ff09541b94b458b6216bc0134b3f954e165a57ece7b07cd2a9e10581fd01790b0e18a82c295130d2c1d847d580ea01cc51947b78faa1eda519c59f0bf51c861ff8efe83e707cc39080808bb31764799409b83be038c04d46f397221bca4e0c5b307f915c62b8898d89d6156a485c1e101fa0682455c5470b2520ee1f181c906411f960e9837902691f8e27585690ab506a607b81d9035206823f0c1a11cca04142ad474b857208843a5472d8e5a1cc23efc07100ae0bcc0e78bb88703146c22d815107021e2a3ebc09703791f3e0178060860f16ec18347cd8bc2179c33c47cb85fa0d121c4c1dd04290e061c0838907ef102c204867887e30fdc1f886b68f93128c21e47c788b611023e2c21f0452391413747c188be01b23dfc4af08851ef601580828f731bc43d9c6d309811eb60ed87ac8f6307a40a647ad87e605d410a47a98b5a15923d3c59d0b8d065e1d481cf032d1e560f587948e770884150873b04951e9631a86330f4716cc2b346218c4202f23cdc1f501061c8675e87208807100c214479789661d3a3cac30b1bdd1e3e2d685668df70af437d478d86960eaa3c5c4a308751e261b087590efe0f923c3cee900b91e1601082668ef71cc473781928ef31d0438d81928eef159c2d685bb04cd1dd61ff84428ee7391418b47679d8e01823b0c58d0d6d15de25885768ea719fc33d83a68e9f0c2c31a428f899a0a3a3a6c4cf0c991d2e1728ebf05411d2618583da8cb31b8c32c474598d2018237dc03504420a843a186fb0101100e20284030cf11cf60e8870e8c0b017472b86048e771c4439f473786e21cce02581248e5f1ba4396cebd01051cae0e38e808e5337ec292472585d231b2088c0ed022109c60e382708e47071c743471d80de31d238cc2ed167d0186029806080bb014c02e405f80a6017a137c05704dd021e0378086854301cc150419380e2064a0cbc071032d0206037808084eb015c13a413780aa04da09dc055027504d602a813488d701d4235446d80ea11b2041c06f01051c5e3eb87668e2b1f8c3a246658f9e1992388c7cf0e551c3e3ef8c5e8c0f1f7c303470d8fbe1e2a385c7870f091c0e3c387728e031e1c3b046ff8f0e1d2a37ec7a70f351be63e387b88deb) (ReplayFast.packedGroup 6 0x1a1c5414faf852e11a42fd4fad815a02ac1ee4fab87fe10fa2fbc59f0bed3ea67a1869c963b138c58e4fa78a8e2eb2628c53d18a13e96009812510153e8e30685da9f4314f45d64f9f899a3e76035854708cd3e6e25585d89f331a3c7cbc6bb0a8a384a7cac6bb0a8a31427c9c0af0af9186e30d8bea9f23081c7c7c4cd03293e3626a84c501793e2e24281be9e333c642e24f898d2a19e4700c5b51c013e1e2958b269a17342c2e24bcd979a30a2177c34905dd3e16127825b004d3e0e38a877e9a171b6c6854f8184b60dca7bfc0d30c760bac71c4cf18d0e33c27bec34109ba19226e4c69d1b9231ea461c5390a56230a7bdc46914653c9679280bc9ef3024c0e04f539ea62d6a7bbc349021a0d8a7bac18f03751e16025878485df09041774f738b3e17e27b8c3491edf09046444783862a37043c183e49edb0d1414a4eb189863ac27b5c10d0482171a7b4c525095e15e27b3c1bb037a3d9602281249ec702bc2bd47838dbe1e0a7b0c10102a13d7e12e850a9ebb13b433c4f5b88d210442444265823a09941b94f59809206fa7abc41d0ac93d5618a863e9ea718345a84f518fb21bd42ee429f8442199439f829e9e4f08ac7934c0b8cfa16ac6054f4f84be148a7a6c3150db93d2e20f850a961f2c3c46a48bd8a6a14e445e4c2398461a7a177c2ef06c13d262108564961f14dc58746e18dc2141a503ca1d0a6a281a527c535149d3d1e56e8e2115f53d16255857a9e871a1c3418a7c9e8316c42b24f3f84ba0dca79dc5a50c1a17e279cc6870d0a279279bc28d07f1313e05480b10432313a797c6870d0a28fa796c1bb037e035c10c4ebf9d7e123a795c31507c93c9e17c82ae9e4b08241fc4f238d2e0a042d585ee9e4317bc78fc4b108753c6e18a82410f111e7e3cf836699af372c3e9865519ad3c663288bcc9e2f1c543e94f158c16191a789c04501b20262788cdc90d393c3e2d882510b9d3c2e34a86789e1309ec2db82389e0f09044e74f05895a192236ec6dd0d3d3c0e6178ca89dd30c3c7744f01809e10a2678c34919e13bfe2678cd89df71c247654ef9851a193277bc59d0d06372a77ac3490d161ab2779c3410c992e5629185cf084e2e52384c7090c993bbe78a864c9ddb0904753cea71b8537e619f8df89dd7134c2cb4ee983de0fa2773c4d30b213b962698644801f0d040074ee38d061a7a770c2411dbf0d241b04edb8d72191276bc23b19d52c862958b209da309041b34ecf8e22091a766c30f05b1103e20785bc89431284256864a9d9712b431b4ea786923a9a764c4a109c13b1614c8363069228da73dc3b51cf53a2e74586a08f3f1e7c3514ebf9e6612842484ebb8042008c15a80bb1e653a6605b80b91d313ae60c78a889d6f008c00c81249d6b0084717436586920d92759c42119b13ac626880bc9d5f19ec35d86b69d5313b40134ea59e0e1a82751c6bf0b213a8619a82e09d3f07e405e4e9d881e3cca677c5a50d0633ba74dc2370456173a74cc2b5004a3cca721c6831c86323a74bc42119413a4e07184e09d233a9c3514e8f895a18ca746c10d10dd3a2e66e87d29d0f13bc33c47818f020fa25ecc67b17b13a0e35f85969d03043445146bd8cf61af273fc0b70431386e5448e1b111139ee19882e09cf3134421184909ceb1c041b14cf399e6370a739c42704c6142a737c76d1b7d39b612c85229cd709642e7430180d60632118c23106020ad2733c33305c1398e18286329c3f1a1c4f64767819a1d9a1c0c179070134ce3428e1e9a63015c6994c3f818e020a17ec2fd187d1c960678724822305940884033806634c2141c30905051eb607087ac84e30154138471d81821c72730c0710d521aac03a8e90998307946604c71877231c22e6c3010b99396e14986489cb301c40398a889ca712cc18280bc9ca312bc28a87209c9f09041624e49802a008c2144e438f6e1a8271fc5ad0b9d338e0e3815f19c538f63208c0d0d4538d615c81a69c6712b418285ff0c61388e25981eb0af1387e29584e30a1d218e431853510d9387607280e10b2530660158c18998304146604e179cb604ea705c21f05e609ba701c1e5025138062db80269bf70ffc3c54df98d82192a300c2310c0130660608c1900b9377e07e8eca9bb716e423b83fc8c5f0ef45d7462d8c5a02ec3174dd98d8e1cc26ebc04901311e66341859d0f321a7a677ccef0d3d373e2ae8f329b9b1cc41374d738e62011a6b8c5890d6d07ce06181f28f0f071c064802d0f0d358633486770715357e18a83e89a7706dc35b4d3983a6338a372c6850dca143269ac1c701921e1a699c073044a1822698c0c30105345634c838a9a230de4391478782be1e1a685c7d90d45341610f826e9a070a746df46e18dc21a8a3cec79d0e020d9a680c24106ce20be41785c899fb0bb475a4cf98d0e33de7608e1884533ba41144cf38fa61d6470c4cf18d3a33be35687d099d716ac2e74ce385e63be266ec75906cd336e23c83fc99b3025c2484cd78eb20d8266ac59d0b850ea61d486a28f130d243c44cd1979a2faa5f9c3bd17e5333e3ac83629997057c0b28d40839f07340e78e1c998f040c07c81ba8f27087c17a80468ecf12ec3b38792807f00fc06a806c998b12c421e446f8b6611ba661c0af015a18da660c5571c5d32f606b81ab013132ee0548401009a009a65bc4710ae1)) (q (ReplayFast.packedGroup 6 0xf0c3be4853981a190240fc8531032090440f504f81de04da826c3b70379412e62682aca0930f8419044bb8da612ea823c4551bf541161a883aca08707940d0504183d2054a0d1c2210572068a698c2ed1a6107de0e381f7026938ee03982e5057238ea81fc043010a01b42318598a07b0ef47574ff98d761662796cf2d03b606ea07ec0fd1ff140ee02081249feb054c0a880ab002a01b26b9c4a9080e110a1bfc05500ae0dfa698cd311ae513a6742866509d23fd281cc1711e3303d40a84cd7821a333a327ccd70c9e3c6266bccd70d3d40de33b866b0a4921e629c8878937721dc4dd4fd78aca12047eb503588fa156a819c54717453da62cf86db0df23da42e25031809e3fda640c1d903411bce0298c80846f0ac4156823707f900ce01986f304e140be2ff8e629fe33fc43bf502b81960182811c6851c510f161e283e484db09b42ee4ff18eda3f6e1a583ac8a1b138c2864fd98c7e3036606869e9f9f16b47a44d1d82b6056468e4fbb86961ab27c5c02f0ecd3046608806086f70d441e1837a9ed33dcc11d829705b13be662682b49ddf025c247426587760992725c6c31c95073e0e281ce8453032411447818f020a6219bc337065202f2765c04100d93a862b28f0f08393a0e1dc86b697131a145c44e2381c63b7257ecafd0d3d328617f8c3a949f3bbc32248058b562012142c049009a06e209fc0b7017218ca006c67d001a0eec12e85cf07320e743368675175e09946278fd4801b00341de809704b23a82006c00d027e1afc26987090c8a32842b284890b5a3b2a09fc00d09a6321435f864d06823be43848645205a3c3c20f8027027e15442588a4e827f1afc32683411df21c243228207022615047418df109660664711813f090a3f247ec863719d616ac1428f209df31afc2c8859903fa37c2527caa71f9e02f2329c07700fa123a006c00d194215942d7818689df01e403e8560830f2f8c3e48488801b061c006902d1e1e107c27786530b562cec7f88fb68ca7061c59d8f0f205a003420f84ef09e606742b0847108f212047db867d0ca6293c81583a6949f189c0ce8fb70d56006c34a857301f2293a329c5cf003619f41d386530af602dc31b828d0c913bce143838a97373f347ed4a4f9e5a02f43598ef289df009c80e807900ee02a40588fba830f40b478784ef0aca19cc33686750b5e2cec5278027045e01e403e80b1030e203a277d02d1e1e107c27786730cea2cec5278ff7004e01e42b04a4f82263edc0ce81070ac2050c09f84710af513be277807900ee01f4058848d20062cea313c32d0c4e1922277d02d1e1e107c01385cf173619f47c586b309de13cc0ce8561090a12042388709204513be35984ef051a1e2c32644ef8d6608ec52784ef090e3be2277c11302863f242778e23037206247b44a4f8d5e063c0818fdb1a2a293a7c5d02d1e1e107c0138113167613cc0ce8f8b0ac13f26334866b020d293e5278fc8a05b109c7a74b9b9e1e16b42b285cf084e2e6c242848108e62ed4811c07d1fee388c05e82030682408a5dac32d0c461922006c67d076e1b0419f8bb51c1a1adc3268565090e120472e800d000540ae34b82811e4140a657d85a51601409e13c82389f933f747e445e98bd219e21edc1eb07b515c62ad85610ae240960f280bca047019c0734a4f942a3a9c53145b1949e29b2129c5b104a6173a73fc0ad1cfd40860ec8e2ea03f07040de80f70e6540760268124a0370d6c7174feb9fd62c127aec6991eb94066661864aa02f0eec0e081bd022e4022160c29d058140562b49011035a1652809c52b0a6a2b32808c56917cd1b5e36b85f8a01f0ae41f2500d8a8215a42ca500b8c3e1742743c6951d0d402603c8026a00f17347fe50058232014275aceb505593fde03e8ff69e0b131c78246538d563f34329500398b2157c800c4a50af53ffe1e189ec9ffb22fc1e64fb7833a3eda329c4eb0ca53fee17c82ff0ba13fe60f0814e987f013c2b24037806e30fa73bc1e101fa053272ec1bd038201e472e80f71cee01340018ff78802009a7fac0eb026d397601280210d5638bc72e80b91e6b3cd40014f9381563e4a7a2cf450ac13fce18586369fe312bc21e4fef9ade34b46ca8d5d0e46360a7f6c1990376076c0834fdd9fba27827f5cacb07862a125cdc5ad1736159c1158fd69fd311d42444fe7833615727f2c6971f9a19e27f1c2fb0bdd3f861e18ac687ff0ffc7e84fdf952e0a745804fdd96f20a745654fdb8d323a1a7ecc5ad0ace3a6c7ebc5670c460ab27eac5cf0cea16bc2d883731fa7045c0134fd186aa0d5c0134fcd86b23f327e7c56f1d053f361ad80269f7f3efc7964fcb833a15827d9c19b03f206ea56dcfb315b5388e0cc811303f206e268acfc516b915d671185790aea07a468a4fc99596386c5164fc7812e1232567caed0a6a2b3a7e2c53516213f0e1e188a68fbf087c3ef40f981f203ec33c4fc1815e02e410c4e9f83be15ea101c2031d3d3efe0ef81ba9f7b0d2c1a48a349f7708640dc4fb98b5a39aa7dbc4f30ab9064635481909f6b233c29b8b0c9f6714ac29c88a8961314ac29c88c68a5314a429b852d16112cce473852d16652b6e56d852d116d3e6e7cd848c9f4b13fc78148cb80363e9243bc52b0a7221da45fc6950bdd14a645f8529119526ee4dd852d110120be41783609f63) (ReplayFast.packedGroup 6 0x19020d8c1b1091944861e1911c8eeb1dd4233511f877a2f6288ec3511835446e2349119899a12227bac1091ee9445e2108e6c9e431a3c2d58ceb050e3c82097cecf0ded04b6097812d1cd144561068eeb8d7e3baa889c42900921232888c24119a1443e5ba8b7b0c1a2de2886c475083e123a3f0c7e10abd15c62b8847b017a442e2b98fe68b6f16cc2db82b4a213414416d51078b5a3d240064e0388f2380c2798121009a011465251058a722332881c56707fa44061828634917714d429c852b1175288e511864ca1ff013421450fd872a0e3409150fb81c20862698c2251a6143e61a886d4a1ef1b7c3ae465584821eac3ac86550b8943d6864867317490f6e183856681470c2c0f580a306160f6a879c1c703e943c628b9040905f0d2c41750ef8842148a0d0c1a1034a07942ad50ed809a3adc21450eb87ee10ea874c017004204825cac021004a2e5421450e7823a045c70050e5809a100a871c3c315a143860de804503753aa614e8f3a98d303ec75445f98bf231a41d550df87ee10fa79ac67f1fa23cd433c50dd8ace121416f50db8ada3f9a86cc025055a0acc1828dda9e9f16ec8644ea19d423c3c5a2841d1e9d18863118620a1af0ee47e88372a1ab04741b950d3866a3ca2868d0d1142a1a1c5318651072a233c29c86a319ae1f4a868c687071a298a5dcc3b91771433e10788aa964b14e42968b2491ab133424848c391862352866c1e51c5d432e3558e8285470a8c1b04e838cfe3a0a79fc60d0c793bfe6c183791ab930c62088efe964f044c5f945339862287c1dd85330d2a2c9c295869714de1a0433586a10fa21d6c79f811b11ae3ece0988d3298631a5434b8a6f06921a04593852b0a662e2635087d30eb23b5c1b045338d2a2c9c2958b890d2e29bc34a8b27169e30c450f853311ae138c59d852b1dda273c7d98411012e32945ab859f19e13ece1de87690f561a5459384e30cd2141c654810916ae3ecc5cb89f30af514ce1a48cd70fa614ca618c695164e14ac34b8a6f1b862d3c59d86690d2a2c9c34b8a6f0d0219ac3e987ab219630c463d841116ae38245d28b97094a066c2bd50cb8776138c295823b06e6042437085c10daa0d4455b4fc982a63f22864c4790acd036e06d8098a18f096467550c5892e075c3874c3d861630f25c1c3b71705430e1db83f88f8301043e0454d88ae1544757854ca1830bfc3218344a17f18b431a84ad0acd3b7623989c08f731ee45874e5781ca3b7209bce57026d42f6815800504dd42ee1bc826e8bd317942f686788bc7178c2f450b989320bdc7554edd85fe3b7202fc0c902d2017a85bc01900d942d61bc8e0a9caf395c39a50b38b6617fc2f750b18a361542857c0cd0de539162f584438962110a13ace4504e9053e0f4814e8017002c1374b0f819a0182206c4ab081922f645e8b0ea15b0cd484650ab95f62b0c1e18a7ca15329e457b83c3157d146628c85110cf1429e4d789990786269a7e1c8931f8622e24e6cdc314f121e643c89cca14b052c851c6990a4923b642f810d11d904ee0af813aa143405c16f5073809241ca7ebc40108513c1e0ff85929213219c08689088a4319ec35c86a90a421ada5ffce8d121d171e4f3898f04822992290cf070d722ffc70985210afe0e941cf85270b8d3c1e35c85211c7e16b47878259051a3f5c32345c7969e287c58890a112ca171c1de8f06a143235c0868a1e8af315e43ff80bca13f037c7654df5954629741e18adc97ff148426986910cd212946fa857b03ca2e92290c6b90c8a187c6008bff0a42384a84ec2930c99426e00b802508513e9e1038fa6908314ac4204c63862a1df20dccdc31c2a36fa03cc07700f6318a00dc07700f2006c0dc8801990a200280bc013003a426a00dc077003e006c009801d0242405c092509b866a099a84cc6b3189d11be03e807b08dd20ce14e877c8f4b1e9423f46c1853a20ca1d9c6c10765425e03e807b0acd4256012802306b939d66548f030f5e194473a509385be20b41705091804613c4821c5612086156a847cf1119513c961de8f24866f11c42b5855a86530ca419b8f8d08e21232846c3b904aa0b62834c6b10a821662514c67b0cfe41a4514508588924212845c6b10c99332606680cb19913cc679885ee9d831a1c7608ede8cab19541b04f25866e3c92844c3350e99421e1068594a10b33b40279072a107112c676508185ce011a83fc4970ecd41f622a8ceca0f7167477a49678cfa19ec4b350798d6207fc83bc56f0b292bf63438afc813b41bc04e412b8d621914384812aa0eb010c09e50738cfa04f2838c0650846119a837c65b0cc2077c0ed852491a314e4468506d821a24323f3c1090d6a19fc40587e691a714e44694bb18d622eb2511ca230c892eb626c828f17622eb2835c539118941a608688e6a0cf1ac426d820f0b31419634b838aa0c70d2c14e83b0984716943068c229d9b0f0c6df83e5052e3b32830c30f1ed1155628a83cc881b10342aa8f329c071584701855a994309043274b9b9736009a511c4b3194127ce25984ab138126ae4d58af9053a2a3a1a6c34d06c526064c089f3053a288a82fc6ab0d6d417665685351e21402e2d9900aa0b71cc475e8062a0b3134c24450578c3e270282ac07b060a388a829c0c100c11c1e0e480d10e0d414618282b4981b128c220477d9b7e))) (q (q (ReplayFast.packedGroup 6 0x44c8a14dd18d8637428e2cd730911097e6758f0f04be009a3d4c421224e1ea470351c387762eba8e0c3f10b2d46fe2b685968887110c32251bd8a562b4a26bc4d7098e02f2659c575196644f2869c6bf21a541ae295906a9df71afc2ba84d31df644f2659c60b1965442e275910a846f08dc23f4f6381563d8a772c61f0c89137626584dd01792c1e2958b068aeb1afc77245738ade15cc2ba48878a5614e444351bb866a0a3a882c52b220946e607b81a4a36f3edc7b351b58b3216542b68dc4a3671acc2cb44db9f26136a8a1c19d228546c670091509faf134c5ef8fc719b2013c7eb4f0b98d23c2a8d7c4ed1f1146b607b8120a3133864513517584aa2f7a811ceed1635296e2b48a5a9ddb0e6c4a54b1188d21f8a1cdca5107362a645898eed162140361de87d69ddb1afc8ba8a090d0e38a44608207161a3bb48068b0a9ddb14ac8118eed02122fcc4d84e298a7238a28bac6bf161a1aac62b50c38d562eba6f1c6c3041a430a1cdcb1b12960e6c54c8b1314a2282434383511c4a3284084810d136223048c48b1087372c6c1cd894a875715a43f184070e510e6e1d5839b07562a645868a5115a2345429591a916161f4c808876d22e90eae58683ab077619fc3558de316210eae54c8a871632294456883511b861f4c3ee876d0e160eac1f28297061e0c5464689b0873714e41cd88c0a35739040dd51a98d3e1a1c52851a78c5218ac05e4a87a34e2a1c51e50e3805e34d2543d1a721c62a1a76ec6291db9469e54c83c314a1469662682b2a3230f0c8c8446b853a3dca008c01108d520561938814a347076c0a951a1815e02e410a4b7f87722dfa7b7c34b1edd408681081bea33f35548c35123a24633628cecedf1c3208ec0848ee8a3371f7411d81090e163ba65f98ee917bd461e1de91869e5b39dc79650eb8cee43aa8ccc4870b31465e8748372a32b3b9c5118598a327025416f461b8b3a1a2430d5191853a17e28c7c3e5231b0a5c1878c8ca317046c5f94ff98a92081c7fc4df7a272026400c8df68f130f0c3c45189840e2fca8c3c09705bd418636f90610c7d461604b81bea3073fec8c0c0d9068945fe8898e08a06b453c81a802681cf0c3c0735021a04207028bec1b302453f4e08e8fd287b31afc1ec517b8b4a3e8a708c6c31c2138a60868e28a2f3138c87c4f839f0636ea8bbc23b1c7d45d60c78e6ca2e718347aa51719ce21b9c815516f8622459a8b6c1311ab945ae12e8e3ea01f0f0c8078dbea2cf1a0c8b351698d7e3ca28b3c60d1fb12f7e1de8bdea2cb060c5f951638d7e3a0a7a8c59d1ea1458666d8673172d3d660268f58a2bf443c6d5515d87fa159c182904aa2b708ec87751598c1e12dc31e4d9d9b5636742fa8d88936714ac4d94f078a823c1a8abc6b10c89455611882d8a2a719843318106a1231ac42c84f5d8d0a42425cdc76306f52c967ae8b9a91872c9446151518d5619e48a7c4f309e2009a8a6c4990c7613028a5c59903be16428a4c5ad228f428c88141a38d0618347718c231dee3f643ec81a30dbe034c31e4c238d06308a26fc4df0c95002e1bc81a705d2002c3a85145844a0bb41504d1f9a3e18ec69541638b760aa42e8413782c604da8a1c4f3020d385e0e983791c2e421a729c07b1ca51cf6038873c9c5702ac05c84e09a87350c49947b79c561edc79d4be7833e15cc5f34a5b89d61492448c52b141d223e52d88910a56223a52dc52d0a72296a8a0c41b1fd1017601680c902ca017289fc07305ca3aaa89ec6bf09a6193424680d9227144ee33586750bdd44e624691379bae1222169c6b319d60b4c3265135882244ce12c850aa04f0aa42dd9026a2630aa411c512f88f227027f8c18f1fe1333e3058cda8ca319446674e159512385434e512d8c0e1c9c1254ff19fe20f9a884c259066a148c32382531c7e19342439108a25715bc85250df8d661932131c3bd04c62572851c62b138135561268257004d350e6aa894484c7428c86f8541077a0ee45ff83b9077a243c1de90a321be149c6a1853d0ad224cc4a58e2905321a1c3ae8bc912461b6c4b98cad04c625a26a1c3bd1a8625da836d06d10d9437e35990a3077a437a7ffcfff13ed428e1de8964a08b02540284f579afe1c646c44e6d878641126aac3c31245350e1de805912c9302e6a18d1d1aa91ca6275872886b719d41ad8f56895311e4246426389d6156c20384ef0d5e12a46058ceb04c63f32254c4eb0ab60ef45f3890b0952101c851843d08ae39b2394c7290ab5437e83c87e30ad216442668728a19f15a477350c185160e2a2bcc327066615e2394c4eb17ce242c39450bb85ca1cea640d0110ad232042cb509f8a2e242c5f350518cea19ac3388677189a08c482885ee8ecf12643b350918d0e2972843c2f3217504ee0e3813aa0f311d484850678cbe437a829c6c3210d136e26d90ce8f8306043e0504f81ca430281ec6a9207940be2a09078a02b00ac8294fd58a8e419a7bfc4ad205d39060f08e409cf30eec7ea4575896615d272ec4991efd300e0628c029bf71abc72e48bb8d664052294c8bb0a51084e36182128113022473c422d879a37ec246404b809608b2742c1cd209d1f960bf909e80173a14769800b0fc930560f18c14a25315646fb50df8cce19d433690dea24f133421084889dcf1afc77351258c163c8a891c30f096a) (ReplayFast.packedGroup 6 0x1b7c37a860d118a3d54479492b90ca254449d9121125529ce53a8a7114e6231452a44df8d7e137a59fc0d322992a963319050803b00745524b23888a4212274c4d3092108762b78f06825b1abc170821d05bd015602a812c81e703cc2744abb80a630422b8c4eb0ae12a9600b8b94918f0b9c85e409d81c60272462c68922f522668078aba8c4f1f4c3da87ab0b3e32a4312cc7b0b8310442a6c23b0a5f461c7d78eee88d701e4179c69b074d090e2958539113101e61ce80788443023c73341399ae2124207dc2e101f60b7a097d18717be03ee19382b4814336b46c8863b1b6501e61cc8221086601e2043c2b7012e34fc01a812f010d01e6050822104aa0ee403c85c104860dcc1c68f19218e0adc1af85d501f63d741eb910505e6104423540fb814209541dc822100f2090c1b9869b0a9e133407d8139054a231a09cc2b521d2115c66c40fb81421a6c2a784cd04aa0ee48c3827305be0a4c04a813902423a0c01180fb01ee16042a684311b9e1222121c42d0c49088605090c704aa170403c8221086e14bc1c6869b1dda0adc1af85d507ae090c29a82f39b0636946bc8db1043e0bcc01e82471bb2011a121c3b904aa090c2e090c7086e14bc03c862506e623148cb8553118e0b7c04a8626918f0ad405683270f824552462c07904aa2f7c77790e7064e3a3c7fe462784aa0ee41b9867f230e09cc090829301ee04e48088d7123d918961dc867f20a2464c7e8452f877219fc2148095009a0b7c828837284430e34863869b1dda09541dc82b706be14a42a88d791b06087c2978db1044200f41b982471e321c9c6ae8e71210e0f5c6d2452f8d3614a42a88255071a431c77684111eba14bc2358015004640e486b4221807a19fc1af835720a20db40a88d8b1aa63574039822101d6015412387270826181a2e0c25504620a24139452f82a23d74235853b0a5e231478188c688d70f5c6ae8d831b4a0de4854908f14fd090e19a9155007e0b82050c805071a02820e6c4d3190a4652050c39d0732090c05086bf0c4a15d4794860b061e3d74882869d0fa61ed48e981cd147629fc2358998839b134c88291d31eba1a743e887630fa61ed438a81cd1f66104427d849120b201fc23482c70bee170487c8ac68c4b1afc2698575190a3ca43138625001e15bc7758b3f03b244f48088e06839b3d7434e87d10ec6474c84788e5158e2cc48908b008143090c2ea869b039a2c8c461854f1eba0f5c34e8da50fa642a43d585330142439477640a18036133c31382b11b162a9421680a11fa20db41b580651613108c028c09300a102861dd8b090ce613cc7c290d501412c8e34d83d7164610cc2a98eed1b4a42a435187d30f5643966568b569e6b19fc8728f8108053cb620d84231e692c8e34d84331179006e05480b10432006a4e5cd6f07c63692121c39d0485238e59189ca84870e3412188e307323ec44648a830d3a1f443b18f2ca287167c78190af89f61ab2796c8e916062cd48908ac891c70e641218fb10d36238c4e98433204641745bb48e38a7213fc4718f0311b53c5e0ad8d5c84870e341214d638a6a14ac5854c4f8d5631742758f8884870e74121869b204614d41cc91d3189e29fc449841723dd313e343869d0fa61f74627870b23e62772627c7ab19592c2635583bb189e19fc33c85b521ce0dcc79691431f090b161628f170d39090e1c682428223358c6a98d6f022234b2121c399073a11142198b09133229fc34d888f149a08f67ae869d0fba1c2c3ed87130fb21b7c3e98715062a2f046e08f55093218444498a3b105229e452e82c1211e357c1f281f1048608f42828415039242bc096816a96133d7458488770d3a1f443b18fb3935e269c441912113792c267ae8fb316121a743ee870b23e72c047f0c3151fc20f927d9cf5d220a1a743e98fb315ee2b748bcc59f22f22a5a7d9c69d0fa21d6c8e88aa31f66229a552c9bf166e0a7455251f19fbe28ca8f7cca90db61f6429c86a2839b246449c89290d0e0f0c1a8869f0fa61f443b687631b7e39b40e6837a8143009c7c280a09ebf47441e188f3223a217a050c27b047202842f74971833a404220ec67506aa0d5c20e8f5e925f097487748f7923e25c447b89411a0624ba8f6ce07091147ae295895084231b0c1088f8e919314ac29c88c8941714ac48b477b8a56282a0e6ccfd06fa0734077877a9e0b129c3194007899e3f1c19a8c8d0c923c140034a3791123b7c51b4a538a56294a8aad1550529050e0a18300a3b71a0c8ed51e99726150c8e2474d899e1d3462b8a4f0c8a02e42568bef0005479e29c88dea3cb14e44704f7d99863df28f1cd03156d474e8e98a78970719f45c151e1949a2b7454b911d11713f7e7ef89aea32f0d548cb51df8a46109c73c51dd877242b412a83351b7a0b8414a839d007d476e342868714ad473e12c8bde96cb473c6794af38d3600347764aeb8eda1c2c8074abd944e260c4ff91d113e9274e5b28a7513a62af48e88af2956704fc1ef47298ad21ca24e5cb5315d629ac4e591d11565476676b8ea6a3af121c6fd8dd0a3ab182c2ba51d395ee2d9c4eb8abf23a30a740dc4c758d0e0d2463a51cf89fa33c28e6c69b1dd9380670085ee8b5f16bc8e6501ba0360e2a8e6c41f0ac9472e07c8120a393080c0e0438387060a528e3c4211f3d05067e680270282)) (q (ReplayFast.packedGroup 6 0x1f443ad87d90dea1f4c3d580010d36001c2a88011239a32b452a8a7109c638842b18ee714c900468ed91cd20ba29ca000c0ff1b861f4c3ec876d00020bcc03c801103b626e44db86df22e626f20edcdc30fa21d6c3ec86f503462b0c6e187d10ec64744890887c8347138c343826a80230bcc008825d01fe370c3ee870b0fa61da43b683b91d9a01546f285cf082219d45dc81090a0e138c492408798e2477a02acc7104ba477a008c2f300f2000407f86870d36001c2a891cd20ba004402a88d903b62ca202acdc313a61f62008c35f1b861f6412a801104e6076c23540119af22f7c0438289043e360a000c0ff0d36001c179800100aa003400840559b861f443b18687000e01548e6905d1255015600082f300f203fc6e187d10eb61d8c3ec86f50fa61db4343800715e6417455c826d1369004612e85cf0b36370c3e887630fa61ed46598f5f1251000617980ff1b861f7438587d30eda1a6c00385510772095419a8ecd05c200fc0008bdf0cfe0ee45d78928800f03fc00382f300f2476c34e87d90dbe068c0088055123a23bc0b5d173123d015600881a305e601e48ed869d0fb2001c1dc892f123a247c230891a8023068c07f82f300f2001c0b5892f23b61a743ec86df03e2004402a41f194b2295c8b9898a80ab29d44c8917314e100468ed869d0fb21b7c37a87d30f6a1f442228dc90b3e423c3ea84150832450c111850500aa004411e8a7a8023185c8b9882514720a741a980110bf5015634e87dd0e161f6437a8871132a264c4c481f10c2e45bc1a98abb00a905ae17981a300f2476c34e87d30f6a001c12a8377230e054414b8a751e7629c202ac7dd0e161f6c38981f100aa05aa0d1c2f300f2476c34e87d3000e068c12487b5123a169465989188493001c1798079125e0eec8ed867f084a29948618a608347476c1af869b056e09548dd8335215a153c6de8d791b06365410f82e704de1cc43638249048e106484741519b92167c2e0908e800f068c46681a301fe0c740038151125e01e46e187d90dbe11ac4a9895522e623ca235c3b912aa254c4a884618c1a41820a8c0ff03460c7403c8007125e05421bbc25d18e20dda0a8cdc30fb21b7c0a88b2b165236cc6e741519b861f6436f87d30f6a1db43e886871b92167c847823b082214bc4dc914306a22a748b9899a800f0c74497831d0346001c6e187d312a21ed42cf8151129d001e4978079034603fc6e187d30eda118400389b488c31a1c212d08f0822133c8e2441d86a2450a18ec1a31b861f4c3ac8f77141d068e07f82f300f20c740d1841d125e09ce6e187d90dbe1a1c435886710ca45cc61191671b92217c14b830f047609ca20ec4e3125e370c3e98687084a107446c44259b861f4c34385a521f2227c2d28dc30fb21b7c3e987b50d0e372484784110a9a22948b98872879f0a5c187908c8347068c49784e31b861f4c343886106a243e4677859f11b1068e6e187d30d0e068c3f98425079e2362212c4e3083b167c87c88a08347138c3438dc30fa6169487c889d0346226a1e7c25d06ef1074132431d9b86089e09887d10eb634ca0a8d1bb1965044643d8d03113d03fe797869b0d3a1f4c3d580ff02a228f46568913148a044451f8f2f0d3a1f6437a869b148e23140068a4882a31a6c0888f2f0d3a1f4c07f87ab044e2b346568ad502a2097441c85cf0cea099449a42279e5e1a743e8875b0fb21bd411388b104db138c135c5a519de177c1bb8d32844f03fc34d855103b704c40a9cd5d02a640e47fa81db1aa634b40b28d6e81ff1a6c07f811180f20e9a07fc0ff147e138c2228f2f0d3a1f6436f86f5148e169430b8cef02222924611860d22ce3cfc17282270bba034c13784bb0e71044607f891304d60442132c2651cf109ae5218a4103471aac080411181fe223479789e31c5228ba07fc46b1e5e1a743ec86f501fe044456b917b15b1044617980ff1e5e24bc34e87d302222bc4271859f21f22a3a088c69d0fa61694088826b0346138c87c8a8c83471a743ec86f50b4a18342ee80570dbe3cfc8b380d31846185c3e887631b92068c71d83cf223909ae34e87d309c643e45494151915231d44fc41118b4a22d445784e30c3103fe179892f01fd040633f91c281ff04448dd8f2f01fe2b5484784111ae6416207fcf2f05e604042d2869d0fa603fc27190f91129040634e87d30f6a2bc48478411135503fe09885a51e5e1a743e987b5196619fc1dd826b02a2054c81c80ff02023fb2135cc1f175d044634d854f074e09ac12e8de5084a04446ae826d107239e449a426d826222b2088c25d0b9e19d46f2835f088a054c0aa903903b604441b984610526437a135cf2f0d3a1f4c3d58ae704d610446548ae484d71a6c2a78ad30d360e9c6d88f2f0d3a1f6437a826d04d616946b985df0bb636d42fa8d8b1b2235741bb84e319dd09ae1af8639056e095419a90ad1af236546de803d063a360c3a8826b1d9d189e313869c936b26d46818a9a913322644e84619a1f2068a30bc5a50c2e176a136c5a50c3209b26ecca551942262a54fc5c1195126e64dc8d03153d274e36f86f51b9e23144e94dcf936a45cc59549b78fa61db44db8d03153936ce611918d22cd2ae646c8b2922422ae26d6d19d144d36460a88153004202dc1574c11923e245c462891c935741644d58f7a972b) (ReplayFast.packedGroup 6 0x76c07f85db0976286c6d990c71431176e0ed868701fe1a7c3ee870b0fa61d64760919d0476176c67589c923a22aba2edc6870d3e1f4c3ac8e190fa217062d284fd1de910fe0ed80010b820ddc48285af1d8208ec675843e8b83076c000854d8d36140e1bb800c897727c48e8897e86a743bc00641db8002076c44886870d3e1f4c3ac83531c322c8408484bb02aa47aa25dc535160d076e25d81db120e1a1c34f87d30b3e423c27d90f911fd076e0ed8968897712ec51084bb0d0e1a7c3e884f9883a27da25dc68701fe1a7c3e9875903b61f74385919d23a50f2e0ed86870d3e1f4420e89f082670f2c099837c884b1ed4297439b801e192a07fc3cf01fd09be05480b3068903fe212826f0d0e1a7c3e98759073603fc675439b8d0e1a7c3e8875b0fb21bd41cd44ad80021184235c8010b5e44f42ba9169095a003c79981ff0ada3baa230c6bf22111096212826f1275109613789350d0e1a7c8bc87d2873724d40d1893c86ef133c74b842123d109be000839d000209bc1bb8687238e404c34e87d30eb207c41cd8cef15f6280c3438b88873713f42718e1913f10dde000826f06ee1a6c0aa868720261a743e987ab073632b457b441983ca37c21bbc10902361a1c34f87d30eb2106470c837713fa138c2cf81f10da9106634387590f6a38644fe89f90a5605420aac2070a8e0c040aa81bb0d663e3a137d1bd0d0e000434e87d30eb209bc56984e3151643e42d28ae708320e744fd44199dae3b7a1e7c39d000109be34391bd0d3a1f4c5698ae509c6167c87c8a8a8003000413788e485e7289c0848cf6800309bc0008892822339d44f6400184de0bcc3438001079e1a7c3e987590eda044429a88831a06140470c8897125e2212088c00105e609bc1e786870d3e1f4c3b687ab09fe32a4088437793f226a47b88ad485e7000434d82f304de0ddc88b886286ef09bc17980010d0e1a7c3e988650b3e3c0c27c90f910c10d4e343869f0fa61d641a98e1885e70004179826f08320ddc29a88c0883309bc46f868706390f3e13788b886a7140c781431d8d3e1f4c3da82738b3e3c0c2e08dca83e30d240f8426f8a720002136c6ab22c509264d08fe1158905ae00684cf1d65021e1e58e5e80f320f425d870680ab33647fb8fc68037448c5ef4007882204245e24001800e29fc003801b010e000417980790d4623bc48987d90dbe05ac48e40018002006c02a8087049209ae78786bf09a63214816913d22d215d42d78709068212b401380bd17ce3cca124c007010e015435f801b00021a8c3e987ab1236298c2698ca90ad2404464084111dd6005465e84e8810f001c04382f300f2006c35187d90dea247434185a51f462a0a043c2f300aa001c35f90cb14c5015600389190037001c02a80790036021c7d487d30f6a2a0c51d89991d5229f2043c05500f2001c12a80871f521f4c3da8f4302a229e200dc00700aa006c1dd867f1e3a2eba11eca5f012e32dc110910b2125015600389ed1476224c08683a8803729bc003c00712e608f4003801b0d0e1a743ee870b00aa2ddc7f089dc80ab092402a824904aa01e40008263047a001c00d86870d3a1f7438587d30eda1eac5b38bdf1d9a0c3c5628853096a33642088cd516e1092611e80070d0e1a743ee870b0fa61d646d6423d800e2c0200dc00712e6001c00d8b57077619fc5d783d71c0a339a00dc01b0d0e001c34e87dd0e161f4c3b68759144e0d241b0823d0492403c7bb88a284933ddc43f423d944e3ddc459401b8d0e001c34e87dd0e161f4c3b6800104c6006c179867f04aa3b345ab8ded175d006e003893f066a45d417940078d0e006c1798079000e1a743ec86df049208f44ba896f22e623ea124c00705e601e400d897512de1edc1e79166847b001c17980790036000449c8941127a24dc5888e42800f001c179825d00f2006c2e7859b044e370c3e987b519662592113d11723b903fe11d8edf1201006e003868700021a743e987d90eda1ed436f80ff05e601e402a801b0446089c3f1901108d2063c6478e6d1585089e4e291731685088e8f189ce8037001c00d80ff05e6015456491d113bd03fe00d800705e601e402a8b0315f63f7c3db401b800e0bcc12e85cf0cda19d4080801b04c9001e003868701fe1a743e9876d15ee275c6818abe81ff001c07f86870b3e088c6e1908f0fa61f6437a86df044e01e427d90f9047a2b248b98ac2847b267c7d189a2844f370c3e98687211e076c2cf84fb21f227da111c59f0d0e1a7484787d309f643e454b41f186a227ba07fc0ff12d203fc343800105e601e482e8965239a1afc7be853d09b23e848a5821481ff001c8e9800705e601e4343869d0fa61eac65691cd01fe1afc3a640ff8d0e1a743e987b50f5632a420880ff0fba1c2c267848908d217dc3058649061e0f941e18ab681ff133c244846923e1001e00380ff00f207c45b58b631b6625a20f8c0ff04aa001c19a8bdf12d103fe0038dc30fa61d645108f7711bd001e6e187d90002098c343905d03e201e400391cd01fe00420f8c1db000e243a0edcdc30fa21a1c1a4914281ff1f6412a83b9066a42b46de8f69052a182c22e8e5a802325d47269060800f1a1c3134001800e000453f400780022cc400088e505e601e48ed82270d39000600382f300f200047d58de480030bcc03c91db0d3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed42828417082a450c47e87fb053224541a7911b034505467ae831c822b13645c940ff80020e7407f801100021a6c08a89190b62290c74b837714ce29ac6d99167062a263a08ac0110d461f4c3ac8115002203fc35187d30eb208ec4f38a351f7a0a6427e8ceb19de299a08dc1c91cbd04564f38889146903fe000839d002203fc53289e70b8e193a07fc01101fe246453289e714a60ef4327823b047903fe35187d30f6a1eac48c8a650b3e2a7c68540f38476193a043c5a51f75012e34f86851bb23ce2008c001073a03cc0258011144e03fc4b985bf010e1a1c34f87d30eb23b7c11d87dd0e16092434d8352810f1a1c34f87d30eb23b7c3ee870b0eda403c04340f3879e00040ab8011009603fc5138ec10d0e1a7c3ee870b0fa61db444c86870d3e1f4c3b687d10ec60d247128ec100720dfc650823f102626841e18e6d1b7e0dec36e837d039e0b9415087190e7e16740798fba81ff0044580404b809600444b940878d0e1a7c3ee870b0fa61db476083491c4a00e41e18dbf21760f92025c0110d0e00041de804b0d3e1f4c3ac876d010e025c0df818f1cda2fcc1038ab0810f042408d918880970044343800115d2081c2d382f317e500463438001010e054434f87d90fba1b7c3858011022a012c2a080ff11f637046af84b503de164c2b4895c81ff03fc00881150d0e1a7c3e9876d11ed0456000839d010e012c0008541040e004407f868702a21a7c3e9876d0eb2055c08a88bb0bba40440e0818f021239b470c89f6822b2d2c4e284bb1429012e0a886870d3e1f4c008876d04450046000839d0022021c131868702a21a7c3ee870b0fa61db4487829f12650046008808704c60004025811b03e1012e0a886870d3e1f7438587d30eb2467404b8001010e004433e826301fe0454355910b196e13ac62e910d02d6150410389710ad22fcc2ed8ba30d2a1354025909282d7098c3558b870d361b1208ac6870d3e1f7438587d30eb2467450a4011810e03fc0a8800102d6083c343869f0fa219fc131861907ae15043ec89691a86140c78191431f4a0254282834706a200446a58927022a313a107c16b12d21a1c30b416b82a200041ce86870d3e1f7438587d30eb2467418e8a2081ff0544043800102d603fc10788f50d0e1a7c3e9876d1a0624a207fc0010a9a03fa0b5c001010e03fc34381510d3e1f7438587d30eda1a6c131816b079607c41308ecd030605f45ea8928879700040a880ff010e1a6c0b582631a862bf40f783cb0d0e1a7c3ee870b0fa61db4482829f12510f2e2a08bd4853f0a7c760427380f601dc16f40ff810e000413980ff041e1a1c34f87d112be107449440ff87960eec000811b010e03fc0a882730d0e1a7c3e9876d0c4a1a1c34f87d10fa61eac63d823b06e60d1c8a143cb8002021c0a8827301fe1a1c34f87d30eda0f2c312caad1a06271a1e5c6871f4a0f2a139c68702a21a7c3ee870b010e000413986250a822f5486781ef07ce0f0c49346258002021c0a882730c33098c343869f0fba1c2c3e9876d0f56257c494829f18f509ce343869f0fba1c2c3e9875901fe467418e839d142d0546000839d02a107c6130837303e219d47a541f184c231c41b990d70cea39ca0a8c1510d0e1a7c3e9875914063b7c70c823b0a0213f46788ceb205105460a88a03135e328457b4151928a00040438151012e098c10381c102121a1c0f88e251405054634d8151010e09cc56f82630d561b145c3427384e61a1c49d86179e063e942828cf3121d09ce13980970d0e2bdc281d05d1e06473420888d484e71a1c34f87d30f6a09cc572426b8b3e18947814151810e0544281861704d624e230bc0010a9a140e0a880870002140c49c820f8a822f5426990cf1dce083c6fb8f9a8a07021c343800101fe1a7c0f887d122862b920a8c15108c21a6c0a880010a0624e20a8c0870002251434380ff0d3e1f4c57287b50f561a6c0a88ca918622b3a07fc54101fd17762a087e30ad2120c5d145a980f601dc85082dc83e700ac0f945a7840e462a14fc23b1d99021e000839d010d068e3ea85f714660bc414f4087810e068c448443f8d0e1a7c3e9875903b7140470c41a38d0e1a7c3e987591c321404043415581da34c207fc20717a9021e043890f010e076c07f800102ae3b0411d815519d61a1c34f87d30eb23864760843f0976068a256ce971ae6449a21fc10b00721a1c34f87d10ec60d241bf85bf09fa33c467785a70b52215489641a38d0e1a7c3e8875b0fb21bd44aa81a312d9055604381db095a10fa043c43f03b61a1c07f869f0fba1c2c3ec86df0002055c34d81550b82471c2ee8abd130e20844118a091abe3d5418a8dc122b218441f280d1010d17760ed843f02aa1a6c00085c1218e176e5158db3144917067d3800c82ab00040ed85bf0d0e03fc34f87d30eb2055c1a48ec11c3208ec0aa810b09fa33c467785a70b5233ac343869f0fa61d6470c8ec100721f443b1834906fe215435386cb0496474425d8ac082ab1a6c000843f0d0e1a7c3e987591c3204240aa800d03b512ee343869f0fa21d8c1a4837f0fba1c2c3ec86df0fa61c545e08d5f1eaa0c546e080d10c22183c04386dc887f12ec48284bb087e076c34380ff0d3e1f64760823b0b82238c6758b9512c11706343869f0fa61d6470c87d1218e17044b044bb887e) (ReplayFast.packedGroup 6 0xa5c2c4825507720b84187893112421df44a145898b66088c3db801c86d314742d9839907ae0e7c1ce85191a86213c3898439086e37fc4a486990cfe217c1b485370b12369242fc7130672218228ec5b30bc20e641cf839d0a3225246a183d7109e1474335835506d20dac42f87a310c60ffc00c804922260b7c17082892165218e19c871305a61a6428d85db0541217e111847912b50986130815b1a491a6642f8d968a3b17845bf867f073e0e741cc851912920f5c6a183390b6621ac42785e10f0e107412d911306e611cc35988670b220f346ff851d0cf117861cc83d7073e0e7428c89491a860ce4427867f06de17842f2c8eb0a6e35c46d245e190fa19fc1cc839f073a14641b8836d10e625241eb8d4302361c4c21c90e902420ce443585e50bc20a5434c8815169a2f9c431487d8cfe0e641cf839d109e14641b783d71a86048419c887d1ae20f5c6a187130e52256a43ec39f0a320e6433f839d109e0dc41b6894907ae350c08d8713067221ac2f282950a9a04a4808895a90e70f5c6a187130d2a0ce42d988608dab217c47388b711020c546c94519873e0e64811839d07ae350c29a870707320e7c811887307ae350c29a8001109e19fc28c83690b6236942c6851b0da914662d986a90cfe14646d2487b8f9a2702439c3991a8619fc1cf839d0732408c00085b306da046c1b7884f10e20f5c29a8da490e31aa42c4886b85a6219e28c8550868f0d1c2a848659a8e34840b28d6690c71d542488095004d1f8e3f1895a8b1316242d848618cf213ac4ad4047843e416c023485f882e23721a9cd9d0b8d0a861a982a11a3121561dd84b700924082427c39f07321b141ce867f07ae213c1dd85b100023fac2d3484f917a154c420c3d7107b350c6d2483998723034322439b8c420e6a414c3cd20b1204e8548417102520966498d88902742ac7f58fc3215233547a1853b1e2120066a58d231b4e367c01687668ffb32ec24645bba29608542cc420f8b76083a3fdcffb068908be316800107ae08ba3f9cff70919171e2e38f568fb714a46d247b78b66428c61a85668f0f100c214866708391d36764848e8b4f154c45e8da4845f3fac8af420f860e08bc03d820e886b2f8c2d3840b086a440a39fc80f229e157239ccc2d0a32164a38cc41b08ee4462389c5290e0f15446d246e1816a02cc00086330d311b566928d6b1aae1e1c6a646cba20a3faa363c3d71f863692360c00110b91a6603e807b07ae21647f58d9c8c4f3d4c5ab412f84aa04ba312cd491a2e11246a3461f8b72107686c841c8c332adc57783c314dd17f605680af0c6908be31683070bfa02cc117461785fe0d12308c5690c3e0f62111c56704460ff22eec6c11031176e2c68e828b8f36246c782bb1a79170605680988b631aa435b44b79fa2436425b45a7887a33145f180bb046d15a680585b320ae187c803454d816e02ac1a245039aca35b431d8d6889771b1435b44b78cea10747e844ad9082213a235c5b908390ab6156823c889b10c405e4447a12e2c92117c5b9041e08bc31a441d88ee159a20ac53911ad0f3e3068b6287973d142ae43ab96e62fac5b5437f9e861a7a19dcbe3091504de09e82d281df03bc09b41518d52378c19d81511db10dde6a98f171a590d4e6658c0a84c3098468d431d8d5216cc18e43478d5216cc28c431d9d0e46bc01342d385a60c7422584471a550c76694844d1b5d0bce29b888085cb2f8c24442d39b6236dc2248d2c8543347468d429f9b4a3bfc7f741a39b62068c69642619ab611246ac424988521004246415382a634b211ed0bf0ba1088e18282ac841f174423f807d060d07c602691ca82a7054c6a941cf9b6234b42248c0d1b6d054e0ad81528243008c00c8120834711243c58db682d70b24793415186162aca0a3cdb91b2a18ec6db411b809a43fc011812082231a642a0814714b503fe3d587b519523d6c2fb408797be461c17c8ef8809711d40ce802680232f7c6468cd91f8e08ac8188fb71d750006000801114fd0006008800101fe021c2a0815100960eac531404b81fe021c008804b022216bc415825f12e2298a088c11b0002004408881571e861a7c3e987d90fba1c5436f870b02d5046e07f8001040e021c1318bf30232044c629811b0095054602580ff238e000208dcb452266107c1298026822303fc00080870a8200448678a62810f0f3c00881111226012c07f800102ae021c2568151123e1ff450589170ff623bc48a8685062a38f47ec8ea50dba12dc25c8611023505460008111009603fc235808780220444025808714161a8c3ec90c70dea3042043c0110222298c355804b0cfa03fc2698baf05a63d7434f87d1122e23f4488891d09c6021a088c04b01fe0044000811102a23d7434f87dd0e161f6436f87d30e2a0004008815702d72934541899917820c547aa8dc11abe0f94308860f01a207244148e5e82a3000407f804b0d361702088c20717e60ef408481130232314c5a28f5d0d3e1f4c3ac811113ca0a6451841118a56138c89a86e080970f3c025801114f1012e000801101fe012c4918a630a82081c2b488bb0bba2e8c0e084cd0212473420b8110809703fc008800102a2012c3e987ab1952104420b8f9f23990546008815102d61a1448b416b802203fc0a882b70b3e1a7c7818dcb0fa61f44208803d0eb2)) (q (ReplayFast.packedGroup 6 0x1a541eb84450bce17b414a830f022e223c56d877d048623ac2968aa0822f348c6cf8d751b4e12647c540db873a380c33f86a90b6607c434a86810cd243a41cf836f06da0dc41cc822305e611cc14a85b1061e15343fd86c50afa38742938d4312b61a843e887dd0ec61c2c1f291e081530e74090839f07320f5c1b68371003a119c21884330a9e3c6405486a90bb61e8c33f8e091d0646e427a85810a3902a61cf839d003a10cc233854f02420dbc1b683710cfe1aa4704813909ea3c4c2f482948103133425d404791922cca00ec39f0732011c117884f01020eec023839d003a00fc14880a9038206fc1b981fd0416304c0368043194902a6354867f06da047408b817b0fca01b405480af060e10f439c8440803b0204023801d01b6046c12a815282370eec0c340db81020eec427801d07320e7c81186a9073a19fc06d851107ae0b4c0a685510a36176c15040db810200741cc839f008e408c1ce867f0bc20dac06d83d710261f240a640db8d5216e443585b902510076040839f008e0e641b8811d022e408c06d90ff003a101423b8ddb0ace440c2fe8dbd094e0a5402a861681b702041b683bb073e011c427839d073219fc1eb88131a4a365c0a687c90896102c4388da481030e7c0238399045e011c1ce839906be046c06d803f05260a44145834702a60f5c6a18d771a9a34f46c78d7f1b2e00ec15f80c5043e091c38886f70101036e1cf80470236408c06d815b04aa0ee40c3c3730cea2f8c2bb83fc82b70e7c023902301b6054e21a8faa81b7046c023839901b609541dc837307ae19d46a1814d02532f8c251910281b704a4023884f05ca036c2628019087904a60238128829b34946cb84491b41046e023839d029a00fc3f2811b06750536023839d02a60a246de814d008a423404c80db0bfa0b94242847e82a70dc4023839d052a054c78982cd064e08f42dc811b030d054e023839d029b046c094cbe3091d011e427839d073e0e642ea8153007e0a4c148828b02520eec0a6800102b60dcc1eb8feb227612c431982e31afe363c6bb80471a79056e01f80410fca01b40548c0921ce3ff409e848a829b0eec01f814d03820dcc40581fd0416469c89d414d807e01043f2811700da38b400e87fc8253054c145829105260e7401f839f0732056c094814d07721624632414d87320e7c1ce815305260a44145815b000204a47f583d706d20dcc1ab913b027e302410a814d06a621b21b4c39d109e054c35983690086021403680dd0b2e39442cc436982a60a440948399073e0e7442782930516056c0008feb07ae2c6c01f8369000223ac29b870686d300047f583d716361b5421b84911d7e4044394890b0b160d4e6a68d5702b235aa094c399073e0e74427815305260a44145815b007e01041b7806d015a02ac0578fad1812088400085d51fd604a41588369079a0d4a1b4c0011fd622fc8088e9d06d1056e01f815b068f0ee4170415b8d5219fc0ad86770cd644ec315904b007e17541eb85f11a86171a0adc6a9007e19fc0ad80430f0d056e0ad83d7068e350c3ed415b87ae17c42ea86951a86123c85985c682a719fc0ad83bb02a609542c783730cee19c4335808702a609540ad83bb0b1e213c4058edd17be2fcc0fe881485430a847e141538b1e054c0ad83bb109e0e741cf83990cfe17940008feb07ae408c19c84ed07fe0dcc2f18f3487ff19fc427815b0776054c2c785e507320e7c0008feb07ae0ce4405839d0c4a0ffc3b08f788c4b1f6c1ab866b077610dc2148f59009239dc52d90208bcb054c2c7815b077616cc20e83f71f0210a22f1c69504b6154409b458f82b6047409e815289db121c2c781c087ef0d5c1aa86750776202c111847910a9054e0ad884f073a0e7c0a9825507ee408c1dd83730ce219fc27685118b1e2fca276c3bb06e619c440582d30aa2176c21b81c10122435a1fbc15304aa056c1ce839f073219fc1b6811d07ee00041eb90230dc23fac19c90e70e2621ac2518f0b04f608e473188be87ef0db412a867f0d5216cc3d182611fa60fdc20385e707f909862d9827b2261054e0ad83bb109e0e741cf83990cfe054c000826107ae408c7f583390bc90986276839902a600041ce839f07ae408c7f582d30d321c4c312851b04c113b60ad839902a600041ce839f0cfe0db408e811707ae408c3608feb067223ac29b87131b4a14447c4415382b60eec1ce839f073219fc276880b0bc2093c12d836b063a0d1c29481530d8d17861dd83731016014425b44ed82b61aa4427867f06da1784276878b0812101c43d44ed86da0dc42d986a9073219fc34a867909da178c13d880d1fa5178e14a904f117d17861b6839f204616cc354839d0cfe21aa2c4caa506e514760f685e90a33205414a43699b3a2562179c5b30d5217342f185d082b71464427839d073e0e6428e815b129223ac29b84811a860f5c6d287e30aa1056e28e83690bc21d540ad8255077200741b980fb00920ffa0adc51d06d217841cc83d7073e0e7428c8d4305e615444758d4d1a4a256c0ad909f1aad0bce1cc839f073a25246a183d7026e369400b825b00920bcc15988248a3b17841cc83d7073e0e7428c89491a86213c38986990a6e369428d851d0b160a8228ec39f073a1c4c6d2851b0d320984312436987320e7c28c85b30a3a0da424384810ace) (ReplayFast.packedGroup 6 0x24cc4b488fb12de3b8c77b87d315d61f72044c081003a0e7c1cc8089015609b457040ab8102007406986a9020202aa069c399073e022457a89ad14962a541a88081003a2bfc2cf829d23aa17e2055c08907320e7c4a14089810200741cc80010d5204044a2408187320e7c040800116b902061cc8619073e2d7400e8081215a0a5c1cc839d15de2adc46b8a6f0d0e06e46df83510ede1db438b877f06fa05841f3408192ca0074354839f07320e7462b90990112020445e88c3099e2ed40558b3881030e641cf839d011200741eb89651fd61aa462b909901022ce42678bb5088a17c431c8479022e367c6cd849508da1c343c884bd019a034c69182931b19045e2678479091a153c0468570815711e465a8570810300741cc83d7073e02247f5808081130e6404490a9073a259400e839f015642ac3cc84111026408c2678e09167502ae00e900b20ae173429990b281130e641eb801d073a02ac5a7808911a213fc3cc4089969e00741cc83d701560222082c297031e43d2044cf430d421f7438587d30eda2bbc4e78b5114de022455b4081810202ae1ce839f0ad210cc461854f1b4902268078ef681030e641cf902307ae0e7440985a68077330c26f401d87320f5c1cf808100023fac01d8805003902068b5801c80a332dc23c91028077443c028401d80760e6400e8001073e443c1eb8feb00a318b46d5401d803a0e7c0288081169a25dc5ae8479099a3f1a040c0510772095401d83991e861a7c3e987d90fa21f743d5876d0dbe1c2c04080ab020a0224766892314f2006c2088cd4820b2bdc082859d215e3352055cac916063b345414089957e1e64208801b1265020657d8ac31d9a29f2028c39f007600741cc805101023fac42e8acb13c22dec5828a850f060c5425a8b4d0efa0a5c70490f52192108c0ce8306810300ec00e83991e861a7c3e987d10fba1eac3b6870b0102022408b80ab21521e6423c84112232186208bc3ab13be2b24581900f150502ae055859d0f3213ec356810507ca0c544cc90f9134d041654b8351149902ae57b8f2b13ad022657d89db16e642ac795408180763d0c34f87d3167a2d0c2ce879909f62aac87c8a6280a301444ad896308f2133489c80ad0bfa08da028c05112d225bc3cc896508222ea2028cf430d3e1f4c3ee87ab0eda1c2c4b48ae314c6249c4b78beb201e23ea01dc01d07320e7c01d808100a21b8404483b904aa04bc1108bdf230e13347e38017004209ec1938f7f1c02381c33490db089902261cf839900760144040839d00023fac1eb80890cfe1b142a788c319c23752054c09708362352044c433003902061cc839f007600044f08acb16f62c145428fdd18c501461cc839f0076011e0008976807700741cc808101120eec405803b04aa0dcc1eb86770cd63b7412a85b317be461c04b8f2d051242cc247403b81120e7c1ce867f00a2093c1b580810776202c12d831d008e153c293828d052208ec2d986a9003a11141cc841d044613342d88f8508f216342c081c10376371c03f808d090a063c0cc8679234e1a042e882970076429c1628fea80770f5c054803b020a02ac5a441058d421f4c3b683af1136141443240478cfe0144127836b010202241dd880b04b60c74143828d052208ec1cc83d70b661aa400e8445073e0e7411185b108e61b142668467090a07040df81ef154e39dc082830d052e011c7e186cb06ed011e40089bb15b6011c7c183e680a3007404480810b660142032d0db017901461dd837306ae0d5420e880b07ee009c03280508113022412a808107720dcc1ab801d1dba0d541cc83d70f4616cc216802700ca0ee41b9866b0cee3cb482240db8b6617442e685ee8113046c31585b3011230d4864895c8113007406d839f073a0204219854f022e1e8c2d98527023618a4315839901120a5413485cd2192256c7ae86a1124e2b8c5318b9b0fa1045e73e846311a90226266854d0c2e37ac8c18089091a12dc23c83730afa46ca06dc11b0c560e641eb80810b66175400e8445073a0e7c21985eb022e0a441468c351a86432406d8d7d1a9636346918d87005a45c467e4117803a16cc0408399023a16cc20e87a308660e641eb839f073a41c47e883730d66045c03485bb118620f208bc2952306123423c811682370e7c00e839d0866046c2a785b3073217442e6845708be23548c1829504b6170461a411b8b6627042e8811b0b9a19ac859411b88de02042d9839d083a336c4e085d10b9a42cc45f811b186a3e1405b8e651f91046e00e839906e61acc08d811d88ba13443fd82948237045c73e84590921045e14a8ffb1bd6166459d41058cfe10b43e681051f0902ae05588ea807736646938da91b4600ec83f40ab8a06059468f40a99a2e35246a78d4700621d9a040c08106de0db41b885b3003a0e741cf83990cfe16c43d186c5099a1c647e9827b04720aac13080ab068a02a421987c108b2133424488d51c123dfc0d985930ac6045c8828b4c822f0f5c0a38da51fd637d458e86e4815702ac0468e0f091a11e475a40818cfe0e7435485b3003a020403291cb0cd246b45d2869500d20e7c1cc80db0f82210206dd10512b502a62d9827b04720aac7b64081873e02a41cc836f003a19fc354808081530e641b783710b661aa400e839f073a19fc05481f101b6437414b8d4308ae))) (q (q (ReplayFast.packedGroup 6 0x51a033c137003a16fc0a191cd067604cc000811901d60d1c15585b3040e16642c986b3061a07dc2b780671bb610a42489183082e0282033c7a30c16469c7ec808d00ce039a0fbc1330232081c09b80eb067600042c989f30286187c21d41378676000408c8143003a0d1c35187d90dbe150409b8147896a18f43058ddb0f1504de08c85410b7e050c19d8133000203ac10381370d66165c30f89f30afa02dc0f28357048e10a209bc1190a820d5c0998353023103ae00e80eb1f621a743e98a130caa270a075c5bf0286473408c81330676000435187d90dbe0d6c07584b5098a18f43058ddb087903ae1038d6f02ae16642c98db70d6612e4186813705160a4c0bb817f1b06051c6ca8d5d1aa612cc3a780eb1b4a272c1bc81f686b7050c08c8541181a0d6a1b4c417089d0d6e08c854102863eac1ab4353840e0c341a94357879a12221a9c33b000216fc30f8428828704640998207067600042668f8f20661acc406830d02860a7e23c856b0ada123404680bd228e19cc183819d1749050e08c8133040e1334819806b0a8e0cec0008719003a050c2d9843313e6136c2be87fb03d607a41a381471c8a0a7a1a3c9c31942284a0a1c1190266081c7c786b30676000426690330a8e1c643df856f028638bc0de833b0002046409984cd2066081c7c786b3061a20342a387190f7e050c1838089090a2e4a0a1c1130285022604483fc8233007408c424f88ee009a08cc33b0d360e9c1ab811902660cec34d800106a61a7c1a3824f08f2317465b910b131a31642bc819d17be34542158d54868f297c21f8a10849f1f7438587d30eb246f43bd919d14a504661ab83551f8a1f4c035875906b610cc099833b05560d1c1aa87d30eb20d6c000847918b206743ff8c2f1f8a093c028823b02320c1a1adc77b14a63b844d943578676000435481330d361b140c38dd506ae341a08cc1191611054e04b82b702ae054c1abc18922c90d1e4df8ca114210cee00e820484bb3edc12e4329851217ba0fdc0971cf60edc0fd901e85af11cc253848884fb03dc80e42058b7e04cc13e832905ae0cec1db8205012e0cc473d8c8d04760a5c1aa87d30f5631ec5138cdd021206fc0c7834686ab1a7c1a9c68714dd0d1e3d5876d18f6289c66e8a891d010cee1db8205119607ee10481fb012e0cc473d8c8d054e02f42398eef1f8e130c7118ddb1e010b5e0998329012e0b5a19cc01701f507ce0ab817f030635bc6d28d3f1a5a07240f9432984fa061a18ec1eb03c646da186c1191ef10c2e23c8cdb0606469c881430388f2066c2af42f38aa6341a13ec13305c609f2176c20d012e41340f287f9065215646468de306060482171c097041a0b5e1db83a1203e39ea13ec1330b7e09f42938e11058b1334158c535239909f613e82b10d461f4c3e8865513321a1c1a4914305890ac613e8e1f144e1a743e884f913d909f615882d70d461f6436f87d30caa1db43ac81330d86383417181330d86374c1db820d1c962e5c25a899d04fa0f046f182ed061e19047d842ed9bc60c3c42989de85af04cc3618e0d1c3e1a743ec86df05ae0b8e17686c3076e16c410682e31e6e320a171c6c3076e16c46f18293174e083463083a105c6384487890e318390bb60f583df06060c2c2e842e38d860edc2d8857f1a0d0b5e09986c31ba63834158820d076e392c1098b97096a131450988530c7a0c3c3058de30ba20ff460a848303790ac6099820d1dd6134c19f8df90146378a13ec2991eea3f6a0c3c27d143d05661268186826700740994139861e45a2067c6870d3e1f443b187d30eda33e41e1837b1b7e04e457e86dd228a056406787410d9243ca099c2b1121e248c17686870d3e1f7438587d10ec61f4c3b68ec1047633e41a482b7000217c44a2893301023b341318927129a36fc736837b02664514076877885a302542144049990a134c35f847905c638242468049011e0b5c168864b21ea0f6c0cf862085571a1c1558e1e85db0074487892307422ffc67c42e388f2417c330865f0ab6158466d81e50c46188426b8b9e858b32844ee42b1921e0ab665088fa855732844cc42a1812a108c6524285940632844d7427d9942273a13cc979026225f213bc33d065609dc05e426d90ee41ac6508886822b151c08a42698d864702132c6a922b9098640591c884bb203c81a425b8176452212ac35906b501963fc833700c9093e5f58b50848f004c10182848487024480242399c82406a11bc6971c8e180415982b1234a08d405d90650a3e43aa117c47919b6440c25980b90fc1089e176873a83e314d429c88c0830f0aa486e415b862e210c8a241539a5a306469f41398d0e0d44371412f8cb24482094c4290ca504867c6848c823b1e84287411b895e1dd208bc27904fa0ab2082ce6f0ec904060138c6901ea1492069c479208502ae8d385d0811312cc88140819cda04146df401d871a0224040801d100a089a044c399073e0074040825d1c7e00047f585cf0cea3c3c40283d7056602ac77d8088815709741328077104a2062044c399073e020412e8e3f00023fac1eb839d125e169a040c39901120074040839f1fd6000435481011a850226044801d01020e641eb80ab073e25da055c6bf02020ce4269909c8113007404086bf073200043548e83003a02041cc80010d52040404486111246) (ReplayFast.packedGroup 6 0x259404b83bd0336442c3eb81bf1d3e07e47db901c8097259404b87ff003a0ef4261804b016e066c88587d7037e3a7c0fc8eb71f6e35540929187002e0ad2025c4c31d6220546468bdf054a012c1a9841b033a3552025cbdf04ae453c07d83bd0d5619ec777804b08ea103c6aa819d01f21a441e5409192ca025c3ff8103077a19ec04881531c5640047db81b70e9a09246aa8220836f025c07d83bd0d5612042ad86690cee309419c840282a703ec1de8cd91f8e392420084711aaa10a408c918717be08847ac81d9105902464b280fb0ffe040c355867b221613ac65b8691102a32345ef8c4d1df2095c05684e119b2392402a40878d1e040c00e8965077a19ec3ff80910462054c33985b50b6e02b405d8087016e15ec21983a504320d1a043c6ab1f6e355404341538bde12c473140918ffe040c1cb801d12ca02447db8153212a467a0a9c965072e040c0488fb70ffe1a3c33d81b702a6095c8d84153a30e2592048c153012206de1268f0881231ffc347867b036e16d4101819d0336009c6aa809105b612bc40a42038ce60ef43eb8561191a077c12941b7877a1aac33c91511982024412b8f591d5a438416d824303be43ea0a9c7ff0d1e00741de86ab0cf619d40a9835d033a03e48c241538cea1a3c00b824d046617bc257813f181220542bd829508660e940364103872e259433d8fb90ffe06dc34785b31dba054c864801d077a1aac15382a90206454412b82a082070d740818cc701f2080c7df42a1877a0054048835d05c219e461d8cc10379054e0db85b30ffe2594210815306660c2a0dbc965036e0a840a9842184ae093412e4153877a0b8416c809102a50a863ff896506660a84339847922c20c2c2538fc68543156c7f3847b102906de4b283bd012e11e46528fc70112129433981b705423a4c2dc811881d319ec35c8421084e2594074911e884f417c4df442192ca0ef44e7441f883e096488b90c70842148a211c395000110861318faa883f19f435b866d1cd5094e238881481f73ee404b83bd04b2094c07d441d9d3238c2183c307030d1016202810905321d5c3ac8e550efe463c3c64405812e0ef45f981bf03de3fc2158c67d05610ffe3558b8687ef32c4033906c87bf3fac03390a887b71e8c8d341078ce619d408343bb8d063d4477143b99502081453a43af86960ebc7ba8c6c875f0a7436b8298875728244448a98874f1a7c3418b14873f10545ae439d819a03246b4439b85ce34121c6c1c1037a03dc81d4377867600021b9c4cb041d0b8e1cc82e286df1084006425b8f1e096c61a42df84820b7a1b6c3d700050dae12087a686b7431c2d690c919b611e411782a706b63f1a1b4c24106962f3216fc01d13d5059e15382de82bb0ddc0ae81671a350d6e253863486b30cc48e743578042005413343558bba21621a9c48120050d1e04b8137203e3364110874c866f081c593430d826e3362162cd73181a3eac24442b18d523742155cf0f205a16bc01341419e1e40b42d78140853f182c13e8626849311d4124427d8b5a336a13dd0671f561592136c41f084e3f32124c4f11fd240042ad422b877a081c04b84d3061a0924274420f8c421912025cc8d012e2f7c777822b037e095c02541e586b207920dbc26d041e06da049c42301263292136c051041f2e940ce820e84c3090430d42479f22256a116c7a10ac614320fbc9b1048228220f9c3cd045a123a0f2c24d204d06de5cb8cdb21922e947b181e51ca5061e5cb84790111056634d8a07086628620a9c2a904b9051e2688428825301ec03b82dc803f025421188d48027004c00f8128828702dc05c8636826713bc19b80bc819f09348188f3d1aa9019e09980cf012e0ef415b80670676000434d85bf003a0cd42d48bdf191a08ec14b82a707ae050c26984cf098e0d543e983a70eda080c13081bd0212063c66e8a0713e207cc7ff83ae8287033c03381330676000419a8c8d1f8e17fc32440cf80ce033c26784d31f8a019c06784cf0b7e473426983550fb21bac25a8368822707f41058112819f1a6c19d80cf01cf00741d340cf81ce019c099820717aa149c19d801d00020aac34e87d31f4e17c42df861f0142285432a899d050a033c4cc4119885243fc7bc41138d6606dc246807d08e60e6a073c01d030d019e09980e700ce046419d80010b7e044c16280eb901a007466c8fc708e604dc0fe80ea826f025c1de8bf304fa06f2089c11906760004406813301ce0ef403385bf040e0c345f98113060e0b1409b40e781ce007408c85bf00ce09b419d8001179214e446740e78232019c2df82c501cd030e061879a81cf019c2df82b102660cec000811900ce149c10385990d66314c5d1830d053e00742df806b0286051c0738f9d090a054a0a3c0670a4e046419d80010266081c2cc86b3061a1c646298ba3053e01ac0a18027060e3e740a38153a19a06f20a3d183090a0a5413d80888287044c8d5818c80cf007419d869b074e04cc0338119040e2fcc0bf8152826f0ef466c815900a903ae5538815054e3232033c33b0d36007403383a681cf099c115877680cf0cec000814300ce187c2df833b0002028425a91cd0d461f643758368814311e48bf40678676000407586a30fb21b7c00e834700ce12d431e860b01421a5406d40a180ce0cec000801d02860d1c35187d90dbe)) (q (ReplayFast.packedGroup 6 0x9246ea8fc302462ffc6a642499f86339a121c6ab083908de06387bc80bf112c02f4079907e01e211ac6a9088d073e22281ce846703ec7eb422f94a2080e1018b12840b00bc8b8839a84070e5c58d894b008e2c641af80fb0722080c7918ceb0c1608ec56889b1075643dc7aa4203808e2c641d387d30fb21f743b686df0e162a6472c8ad113622c5418a8dc11eaa357c30a861307ca01e60688078800f006c0038ee8836b22040868984835b1e7428341438466265a083cec111150226044822e810f3e5c00840478006004201dc3910675003661f85ce8007000c5ea8eeb09a608dc35f800d00b23b6c38484b3040a18da006c4d300061afc01d800d06de021c6288202807700ec67584d3046e1afc023823508c240b404c40478076000c35f84d31dd608dc675848d0956293a01dc0031dd6134c64282370cfa1afc08386af007612342748f9b0802103425585cb009e46fc8b48a4f065e3f94023403b89a61afc01d410780063bac26982370cfa1afc8618f9b00773b0c32640038d7e00ec2c5864d051a000a01dc6bf1dce161c6428a22800708dc33e86bf19d6000c5e785cf0a92162c2c1866d0c9a09a401d91a1149d00ee00185cf0cda1afc5e78bd900b2162c01d854923463b6c6758237036a06b40838243055500ee1cb80038076134c00181891d4500ee2698ceb046e1afc2ba82431445000e26986bf0c8a000c291803b01c233ac11b814306de085201dc33f000700ec11b867d0d7e0fb41f790c309a62e1c33680030a16121425085d8848702cc05a863680771afc3238ceb051e08dc006803b0286085211bc6bf09a6193419a82370d5219f41f886bf09a616c400e8113077d08de2d68f490cfa1afc2d88eeb22d2007419a833f0a42441c1df423581b24062119c2df14ed08c6269801084431afc0084219803a27a20d7c01d1115047e01f838c81ef03dc8044045808a03dc0d7811e840b16ac390856484071594205844281d30ef404b80e9230d07e6012801904cd07a60658c05005e1d120ecd12118be340a0dbc54f1186341a0d8c7732029067605682ff1e61061e029844b019238dc02f41818a2a152a0b7c4cd0021017e018805e820703d4020816f0205051e0c08eca824b234c5ac4103803a0492040c0530396125c89f8ec71d29012e5fd8bf90d6d00460c3819d0206012c55b8147078600440d88d030eda1dfc1f381ef033a0a743be8081036e0c3c1a889650d72191c326860b2322166c2b284871bf6315c50f41b7833a061c04081d90207007450d408180960dd40db80810002040a0ecc01d0d722adc025801103620a743be830f1a061dc437c819d142e3c547b941b1833a061c0258375036e02040008965166e2d4c5138b550d561ae462b419d836e2bbc0408b57033a2adc02580111a061dbc1a18ee1169d06760c38b5b036e2bbc0db896500220adc040804b06ea0f5c55b8f0f05662d5c1e18d03053a1dbc3be8343061e222411d82bf21de148c69b800d090e1ae43264187956e0044040804b028e0c543be829d16ad051e0db8aee8103004415b8081167611e45a785ad02831e3c74d822281032cec02581b700222adc57780810ede0d0c7708202809729bc0a08b5b16761ffc4b28011056e076430f84790096061c14085b304be43241118017046a0674046848d028e32920ced12f0c5216cc34b83db061607a40f5838a830f2cec0ce81d8811311e466d81870112440c330855f094e06c42d8419d80220adc00e8ab7143e2d441a59111033a2d3a0ecc011036e2bbc5ab8ab7062a0a740ec8b5118460e5c5ae41d9872e004415b8b3b156e2d5c14e86ab003a07e433e8e9719d608dc1468d84833b076471f414196760e5c00e81f9003a1ffc0db8011056e259400685af1e1e40b40a09107010e0dbc15584cf21de3d2412a8091033a3edc248866708e2293c3598fbf01ea3124779831d1fe63bf432441f980222d745a78ca1143d06de1c881b683b311e412d41b7836e0cec5a781d91d2e0e640db869b143e34548ec8a6e83b3259459d81f90d560ecc5c1839103b107e6102839103f108160db82050d0e2cec14f8011003a287c10c869f1d821f6436f8221057218fc5ad422196b62d5c6118b5084332cec3ff896500960aaa102c205072200744f3420587222cec14f867d0d5625941db86b7036e28d45358219040a0044534829d184629f210cca3512ca0edc008859b0b5a29a41fa83ae840b11e47a18051219202242af8a53052e063c70a41f9836e0cec5a741d9836e08145a741b792ca0edc59d86ab0d7a2d720acc2c119321d1a008c159072200420acc01112ca273c1ac8159169e0cec5ae415987460042074c1bf052e3ae2008c011139e07640ac806701d105660088b5d15de2adc00889cf12ca07640fc87d30eb205640db8203803a287a0acc39f0a0213fc7c3838f05321e640ac41f98d463b8c68a8b5108663e1a0ecc96501f62d3a0dbc34b0d460ea48cd8e9082a70a643ab8e5506960ef48c38bdf052e0c3c1d88781031e07bc3eb40e994da25945768ab501d2040e00e8a1c81d30f0c2024091a29e3f2c01340879d2e0032008c011139d012e0ce84f31749004659d80e90ffe021c081801d12ca0ef4355867b01f6025c048804b228233647e3847102a620545ef824d1aaa00442de819d0af606fc34880f882a7) (ReplayFast.packedGroup 6 0x2746898c6105ea03240b487c480af0cfc07782890cf61d4c6538057174e0dd410186431a260bd46828ed308b6154c2bf858b1a1a318424f81cb01920e02101d157054a07da077c33f01de190c10141e18cbe425c00081e0840715d400840ef872a0d0410181e122ae07dc077812a83ef07dc0244203a2ae197c00090970c42087400841f7974e33fc2bb844919d903be0a281c30d621c24284867d0cb619ec33084450a861fac83783d705ae0f7c6198b9919be303c1ce80ee83c30cd433e867b0cfe405c40f8c82837f1ad4139826e83530cd41598395037e06a414486630cbe3fec32d86b50cfe0e2c07a8f67066607840fb41a985660dd432f8ffb0cb6198c0d98aa70352124c76e823d186e0a241c5810319ca2e9c6418ca71796310406087de837f0e5419a82b30cbe3fec35a8bf303fa082c5538edd047a0b340df828903ef196c331838b047215c407e41db854e3fec16e4075812e11d420d848e809300745048075009200441d18059074a2c2c4608a511eee0d243ab876303b503a608480e883b72a1c60d4075872e012600e8a091636012403a894b16260ddc0f887d30f562c5c65484110b3e0074327825503ed01d64a58b1b009200441a385bf00ea1b0c1db83ff043501d6101800080932c6c03a91cd07220074504894b163601d402491cd03e21f7438587d90dbe2c4c58c87d30eb21eac650864f04762b4400389b080f300fc76581c0809301d45898b1b00ce01d458d807903b600444788049128d076e58d8075002201e45898343118208ac4d8407983e21f4c00e8b13056e004432a8a0509a611e430f917e80eb01d41ba85bf045e0d1a03ac04700ea2c640ed8b1b14a20c54343869f1fb2214c3ee84990e16357c79583c900f1076e4d88b1b003a01d452881db0d0e1a7c5048cf902121f743858ee906b6251a0edc23b04b23b044bd4075963600741bd87d30eb2004452881db15a216b4158822719d601d44a3422784763a9c48141db844e076c502437ba3522c6a113cbc91ac5031606282bf063506e60dc900f044e0dea0b9cfc102e50b5e16b841886ff07c41bf43d38cce3d221d3c281072a03f483241f18d4607c41ca910483e31a7c34181f1074e2d420f8c6a308660e540f843a78d3e1a0c35191e50222021a053c1c9093203441e980a706e1030e1f483e5058e07240614187874e3732037c06f030d0f6e03790c4879701bc77843c380de42e21dfc06f1cd10ece0378aba876301bc37943af80de39721d5c06f0cdd0e9e0378608873f01bc303439b80de3c321c7c06f0e1d0e060378eaa86e301bc382436f80de1a9a1aec06f0cc90d660378e3886a701bc3954347803a28221a1c343003a434c0fb4343803a28240ab81f1021a1e7a19ccffb221d0b7e2bf8010854709044268ede81d303a43b58ee884670a8c6dd421b85be2d341d18ae304662c3410d8b3d0f520042043c2df169a1a4c119808716190b7e19c82df167a0d0c119915b16190d0e1198b0d05be2cf459d90d10d3e1f4c3ac8367021a471c46742df85be32844e242df85be2cf407d895c85bf00ec16f423384662d341d2834284670d0c1ca801d142a0d1c34d8a63000208cc760917716790d1e1d08343803a2854467810d068e2d341a183a915550d1e4678347163e007450a84e306860e5c53183490d1a04c408eccd702390d1e02c8b3a86870d0c467853b0a622d3459d8059163d0d0e29a83a516990b7e10d8ae28467019c5a6421b84360044269895d109608cc5a682df1ff22c347da88cf003a434c50a8f6b138908ce00e821b00221afc4ae8a151942271484483350465086e00e821b169a2d2c50a895d00de193c11d8ca1138a212400890d117be1a7c18787d30fba214c36e8fd90f561ed438584b505ee126413583e9168e03440e480eb02ae397a10dc3e1003a285410d80110a8a0e9402c8397119e2c7c5318aab07ae14b41e18da48673007450a421b961a105c19c823b048227144ae83bd17be2cec10d8eae867320bc555432f8a263d8215dc2bb057a0afc65742bb98d60aec637431d8d621ad41fc875286173d9c09142ef82f2116c28d82ef00460e0433d855085ff1cdc1b8878485df116c28d8f1e85db05e473b42d7894a4092160c7c901be42da121c10901d1064629a8a0880e711cc16b83fc80df0074039806f10461a8c41b8501058101ce3e9801d0eda01cc41140758d860222039ce59106d01be037880880e3434c008406f90b6004433d86bb00e240f46ea807500de01cc3558e61012e2ef40c88bc680e301c400e824285bf151435d8bac84870e944118243021a0b0441b424380de01cc3f787e90fda39643b8829b1c9e0b0c3f880030fe9064675d824280e30e8c401807100220b7c42b81910cc2211c1768b9685bf007440e82df10a21f543dd87031cb220c216fc0fb00e3205c16f8857003a2074038875707420e443fb8f77104d01c60388e5520c620c216fc817002201bc03982b110a200741c8881d05de209a160cba11cb10ad65f88be50c762ff2159c07b00fa02cc05a87a4849f01f412742a58a7a0042150c1df1bdd0a7e41788a684d3468c82085948133026413182d884cf0074515425b8742000212ac23b084908466b18011220a0844211425398f6289a126c3bd0b61092612483a3072e0f5a124c883074619ec35d835f072e)))) (q (q (q (ReplayFast.packedGroup 6 0x134c0e59049005100d600780130cf614a42a88d06806700c40178c76801f003c03d865f00fa159c35a8077088a19f433d828905260a346538ba7197e2f2c641827306aa0af40d8881106ea0dda007c057001e0a4c02d80130d6a1ac433f8c61174e00d40b28c1d009603f4019405b8526004c0778c61174e00bc69a8229183a071407e8c40806703d4185400f81c2015c32f86b10cf60a241f980e7013a00cc0fe800f1ff60174553403381c2196c33190fb1cfe05cc0ee838a801f015c144809d03fa003c0198431154d003e0378057051202740fe8293088a03bc5d3805b005e18e4007832d09ba124c67f80cd0f7101be02b8289013a0fcc1498445002603bc5d3808303fa022403786cd0b0633fc68684971f15027633d83f301ce038432d86630f5a0e241c540898cbe3fec00980570cf60fcc073808301c21ac455381fd00bb017476e8345047a2e340d440838cf606da02ec0b9015e0dca02bc01300d6015c02e801080df0844683405d817202bc05d84c90a8e113408d909080af0e8432f80111faa151c5d8805700ba1fec211405d80221ac440a81ff1f1d015e008854717623f541d086b10cf6015c193881503fe46d412340578cbe196c33d854d068a1f2c30b87fb033a443c1ca8feb19d1009e69c8be88027004c1c88026806b057c1498ba6804f0a2401a8439002609dc00983a1006a10cc00980270402015c1498013174e329c630851b07d6032460e8ce319c9009e33d88bd05e5004e01a8013004e0cb41a0843903c202f43a9902f0021009e013803504de15340198deb0052004c3a99069002100ce32f865b00dd00a62a6826f0cbe196c0728e571fc60d12013c0130cf6039c0138013005207ac0f3865b0cc214940f181dd0a12055c35a86b118c2310460e8e851bfa0a4c0c186ed174e01740254029864e0f72013c327002600d433e865f0cb619ec3308289051a0a4c3a98437117e10cc0df84390092205409f902f1c5605140138525031207b401483df029900a633e86b50cc2392408c80d30349009e0248035087219f461d851505a643fc0c640138026052c05c80b701620dd401a865f0cb6198c358867b0cc20a04219839520ca0a4c17e81eb03c610dc45f85250aa6165c321904f1e0a40340f290fd22a6009c01480950066307463080c902be1814620403396fa2e2c5c280331701004e01a865f0cb6004c059806f81760672009c0350d6a19fc00980e1072a085446584390179004e01a84330026004435885990a2a165a009c67d0026027a02bc6b120de41da01ac057006a19f435a86b10cf619fc1f583f319ca3184198839101de0a2414983a10286329c5d388eb06f2059460e804b01ea39dc185405b8cf618b48878d1280af004428486b50d6203bc1448ca7043e015c0ab83950a8240bc68383d50a0233940258e1702e2307202bc293174e0a34144803500ae02d432f867b0cc223ac073805b0a7a341c217912b02d237a428c8c611a260ce46f5405b8cf60a4c14480ef006a015c32f805b017237a45f18d132206443a02dc67b11d62e9c024805b01ce0dd40178ca70cb6198c35a86b11dfa33941c58e0b02921cc475e806f0096140428d8d0680df19fc7b28083179500d602b80bf00de197c358803501122d0201ac057017e01bc1bf87d90dbe197c7fd823d013a03645e58289194e0c3c31f8641018e03bc01a872d0f250276037867d16c501be060865f00ae02fc7fd823d016a19f40ad8f7f1a260a2465382f517c6101c0b580e51d1241f422d8ddd013a070c6838ba718c201bc3098b6a82d733fc2228f7f1a260bd433e86830d3e1f440b58a7901de175c10f867d0cfe28841498ef5174e139427380cd005e0eca0b5ccff088a0dd407782931a0a2e9c738802f0dce2c3a0adc0570cbe02fc88184b107f9030632f8057017e3fec0608d13096218d206cc2cd01b1030602b80bf01821f4c1bf40c18cbe182c1fe8ffb047a056c16682c917960304641415b8f56197c30583fd01b22f2c5f580c1806a0a4c5d380c117c61114397806081b3197c01d9182817f015c33e867f0c5a344c05f816b05f2320c06c812b06ee0dd40f887d30f561ed40ad8a2704820a241c88293194e2e9c17a8d050e623af438e8bcb059a46020adc59d052e19fc30685fb195228ac23484110482123c16689de82572d9c3068b6a81b318b4689867d01b2056c5af40d982d6320c17c829706ee07c43e987d90fba1eac3da86df0e1604ac6548a33082211a424782cd01b20e441a2412b8eb21eac33f8a2716de09044ec896b0662001c57c40bf80ae18b468980b5197e02fc5b8867d0256056e1e78b60825719fc09585f306ee07c43e987ab0b8a08ec65484110f6a14bc4ed8ca1130104ae726896c817f19f435a86b10cfe02fc2d2860d16d628ac1bb81f10fa61eac3da865519522fac4ef8411047614bc1ca90fd17fe012a05fccbf0cfa2d9c1bb81f10fa61eac095815b017e32dc5a3415b86ee19fc5138ca106ea32fc17d815b194d02fe05e80bf01b22f2a095c97322162d1a05fc2f1017a02fc37d8bea816b197c03d807d016602d462e8567197e33d43188d130bea211202bc29300ae03be1468c8280af0a24077833f06820cb433186b50d6219fc330875306ea329c5d380571a0e140402581231196080c09591570ae64292101cd070c86) (ReplayFast.packedGroup 6 0x3c0098ba71992014c03d80570cf600bc04d80610dce1bbc73886d9001232ac64382e7043e08141ba80e707c20fb40628ce9013e0f6c85a82b51a1e308487885011a1100260078cc900c21ba475e86e7001200c4633804500c60272022cc670fce01140318bb701ae06ac61580ed00ee322c0f485f10c5901de18282a1194607440c940458cfa19ec33f8cb120da0eec4844031801e332403086ef0db21b9c029867d0cf619fc1738031008a02245d98bdb00ee32c48368ef7121101de06b80771ce200240d58c2701da029463583051c660a8463c8c7f03a23112052c67b062e065c1ba8c7307da039a044c2e7001e332433d820506ea039c1f0831b056e0ae4044820d0021022633e867b0cfe0fdc6978be101ae38cc89b404580c21ba475e8236806301843748ebd0dce39c411b867f024606cc33d8bb3043e08141ba80e707da027a017c6b50d6219fc6538d13005e1b9c80a8061179600b48be804a805f0b9c029802f1a1a125c1ed873d071e339462081d51bbe3072017ce710d6a1ac40ef879709663394015804b005a018437786d9005e0dd418b9101197d00be0ef82e70cfa19ec33f80e707ee0f84104831b1ca60adc65f8357044a1ec48438c1c8057003c33e865b0cc61ad4358867b0cfe048c39982ff0366232c07a82dd1de60c1479280e6800b02bc33d867f1456003c0098ba7199201ec01980570cfa1ad4358802b05ce02241f0839107420fe419183b907821d441a48ec71da61f3c0308005005a00c484083650d161d5c3b1837d1daa311c5eb8c55024604dc17f402b801e332464d8c4b008a0294018802b005e32545db8157090a1cd464b86f1092a1eca052c0610dce1bbc5c886d90e4a3244368867b0cfe28ac3a98375070a301c0e3815f04e204ec47581350a561a140788e26808b0f841d0802f00c21bbc37886d90da60c8c05284c0805f19f433f802d005600bc5ee8bb718ce048c022900d05fd02be0078013174e332403d803300ae19f433d867f01120f841c883a107da0ee405782b70162324417483230ea23b1c80a8061005a0272058c67d0cfe0b9c19187511d8e3b4c3e7901500c20014016809f17b62fa41ab837906262f42057c00f19921ad435883250ea23b1c769901500c20014016809d0096027e33f812302da06cc5d590871785027633f8bb722fa2f72044c00f00ae022414a409b8cfe00b4015802f17b601745d9408980ae329c0078013174e332403d803305ce026c18f87511d8e3b4c39a88c702ae022204dc033174e01ec33e867f056e0d5c515823b0d6a1ac404d8ec1194229d41ca873711b60434025409b8cf619fc515867d16d2026c04e902b00321b9c1518e710b46420204ec02d0062340204dc67d0cf62da433f8a2b0b3a2fac15187af15021c041ca8a2906cd02261ba875280fb0434474407b974e004c67f8b2300b7016c02bc01319fe0a1c02b82b70b9a01be0078cd319060ae465f4057850e003c5d3806f00ae36f41c18387001e004c664805319a6320c6728c1d005e0ba40e983af1a2638cc0fb8cf5088a12541d84057850e003c0098ba7199201bc6698c83197e015c22281f717c6344c3a58cf480af01bc1438ba7001e197c6698c8300ae344c18490be806b19f433d867f006a2bd2037c03300262e9c2f58cff1a2601bc1438c8280df18ec1758057088a1124676907318062f2a02bc02f20561bc43698b3e8067003c6694023801e0aec5df8bb305722eea009c011099a004c5d380231a0d004e0198057174e01f4009800f19a6320c6308d1300de0bac24f8353183900ce0198013001e0e0c253800f052a17ac14180250879015e16f8d0c80672e9c02b845b00f6015c0198013001e19ec14a82810112162c6f94089801e334c672802f18c20c740e483e302ae0c8203ec0e30b16128c270407b8026320a037c67b02f242c202ec17d22f9015e0198013001e19ec5d38cd319063394683802f0046111421984cd095a0a5402b827f0bd6318404d805c80471ad435880492106008c026805f8a02012a019c03300222e9c6728d0d099a012402f8d071bc2420a02fc4cd001e334c5d3801319060ba42c58c61058a2f8c28d8cf5183a126c1a9405d801e2e9c6698c8319ca343468980cb005e0ba40eb849f0761016e0078294806700cc2c380108067003c6698ba70026320c0658de119da00cc630805d0dde1b6402d829480bb018402f84451802341a02dc00f19a6339471a81a7197e0adc2e6405782d220ea01ac241140100ce0198b9d007a2e3a009c013009e008a009c16f002500a63ca85950021004e0248ced174e420c683800f19a6032c02984a3009208ec33e865f0cb619fc1438ca705ce00a468985ef17c61f1c3e48c0107fa33d428d81f91a1a127460e82b703aa0d6420b80128053329c0078cd30cba19ec33f82ef183a00a42a9858b18c2057c391810711d500a60078cd3194e032c0ab8395074234e41eb8ce4804719f422a813c80330b9c13a902a802704ac1e78b5e801f0a4c5d3800f0026197c32d82c50652003c00983cd03e641cc244878b004619840148eef059a068416a8033003219fc09383fb058a175435a86b10bd6329c0258c4102aa32fa014c00f00260f340f9907309121e2c33e867f03f2003c0098c0d208e012433d8033006a055c8418d070a9615fc2c58d0d18c2)) (q (ReplayFast.packedGroup 6 0x17fc6c04089808207c43e98759134e0a64085881b0c9e091411f87ab00de0dbc3a183ab0e36277c3b6860f180a064c54440878c7e0f0c320408390360d2c040839f0e3e0f9c08681f481030f1c1f381c5075901ee18883c480df168428285c2808301ec03789a7010201bc020801d0eb21eac4c3829913ba1414654406f803a004404086550082289c26991d501fd0106008806709a6187c02085bf0142021a020c4d9008214f40418eeb011201bc2b6821a81133e4c04684a880df32140374083990a136435f81fd0416083a020c4d90d5201040898bd481031f4c0f8806680f70ab403bc01d121d01be31083d880db1fe40cd80651b8a155c725406ba192086a034c1f10055013e0278e490fe5018e10d86ab009501867cc8b2e800b0014126405f800a08d202ec0050b61016e0028dd080af00143174053800a0992025c0051ba901160028d3a8087001407c4041800a2eba01cc0051ae100d60028de68067039c5ff890f05321c043ee81f112ed00c65658a2d16da27847b78b78805f04343288e8a805b0964015c02d004e00ac008800500023744106866d0a16475c7258e511c2100b671f80268057009c71f8973003a009c67580490a6a248c4b785a516ca243a013c067004e012400e8af7144214d400085f1139a1f4c3e887dd0eb21db43b1870b146e3b1401c8a790d0e06e455f4027804e0e8419d802994f231d446f402787320cec51040238ada067c39f401991120a6411d8242802f08ec0074013803a0e4c0fd400f81d2054a005c4170091002600e8a20800b0014009845d0016344c00980050016003c358864b00d6002433d80170046049200bc0090a4e004c0028017003219fc03581230d6200a42cc402399a618ec67f4019800a1164009c00500261f9400bc0090d6a1ac402f40138016001432f865b002500266838017000a117c0048e510aaa15fc24440178016001432f867b002e006468384650aa20a2c45f82c08033002c00786b10c8e005c002818b030a16542e94017802e002c002865f0cb60064009c013051617ba009c01305c9006622f8004802f002c00786b10c963424666859119f618ec5ad400b800a0a44005800508be006400b8d070022005c01180050016119423180330cfe040c0918027005306cc24840278d6200c42cb4023800a062c01740178a4e002c002800f0d6a19ec33f8017004e0b840198123071a01a401488c3137607f401190551ca64242014c00b000a1ad433f8069051640ec07a80210246232c1c68eb70082003c17085270cb6198c33d810120de1e54729838b00461d4c6f18878804f19ec015801711d6001435a86b10cfe012c02e810318c2058460e4017804e002e00286b50d6200b40bf804b005a0014021800f0d6a00d4170828b01aa04a415b81770316055c00b86b10a02316c6668c17193e002c0148cde80870a440024035800a00b40bf818b002e0124015867d0cf6010c01a89d5082e00643588bed2332004201ac017000a00b40bf86b5008639f40dd83a1072a00ac007804517b62f945eb803505720f8c5f08bf717d1011600b8005005a05fc35a80431cfa06ec1d08395031600ac64180350a02003c666805705722fdc65c4043800a00b40bf818b002e00ac35a81c100860114029850118f9014e35a8005005a05fc00b81c10056259c021867b0cfe09044864045801e2f6c5f282bf1a5d010e33d88f8805b005c01580050d6a19ec33f811f20da014a00bc02b000a003c35a867b0cfe03740c2829102f601b401f801700860b8401981b500460c1415785ff091d00ae002800f0d6a1ac433f802b030a0a44022817b007e0b845e58cd31906012c15f802c808b00140158185008a018402d86b10a4e164420a406188ba001202dc45f1a0d011600786b5000a00ac14880dd03be394c16c8185008a01bc29c8882808b341c0158583002100b6441810d130d00ae35a867f005600b4084804517fe06ec01880fd0a2e0062022c0270089015e0078cdf199a0f8c62d4045805a140400280450316341a022c0050d6a19fc08f8bfe805b001435a86b1008a00b40bf804a805b001435a86b10cfe047c016804a80a700b40194045808a0014029817702fe0c02029c02b000a1ad435880310206012a022c02b000a19fc0c58033207603d401840338d621ad40254031800a003c32d86630146430418e402f82fe2fd2016c0050cfe05fc091402b8022001400786b50d6219fc2cb859501be11940c58147052200fc03c903f05c23bac2478f7f004623b4025402780d60012009c0050cfa41d2004c67b030100160028231000a003c8454005800a00240ba817d07420e540ab8ba700ae004c015800f19922f745e883d7004d00ae0028009031200662808d068013004c03d8049000a00443588194800b003c5d380570012001414a867d0cf619fc11d8c6102ca23ac445864f11bd00160048005001e004c5d38cc900f600cc02b867d0cfe016c00c8bf102460c3417f40198cfa1ad4358867f0c7631840258ca71a26048c39982ff1196407c07a82cf0116307465f8d1102be020467287951a1900260098cff174e01ec024803300ae003c32f865b0d6a1ac433f80090baa10cc2f7843101060a5465380190096048c46581fd041630f401540198cfa19ec33f802d00320dd4073820d07ed002601980050c76) (ReplayFast.packedGroup 6 0x741d186c300ee0edc171805d1bc607ac3018031970e00c203dc00b000100561d1801480ef0e8c0134075803a004a039c05f00e1012629b804880e3157c10d406f8ac2086a036c19b043501a623e821a80cf13c410d406589d6086a02dc6ab04350156346812e800300045b64031800200c2028c00111d501360008b74807f00047f5403d80023f7201dc001152900e60008a00806f00044d6403380022c12017c00116f500b60008aca80570004542402980022692013c00112ed00960008b78802b0cac19e8014803f00044f040158002007400a821b12ee0edc032820d09d613cc7b3806d0aa10056000801d043625dc1db80650742083482984f30aae3d9a009c001145900362ae821a800f3edc10d4001801a005488b8049002614ec12c80690fa61da43ac80fb056e0004003810d005e0d8c1a68657069e141c01e841304961c9c403839e8027003400a80fb002621ba00ac013000e237c0098001000e479c08683a9157d004e0068013072a0092009c395001a00b40138011003e0cdc009400d802200a4000800d005608ec00a8ec114750056014800d005608ec00088890e021f74014837f0d4616ac29a8014801b00a4001800103e21f4c3ac800d15920a641ca807c801b0e4401981f10fa21d6c3e987b50eb200a40018001152e26bc4448299128a08ec0868ceb1172086c27e850115f604447548f471602158c0064033806e20d401989a6806f07c43ee870b0fb21b7c37587d30eda1d6401480010696222414c808100f608ec086810f21de33ac0248535006e141427e80391abe3d546e080d109320f2c228403993b633bc4ee4037805207c43e9875900020a640868039072a220a019c37503e21f643ee86df0e163d546e08d5f1e560bdc053402ba1de00aa014c033000e00dc8548027002200b400089d7005229e457b8fa70d0e3d345b54037800e00cc00083a1005100ce1ca8007000200cc08688de806707c43e980010eb20a640038abe805b001c4b44001800201da012d1170059000600e8033145600dc07d8987002200041588a03007200947e78190807316b40f887d904361b7c6678f54804b007407d898713da370c3ee870b1ffe3caa000c011003a00cc5158037000214e40d7839504b5000600e8a2701f6261c35187d30fb21ed436f821b0d56016c4fb800114063aa47aa9125144900367db880f01f616b41588ea1001a097401282511e82097c015826d060e014408b827d08f20c0c334855f0e920e2c1ca80fc806f001c0044033800e00440018008803316cc84b80ad016e0a9c05540159e920122009c4cd0152004c0678cd88027081c02a9186800f001c03381f10fa61eac0378cad0091001e00980670c9e07c43e987ab002a0d7c3ee870b0fb21b7c3b68759006e001c00c8299072a21a200cc03700ce07c43e987ab0eb21db43ec86df0fba1c2c00980150c9e24b4003c019000d005600980f300ce0e5400a401b891a0b44244401580de16fc00d8015006641e4050403380260d7c03381f10fa61d644938bff0531005601b804d056600ec00d801109aa01bc00980670d36079400a8033054e3e3401c803f00bf11e410d40398d52098c0a5856f05c200e481b84bf012a017a01fc69b006e019c037804d00360044009803b002a0d7c25a8123009207c43ec86eb056e14a42a8803f091e104404284531a7e354c14a838702ba306201fc06f0092019c01f8487052a0a040e74033809211ac16d8095007e026424385290aa2068a00ac037098a0d7c34d8327002a0b2c3d284790066249a00ac4c50d5200d401b832703ca0acc10d8479002a45845e48b970abe310c6f48677074d006e01b804d056600ec009806703e21f4c3b687590d360ef404b8019000a059c362801b01d63e342c28303155101be037839500cd015604b83bd037a133445580a9091a015489485ff02c5001e11d8bdf066a0cc45628007152101be009806703e21f4c3b68759006e01c400c88a7077a0d7c46587b50f560434328826b04362b1c049807508f201bc048407180e2019c0f887d30eb2004c14c893280e33a34009406f85523d3a009c01d00ce07c43e987ab0026094c11d87b5144e00dc2cf8ca9082214bc487404d80e200da009c01d0026243a011c46b1aa9005600a8479229e008c090808f0265004e01b86a90026006c13380570021006e01b806703ca07c43ec86df0fa61eac31c80370d52012c04b83bd0d360acc362806f04762f7c00d8167061e18fc320860b096a376c64e8aa7038206f402680f680df025c1de85c50b92166c20881db19b2006c2478073154e3e3412b824f033206f2009c01d00ce07c43e987ab006e16fc1da8331025201dc5ef823b0026094a02ec3b700b901062ad821a806f00ec00e808300de0104033837503e232843e987d90fba28ac3d587150dea1b7c3858dc11eaa3cac6af81c901a20bdc24c8ca113ee20841c0839b06e23b4c75e86cf006e1874341859d17d6382c2ef403799520a7401b82c281070074142406f935e00744c3806703e21f7438587d90dbe01044ef806f06320fa4068864080df010403381f10fa61db43ee870b134e0d2c04087590532042c1ba87ab00de193c122823f1036277c03d818706de1d0c1ae87d90dbe1ed41df8083010e022431e83bb092a276c2fb86970502277460280db1af6))) (q (q (ReplayFast.packedGroup 5 0x15c03780230006426c0258097009e04b2001c01300d2008c0398003008901ce01d801100ae01a402181f280071214001406f8b563d240348011008600062d78000808b035c0228dd680db3404120810d053d00be7ff802e80d300ec0208065807e0042001c00306d90006790800080c30924000405f8006153202ec0031be9016600191a080af3e5c00040539f2a0002028cf99000101361e88000808f151400040438a7e0002020ce13000100fe35d8000807b1a4c000403b8d1e000201cc00315b900de0018216806b000c4574033800622e2018c00313fd00be0018a02805b000c458402b8006278a013c00310e900960018a4c80471a94000402180020164030401f874a000200dc059000100360008397074a0bb4878800c8033000c1eb4015879a10ec204804080270e5c000400f86960d2451d400584c2237a001c015002100060088015004e0074009800f000216b4001805f028100060018001006a000c000802d0696003c015888919a21d5c0268e550d2e16cc140805f0ace088c02982970042019470d878d031e0f040398d61072a053a001c00f00060acc354801d005a00ac00980fb000a0d2c00086c5003608ec4448cd10eae013472a86970b663b7400c8aa7201a2fcc0c7804315120a5c011401b812e03ec1de816700be3f1c09084cd00da006a007c01d005a009400f801301f60d2c0008c890476003c019401f804a0074016802f003e0a74009834b006200cc02e8232806300940268ea90f6a1f0c8b98032805f000c017402b800600bc03a802d006200ac01f8033003e318c78d8297007a000402f878e806300cc01f802d080a01d2014c2970b6601aa001c011003a004c00180010d7e00c401b875d0db600ec013804709a600a4120836b185200e201dc02700b6015c00180010d7e007c269836906d600e60128ee5009900de0018001006e22240138241008e007a01bc037000600040188027008e00a4120803906c21ebc5e940398dfe1c2c001800104823b44086810f0272030a01bc01d007200ec1a580310022000c35f8001004e016c02b84d3006e09044448bcd0eba009436d8ee506d60132018c075004e00c4008804780b6015a018c069003e011c00080110016104401884d900a20434768875d05360a3c18782c700fe1242034c4110476148c00080358482007a018c4110006045403d401b80be01cc3548031006a006a033c1052241017611d824119d6000200ac3a1002900c6033806900dd0036197800c802b01dc361805d002a01f47258391076e0834040801d07461b0c0418213099a01e40a88030810701f488a408187460b8c013407d802a) (ReplayFast.packedGroup 4 0x2fbc00e8001000e00240038157001600bc6cb90ed1a990036000800700120124003801d002600040ab802121da35146a98011001a006c00b8d408043002c0038d511b26005400e80132072356400bc017062a09e200bc01d002600ac09880388003000400883d300ad0006008801b000209ea007c03f001a09a2003c015004200940118021002200fc00980071246016c0258999062a1e0451d40078042008c00880370a5a004c49181ef1056138c0ab8053002e29e41558001001e29f466b80070d1208b200bc00b00da06b451d8017133100de010801314b900960098a8280470084009802480430d240108015007204c434684e30a5a0472010ce190eae008c2968049002213dc00d8057004241ec3338f491659008e70c87590efe1d7c37e837500b6004401f801b0046141c2718957166a012c4de831500ba0f92011c0111c32104427d8037008e002c01d8011003600fc59a8b2d0046148c18a8aa304761e2201dc7570eb604c4346850e806f004400d803f1c321d5c1ba815704d2010401d866722da004400d8b2f0aca41ec5964023965a107c4de401580360042001c069031200ec001803700b2015c02185830029000e03480110b06162c0018045004601c2022c01100d2010c01d80570799008e0d5848a80070044034858b0076)) (q (ReplayFast.packedGroup 3 0x2e3c488a68013000401940058022001c000801d1116006c00588df119a002427188a711060d2c18a800504820564470823300522392005c035114e0d2c0048027222200b4028800b00d9002615b8060800f23a4000c01d000204340038013005d001e00480110036055c0038375001e04c41ba80191aad0026008801b141d001e00989ec8003004400e8007000200fc031890e80030004003801d13ea001c000801d1306004c10c8009002a2832004c3510062138c03381d900aa0a5c513859b00d5000600e80070002004400d80090a5a283a004c057007a011c00d8d53207235744f68131141d0006009800d00be) (q (ReplayFast.packedGroup 1 0x4400d8eeb1ca220a2002c0110002088402381cc8003007c00e8001000a0024008803f000e107c4458883062a004c449800b047638fc4728833114d) (ReplayFast.packedGroup 0 0x5000200440018065003620e2001c003009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29099 : (runProg 6 (evenMask 217) (s29099,get4 s29099 0) p29099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s29099 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4096 u14 14) u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z794,Z5350,Z794,Z794⟩,⟨(R u65 Z1692 65),Z6172,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2766 u118 118)⟩,⟨⟨(R Z268 u14 14),Z4782,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z952 84),Z5506,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1951 102),Z6392,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),(R Z4939 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R Z5649 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6684 u52 52) u116 116),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3385⟩,⟨⟨Z587,Z5203,Z587,Z587⟩,⟨(R u92 Z1370 92),Z5958,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2486,(R (R Z7621 u52 52) u116 116),Z2486,Z2486⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4309 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5407 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1750 102),Z6230,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2854⟩,⟨⟨(R u7 Z309 7),(R Z4821 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,(R Z5557 u93 93),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6436,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z488 u106 106),(R Z4964 u14 14),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1206,(R Z5796 u48 48),Z1206,Z1206⟩,⟨(R u99 Z2232 99),Z6848,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3470⟩,⟨⟨(R Z646 u93 93),(R Z5231 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z6012,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u57 Z2515 57),(R (R Z7789 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4596 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,(R Z5435 u45 45),Z882,Z882⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z6286 u52 52) u116 116),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z335 7),(R (R Z4848 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5578 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2055 u48 48),(R (R Z6488 u52 52) u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u126 Z3305 126)⟩,⟨⟨Z522,(R Z4988 u14 14),Z522,Z522⟩,⟨(R u84 Z1227 84),(R Z5829 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2275,(R (R Z7051 u52 52) u116 116),Z2275,Z2275⟩,Z3522⟩,⟨⟨(R Z704 u110 110),(R Z5288 u45 45),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,Z2570,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4737 u14 14) u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,(R Z5482 u45 45),Z908,Z908⟩,⟨Z1857,(R (R Z6342 u52 52) u116 116),Z1857,Z1857⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4897 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u118 118),(R Z5630 u45 45),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2081,Z6588,Z2081,Z2081⟩,Z3337⟩,⟨⟨Z553,(R (R Z5037 u14 14) u48 48),Z553,Z553⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5854,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z7309,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R Z5312 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z6122,Z1606,Z1606⟩,(R u99 Z2651 99),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4119 u14 14) u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z798,(R (R Z5362 u63 63) u127 127),Z798,Z798⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6184,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,Z2771⟩,⟨⟨(R u102 Z286 102),Z4795,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5513 u45 45) u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6400,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,(R Z4947 u14 14),Z440,Z440⟩,⟨(R u71 Z1174 71),Z5678,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6698,Z2189,Z2189⟩,Z3413⟩,⟨⟨(R u92 Z591 92),(R Z5208 u93 93),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 Z1377 92),Z5968,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2497,(R (R Z7658 u52 52) u116 116),Z2497,Z2497⟩,Z3656⟩⟩,⟨⟨⟨Z35,(R (R Z4365 u63 63) u127 127),Z35,Z35⟩,⟨(R u65 Z840 65),Z5415,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z6240,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2863⟩,⟨⟨(R u71 Z318 71),Z4829,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1056,(R (R Z5563 u45 45) u93 93),Z1056,Z1056⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z6444 u52 52) u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R Z492 u106 106),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1210,Z5802,Z1210,Z1210⟩,⟨(R u42 Z2244 42),(R (R Z6861 u52 52) u116 116),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3489⟩,⟨⟨Z679,Z5238,Z679,Z679⟩,⟨Z1461,(R (R Z6024 u52 52) u116 116),Z1461,Z1461⟩,⟨(R u57 Z2525 57),Z7795,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z886 u20 20),Z5440,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1831,Z6296,Z1831,Z1831⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R u7 Z339 7),Z4873,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1103,Z1103⟩,⟨Z2061,Z6514,Z2061,Z2061⟩,Z3318⟩,⟨⟨Z535,(R Z5000 u14 14),Z535,Z535⟩,⟨(R u57 Z1239 57),(R Z5835 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,Z7140,Z2287,Z2287⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z5293 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1558,Z6084,Z1558,Z1558⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3833⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4747 u14 14),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z917,(R Z5490 u48 48),Z917,Z917⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,(R u121 Z2956 121)⟩,⟨⟨Z387,(R (R Z4902 u63 63) u127 127),Z387,Z387⟩,⟨(R u7 Z1137 7),(R Z5634 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z6598,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3352⟩,⟨⟨Z564,(R (R (R Z5046 u14 14) u63 63) u127 127),Z564,Z564⟩,⟨(R u92 Z1315 92),Z5860,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2428,Z7456,Z2428,Z2428⟩,Z3579⟩,⟨⟨(R u71 Z749 71),Z5324,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6134,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2657,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z803,(R (R Z5390 u45 45) u48 48),Z803,Z803⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,Z2829⟩,⟨⟨Z290,Z4811,Z290,Z290⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5517 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6414,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z4952 u14 14) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1191,(R (R (R Z5692 u48 48) u63 63) u127 127),Z1191,Z1191⟩,⟨(R u99 Z2217 99),Z6708,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3428⟩,⟨⟨(R Z620 u14 14),Z5216,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5976,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2501 u110 110),Z7708,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4415 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R Z5422 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),Z6252,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2874⟩,⟨⟨(R u71 Z324 71),Z4833,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1073 u93 93),(R (R Z5568 u48 48) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6452,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3200 126)⟩,⟨⟨Z503,(R (R Z4977 u14 14) u93 93),Z503,Z503⟩,⟨(R u84 Z1219 84),(R (R Z5813 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2251,Z6918,Z2251,Z2251⟩,Z3500⟩,⟨⟨Z686,(R (R Z5257 u63 63) u127 127),Z686,Z686⟩,⟨(R (R Z1472 u30 30) u61 61),Z6044,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩⟩,⟨⟨⟨Z87,Z4687,Z87,Z87⟩,⟨(R u84 Z894 84),(R (R Z5453 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1842 u35 35) u52 52),Z6308,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z343 7),(R Z4884 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1110,(R (R Z5597 u63 63) u127 127),Z1110,Z1110⟩,⟨(R u102 Z2069 102),Z6524,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3322⟩,⟨⟨(R Z543 u67 67),(R Z5023 u14 14),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u57 Z1248 57),(R (R (R Z5846 u48 48) u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2292 u106 106),(R (R Z7150 u52 52) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3547⟩,⟨⟨(R u7 Z720 7),Z5299,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u63 63),Z6102,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2611 u118 118),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4769,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z5494,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),Z6360,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u1 Z401 1),(R Z4925 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1145 7),Z5638,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z6656,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨(R u92 Z575 92),(R Z5051 u14 14),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1328 92),(R (R Z5865 u63 63) u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2438,(R (R Z7510 u52 52) u116 116),Z2438,Z2438⟩,Z3594⟩,⟨⟨Z775,(R (R Z5333 u48 48) u93 93),Z775,Z775⟩,⟨Z1646,Z6150,Z1646,Z1646⟩,Z2719,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,(R Z5398 u48 48),Z809,Z809⟩,⟨(R u42 Z1732 42),Z6220,(R u42 Z1732 42),(R u42 Z1732 42)⟩,Z2838⟩,⟨⟨Z294,(R Z4817 u93 93),Z294,Z294⟩,⟨Z1025,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6428,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z477,(R (R Z4959 u14 14) u48 48),Z477,Z477⟩,⟨Z1202,(R (R Z5706 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u99 Z2223 99),(R (R Z6746 u52 52) u116 116),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3445⟩,⟨⟨Z626,(R (R Z5221 u63 63) u127 127),Z626,Z626⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5994,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2506 u110 110),Z7775,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z5428 u93 93),Z859,Z859⟩,⟨(R u99 Z1808 99),Z6272,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2878⟩,⟨⟨(R u71 Z331 71),(R (R Z4837 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R Z5572 u93 93),Z1077,Z1077⟩,⟨Z2049,Z6478,Z2049,Z2049⟩,(R u126 Z3301 126)⟩,⟨⟨Z516,(R (R Z4984 u14 14) u48 48),Z516,Z516⟩,⟨Z1223,(R (R Z5821 u45 45) u48 48),Z1223,Z1223⟩,⟨(R u42 Z2258 42),(R (R Z6980 u52 52) u116 116),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3506⟩,⟨⟨(R Z700 u110 110),Z5282,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1544 126),Z6052,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2550 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4716,Z141,Z141⟩,⟨(R u84 Z903 84),Z5478,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1848 99),Z6332,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z363 71),Z4889,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z5622,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2073,Z6572,Z2073,Z2073⟩,Z3326⟩,⟨⟨Z547,(R (R Z5032 u14 14) u45 45),Z547,Z547⟩,⟨(R u121 Z1276 121),(R Z5850 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R (R Z7270 u52 52) u116 116),Z2336,Z2336⟩,Z3564⟩,⟨⟨(R u71 Z733 71),Z5303,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6112,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2631,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4777 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5498 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1905 102),Z6378,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z421 65),(R Z4935 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5643,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2138 42),Z6672,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3376⟩,⟨⟨(R u92 Z582 92),Z5193,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1358,(R (R Z5871 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2451 u127 127),(R (R Z7562 u52 52) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3611⟩,⟨⟨Z785,Z5343,Z785,Z785⟩,⟨Z1656,(R (R Z6162 u52 52) u116 116),Z1656,Z1656⟩,(R (R Z2741 u54 54) u61 61),(R Z4060 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4115 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,(R (R Z5351 u63 63) u127 127),Z795,Z795⟩,⟨(R u65 Z1694 65),Z6176,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2767 u118 118)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4783 u63 63) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z969 u67 67),(R (R Z5507 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1954 102),(R (R Z6394 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),(R Z4940 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u42 Z2151 42),Z6688,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3386⟩,⟨⟨(R u92 Z588 92),Z5205,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u92 Z1372 92),Z5960,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2487,(R (R Z7628 u52 52) u116 116),Z2487,Z2487⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4311 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z5408,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1751 102),Z6232,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2855⟩,⟨⟨(R u7 Z313 7),(R Z4822 u93 93),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1049,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6438,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z489 u106 106),(R (R (R Z4965 u14 14) u63 63) u127 127),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R Z1207 u20 20),(R Z5799 u48 48),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 Z2233 99),Z6852,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3471⟩,⟨⟨(R Z649 u93 93),(R Z5232 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z6016,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u57 Z2516 57),Z7790,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4633 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z5436 u48 48),Z883,Z883⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z6288 u52 52) u116 116),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,Z2914⟩,⟨⟨(R u7 Z336 7),(R Z4869 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),Z6492,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 Z3306 126)⟩,⟨⟨Z523,(R Z4989 u14 14),Z523,Z523⟩,⟨Z1228,(R (R (R Z5831 u45 45) u63 63) u127 127),Z1228,Z1228⟩,⟨Z2277,(R (R Z7080 u52 52) u116 116),Z2277,Z2277⟩,Z3524⟩,⟨⟨Z705,(R Z5289 u45 45),Z705,Z705⟩,⟨Z1554,Z6066,Z1554,Z1554⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3827⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4739 u14 14),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z909,(R (R (R Z5487 u45 45) u63 63) u127 127),Z909,Z909⟩,⟨Z1859,(R (R Z6344 u52 52) u116 116),Z1859,Z1859⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z369 71),Z4898,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1129,Z1129⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6592,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3339⟩,⟨⟨Z555,(R (R Z5040 u14 14) u48 48),Z555,Z555⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5856 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R (R Z7393 u52 52) u116 116),Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u71 Z745 71),Z5314,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,Z6124,Z1614,Z1614⟩,Z2652,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4120 u14 14) u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,(R Z5383 u48 48),Z799,Z799⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6188,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2825⟩,⟨⟨Z287,(R (R Z4798 u63 63) u127 127),Z287,Z287⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5514 u48 48) u93 93),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6402,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u42 Z450 42),(R Z4948 u14 14),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1175 71),(R (R Z5679 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6700,Z2196,Z2196⟩,Z3422⟩,⟨⟨(R u92 Z592 92),Z5213,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1393,Z5970,Z1393,Z1393⟩,⟨Z2498,(R (R Z7683 u52 52) u116 116),Z2498,Z2498⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4368 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z5416 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1793 99),Z6242,(R u99 Z1793 99),(R u99 Z1793 99)⟩,Z2864⟩,⟨⟨(R u71 Z320 71),(R Z4830 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R (R (R (R Z5565 u45 45) u63 63) u93 93) u127 127),Z1062,Z1062⟩,⟨(R u71 Z2018 71),Z6446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z493,(R (R Z4973 u14 14) u93 93),Z493,Z493⟩,⟨(R u84 Z1213 84),Z5804,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u42 Z2245 42),(R (R Z6876 u52 52) u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3491⟩,⟨⟨Z680,Z5242,Z680,Z680⟩,⟨(R (R Z1469 u30 30) u61 61),Z6034,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z7796 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4648 u45 45) u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z5441,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z6298,Z1833,Z1833⟩,(R Z2928 u118 118)⟩,⟨⟨(R u7 Z340 7),Z4874,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1104,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1104,Z1104⟩,⟨Z2062,Z6516,Z2062,Z2062⟩,Z3319⟩,⟨⟨Z538,(R (R (R Z5001 u14 14) u63 63) u127 127),Z538,Z538⟩,⟨(R u57 Z1242 57),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2289 u106 106),Z7141,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3534⟩,⟨⟨(R u7 Z714 7),(R Z5295 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1559,(R (R Z6094 u52 52) u116 116),Z1559,Z1559⟩,Z2596,Z3835⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4748 u14 14),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z932,(R Z5491 u48 48),Z932,Z932⟩,⟨(R (R Z1893 u38 38) u45 45),Z6354,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4903 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5635 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),Z6600,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3353⟩,⟨⟨(R Z570 u28 28),(R Z5047 u14 14),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u92 Z1316 92),(R (R Z5861 u63 63) u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2429,(R (R Z7459 u52 52) u116 116),Z2429,Z2429⟩,Z3589⟩,⟨⟨(R u71 Z751 71),Z5325,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u92 Z1637 92),Z6136,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u99 Z2658 99),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4239,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R Z5394 u45 45),Z804,Z804⟩,⟨(R u42 Z1714 42),Z6212,(R u42 Z1714 42),(R u42 Z1714 42)⟩,Z2831⟩,⟨⟨(R u102 Z291 102),(R (R Z4812 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5518 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1977,Z6416,Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨Z467,(R Z4953 u14 14),Z467,Z467⟩,⟨Z1196,(R (R Z5697 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2219,(R (R Z6710 u52 52) u116 116),Z2219,Z2219⟩,Z3437⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5217,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u92 Z1426 92),Z5980,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2502 u110 110),(R (R Z7710 u52 52) u116 116),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5423 u45 45) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),Z6258,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u71 Z325 71),Z4834,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1074 u93 93),(R (R Z5569 u48 48) u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2023 71),Z6460,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126)⟩,⟨⟨Z512,(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),Z512,Z512⟩,⟨(R u84 Z1220 84),Z5814,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2252,Z6921,Z2252,Z2252⟩,Z3501⟩,⟨⟨Z689,(R Z5278 u48 48),Z689,Z689⟩,⟨(R u126 Z1539 126),Z6046,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2544 121),Z7814,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5474 u48 48),Z897,Z897⟩,⟨(R Z1844 u52 52),Z6316,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z344 7),(R Z4886 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1113,(R Z5618 u48 48),Z1113,Z1113⟩,⟨(R u102 Z2070 102),(R (R Z6526 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3323⟩,⟨⟨(R Z544 u67 67),(R Z5024 u14 14),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u57 Z1254 57),(R Z5847 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2294 u106 106),(R (R Z7168 u52 52) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3548⟩,⟨⟨(R u7 Z722 7),Z5300,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u63 63),Z6104,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2612 u116 116) u118 118),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4770 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),Z5495,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1900 102),Z6366,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z402 1),(R Z4928 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5640,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z6664,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨Z577,(R (R (R Z5053 u14 14) u63 63) u127 127),Z577,Z577⟩,⟨Z1339,(R (R Z5867 u63 63) u127 127),Z1339,Z1339⟩,⟨Z2440,Z7513,Z2440,Z2440⟩,Z3596⟩,⟨⟨(R Z779 u14 14),(R Z5335 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u92 Z1649 92),Z6152,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2732,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4249 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z810,(R Z5400 u48 48),Z810,Z810⟩,⟨(R u102 Z1739 102),Z6224,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2848⟩,⟨⟨(R u7 Z304 7),(R (R Z4818 u45 45) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1027,(R Z5553 u93 93),Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z6430,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨Z478,(R Z4960 u14 14),Z478,Z478⟩,⟨(R Z1203 u20 20),(R (R Z5707 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 Z2224 99),(R (R Z6762 u52 52) u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3446⟩,⟨⟨Z629,(R Z5226 u93 93),Z629,Z629⟩,⟨(R u92 Z1432 92),Z5996,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2507,Z7783,Z2507,Z2507⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4467 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R (R Z5430 u63 63) u93 93) u127 127),Z864,Z864⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6276,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2888⟩,⟨⟨(R u71 Z332 71),Z4840,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5573 u93 93),Z1079,Z1079⟩,⟨(R (R Z2052 u38 38) u48 48),Z6480,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u126 Z3302 126)⟩,⟨⟨Z518,(R Z4985 u14 14),Z518,Z518⟩,⟨Z1224,(R (R (R (R Z5822 u45 45) u48 48) u63 63) u127 127),Z1224,Z1224⟩,⟨Z2262,Z6983,Z2262,Z2262⟩,Z3517⟩,⟨⟨(R Z701 u110 110),Z5283,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1545 126),Z6054,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2551 121),Z3809⟩⟩,⟨⟨⟨Z159,(R (R Z4731 u63 63) u127 127),Z159,Z159⟩,⟨(R u84 Z904 84),Z5479,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1849 99),Z6334,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z364 71),Z4891,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1125 u118 118),Z5623,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2074,Z6580,Z2074,Z2074⟩,Z3327⟩,⟨⟨Z548,(R (R Z5034 u14 14) u45 45),Z548,Z548⟩,⟨(R u121 Z1277 121),(R (R (R Z5851 u48 48) u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u110 110),(R (R Z7285 u52 52) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3566⟩,⟨⟨(R u71 Z736 71),(R (R Z5306 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6114,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2634 u35 35) u52 52),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),Z5500,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,Z6380,Z1911,Z1911⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4936 u14 14) u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6674,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3378⟩,⟨⟨Z583,Z5196,Z583,Z583⟩,⟨(R Z1363 u28 28),(R (R Z5872 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2452 u127 127),(R (R Z7576 u52 52) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3613⟩,⟨⟨Z787,(R Z5345 u48 48),Z787,Z787⟩,⟨Z1659,(R (R Z6164 u52 52) u116 116),Z1659,Z1659⟩,(R (R Z2744 u54 54) u61 61),(R Z4061 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4116 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,(R Z5355 u45 45),Z796,Z796⟩,⟨(R u65 Z1695 65),Z6180,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2769 u118 118)⟩,⟨⟨(R Z270 u38 38),(R Z4785 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z997 84),(R (R Z5508 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1957 102),(R (R Z6396 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4945 u14 14) u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6692,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3388⟩,⟨⟨(R u92 Z589 92),Z5206,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 Z1373 92),Z5962,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2488,(R (R Z7641 u52 52) u116 116),Z2488,Z2488⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4357,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R (R Z5411 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z6236,Z1754,Z1754⟩,Z2857⟩,⟨⟨(R u7 Z316 7),(R Z4823 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1050,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1050,Z1050⟩,⟨(R u71 Z2012 71),Z6440,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u92 Z3116 92)⟩,⟨⟨(R Z490 u106 106),(R (R Z4970 u14 14) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1208 u20 20),(R Z5800 u48 48),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2238,(R (R Z6854 u52 52) u116 116),Z2238,Z2238⟩,Z3472⟩,⟨⟨(R Z650 u93 93),(R Z5233 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z6020,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u57 Z2518 57),(R (R Z7792 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4636 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,Z5437,Z884,Z884⟩,⟨Z1818,Z6292,Z1818,Z1818⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨(R u7 Z337 7),Z4870,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5581 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2058 102),Z6500,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R Z3315 u127 127)⟩,⟨⟨Z526,(R (R (R Z4990 u14 14) u63 63) u127 127),Z526,Z526⟩,⟨Z1232,(R Z5832 u45 45),Z1232,Z1232⟩,⟨Z2285,(R (R Z7126 u52 52) u116 116),Z2285,Z2285⟩,Z3528⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,Z6068,Z1555,Z1555⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3829⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4745 u14 14),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z910,(R Z5488 u48 48),Z910,Z910⟩,⟨Z1862,Z6348,Z1862,Z1862⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4900 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),(R Z5632 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6594 u52 52) u116 116),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3341⟩,⟨⟨Z557,(R (R (R (R Z5041 u14 14) u48 48) u63 63) u127 127),Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5857,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z7435,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3574⟩,⟨⟨(R u71 Z746 71),Z5318,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6126,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u99 Z2655 99),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z5387,Z800,Z800⟩,⟨(R u65 Z1703 65),Z6192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2826⟩,⟨⟨(R u102 Z288 102),Z4800,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5515 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6404,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u42 Z456 42),(R Z4950 u14 14),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1177,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1177,Z1177⟩,⟨(R Z2210 u35 35),(R (R Z6702 u52 52) u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3425⟩,⟨⟨Z594,(R Z5214 u45 45),Z594,Z594⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5972,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2499,Z7701,Z2499,Z2499⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4392 u45 45) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R Z5417 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1794 99),Z6244,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u71 Z321 71),(R Z4831 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u93 93),(R (R Z5566 u48 48) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),Z6448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z497,(R (R Z4975 u14 14) u93 93),Z497,Z497⟩,⟨(R u84 Z1215 84),(R (R Z5806 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u42 Z2246 42),(R (R Z6879 u52 52) u116 116),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3495⟩,⟨⟨Z681,Z5245,Z681,Z681⟩,⟨(R (R Z1470 u30 30) u61 61),Z6036,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z7808,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4660 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R Z5442 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z6300,Z1836,Z1836⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨(R u7 Z341 7),(R (R Z4875 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,Z5589,Z1105,Z1105⟩,⟨(R u102 Z2067 102),Z6518,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3320⟩,⟨⟨(R Z540 u67 67),(R (R Z5021 u14 14) u45 45),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u57 Z1244 57),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2290 u106 106),(R (R Z7143 u52 52) u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R Z5296 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,(R (R Z6096 u52 52) u116 116),Z1564,Z1564⟩,(R (R Z2607 u116 116) u118 118),Z3841⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4749 u14 14),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z935,(R Z5492 u48 48),Z935,Z935⟩,⟨(R (R Z1895 u38 38) u45 45),Z6356,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z392 1),(R Z4921 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5636 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355⟩,⟨⟨Z573,(R Z5048 u14 14),Z573,Z573⟩,⟨(R u92 Z1317 92),(R (R Z5862 u63 63) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2431,Z7460,Z2431,Z2431⟩,Z3591⟩,⟨⟨Z754,(R (R Z5326 u63 63) u127 127),Z754,Z754⟩,⟨(R u92 Z1638 92),Z6138,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u99 Z2659 99),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z805,(R (R (R Z5396 u45 45) u63 63) u127 127),Z805,Z805⟩,⟨(R u42 Z1720 42),Z6216,(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2832⟩,⟨⟨(R u102 Z292 102),(R Z4813 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5519 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6418,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z469,(R Z4954 u14 14),Z469,Z469⟩,⟨Z1197,(R (R Z5701 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u99 Z2220 99),(R (R Z6712 u52 52) u116 116),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3441⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z5219,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5984,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2503 u110 110),(R (R Z7728 u52 52) u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4417 u63 63) u93 93) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5424 u48 48) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1802 99),Z6260,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z326 71),Z4835,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1075 u93 93),(R (R Z5570 u48 48) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2030,Z6472,Z2030,Z2030⟩,(R u126 Z3206 126)⟩,⟨⟨Z514,(R Z4982 u14 14),Z514,Z514⟩,⟨(R u84 Z1221 84),(R (R Z5815 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u42 Z2256 42),Z6950,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3503⟩,⟨⟨Z690,Z5279,Z690,Z690⟩,⟨(R u126 Z1541 126),Z6048,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R (R Z7838 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z5475,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1845 99),Z6318,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z361 71),(R Z4887 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,Z5619,Z1114,Z1114⟩,⟨(R u102 Z2071 102),(R (R Z6528 u52 52) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3324⟩,⟨⟨(R Z545 u67 67),(R Z5026 u14 14),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1270 121),(R Z5848 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,(R (R Z7200 u52 52) u116 116),Z2332,Z2332⟩,Z3550⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),Z6108,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2613,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4771,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),Z5496,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1902 102),Z6368,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4930 u14 14) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u106 106),(R (R Z6666 u52 52) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3373⟩,⟨⟨(R u92 Z578 92),(R (R (R Z5055 u14 14) u63 63) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1341,(R (R Z5868 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2448 u127 127),Z7535,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3609⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5337 u93 93),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u92 Z1651 92),Z6154,(R u92 Z1651 92),(R u92 Z1651 92)⟩,Z2735,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4307,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5401 u48 48),Z811,Z811⟩,⟨Z1741,(R (R Z6226 u52 52) u116 116),Z1741,Z1741⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z305 7),(R (R Z4819 u48 48) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z5554 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6432,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z483,(R Z4961 u14 14),Z483,Z483⟩,⟨(R Z1204 u20 20),(R Z5793 u45 45),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u99 Z2226 99),(R (R Z6791 u52 52) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3447⟩,⟨⟨Z632,(R (R Z5227 u45 45) u93 93),Z632,Z632⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5998,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u57 Z2509 57),(R (R Z7785 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4509 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z871,Z5431,Z871,Z871⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6280,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4842 u48 48),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1082,(R Z5574 u93 93),Z1082,Z1082⟩,⟨(R Z2053 u38 38),Z6484,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3303 126)⟩,⟨⟨Z519,(R Z4986 u14 14),Z519,Z519⟩,⟨(R u84 Z1225 84),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2273,(R (R Z7007 u52 52) u116 116),Z2273,Z2273⟩,Z3519⟩,⟨⟨(R Z702 u110 110),(R (R Z5284 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1546 126),Z6056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2556,Z3821⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4732 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z905 84),(R (R Z5480 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1851 99),Z6336,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z365 71),Z4892,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u118 118),(R (R Z5624 u63 63) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2075,Z6584,Z2075,Z2075⟩,Z3333⟩,⟨⟨Z550,(R (R (R (R Z5035 u14 14) u45 45) u63 63) u127 127),Z550,Z550⟩,⟨(R Z1282 u93 93),(R (R (R Z5852 u48 48) u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2344 u110 110),(R (R Z7288 u52 52) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R (R Z5309 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1604 u127 127),Z6118,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2635 u52 52),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4779,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5502 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1914,Z6386,Z1914,Z1914⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z424 65),(R Z4937 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5647,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6680,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3382⟩,⟨⟨(R u92 Z584 92),Z5199,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1364 u28 28),Z5954,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2453 u127 127),Z7601,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3614⟩,⟨⟨Z788,Z5346,Z788,Z788⟩,⟨(R u1 Z1666 1),Z6166,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2758,(R Z4063 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4117 u14 14) u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z797,(R Z5356 u48 48),Z797,Z797⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6182,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R Z2770 u118 118)⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4790,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5509 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u102 Z1963 102),Z6398,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,(R Z4946 u14 14),Z436,Z436⟩,⟨(R u71 Z1172 71),Z5674,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z6694 u52 52) u116 116),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3390⟩,⟨⟨Z590,(R (R Z5207 u63 63) u127 127),Z590,Z590⟩,⟨(R u92 Z1375 92),Z5964,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2489,Z7656,Z2489,Z2489⟩,Z3620⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4363,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z828 1),(R (R Z5414 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1757 102),Z6238,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2858⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1053,(R (R Z5562 u45 45) u93 93),Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R (R Z6442 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3118 u116 116)⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4971 u14 14) u45 45) u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1209 84),(R (R (R Z5801 u48 48) u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6855,Z2242,Z2242⟩,Z3488⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u92 Z1443 92),(R (R Z6022 u52 52) u116 116),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u57 Z2524 57),Z7793,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4643 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z5438,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1829,Z6294,Z1829,Z1829⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u7 Z338 7),Z4872,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5583 u63 63) u93 93) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),Z6512,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3317⟩,⟨⟨Z529,(R (R Z4994 u14 14) u45 45),Z529,Z529⟩,⟨Z1235,(R (R (R Z5834 u45 45) u63 63) u127 127),Z1235,Z1235⟩,⟨Z2286,Z7137,Z2286,Z2286⟩,Z3530⟩,⟨⟨(R u7 Z710 7),(R Z5292 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,Z6080,Z1556,Z1556⟩,(R (R Z2585 u54 54) u58 58),Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4746 u14 14),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z915,(R Z5489 u48 48),Z915,Z915⟩,⟨(R Z1870 u116 116),Z6350,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨Z386,Z4901,Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5633 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6596 u52 52) u116 116),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3351⟩,⟨⟨Z561,(R Z5045 u14 14),Z561,Z561⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5859 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2427 u45 45) u63 63),Z7453,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3575⟩,⟨⟨(R u71 Z748 71),(R Z5320 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6128,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u99 Z2656 99),(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z802,(R (R Z5389 u63 63) u127 127),Z802,Z802⟩,⟨(R u65 Z1704 65),Z6198,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2828⟩,⟨⟨(R u102 Z289 102),Z4804,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1008 84),(R Z5516 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6408,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u42 Z460 42),(R (R (R Z4951 u14 14) u63 63) u127 127),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1182,(R Z5691 u48 48),Z1182,Z1182⟩,⟨(R Z2213 u35 35),Z6706,(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3427⟩,⟨⟨Z599,(R Z5215 u48 48),Z599,Z599⟩,⟨(R u92 Z1423 92),Z5974,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2500,(R (R Z7703 u52 52) u116 116),Z2500,Z2500⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4396 u48 48) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5418 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1796 99),Z6248,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z322 71),Z4832,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R (R Z5567 u48 48) u93 93),Z1072,Z1072⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6450,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3199 126)⟩,⟨⟨Z500,(R (R Z4976 u14 14) u93 93),Z500,Z500⟩,⟨Z1217,(R (R Z5810 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2250,(R (R Z6899 u52 52) u116 116),Z2250,Z2250⟩,Z3498⟩,⟨⟨Z683,(R (R Z5246 u63 63) u127 127),Z683,Z683⟩,⟨(R (R Z1471 u30 30) u61 61),Z6040,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R (R Z7810 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5447 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u35 35) u52 52),Z6304,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4882 u45 45) u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R Z5591 u48 48),Z1108,Z1108⟩,⟨(R u102 Z2068 102),Z6520,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3321⟩,⟨⟨(R Z541 u67 67),(R (R Z5022 u14 14) u48 48),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u57 Z1245 57),(R (R (R Z5842 u48 48) u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2291 u106 106),Z7144,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,Z6100,Z1565,Z1565⟩,(R (R Z2608 u116 116) u118 118),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4750 u14 14) u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z5493 u48 48) u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u45 45),Z6358,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u1 Z398 1),(R Z4922 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5637 u48 48) u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6628,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨Z574,(R (R (R Z5050 u14 14) u63 63) u127 127),Z574,Z574⟩,⟨(R u92 Z1326 92),Z5863,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2434,(R (R Z7484 u52 52) u116 116),Z2434,Z2434⟩,Z3593⟩,⟨⟨Z758,(R Z5327 u93 93),Z758,Z758⟩,⟨(R u92 Z1644 92),Z6148,(R u92 Z1644 92),(R u92 Z1644 92)⟩,(R Z2661 u116 116),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z807,(R Z5397 u48 48),Z807,Z807⟩,⟨(R u42 Z1726 42),Z6218,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2837⟩,⟨⟨(R u102 Z293 102),(R Z4814 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1023,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6426,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z472,(R Z4957 u14 14),Z472,Z472⟩,⟨Z1198,(R (R Z5704 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2222,Z6739,Z2222,Z2222⟩,Z3443⟩,⟨⟨(R Z625 u45 45),Z5220,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5988,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2504 u110 110),(R (R Z7774 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5425 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1805 99),Z6264,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z330 71),Z4836,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R (R (R Z5571 u48 48) u63 63) u93 93) u127 127),Z1076,Z1076⟩,⟨Z2036,Z6476,Z2036,Z2036⟩,(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩,⟨⟨Z515,(R (R Z4983 u14 14) u45 45),Z515,Z515⟩,⟨Z1222,(R (R Z5819 u45 45) u48 48),Z1222,Z1222⟩,⟨(R u42 Z2257 42),Z6973,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3505⟩,⟨⟨Z692,Z5280,Z692,Z692⟩,⟨(R u126 Z1542 126),Z6050,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R (R Z7844 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4715,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z5476,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1846 99),Z6328,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4888 u48 48) u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1116,Z5620,Z1116,Z1116⟩,⟨(R u102 Z2072 102),Z6532,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3325⟩,⟨⟨Z546,(R (R (R Z5028 u14 14) u63 63) u127 127),Z546,Z546⟩,⟨(R u121 Z1271 121),(R (R (R Z5849 u48 48) u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R (R Z7263 u52 52) u116 116),Z2334,Z2334⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R Z5302 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6110,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2626,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,Z5497,Z943,Z943⟩,⟨(R u102 Z1903 102),Z6370,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),(R Z4934 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z6668 u52 52) u116 116),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,Z3375⟩,⟨⟨(R u92 Z580 92),(R (R (R Z5056 u14 14) u63 63) u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1355,(R (R Z5870 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2450 u127 127),(R (R Z7537 u52 52) u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3610⟩,⟨⟨(R Z783 u48 48),(R (R (R Z5339 u63 63) u93 93) u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1652,Z6160,Z1652,Z1652⟩,(R (R Z2740 u54 54) u61 61),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4308,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5402 u48 48) u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),(R (R Z6228 u52 52) u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2852⟩,⟨⟨(R u7 Z308 7),(R Z4820 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1044,(R Z5556 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6434,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z487,(R Z4963 u14 14),Z487,Z487⟩,⟨(R Z1205 u20 20),(R (R (R Z5795 u45 45) u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u99 Z2230 99),(R (R Z6837 u52 52) u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3469⟩,⟨⟨Z638,(R Z5230 u93 93),Z638,Z638⟩,⟨(R u92 (R u84 Z1435 84) 92),Z6008,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u57 Z2512 57),Z7787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4511 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,Z5434,Z873,Z873⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6284,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z334,Z4847,Z334,Z334⟩,⟨Z1088,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z6486 u52 52) u116 116),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u126 Z3304 126)⟩,⟨⟨Z520,(R Z4987 u14 14),Z520,Z520⟩,⟨(R u84 Z1226 84),(R Z5828 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2274,(R (R Z7032 u52 52) u116 116),Z2274,Z2274⟩,Z3521⟩,⟨⟨(R Z703 u110 110),(R (R Z5285 u45 45) u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1547 u93 93),Z6058,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2560,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4734 u14 14),Z163,Z163⟩,⟨(R u84 Z906 84),(R (R Z5481 u45 45) u48 48),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1853 99),Z6340,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4893 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u118 118),(R (R Z5625 u45 45) u48 48),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2076,Z6586,Z2076,Z2076⟩,Z3335⟩,⟨⟨Z551,(R (R Z5036 u14 14) u48 48),Z551,Z551⟩,⟨Z1288,Z5853,Z1288,Z1288⟩,⟨(R Z2345 u110 110),Z7308,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3569⟩,⟨⟨(R u71 Z740 71),(R (R Z5311 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6120,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2637 u35 35) u52 52),Z3866⟩⟩,⟨⟨⟨Z247,Z4780,Z247,Z247⟩,⟨(R u84 Z950 84),(R (R Z5505 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,Z6390,Z1923,Z1923⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z4938 u14 14) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5648,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6682 u52 52) u116 116),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3384⟩,⟨⟨(R u92 Z586 92),(R Z5201 u48 48),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R Z1365 u28 28),Z5956,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2485,(R (R Z7603 u52 52) u116 116),Z2485,Z2485⟩,Z3615⟩,⟨⟨Z791,Z5349,Z791,Z791⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6168,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2761,(R (R Z4068 u14 14) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29099 ok29099)
