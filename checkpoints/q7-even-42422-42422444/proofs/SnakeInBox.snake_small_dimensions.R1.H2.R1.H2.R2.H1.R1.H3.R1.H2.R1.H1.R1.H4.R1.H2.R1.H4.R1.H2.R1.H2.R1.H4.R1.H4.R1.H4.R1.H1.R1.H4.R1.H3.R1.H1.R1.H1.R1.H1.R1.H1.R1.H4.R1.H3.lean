import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26020 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1026940568519524376) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 31339772698647) (lf 954873077803057210) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160269340878) (lf 134701180715044) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359063) (lf 96768163774502) (lf 3359063) (lf 3359063))) (node (node (lf 14161240211) (lf 8265123215508996046876) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 1053947873438023744) (lf 565315) (lf 565315)) (node (lf 15638257893) (lf 81372987719700) (lf 15638257893) (lf 15638257893)) (lf 1053928084040663068)) (node (node (lf 1297089473536032792) (lf 7822239241346715402292) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8634004080183119200394) (lf 116556689178708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056518695862450) (lf 855765302456598548) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112159515082828)) (node (node (lf 1053937981860438154) (lf 1026920777309962294) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295916693) (lf 128651317084266) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 114359141859348) (lf 3277079) (lf 3277079)) (lf 1026915279751708696))) (node (node (node (lf 2483200005) (lf 128651317035032) (lf 2483200005) (lf 2483200005)) (node (lf 1107989974220062870) (lf 1008926169741606970) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789603) (lf 1103492970789290026) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 855780697632653354) (lf 3391851) (lf 3391851))) (node (node (lf 954848892909928580) (lf 1116978477951549468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111747289283) (lf 981894678385999944) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224444023324234498250) (lf 1071939183813967894) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 954862086377865268)) (node (node (lf 10773132750418740527108) (lf 864790092018352180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912724033677) (lf 1035945570495938646) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 882790198755754010) (lf 16712130791) (lf 16712130791)) (lf 1008926172627337306)) (node (node (lf 8707709976289488486564) (lf 864791192469504054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101255893) (lf 16846028936) (lf 15101255893) (lf 15101255893)) (node (lf 3227943) (lf 8560036930209727168534) (lf 3227943) (lf 3227943)) (lf 900819985864507416))) (node (node (node (lf 13490004101) (lf 7896026204447548293148) (lf 13490004101) (lf 13490004101)) (node (lf 1414164371814629418) (lf 136347898544186) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307766132933) (lf 16846028856) (lf 130307766132933) (lf 130307766132933)) (node (lf 3219847) (lf 882809992380973118) (lf 3219847) (lf 3219847))) (node (node (lf 3825410071) (lf 7896125292435443646508) (lf 3825410071) (lf 3825410071)) (node (lf 8412670172896167501956) (lf 954875278705459276) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1648386740300103782) (lf 909820592344612906) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 100064887177270)) (node (node (lf 125906229436549) (lf 8043744285419708792884) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040845519) (lf 1035947768579670106) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 104463000387640) (lf 2056413) (lf 2056413)) (lf 125353386295396)) (node (node (lf 12953460911) (lf 963870383332311094) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 137998641856532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359031) (lf 936859783234404374) (lf 3359031) (lf 3359031)) (lf 981890277923356696))) (node (node (node (lf 1433735) (lf 8412616103305648078876) (lf 1433735) (lf 1433735)) (node (lf 1432179870104240182) (lf 8265123235300205346880) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 9076870068535266394278) (lf 1103512766159634536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9060614168) (lf 127557308317752) (lf 9060614168) (lf 9060614168))) (node (node (lf 86322065875085) (lf 1008900882987483180) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 981901274516242516) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 114362363740228) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963880280480464968)) (node (node (lf 15637733513) (lf 1035926877858742324) (lf 15637733513) (lf 15637733513)) (node (lf 14430150867) (lf 1117015861346893920) (lf 14430150867) (lf 14430150867)) (node (lf 991345) (lf 8191029990041315360788) (lf 991345) (lf 991345)) (lf 136348771008632)) (node (node (lf 1387139475112869924) (lf 1053942375879884854) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 1044919782925074458) (lf 3350935) (lf 3350935)) (lf 954875276826345496)))) (node (node (node (node (lf 1335429) (lf 119855223881752) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407855654) (lf 109959619084346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321425) (lf 138000521805862) (lf 15101321425) (lf 15101321425)) (node (lf 3490139) (lf 114360349818918) (lf 3490139) (lf 3490139))) (node (node (lf 46731190542357) (lf 1008892085954936860) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161584323) (lf 105561572900928) (lf 14161584323) (lf 14161584323)) (node (lf 16712016101) (lf 114359142514708) (lf 16712016101) (lf 16712016101)) (lf 819749699509993516)) (node (node (lf 11208532131) (lf 8486322028001467220020) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 981902374027870294) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 1044916486806503444) (lf 2007221) (lf 2007221)) (lf 1008922874092453972)) (node (node (lf 164929764409380) (lf 1116992771199549494) (lf 164929764409380) (lf 164929764409380)) (node (lf 14295802005) (lf 137998642511892) (lf 14295802005) (lf 14295802005)) (node (lf 3162395) (lf 8560145015501272629268) (lf 3162395) (lf 3162395)) (lf 1116987273641295896))) (node (node (node (lf 11074084997) (lf 7895981168451274506268) (lf 11074084997) (lf 11074084997)) (node (lf 66524279136309) (lf 123152819290170) (lf 66524279136309) (lf 66524279136309)) (node (lf 15772442819) (lf 1130534359763107882) (lf 15772442819) (lf 15772442819)) (node (lf 3342703) (lf 114360618254378) (lf 3342703) (lf 3342703))) (node (node (lf 954862087519248516) (lf 8486322023603420708908) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125907840344261) (lf 1026930673720262728) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444022773874507946) (lf 114359545167898) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1116991672695062580)) (node (node (lf 12148056227) (lf 900818889037381684) (lf 12148056227) (lf 12148056227)) (node (lf 130305886822541) (lf 117656200806486) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 91268860805158) (lf 16577781943) (lf 16577781943)) (lf 1026943869403299936)) (node (node (lf 8707709976289488437388) (lf 7822338321638029361206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950551) (lf 137998642544660) (lf 16711950551) (lf 16711950551)) (node (lf 3195179) (lf 96767090032662) (lf 3195179) (lf 3195179)) (lf 1053942375476805656))) (node (node (node (lf 1400971) (lf 819740902544556060) (lf 1400971) (lf 1400971)) (node (lf 12953559221) (lf 8043681241621995257920) (lf 12953559221) (lf 12953559221)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 94567328481304) (lf 122059750768734) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 50031738724379) (lf 8265096202707324796972) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 1026932873683042380) (lf 1646665) (lf 1646665)) (node (lf 131407344877742) (lf 111062486679626) (lf 131407344877742) (lf 131407344877742)) (lf 100064887291958)) (node (node (lf 161635054706722) (lf 8265123228703135580212) (lf 161635054706722) (lf 161635054706722)) (node (lf 123709085573321) (lf 1117012562409291866) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941725) (lf 122055186694200) (lf 1941725) (lf 1941725)) (lf 1117019160754192486)) (node (node (lf 3691421747) (lf 981884781841825846) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 138002669142036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277113) (lf 8560027925209495666714) (lf 3277113) (lf 3277113)) (lf 1053947873035026456))) (node (node (node (lf 1204243) (lf 8412634117704157593628) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 981890280339488832) (lf 12886466742) (lf 12886466742)) (node (lf 1108016365720846502) (lf 84671791693850) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9060728856) (lf 7453367415764194721854) (lf 9060728856) (lf 9060728856))) (node (node (lf 846763051944411276) (lf 1026915281496997932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1486246157188948034) (lf 1008922873220038740) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2007251) (lf 1071967771116290122) (lf 2007251) (lf 2007251)) (lf 1026930675532202056)) (node (node (lf 15637815433) (lf 9150639001836842729524) (lf 15637815433) (lf 15637815433)) (node (lf 14698602707) (lf 1035953267077333092) (lf 14698602707) (lf 14698602707)) (node (lf 925761) (lf 8191048004439824875540) (lf 925761) (lf 925761)) (lf 864776894657298456)) (node (node (lf 103915996995749) (lf 100064014762038) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332690034775) (lf 1130496975293464602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 7010510435711887654948) (lf 3293511) (lf 3293511)) (lf 981901273039798296)))) (node (node (node (node (lf 1597575) (lf 1035953265466703896) (lf 1597575) (lf 1597575)) (node (lf 105015642742935) (lf 963886874261880890) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 8191210143922015158310) (lf 3375461) (lf 3375461))) (node (node (lf 99516339626131) (lf 1026906485403975708) (lf 99516339626131) (lf 99516339626131)) (node (lf 1017928978064244931) (lf 918844283602698312) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1925227) (lf 765694409152217110) (lf 1925227) (lf 1925227)) (lf 963864887586111532)) (node (node (lf 11476983971) (lf 954862082686664756) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 1008923971792142422) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 882787999732498454) (lf 8121147479) (lf 8121147479)) (lf 1117009265149542484)) (node (node (lf 97318390292621) (lf 7896071254737473241142) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376054867) (lf 137999850471462) (lf 6376054867) (lf 6376054867)) (node (lf 3440925) (lf 8781695095570539806740) (lf 3440925) (lf 3440925)) (lf 963869282075574296))) (node (node (node (lf 13221601413) (lf 7896017197248293535772) (lf 13221601413) (lf 13221601413)) (node (lf 35737953542169) (lf 1053968763756265530) (lf 35737953542169) (lf 35737953542169)) (node (lf 57731139264581) (lf 16846028976) (lf 57731139264581) (lf 57731139264581)) (node (lf 3506547) (lf 8781505956480817807402) (lf 3506547) (lf 3506547))) (node (node (lf 1252047979033059346) (lf 1053936877918699564) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 117111747289221) (lf 1035937872975020104) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 999889286357303332) (lf 15906676941) (lf 15906676941)) (lf 864791193341919286)) (node (node (lf 12148121765) (lf 8486421107193269551156) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898132620) (lf 1008926170815397978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147497) (lf 93467884060714) (lf 8121147497) (lf 8121147497)) (lf 123154362925152)) (node (node (lf 16040468655) (lf 8043735279319965663286) (lf 16040468655) (lf 16040468655)) (node (lf 16711852233) (lf 16845766796) (lf 16711852233) (lf 16711852233)) (node (lf 3457325) (lf 114359276077078) (lf 3457325) (lf 3457325)) (lf 105557411708952))) (node (node (node (lf 112711552966797) (lf 981870486714007580) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058205) (lf 7822338327135587500096) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 1130534361105285182) (lf 7449944167) (lf 7449944167)) (node (lf 105562444922904) (lf 1044939574134423608) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 120407060603027) (lf 963864885774172204) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638012101) (lf 1053954471447314508) (lf 15638012101) (lf 15638012101)) (node (lf 1076488969238724782) (lf 13959757880) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 119856096297018)) (node (node (lf 15503581351) (lf 9150593965840568942644) (lf 15503581351) (lf 15503581351)) (node (lf 123159329751244) (lf 9150612004428334268512) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523735135) (lf 909831587729326142) (lf 8523735135) (lf 8523735135)) (lf 1117021359777448042)) (node (node (lf 12282405043) (lf 1008906380545622070) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956382669815962) (lf 138000521674774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440955) (lf 792727003240677402) (lf 3440955) (lf 3440955)) (lf 918844280247222296))) (node (node (node (lf 10134659219) (lf 8486457122796149047324) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 1008911878103760960) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 9396355128) (lf 57731273498697) (lf 57731273498697)) (node (lf 819740903416971292) (lf 1044949475510779966) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 8117414155484147122316) (lf 1035922480751755308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410282221763) (lf 1026937271729553492) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 1071984263790706792) (lf 2023635) (lf 2023635)) (lf 1117002667811340360)) (node (node (lf 127555161342088) (lf 1116991672091082804) (lf 127555161342088) (lf 127555161342088)) (node (lf 14698569875) (lf 125352782200932) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 7453232284685629177876) (lf 3219847) (lf 3219847)) (lf 1053928081825431576)) (node (node (lf 1098981675319574676) (lf 963875879145439290) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1576329145255452758) (lf 1103492969715548186) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3391821) (lf 114360215601188) (lf 3391821) (lf 3391821)) (lf 1117009263874179096)))) (node (node (node (node (lf 1335443) (lf 125352782102552) (lf 1335443) (lf 1335443)) (node (lf 855784546461073558) (lf 1117009263874179130) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6913024067) (lf 1130534359494672422) (lf 6913024067) (lf 6913024067)) (node (lf 3506533) (lf 8560199068592405823526) (lf 3506533) (lf 3506533))) (node (node (lf 117108525670533) (lf 1053928082228723740) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042054213) (lf 8265105225299742343240) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 909809597228335126) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116987274916986924)) (node (node (lf 15235113123) (lf 7896071253637961613364) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1026938370301657174) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 747682209934393370) (lf 8523800631) (lf 8523800631)) (lf 1008923973604081750)) (node (node (lf 103915728511117) (lf 8486367065097252634678) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134423) (lf 16845439032) (lf 14430134423) (lf 14430134423)) (node (lf 3227941) (lf 738672806019235862) (lf 3227941) (lf 3227941)) (lf 1116991671687872536))) (node (node (node (lf 7231862348606289805445) (lf 9150395794262824747036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11511056563710617616408) (lf 1117021358502264890) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1603336999258325028) (lf 138001460478008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408249) (lf 999913477894815786) (lf 3408249) (lf 3408249))) (node (node (lf 963870385950048390) (lf 7822320301741961707564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7822338331541218279556) (lf 1053952272424058952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856929895) (lf 114360350474278) (lf 62129856929895) (lf 62129856929895)) (lf 1008906381149601846)) (node (node (lf 15369412773) (lf 8486457135990288580660) (lf 15369412773) (lf 15369412773)) (node (lf 14966989007) (lf 8634103167064992415834) (lf 14966989007) (lf 14966989007)) (node (lf 136905708437736) (lf 114360618942506) (lf 136905708437736) (lf 136905708437736)) (lf 123154363039840)) (node (node (lf 12819226791) (lf 954863185017077814) (lf 12819226791) (lf 12819226791)) (node (lf 136353804878024) (lf 1130488178797658132) (lf 136353804878024) (lf 136353804878024)) (node (lf 3424565) (lf 7231979443291280621590) (lf 3424565) (lf 3424565)) (lf 8456192024))) (node (node (node (lf 918828892453707914) (lf 7822284264148849655836) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35738356244535) (lf 8043744292016778559552) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798886) (lf 138003609157726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 117657073008664) (lf 114362765885496) (lf 117657073008664) (lf 117657073008664))) (node (node (lf 119857170497674) (lf 8486511174787770613804) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027399305) (lf 8043744303011894837332) (lf 14027399305) (lf 14027399305)) (node (lf 974899) (lf 909831587460890686) (lf 974899) (lf 974899)) (lf 1053947875249963072)) (node (node (lf 11208532105) (lf 1026919678603984948) (lf 11208532105) (lf 11208532105)) (node (lf 5839167571) (lf 1053965465624068192) (lf 5839167571) (lf 5839167571)) (node (lf 1040505) (lf 122059750473822) (lf 1040505) (lf 1040505)) (lf 136348770959472)) (node (node (lf 12282388627) (lf 1026920779055136822) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 1103492969447112726) (lf 14832853149) (lf 14832853149)) (node (lf 3211583) (lf 8560054946807259938842) (lf 3211583) (lf 3211583)) (lf 1053952271081603096))) (node (node (node (lf 10403111059) (lf 8043744272225569259548) (lf 10403111059) (lf 10403111059)) (node (lf 12953567420) (lf 1026926276613275712) (lf 12953567420) (lf 12953567420)) (node (lf 66528037642341) (lf 122055187038302) (lf 66528037642341) (lf 66528037642341)) (node (lf 963856091493089308) (lf 8560289160376162697290) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 6509797401) (lf 1116987273641852972) (lf 6509797401) (lf 6509797401)) (node (lf 129206509461699) (lf 1035944470984310868) (lf 129206509461699) (lf 129206509461699)) (node (lf 2056371) (lf 747678911399510036) (lf 2056371) (lf 2056371)) (lf 954875280517398604)) (node (node (lf 1342130966025822242) (lf 954863182198292534) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1531270608053633044) (lf 1117019159479058534) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178773) (lf 882802293920530452) (lf 3178773) (lf 3178773)) (lf 819749693805658136)) (node (node (lf 1499191) (lf 1053947873035026490) (lf 1499191) (lf 1499191)) (node (lf 122610245099727) (lf 1130531060154433562) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424597) (lf 8191237164420267802660) (lf 3424597) (lf 3424597)) (lf 117655261069336))))) (node (node (node (node (node (lf 1106053) (lf 1035947767908483096) (lf 1106053) (lf 1106053)) (node (lf 65424767508519) (lf 1008916274136809530) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610177982670) (lf 1130507971080994852) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408215) (lf 909823892892762150) (lf 3408215) (lf 3408215))) (node (node (lf 7748434236364146507923) (lf 8412697168098940895260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 9150639008433912496192) (lf 5033730115) (lf 5033730115)) (node (lf 136904835915977) (lf 855765302188163092) (lf 136904835915977) (lf 136904835915977)) (lf 85771236016156)) (node (node (lf 2617548835) (lf 7896026217641687826484) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478226456714) (lf 1117009264277127252) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040053) (lf 909808497985142804) (lf 2040053) (lf 2040053)) (lf 1117004867103031372)) (node (node (lf 1053936882281627786) (lf 1035927976698921014) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117112149942421) (lf 1117021358905032810) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 1044916484390191124) (lf 3293463) (lf 3293463)) (lf 1035922479140667416))) (node (node (node (lf 4630814725) (lf 136347495825432) (lf 4630814725) (lf 4630814725)) (node (lf 9076653868811560468630) (lf 1035947767908483130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 1130514568553513002) (lf 15772475619) (lf 15772475619)) (node (lf 3441003) (lf 909823893161197610) (lf 3441003) (lf 3441003))) (node (node (lf 954862087519248530) (lf 810742498443296812) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 125907840311491) (lf 1008916275210747976) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224444023324234498218) (lf 765696608175472666) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 963869285364187188)) (node (node (lf 10773348923200854310916) (lf 864790092957876276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510062301325) (lf 1053959968065929302) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130775) (lf 909811796520026138) (lf 16712130775) (lf 16712130775)) (lf 119856096477274)) (node (node (lf 8707655931444491223180) (lf 900819988549009462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150857) (lf 138003608567902) (lf 14430150857) (lf 14430150857)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711)) (lf 963870381587218456))) (node (node (node (lf 109960357789828) (lf 8043600157037493141532) (lf 109960357789828) (lf 109960357789828)) (node (lf 1414164371814629402) (lf 7527172407557188288576) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474179749) (lf 134705744511032) (lf 128108474179749) (lf 128108474179749)) (node (lf 3416479) (lf 909834888680128580) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 8486421102795223040044) (lf 3825410069) (lf 3825410069)) (node (lf 6912925769) (lf 8412679180088710447180) (lf 6912925769) (lf 6912925769)) (node (lf 131407411994831) (lf 114360618909738) (lf 131407411994831) (lf 131407411994831)) (lf 1116992772206690358)) (node (node (lf 8412526040113556504708) (lf 8265105214304626065460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1071978771065200842) (lf 1035947769519194202) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056381) (lf 107761535320120) (lf 2056381) (lf 2056381)) (lf 125353654730852)) (node (node (lf 12953460909) (lf 963870384271835190) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 1130507970007253012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 1044949472826425366) (lf 3408183) (lf 3408183)) (lf 1008911876090232856))) (node (node (node (lf 1695879) (lf 8486403079600620503068) (lf 1695879) (lf 1695879)) (node (lf 1432213955031851062) (lf 8486484164185122619456) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1071984270166999206) (lf 1130534363923857512) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 9329049624) (lf 1044957166320730168) (lf 9329049624) (lf 9329049624))) (node (node (lf 103914386186389) (lf 8634103141776224976940) (lf 103914386186389) (lf 103914386186389)) (node (lf 58829979623499) (lf 981901275455766612) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 114362766393418) (lf 2023669) (lf 2023669)) (lf 963880280748900424)) (node (node (lf 11879620745) (lf 9150620987438333214772) (lf 11879620745) (lf 11879620745)) (node (lf 14698586323) (lf 8634112179761805312100) (lf 14698586323) (lf 14698586323)) (node (lf 991329) (lf 8559964871516177481748) (lf 991329) (lf 991329)) (lf 774704900767711256)) (node (node (lf 1387139475112869908) (lf 9150639002936354357302) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 7453340374375221149722) (lf 3547567) (lf 3547567)) (lf 1026932871938015256)))) (node (node (node (node (lf 1597573) (lf 1026943867054456856) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855638) (lf 954875276826345530) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305041) (lf 137999849816102) (lf 15101305041) (lf 15101305041)) (node (lf 3277151) (lf 999890383050047526) (lf 3277151) (lf 3277151))) (node (node (lf 46732801155093) (lf 1008892086894460956) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 1116998269160849472) (lf 15235326147) (lf 15235326147)) (node (lf 15638241481) (lf 999880490264281108) (lf 15638241481) (lf 15638241481)) (lf 864785695783780396)) (node (node (lf 11476967587) (lf 8633895980591412068404) (lf 11476967587) (lf 11476967587)) (node (lf 182524098199620) (lf 9150566962934502342742) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023543) (lf 1071938084570775572) (lf 2023543) (lf 2023543)) (lf 1026937272601968724)) (node (node (lf 164929764409380) (lf 7379562420672666271798) (lf 164929764409380) (lf 164929764409380)) (node (lf 121510330671253) (lf 137998776729622) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195163) (lf 936856484565254164) (lf 3195163) (lf 3195163)) (lf 94566456066072))) (node (node (node (lf 13221568645) (lf 8486276978811053899804) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558553) (lf 123153758814266) (lf 35737953558553) (lf 35737953558553)) (node (lf 15772442787) (lf 16845766712) (lf 15772442787) (lf 15772442787)) (node (lf 3482023) (lf 999892582073303082) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 8633895976193365557292) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726117) (lf 1044919785072951322) (lf 15906726117) (lf 15906726117)) (lf 1116991672963498036)) (node (node (lf 15369281699) (lf 9150485879449511854132) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898132676) (lf 1117010363788755030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577650871) (lf 882796795825520678) (lf 16577650871) (lf 16577650871)) (lf 1026943869671735392)) (node (node (lf 11879702699) (lf 8486421108292781178934) (lf 11879702699) (lf 11879702699)) (node (lf 16711868617) (lf 137999045197850) (lf 16711868617) (lf 16711868617)) (node (lf 3244331) (lf 855766396733685782) (lf 3244331) (lf 3244331)) (lf 100063074762776))) (node (node (node (lf 1663115) (lf 864776894657544220) (lf 1663115) (lf 1663115)) (node (lf 12953559213) (lf 8412616123096857378880) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 138002669486142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 98965375057944) (lf 909831583300042808) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 1270046982634954770) (lf 954857686519414828) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 7047028805) (lf 1035940071998275660) (lf 7047028805) (lf 7047028805)) (node (lf 1076488969238724782) (lf 104462731952184) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 105562444922938)) (node (node (lf 1324114369164140578) (lf 981883682330198068) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 123709085556937) (lf 119855224062042) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 127552744915000) (lf 1941693) (lf 1941693)) (lf 126452897923174)) (node (node (lf 3959857203) (lf 981884782781349942) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309881) (lf 6272640667264605274138) (lf 3309881) (lf 3309881)) (lf 105560632983576))) (node (node (node (lf 1543675923) (lf 918820093407363100) (lf 1543675923) (lf 1543675923)) (node (lf 12886466734) (lf 8412724209487914467392) (lf 12886466734) (lf 12886466734)) (node (lf 1908841) (lf 90169349832740) (lf 1908841) (lf 1908841)) (node (lf 9329164312) (lf 936856487383826494) (lf 9329164312) (lf 9329164312))) (node (node (lf 990878240020267148) (lf 8634112148975479734316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113813212455107) (lf 8486529211176512684116) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 122059750441054) (lf 2007219) (lf 2007219)) (lf 1035937874786959432)) (node (node (lf 96768164659336) (lf 1053941277307781172) (lf 96768164659336) (lf 96768164659336)) (node (lf 14430134467) (lf 1053967664647323748) (lf 14430134467) (lf 14430134467)) (node (lf 794689) (lf 8781343814799604269076) (lf 794689) (lf 794689)) (lf 981870486713761816)) (node (node (lf 99517816152213) (lf 1116992771602710582) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 138000521707546) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342663) (lf 7453232293481722200100) (lf 3342663) (lf 3342663)) (lf 1026937269984591896)))) (node (node (node (node (lf 1204363) (lf 1053967664244621336) (lf 1204363) (lf 1204363)) (node (lf 135802505322663) (lf 981901273039798330) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 138002669289510) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 8560145025396877279270) (lf 3391845) (lf 3391845))) (node (node (lf 117108525670547) (lf 8634112140179386712092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 954873079682203720) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 82472499347478) (lf 61030076604459) (lf 61030076604459)) (lf 981879286095626284)) (node (node (lf 12013854883) (lf 1053941275965210676) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 9150593984532266614870) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 909809597496770582) (lf 8121147447) (lf 8121147447)) (lf 116557293273172)) (node (node (lf 103915460059301) (lf 8043645207327418089526) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376054807) (lf 138000118906922) (lf 6376054807) (lf 6376054807)) (node (lf 3211553) (lf 6272586621870053474326) (lf 3211553) (lf 3211553)) (lf 1026919677798285336))) (node (node (node (lf 11074183301) (lf 8412526031313100505116) (lf 11074183301) (lf 11074183301)) (node (lf 66524816023605) (lf 126451354222650) (lf 66524816023605) (lf 66524816023605)) (node (lf 57731139018789) (lf 138003608895582) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539315) (lf 7453367404769078444074) (lf 3539315) (lf 3539315))) (node (node (lf 118209782145171) (lf 94565516656684) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 9150620998433449492552) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 765703205245239334) (lf 15906676909) (lf 15906676909)) (lf 900819990092513334)) (node (node (lf 11611185285) (lf 918833287546896436) (lf 11611185285) (lf 11611185285)) (node (lf 8707854107422429315212) (lf 9150593986731289870426) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121032761) (lf 855777397084504106) (lf 8121032761) (lf 8121032761)) (lf 123154631360608)) (node (node (lf 11745452199) (lf 8486457137089800208438) (lf 11745452199) (lf 11745452199)) (node (lf 16711950537) (lf 138001461116990) (lf 16711950537) (lf 16711950537)) (node (lf 3522861) (lf 999881586957025302) (lf 3522861) (lf 3522861)) (lf 116553870163992))) (node (node (node (lf 774704907278172292) (lf 1053928081825677340) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992669) (lf 8412634137495366893632) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 138002669584458) (lf 61029942616103) (lf 61029942616103)) (node (lf 109960223064088) (lf 999906875724562488) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 85772310036618) (lf 963864886713696300) (lf 85772310036618) (lf 85772310036618)) (node (lf 13490495625) (lf 1117004865827897420) (lf 13490495625) (lf 13490495625)) (node (lf 7584211049) (lf 122054918258744) (lf 7584211049) (lf 7584211049)) (lf 123154631229498)) (node (node (lf 15503646887) (lf 1008905281033994292) (lf 15503646887) (lf 15503646887)) (node (lf 123159329751240) (lf 1026943868799320160) (lf 123159329751240) (lf 123159329751240)) (node (lf 8523735103) (lf 114362363772996) (lf 8523735103) (lf 8523735103)) (lf 128651921178730)) (node (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 15101305051) (lf 134700241190934) (lf 15101305051) (lf 15101305051)) (node (lf 3473723) (lf 765696602806763546) (lf 3473723) (lf 3473723)) (lf 954873077803057176))) (node (node (node (lf 10403094675) (lf 954848890426392604) (lf 10403094675) (lf 10403094675)) (node (lf 4362592313) (lf 8486529200181396406336) (lf 4362592313) (lf 4362592313)) (node (lf 66528037642343) (lf 104463000993854) (lf 66528037642343) (lf 66528037642343)) (node (lf 85771235573788) (lf 8781695118660283990078) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 990895282651824268) (lf 1053936878321745964) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 129206375243971) (lf 8634112170965712289876) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023603) (lf 675621317361451028) (lf 2023603) (lf 2023603)) (lf 1117002668079775816)) (node (node (lf 127555161325704) (lf 864791188308705334) (lf 127555161325704) (lf 127555161325704)) (node (lf 8043744303020015894674) (lf 1117018060370149476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3318163) (lf 765693304271880212) (lf 3318163) (lf 3318163)) (lf 85769423388696)) (node (node (lf 1098977826827436180) (lf 981890277923356730) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195735) (lf 1130514567479771162) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457357) (lf 1044925280483213348) (lf 3457357) (lf 3457357)) (lf 116556688949272)))) (node (node (node (node (lf 1597587) (lf 126451354222616) (lf 1597587) (lf 1597587)) (node (lf 1107989974220161190) (lf 116556688949306) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504023779) (lf 138000521838634) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 999913477626380326) (lf 3539301) (lf 3539301))) (node (node (lf 117110136348821) (lf 1053928083168247836) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042086981) (lf 963880278936961096) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407546245347) (lf 114359276732438) (lf 131407546245347) (lf 131407546245347)) (lf 94567329153068)) (node (node (lf 8338730055520019054755) (lf 8043645206227906461748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1026938371241181270) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 765696608443908122) (lf 7986798679) (lf 7986798679)) (lf 117656804786262)) (node (node (lf 130304007577741) (lf 8633941017687197483062) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038103) (lf 138001461084222) (lf 14967038103) (lf 14967038103)) (node (lf 3309861) (lf 7010501420816051503126) (lf 3309861) (lf 3309861)) (lf 98964502642712))) (node (node (node (lf 1122439) (lf 810733703289798684) (lf 1122439) (lf 1122439)) (node (lf 11511308769138242404376) (lf 128651317035066) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1603338648727093284) (lf 138001863180344) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3449251) (lf 8560289142783976652842) (lf 3449251) (lf 3449251))) (node (node (lf 117659959222406) (lf 900814490990870572) (lf 117659959222406) (lf 117659959222406)) (node (lf 8412634141899923931268) (lf 1117002666804641864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574827) (lf 999890385868931110) (lf 69826572574827) (lf 69826572574827)) (lf 1008906381418037302)) (node (node (lf 15369281669) (lf 954862084565925940) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 1026940569324912730) (lf 16040730831) (lf 16040730831)) (node (lf 2056427) (lf 11812307000) (lf 2056427) (lf 2056427)) (lf 123154631475296)) (node (node (lf 16040452263) (lf 8043744286519220420662) (lf 16040452263) (lf 16040452263)) (node (lf 136354475983048) (lf 1130494775867523092) (lf 136354475983048) (lf 136354475983048)) (node (lf 3473717) (lf 8191210135125922136086) (lf 3473717) (lf 3473717)) (lf 900825483422728216))) (node (node (node (lf 7527046286980775231620) (lf 8412580074508629049372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 69823350956091) (lf 8486466149786613104704) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143526567) (lf 134705745363048) (lf 131407143526567) (lf 131407143526567)) (node (lf 119856096296984) (lf 999910174259494968) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 1286173) (lf 8634085127377715462188) (lf 1286173) (lf 1286173)) (node (lf 128107132035209) (lf 963886876006727764) (lf 128107132035209) (lf 128107132035209)) (node (lf 811091) (lf 114361961087038) (lf 811091) (lf 811091)) (lf 1116998270033264704)) (node (node (lf 15637733541) (lf 9150611980239078457396) (lf 15637733541) (lf 15637733541)) (node (lf 6107603027) (lf 1053965466563592288) (lf 6107603027) (lf 6107603027)) (node (lf 1040497) (lf 1044957168736731230) (lf 1040497) (lf 1040497)) (lf 9060728944)) (node (node (lf 819754100241744018) (lf 8634112154473037873206) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 8781415875692177211418) (lf 3244351) (lf 3244351)) (lf 109958679560216))) (node (node (node (lf 12013723795) (lf 8412679153700431380508) (lf 12013723795) (lf 12013723795)) (node (lf 106115624304816) (lf 8634112159970596012096) (lf 106115624304816) (lf 106115624304816)) (node (lf 62129454227529) (lf 675621317093015572) (lf 62129454227529) (lf 62129454227529)) (node (lf 981870490002604060) (lf 8781650089261079969866) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 532505) (lf 94566456623148) (lf 532505) (lf 532505)) (node (lf 129207314800843) (lf 1053958868554301524) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 765693309909024788) (lf 1859795) (lf 1859795)) (lf 963882479772155980)) (node (node (lf 1342130966965346338) (lf 963870381587251254) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1531270608053633044) (lf 126452293828710) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195157) (lf 855765297222058004) (lf 3195157) (lf 3195157)) (lf 954857684640038936)) (node (node (lf 31339772796967) (lf 1116998268757737530) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008928926708973774) (lf 1130534358689366042) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473749) (lf 7453250308979743342630) (lf 3473749) (lf 3473749)) (lf 1117010363385823256))))) (node (node (node (node (node (lf 1138821) (lf 119854284357656) (lf 1138821) (lf 1138821)) (node (lf 65424767508503) (lf 109958679560250) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843297) (lf 1130514568150859812) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 855775192826708006) (lf 3391835) (lf 3391835))) (node (node (lf 1220629) (lf 8486484144393913319452) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 1053947874377547840) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 882786899952435220) (lf 16712016103) (lf 16712016103)) (lf 1116978478823964700)) (node (node (lf 2885984291) (lf 8043600170231632674868) (lf 2885984291) (lf 2885984291)) (node (lf 8634058123378647646346) (lf 8265123247394833252438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007269) (lf 114359142547476) (lf 2007269) (lf 2007269)) (lf 963886877818667092)) (node (node (lf 1053937981793255562) (lf 1053942375476838454) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832804037) (lf 136347898544240) (lf 14832804037) (lf 14832804037)) (node (lf 3326231) (lf 1071938082557067284) (lf 3326231) (lf 3326231)) (lf 1053936877918584856))) (node (node (node (lf 9463472261) (lf 8456634392) (lf 9463472261) (lf 9463472261)) (node (lf 35737953558581) (lf 119854284357690) (lf 35737953558581) (lf 35737953558581)) (node (lf 15504007363) (lf 138002669322282) (lf 15504007363) (lf 15504007363)) (node (lf 3457387) (lf 1071953479746830378) (lf 3457387) (lf 3457387))) (node (node (lf 954862087049461892) (lf 9150395803058917769260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125908377182403) (lf 1008916276150272072) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444023324234301610) (lf 84671522603034) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1008905281637974068)) (node (node (lf 10773348927598900822020) (lf 7527172400960118521908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323533) (lf 1053959969005453398) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 90169349177380) (lf 16712130743) (lf 16712130743)) (lf 1117012563684425818)) (node (node (lf 8707709976289488486540) (lf 9150485880549023481910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711868629) (lf 138004682309742) (lf 16711868629) (lf 16711868629)) (node (lf 3309863) (lf 936842191048097814) (lf 3309863) (lf 3309863)) (lf 1026920777309929496))) (node (node (node (lf 1155211) (lf 8412535038512355262492) (lf 1155211) (lf 1155211)) (node (lf 1414164371814563866) (lf 7822320312737077985344) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074085041039229124) (lf 138004279394360) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3383707) (lf 114362766721098) (lf 3383707) (lf 3383707))) (node (node (lf 1261038683667218452) (lf 918828889500385324) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 179227241021506) (lf 8486529206778466173004) (lf 179227241021506) (lf 179227241021506)) (node (lf 131407411994799) (lf 1071950178930245674) (lf 131407411994799) (lf 131407411994799)) (lf 1116992772475125814)) (node (node (lf 1368103) (lf 963869283820683316) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 1053962167089184858) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007277) (lf 111060070252600) (lf 2007277) (lf 2007277)) (lf 126452897808486)) (node (node (lf 105564995961004) (lf 8265123229802647207990) (lf 105564995961004) (lf 105564995961004)) (node (lf 1558295504352788506) (lf 1130514567077117972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424567) (lf 8781695096670051434518) (lf 3424567) (lf 3424567)) (lf 1026926274868150296))) (node (node (node (lf 1695919) (lf 900805694897848348) (lf 1695919) (lf 1695919)) (node (lf 106115691372719) (lf 981890279399964736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108013067185963174) (lf 81373256810516) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 136348502523928) (lf 1071978764487606328) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 103914386137229) (lf 1026915280557473836) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486246156249423938) (lf 8412724220483030745172) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056437) (lf 999910177078231114) (lf 2056437) (lf 2056437)) (lf 1008916276754251848)) (node (node (lf 15637815461) (lf 1035926878798266420) (lf 15637815461) (lf 15637815461)) (node (lf 14295916739) (lf 1035953266137808996) (lf 14295916739) (lf 14295916739)) (node (lf 991297) (lf 693635710233821204) (lf 991297) (lf 991297)) (lf 819740897712504856)) (node (node (lf 1387137825643986964) (lf 1053942376819408950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 936859783502839834) (lf 3211591) (lf 3211591)) (lf 112157702848536)))) (node (node (node (node (lf 1204359) (lf 123152819290136) (lf 1204359) (lf 1204359)) (node (lf 105015642841255) (lf 963882476215304250) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709958095056) (lf 1130507971215212582) (lf 123709958095056) (lf 123709958095056)) (node (lf 3318163) (lf 1044926379994841126) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 8486529180390187106332) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 8265060189303468556360) (lf 14161633475) (lf 14161633475)) (node (lf 16712016073) (lf 1044916486538067988) (lf 16712016073) (lf 16712016073)) (lf 918828891312324652)) (node (node (lf 12013838499) (lf 819754095744565300) (lf 12013838499) (lf 12013838499)) (node (lf 22280773706) (lf 981902374967394390) (lf 22280773706) (lf 22280773706)) (node (lf 8523817079) (lf 693636815382593558) (lf 8523817079) (lf 8523817079)) (lf 1053958870366240852)) (node (node (lf 20133027876) (lf 7527136373262611120182) (lf 20133027876) (lf 20133027876)) (node (lf 9003002017000365523092) (lf 137999045165082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 8191237155624174780436) (lf 3277083) (lf 3277083)) (lf 98959939239960))) (node (node (node (lf 10000375941) (lf 774704905331245084) (lf 10000375941) (lf 10000375941)) (node (lf 66524816023607) (lf 1053967664244621370) (lf 66524816023607) (lf 66524816023607)) (node (lf 8634112179769926238370) (lf 138001461411902) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359091) (lf 1044928579018096682) (lf 3359091) (lf 3359091))) (node (node (lf 1252030384833749010) (lf 819749697698054188) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 125907571875973) (lf 1026930674659786824) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726093) (lf 90169080741924) (lf 15906726093) (lf 15906726093)) (lf 98965375664180)) (node (node (lf 125905692565667) (lf 900818889976905780) (lf 125905692565667) (lf 125905692565667)) (node (lf 8117504253868195217548) (lf 8412724223781565628506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117028512710705334) (lf 909818393589792806) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035951068658057312)) (node (node (lf 11879702695) (lf 918834387058524214) (lf 11879702695) (lf 11879702695)) (node (lf 15101239497) (lf 137999850504230) (lf 15101239497) (lf 15101239497)) (node (lf 3260715) (lf 882787994900561942) (lf 3260715) (lf 3260715)) (lf 1116992771199516696))) (node (node (node (lf 95118293049477) (lf 918820090991296540) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 900825486107148352) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041038983332) (lf 1130525565012131902) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 100064886702104) (lf 114361960480824) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 1270064574820999186) (lf 9150539918246993887276) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 180326886875204) (lf 1035940072937799756) (lf 180326886875204) (lf 180326886875204)) (node (lf 131407344681134) (lf 107761266884664) (lf 131407344681134) (lf 131407344681134)) (lf 116557561364538)) (node (node (lf 12282290339) (lf 981883683269722164) (lf 12282290339) (lf 12282290339)) (node (lf 1008921229322191048) (lf 1117012562812010586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1810621) (lf 130851279847480) (lf 1810621) (lf 1810621)) (lf 126453166358630)) (node (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1130494776001740822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 7453232287984164061210) (lf 3359035) (lf 3359035)) (lf 1116998268757737496))) (node (node (node (lf 1812111379) (lf 8043735265026314502172) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 1008911877164236864) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129454243941) (lf 91268861460518) (lf 62129454243941) (lf 62129454243941)) (node (lf 774704907143184412) (lf 936859785918758974) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 990895282651873428) (lf 1035922479812231212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 120410416455883) (lf 1026937270790029396) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 127557308579944) (lf 2056439) (lf 2056439)) (lf 109960223391816)) (node (node (lf 127555161342116) (lf 1116991671688364084) (lf 127555161342116) (lf 127555161342116)) (node (lf 14430134419) (lf 1053967665586847844) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 738671706507608084) (lf 3162371) (lf 3162371)) (lf 1026906483658555416)) (node (node (lf 103915996881045) (lf 900825483422728250) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 137999044509722) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408201) (lf 7453250307880231714852) (lf 3408201) (lf 3408201)) (lf 1035944469373550616)))) (node (node (node (node (lf 1335435) (lf 125351842578456) (lf 1335435) (lf 1335435)) (node (lf 135802505322647) (lf 1008922871206674490) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 1130525563401519142) (lf 6778806339) (lf 6778806339)) (node (lf 3424613) (lf 7453367402570055188518) (lf 3424613) (lf 3424613))) (node (node (lf 117110136283283) (lf 1035913683719208988) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412161093) (lf 954873080621727816) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098570) (lf 855766401699790870) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008900883859898412)) (node (node (lf 15235080355) (lf 98963563167796) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323595) (lf 1008923972731666518) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 999881590044344342) (lf 8523800679) (lf 8523800679)) (lf 981902375839809622)) (node (node (lf 97318390243469) (lf 8265006136212335362102) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672278) (lf 16845766792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293473) (lf 8191048005539336503318) (lf 3293473) (lf 3293473)) (lf 1035926877187244056))) (node (node (node (lf 13221666949) (lf 8486313007608072929308) (lf 13221666949) (lf 13221666949)) (node (lf 66524279119897) (lf 126452293746746) (lf 66524279119897) (lf 66524279119897)) (node (lf 1603338648727339076) (lf 138004279984232) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3252619) (lf 936859784576581674) (lf 3252619) (lf 3252619))) (node (node (lf 100065692762246) (lf 8486367059599694495788) (lf 100065692762246) (lf 100065692762246)) (node (lf 125908377182341) (lf 1035937873914544200) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 91268592369702) (lf 15906480301) (lf 15906480301)) (lf 954863185889493046)) (node (node (lf 15369347237) (lf 918833288486420532) (lf 15369347237) (lf 15369347237)) (node (lf 8707854109071898083468) (lf 1008926171754922074) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264484920) (lf 882798994848776234) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 1117015861950873696)) (node (node (lf 12819226795) (lf 954863184077553718) (lf 12819226795) (lf 12819226795)) (node (lf 123159665344712) (lf 138003608600670) (lf 123159665344712) (lf 123159665344712)) (node (lf 3375413) (lf 1044917583901818902) (lf 3375413) (lf 3375413)) (lf 7516667928))) (node (node (node (lf 918820095354028164) (lf 85769423634460) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 864795044384964764) (lf 954868681635692608) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047274535) (lf 1130525565817438282) (lf 7047274535) (lf 7047274535)) (node (lf 116557561364504) (lf 1044942872669356088) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 119857237680266) (lf 981879284283686956) (lf 119857237680266) (lf 119857237680266)) (node (lf 128106595131529) (lf 112158642667596) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 127552476479544) (lf 974947) (lf 974947)) (lf 9329049658)) (node (node (lf 8486322024707295297670) (lf 8486529193584326639668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329734856) (lf 1035951067114553440) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523604031) (lf 1044942875085570116) (lf 8523604031) (lf 8523604031)) (lf 128652189614186)) (node (node (lf 12148170899) (lf 8634103147273783115830) (lf 12148170899) (lf 12148170899)) (node (lf 14832853205) (lf 137998776074262) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 7010528444612839030810) (lf 3506491) (lf 3506491)) (lf 981894675969933336))) (node (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421873) (lf 8634103152771341254720) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454243913) (lf 111060070760522) (lf 62129454243913) (lf 62129454243913)) (node (lf 900805696709787676) (lf 1044949475913433156) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 237593) (lf 9150638997438796218412) (lf 237593) (lf 237593)) (node (lf 129207314784459) (lf 1035944470044786772) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056419) (lf 693635715870965780) (lf 2056419) (lf 2056419)) (lf 109960223506504)) (node (node (lf 1400875) (lf 900819985864540214) (lf 1400875) (lf 1400875)) (node (lf 186922681647172) (lf 9150639029324633423974) (lf 186922681647172) (lf 186922681647172)) (node (lf 3416479) (lf 7453250299084138692628) (lf 3416479) (lf 3416479)) (lf 1116978477548142616)) (node (node (lf 9002857884217955877012) (lf 1026926274868150330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195727) (lf 138002669191194) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 1071946878650089508) (lf 3375445) (lf 3375445)) (lf 981902372551442456)))) (node (node (node (node (lf 1597603) (lf 126452293746712) (lf 1597603) (lf 1597603)) (node (lf 1107989974220161174) (lf 981902372551442490) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15772459235) (lf 138000118251562) (lf 15772459235) (lf 15772459235)) (node (lf 3359079) (lf 8560289140584953397286) (lf 3359079) (lf 3359079))) (node (node (lf 117110136283269) (lf 1116978477548830748) (lf 117110136283269) (lf 117110136283269)) (node (lf 112713432342723) (lf 963880279876485192) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407546245323) (lf 999881589775908886) (lf 131407546245323) (lf 131407546245323)) (lf 98965375107124)) (node (node (lf 1351717) (lf 8486367063997741006900) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 8634112172065223917654) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 84671791038490) (lf 7986798647) (lf 7986798647)) (lf 117656804900950)) (node (node (lf 130303739076749) (lf 864791191529979958) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577650839) (lf 134703731507274) (lf 16577650839) (lf 16577650839)) (node (lf 3162407) (lf 7231862349700968775702) (lf 3162407) (lf 3162407)) (lf 100059450884120))) (node (node (node (lf 1237127) (lf 819740897981153308) (lf 1237127) (lf 1237127)) (node (lf 11511308769138242387992) (lf 136347495825466) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 128108474425541) (lf 134703730999352) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539321) (lf 104465416306744) (lf 3539321) (lf 3539321))) (node (node (lf 1677910037) (lf 900814491930394668) (lf 1677910037) (lf 1677910037)) (node (lf 8412670170696942895236) (lf 109959619412040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574823) (lf 1044926382142717990) (lf 69826572574823) (lf 69826572574823)) (lf 1053942377691824182)) (node (node (lf 125906229502117) (lf 9150539922645040398388) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972619) (lf 1026940570264436826) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 111062486712394) (lf 2056411) (lf 2056411)) (lf 125353654616164)) (node (node (lf 16040583343) (lf 8412679167994082541622) (lf 16040583343) (lf 16040583343)) (node (lf 136354475966664) (lf 1130496974890811412) (lf 136354475966664) (lf 136354475966664)) (node (lf 3506485) (lf 8560145016600784257046) (lf 3506485) (lf 3506485)) (lf 954868679756480536))) (node (node (node (lf 1433739) (lf 864776897878818844) (lf 1433739) (lf 1433739)) (node (lf 69823350956087) (lf 963875880890449984) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941351) (lf 138004682899566) (lf 135805726941351) (lf 135805726941351)) (node (lf 123154362794008) (lf 1044946171204288568) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 1946378261) (lf 1008900882047959084) (lf 1946378261) (lf 1946378261)) (node (lf 15638012041) (lf 963886876946251860) (lf 15638012041) (lf 15638012041)) (node (lf 811059) (lf 1044939576282251326) (lf 811059) (lf 811059)) (lf 105562445430848)) (node (node (lf 11879637129) (lf 1026919679543509044) (lf 11879637129) (lf 11879637129)) (node (lf 6107619411) (lf 1117015860944175200) (lf 6107619411) (lf 6107619411)) (node (lf 1040481) (lf 7231799298206673846292) (lf 1040481) (lf 1040481)) (lf 9329164400)) (node (node (lf 1482805) (lf 1035927977370370102) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 138002669158422) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 909811792090693658) (lf 3277119) (lf 3277119)) (lf 1117002666804314136))) (node (node (node (lf 14161207443) (lf 963856089681149980) (lf 14161207443) (lf 14161207443)) (node (lf 12953567408) (lf 1035933474928508992) (lf 12953567408) (lf 12953567408)) (node (lf 66527500738633) (lf 693635715602530324) (lf 66527500738633) (lf 66527500738633)) (node (lf 1008892087766876188) (lf 1044957173300133982) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 794649) (lf 1116987274044571692) (lf 794649) (lf 794649)) (node (lf 129207314768067) (lf 1053958869493825620) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 96766956503060) (lf 1859763) (lf 1859763)) (lf 1008918476045942860)) (node (node (lf 129204361715875) (lf 981884780365168694) (lf 129204361715875) (lf 129204361715875)) (node (lf 186922681532436) (lf 1117019159881777254) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293461) (lf 882786895388934164) (lf 3293461) (lf 3293461)) (lf 963864884028997656)) (node (node (lf 34638441930791) (lf 105561572507706) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269373654) (lf 1130494776941264932) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490133) (lf 936842192121839654) (lf 3490133) (lf 3490133)) (lf 117656200593432))))) (node (node (node (node (node (lf 1204357) (lf 1117012562409111576) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 1117002666804314170) (lf 34638307581975) (lf 34638307581975)) (node (lf 794719) (lf 1130496976098770982) (lf 794719) (lf 794719)) (node (lf 3440987) (lf 909818389160460326) (lf 3440987) (lf 3440987))) (node (node (lf 29139004497941) (lf 981870488190664732) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624713411) (lf 1116998268758130752) (lf 13624713411) (lf 13624713411)) (node (lf 15638257865) (lf 909808497716707348) (lf 15638257865) (lf 15638257865)) (lf 85771236130844)) (node (node (lf 2886000675) (lf 8412535051706494795828) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 8486484176279750525014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007253) (lf 999880490532716564) (lf 2007253) (lf 2007253)) (lf 1008922873824018516)) (node (node (lf 1417261) (lf 100063074795574) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 16845471880) (lf 14832803989) (lf 14832803989)) (node (lf 3490073) (lf 7453340371076686266388) (lf 3490073) (lf 3490073)) (lf 94565516541976))) (node (node (node (lf 10000343173) (lf 136347898544152) (lf 10000343173) (lf 10000343173)) (node (lf 31339772813337) (lf 119855223881786) (lf 31339772813337) (lf 31339772813337)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 909820588183715882) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957683957892) (lf 7084369473998944649260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 117111747322053) (lf 8486529204579442917448) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224435015574619766954) (lf 909811796251590682) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1035926879402246196)) (node (node (lf 11611185315) (lf 7822320306140008218676) (lf 11611185315) (lf 11611185315)) (node (lf 121509793800333) (lf 1117010363386036310) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781975) (lf 909817294078165028) (lf 16577781975) (lf 16577781975)) (lf 119856096591962)) (node (node (lf 8707709974640019669132) (lf 900819989488533558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101255881) (lf 134700107661332) (lf 15101255881) (lf 15101255881)) (node (lf 3326247) (lf 8191120063133374562326) (lf 3326247) (lf 3326247)) (lf 1035927976698888216))) (node (node (node (lf 1269899) (lf 819740901605031964) (lf 1269899) (lf 1269899)) (node (lf 1414162721943142426) (lf 7896107289032050409536) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041039229092) (lf 138004682096696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 85771235328024) (lf 1044946176036372554) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 1269787) (lf 918828890439909420) (lf 1269787) (lf 1269787)) (node (lf 179227241136194) (lf 1026932872743518284) (lf 179227241136194) (lf 179227241136194)) (node (lf 131407344877774) (lf 11812274232) (lf 131407344877774) (lf 131407344877774)) (lf 100064618856502)) (node (node (lf 161631833481250) (lf 963869284760207412) (lf 161631833481250) (lf 161631833481250)) (node (lf 123709085573325) (lf 1053962168028708954) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007229) (lf 13959790648) (lf 2007229) (lf 2007229)) (lf 126453166243942)) (node (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 134704134258708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178809) (lf 7453223280784909303834) (lf 3178809) (lf 3178809)) (lf 1035933474257109016))) (node (node (node (lf 113261375733894) (lf 900805695837372444) (lf 113261375733894) (lf 113261375733894)) (node (lf 105565935550638) (lf 9150566950839874437184) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365787996326) (lf 82472768438294) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 136348770959384) (lf 1071984262045827128) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 121506572181645) (lf 9150611975841031946284) (lf 121506572181645) (lf 121506572181645)) (node (lf 1486246157188956235) (lf 1008922872280514644) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2007267) (lf 1044946173352017994) (lf 2007267) (lf 2007267)) (lf 1008916277022687304)) (node (node (lf 15637717129) (lf 1053941276368257076) (lf 15637717129) (lf 15637717129)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 925793) (lf 7453178241490100633620) (lf 925793) (lf 925793)) (lf 85765799510040)) (node (node (lf 1387139475112755220) (lf 1116992771199991862) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1826911) (lf 1103475377529241626) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 747687701855387684) (lf 3260743) (lf 3260743)) (lf 112158642372632)))) (node (node (node (node (lf 1335431) (lf 123153758814232) (lf 1335431) (lf 1335431)) (node (lf 105015642841239) (lf 1035940071326974010) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 1103492970520854566) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 1071947978161717286) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 1026906484464451612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15235375299) (lf 918844282663174216) (lf 15235375299) (lf 15235375299)) (node (lf 1117020816129425608) (lf 747680010642702358) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 954857688331354156)) (node (node (lf 15235063971) (lf 819754096684089396) (lf 15235063971) (lf 15235063971)) (node (lf 182524098199620) (lf 8486511197877514797142) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147495) (lf 765694409420652566) (lf 8121147495) (lf 8121147495)) (lf 116557561593940)) (node (node (lf 97318390292645) (lf 7822284278442500816950) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 137999716253732) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 936859783100186644) (lf 3293467) (lf 3293467)) (lf 900818886352863256))) (node (node (node (lf 11074117765) (lf 774704906270769180) (lf 11074117765) (lf 11074117765)) (node (lf 66524279136281) (lf 125352782102586) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 138002266718282) (lf 1876069) (lf 1876069)) (node (lf 3424627) (lf 1071950177184972842) (lf 3424627) (lf 3424627))) (node (node (lf 1252047977019793426) (lf 819749698637578284) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 125908377247941) (lf 8634112164368642523208) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 114360216256548) (lf 15906726061) (lf 15906726061)) (lf 100064886734902)) (node (node (lf 125906229436579) (lf 7896125296833490157620) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707800064226900869260) (lf 8486511200076538052698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2039929) (lf 999890386137366566) (lf 2039929) (lf 2039929)) (lf 1053965467436007520)) (node (node (lf 12819243183) (lf 918834387998048310) (lf 12819243183) (lf 12819243183)) (node (lf 16711950549) (lf 138000118939690) (lf 16711950549) (lf 16711950549)) (node (lf 3375405) (lf 909809593067438102) (lf 3375405) (lf 3375405)) (lf 100064014286872))) (node (node (node (lf 112710479093893) (lf 954848888547131420) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685058221) (lf 900825487046672448) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1130531062570352702) (lf 1892455) (lf 1892455)) (node (lf 9328607256) (lf 999903577189630008) (lf 9328607256) (lf 9328607256))) (node (node (lf 1270064576834265106) (lf 954857687458938924) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 114912455598217) (lf 1053954470507790412) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407076245678) (lf 111059801817144) (lf 131407076245678) (lf 131407076245678)) (lf 117657073008698)) (node (node (lf 12282355879) (lf 1008905280094470196) (lf 12282355879) (lf 12282355879)) (node (lf 114912791199944) (lf 1026943867859796064) (lf 114912791199944) (lf 114912791199944)) (node (lf 1126034063100707004) (lf 882809989965054014) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 128652189499498)) (node (node (lf 3959840787) (lf 1008906379606097974) (lf 3959840787) (lf 3959840787)) (node (lf 9224362949183415074970) (lf 1130496975025029142) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 8191102050933888303130) (lf 3391803) (lf 3391803)) (lf 105561572507672))) (node (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 12819284142) (lf 9150593972437638709312) (lf 12819284142) (lf 12819284142)) (node (lf 66527500755045) (lf 11812307080) (lf 66527500755045) (lf 66527500755045)) (node (lf 810733704162213916) (lf 8560199081786545356862) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 990895282651873420) (lf 9150620983040286703660) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 129206509478091) (lf 9150611997831264501844) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023651) (lf 1044957168468295774) (lf 2023651) (lf 2023651)) (lf 109960491827272)) (node (node (lf 127554490237064) (lf 98964503134260) (lf 127554490237064) (lf 127554490237064)) (node (lf 14698569923) (lf 1117018059967430756) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 747678905762365460) (lf 3195139) (lf 3195139)) (lf 1035913683047514136)) (node (node (lf 1098981675319574692) (lf 954868679756480570) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 69825364451415) (lf 1130507970409906202) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195211) (lf 855774093315080228) (lf 3195211) (lf 3195211)) (lf 116555749425176)))) (node (node (node (node (lf 1597579) (lf 1117018059967332376) (lf 1597579) (lf 1597579)) (node (lf 135801968320663) (lf 1035944469373550650) (lf 135801968320663) (lf 135801968320663)) (node (lf 7181492323) (lf 1130531060959739942) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 936859784308146214) (lf 3457381) (lf 3457381))) (node (node (lf 99516339626117) (lf 1035913684658733084) (lf 99516339626117) (lf 99516339626117)) (node (lf 55530505183301) (lf 8043744296414825070664) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545429098538) (lf 882787999464062998) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567329038380)) (node (node (lf 12013887651) (lf 7379562419573154644020) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 8486529212276024311894) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 738675010679635994) (lf 8523800663) (lf 8523800663)) (lf 1008923973335646294)) (node (node (lf 130304007577765) (lf 8412580088802280210486) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967038163) (lf 16442785848) (lf 14967038163) (lf 14967038163)) (node (lf 3195173) (lf 6125057705276382412822) (lf 3195173) (lf 3195173)) (lf 98963563118616))) (node (node (node (lf 13221798021) (lf 810733702350274588) (lf 13221798021) (lf 13221798021)) (node (lf 66524816023577) (lf 128650377510970) (lf 66524816023577) (lf 66524816023577)) (node (lf 1603338648727339044) (lf 138004682637422) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375481) (lf 8560199070791429079082) (lf 3375481) (lf 3375481))) (node (node (lf 117657878806662) (lf 7527172396562072010796) (lf 117657878806662) (lf 117657878806662)) (node (lf 8412670172896167502018) (lf 1053952271484534856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1067481769849749676) (lf 909818393321357350) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 981884783653765174)) (node (node (lf 12148056197) (lf 8412670159695316156468) (lf 12148056197) (lf 12148056197)) (node (lf 14027448523) (lf 8486529214475047567450) (lf 14027448523) (lf 14027448523)) (node (lf 16712130793) (lf 909820592613048362) (lf 16712130793) (lf 16712130793)) (lf 1117015862219309152)) (node (node (lf 16040452267) (lf 9150539923744552026166) (lf 16040452267) (lf 16040452267)) (node (lf 136354475983060) (lf 138004682342510) (lf 136354475983060) (lf 136354475983060)) (node (lf 3391797) (lf 1071939182068695062) (lf 3391797) (lf 3391797)) (lf 136347495383064))) (node (node (node (lf 918828891447050372) (lf 85770363158556) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564735) (lf 954868682575216704) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1130534361910591562) (lf 7449927719) (lf 7449927719)) (node (lf 117656804573208) (lf 1071964470836232248) (lf 117656804573208) (lf 117656804573208))) (node (node (lf 981870491076804746) (lf 981879285223211052) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15638077641) (lf 1117004866230616140) (lf 15638077641) (lf 15638077641)) (node (lf 974931) (lf 130851011412024) (lf 974931) (lf 974931)) (lf 136348770959418)) (node (node (lf 11879637157) (lf 8634103146174271488052) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 114362766426186) (lf 69826438225983) (lf 69826438225983)) (lf 136348502524016)) (node (node (lf 12282388643) (lf 1026920778115612726) (lf 12282388643) (lf 12282388643)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)) (lf 1026930672914726936))) (node (node (node (lf 14161191059) (lf 954848891365916700) (lf 14161191059) (lf 14161191059)) (node (lf 106115624304816) (lf 1026926275673751616) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500755017) (lf 13959790728) (lf 66527500755017) (lf 66527500755017)) (node (lf 954848892238331932) (lf 8560289157077627813956) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 4362313753) (lf 1053936879261270060) (lf 4362313753) (lf 4362313753)) (node (lf 120410416439491) (lf 9150621005030519259220) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056403) (lf 738671712144752660) (lf 2056403) (lf 2056403)) (lf 109960491941960)) (node (node (lf 58827831877675) (lf 918834384642457654) (lf 58827831877675) (lf 58827831877675)) (node (lf 186922681647124) (lf 1053968765098475622) (lf 186922681647124) (lf 186922681647124)) (node (lf 3514795) (lf 96766955814932) (lf 3514795) (lf 3514795)) (lf 85770362912792)) (node (node (lf 1098981675319459988) (lf 1035933474257109050) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 123710025162959) (lf 1130525562596212762) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391829) (lf 7453340379872779288612) (lf 3391829) (lf 3391829)) (lf 1008923970718318616)))) (node (node (node (node (lf 7158066364012550996100) (lf 128650377510936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107986125593821334) (lf 117656200593466) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 8781650069469870669862) (lf 3359083) (lf 3359083))) (node (node (lf 810733704834072708) (lf 85770363600924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907571876035) (lf 8265123239698251857992) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962027) (lf 1044917586049695766) (lf 131407411962027) (lf 131407411962027)) (lf 864790093830291508)) (node (node (lf 55528894341157) (lf 8633941016587685855284) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323589) (lf 1035945569556414550) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 855768600991481882) (lf 7986667575) (lf 7986667575)) (lf 117657073336406)) (node (node (lf 6936768500368374268044) (lf 9150449851752004452406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553951382) (lf 138002266390602) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211559) (lf 8191102048734865047574) (lf 3211559) (lf 3211559)) (lf 864791188308672536))) (node (node (node (lf 1368199) (lf 7084369465202851627036) (lf 1368199) (lf 1368199)) (node (lf 34638576050203) (lf 8456634426) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 138002265882680) (lf 125909316706469) (lf 125909316706469)) (node (lf 3187075) (lf 130853695766584) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 7822338316140471222316) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670172895966150788) (lf 1117002667207360584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 1071947979906990118) (lf 69826438324327) (lf 69826438324327)) (lf 100064618741814)) (node (node (lf 125905692565637) (lf 954862085505450036) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 8634112174264247173210) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 127555161129064) (lf 2056429) (lf 2056429)) (lf 1117018061242564708)) (node (node (lf 11879702701) (lf 8486466144289054965814) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 138000521658388) (lf 1794139) (lf 1794139)) (node (lf 3522869) (lf 936856484699471894) (lf 3522869) (lf 3522869)) (lf 963875879145439256))) (node (node (node (lf 1695883) (lf 864776898818342940) (lf 1695883) (lf 1695883)) (node (lf 69823216705591) (lf 963875881829974080) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365787996386) (lf 1130534363252768862) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 123154631229464) (lf 1071967769371164728) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 156132597514260) (lf 9150593961442522431532) (lf 156132597514260) (lf 156132597514260)) (node (lf 1044949476249731208) (lf 8634058127770183745620) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 679987) (lf 1071961174046523454) (lf 679987) (lf 679987)) (lf 954873081494143048)) (node (node (lf 15637815463) (lf 8634112153373526245428) (lf 15637815463) (lf 15637815463)) (node (lf 6107586627) (lf 123153758945376) (lf 6107586627) (lf 6107586627)) (node (lf 1040449) (lf 936831195797438484) (lf 1040449) (lf 1040449)) (lf 136348502573176)) (node (node (lf 31339638464533) (lf 1035927978309894198) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 999883785980280858) (lf 3309887) (lf 3309887)) (lf 109959619084312))) (node (node (node (lf 12013756563) (lf 963856090620674076) (lf 12013756563) (lf 12013756563)) (node (lf 12953551024) (lf 1035933475868033088) (lf 12953551024) (lf 12953551024)) (node (lf 66528037642313) (lf 747678911131074580) (lf 66528037642313) (lf 66528037642313)) (node (lf 1026906486276390940) (lf 8781695136252470034526) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 6510092313) (lf 7379517383576880857140) (lf 6510092313) (lf 6510092313)) (node (lf 8043708269824413548682) (lf 1117009263874408532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 81373256155156) (lf 1728691) (lf 1728691)) (lf 1026932874555457612)) (node (node (lf 783720904639398026) (lf 1008906378532044854) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916741) (lf 1117021358502314090) (lf 14295916741) (lf 14295916741)) (node (lf 3162391) (lf 909808493555810324) (lf 3162391) (lf 3162391)) (lf 1008900880973791256)) (node (node (lf 34638441930775) (lf 918844280247222330) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160269373646) (lf 138000521789476) (lf 123160269373646) (lf 123160269373646)) (node (lf 3539285) (lf 8781415882289246978086) (lf 3539285) (lf 3539285)) (lf 1008926169741606936))))))
set_option maxRecDepth 524288 in
private def p26020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x822601c1f91dee3b6c5eb8969840230e248fc0470a763c2a104c1f91dee3034104891f180605645cd491f9d9213e42a184e5023a07bc0fc8ef709da14ec0398bc303be247c616822d02be257e29c89688ea707e477b8ed08b0307e40e78ef717dd073e0c3853b0b02073c0fc825f0eaa1d4c4af8be9030600640888be5040e02d45e5495f8a761d540c38edb12be3c2e0c18bbd80323b224afcbcf03fe30720e7c58104ae061c2a1853d09f213b429d81cf04b6257c0238edb043a266c13b81c101b206040398bcf183a3c9c5de41cf8b02095c0e78edb12bd035606a82570b02091c0e681cb12be3b6c023854309ca14f427c84ed0a76087448581f100e603624afc1870a762fa4024818103562faa2c0c2570b023d247a6825b12ae061c27284f909da14ec5f6895f1e16055c0b2821b0a72278c11a87a89e17255c2a184e509f213b429d82771336086c0a9815b14f614e45fc8a8308e62a024afc54309ca13e4276853b12be09dc48f899b0272086c53a815302b629ec29c8bf908de2a0a4afc4e509f213b429d815702ca086c29c8bf91216278c09c8f0b08f227524abc54309ca13e427a84ed0a7e14ec5f18beb03de3d4410d815302be14e45fc84471ea6255c4af846f12d13d4e2a1853b023e09e453a4f518a8614ec13c899a9e9b095c29d89e51e9a2f8c5f5854309ca13e427a84ed0a7e14ec10d81ef02be3d3e4b58447023e2db27a6c25709f213b410d815717d53d262c0853b04be09645428f491e97095c2a1827717da055c0fe8be49e93139427c84f50a7e14ec5f18ea912d6047c5b6844709122fb41148b828b03095c29d858104be09645428ed18a8609e22c0c257048b3b6c0e7818709f213b410e855b1e15073e27c84ed0a7608744f240d58a86139427c853b048609140e781cd039603544b581f103de3cdc5f7857f971a3d142a181631da103560c380d51dda2e345d58045004a015c01d8f450086019c1a28bf481ab2fbc5cd8edb17ae2ecc7a38bc3017a3b6c5eb8f47178602b42bf85810c7e189c2bc85a301aa3b7c0108c0d02b2300a06ac0470a7a3d1c5e1808f01b603527a3c0470a7a01cc07080d69ddb3d14776826a9e8b06f40d782e69ddb3b6c79b854309ca13e4276853b1dda070413781f1043e054c4b384c912be3d0e25e8bb69e83073412f82429e7f0cec2664f3d97d2124c5f94e8f9d1e2e3279dc34109993ce619d80669e6f01cc7644f35975203745d54f2d83963cb2799c0ad00de01ac5dc4f31820e115c0a54f2f8c6a1682796c1e1022a090a795c6450b993ca622b8b1d87262c72784c53b14f63c2425e8a849e4f02fc3d44f2588ae3042777c4e11dde1842791c457180d3c8601780529e3f041c2b881790b3e16a632085a89e3b01140128052905720ac41a811f11193c6e25d88969e3314ec51a84bb14613c5601e80431e0f150c2a08ee7804a009c0784c35866e3b9a2b9c5a50c1a17a22b8c10702910b9e7838bb718122ec478c8f1518362e546188025020e3b6c5f58c350b3e16942b8857305ce17a461983390a7a3b9c6178403071e3c4622b8285058d30d601e814908a630d416d804285cf01142d485ef1e223b9c6178493078205e417381870612015a773c0450a7a14ec7734f199e0e150c27c84ed043e09fc1344f17850a0e4c1634f15836a3ba2789c45702913c4619b8c2f09260a141e082e89db7011c76d4f0f892630fa786c04b066e019a785c53b130e22b40bb89e09e1314ec5448a81097e29f2783c1b91dd13c160ef80bf047202b42e38f038c7e15fa5dbcbb7186e3c060d78eff838609aa77ec63f0b393ba62a18ed08b1719042c54bb79dae2edc5d28c5d186e011401281af1dd13bee29e8ef9808e035277bc54304d23bd613781af04fd3b5e27c84ed007a00fc10f8ed69de7051c778c5810c4e168a2bdc6410af53bbe322862c9ddb150c13f4eeb8a763b8e0248ee29dd3010c033834500ad3b9e18b83029dcb15cc2d246218c86188276dc53d1db53b8e0da81809dc3011c76d4edf820e051a76ec39b08053b6e03c80d89db3059413f4ed780c209ba76ac4ed09ca122429c4ed39d823b3a768c27f04d53b062ac8ec09d9f23f42ad88f89d9b1e2c2ad87869d9704e47544ec98a7a3b1e02380d89d83158447d41159d821732089c113022a1402762c6390b6f190c2db4ec38a1207440f845c18c8a1702760c6450b6918be1ad83768c1302ac10545f98c5e13822c3c63b0bf115d605583c30c0a15d430183948aef15dc2c345d58c12183c2ea460189c2181c31d862e8beb17d432286009d7f078c75ec5bd0aee17f41bb4ebb9d6a14022c8c1e30b2216e631d85b89d730d741e14eb78752100a75ac019003610b2744c4f509ce3a22759c24d0a9d3ac60da817e9d5f0d641ba4ead800e006c15c41938216064c0bf4eab83d601d404f4ea98a1209240f74ea78496153a2f3c5e70c4e1602087c05f00c6007a086c10d021e1402752c2d900853a8e1a080669d4301dc1b94e9f87ba0cc274ec03b1d370b4c0214e9980e2028274bc3dd06693a5619c83529d2714ec51d4e918362133a747cb9f07822e8a167c03b059e010a746c141025e007a745c3e504a6153a274c4f709d23a2612683e50a9d3a1e088817e8c27190c3094e8587ba153a1a4c34900cd3a0e1b28367003d3a0608881b302a9) (q (ReplayFast.packedGroup 6 0xb6c230845713aa309c1ff834b037e015a7a4cf15037e3c727a2cc2909ea13b461283391e32309c23489d49e8706c45c98f3d89ea13b429d81691e6f11942644f33982207f461f4f27843e244a790cf2117c13c8e13d89569e43124c5e74f199e4630a2785c557040e277a784c33b0bbd3bfe6068a850a7a13d4276853b12bf11a422b8b3e92af255c4af4eed85ae2a82774c55708ae2d0a5a2c53d0a762d2c5a284bf1681288629e823f0aae289a174c34106763162142c28505d1287629e8a2714420fb450e4ed1950a303429e84f509da14ec2348457167e2d0c25d8b409d8b08fc2aa8a268bdf19042f74e93809206ac033430380960c0a5d6cc0703222eb25d9cbb30322307a628c21104dd0c1e025830697c728cc5f18a3a94673c645194c4f840e124c4c24c39807e06b40334c1398a6317424984f509da14ec5188c1297f310241ff4bed8682177e29d85de97c712f451b4bc3982a317c5dcc4f509da14ec518c46908ae28c20c8c1ab03212e3629d84bb097a3c640648892950b2edc6284a8398ae155c11f84f509da11a47928a3494eb0cfc2664a39837a1332516cc5f07262f824f1c23f0a76278a4fccbdf07822f6a4f9c1cf1e7a2fea174c49305d1278e24985531475275629e8c1f1846155c1e08b429337115c2b849578a7a255c12c825d144d257e29e899314d2097c4f94261847e09824abc53d1396096c4be45dd8c4e177248fcc2d040e2f42489c1af04dd17ae2f085ea8323011429d81910301177e0d884cc8b1f098406585df0c1a163a485cec5041123d6036806b17ca3b6c5e645cd80921732475c55916e1238e0d7826a91573b2403980f28b9b14ec2e645cf8c86173a3c2c6270b5918162ad8a848bef01140ca8f208b9b04440d981848b43001c01280f301ad167632186048b03190c2fb42458396078a102c1cb0485073e06a81cf040a30b476d85430b02091427c84ed0439160627c84ed043a09c429d85a10b3a3a4a122c2770a7616844fc420581aa2faa0e7c58101ab035427c84ed0a76073c7a28245040a3b6c77b826b043e070c0a988f309923d0c475420581aa073c7a2826f01aa09140e78f4509ca13b429d85cd03863bac4798be9040a057c0a9853917f223ac23988f4840b14ec5f28f1f089e08122e6c0d5039e16be7a2826a848b073c7a2853b1dfe23da0e7c1cf09ca13e427a84ed0a7e14ec1228bef0b5e070c2d085cd04b62e0410d815702be054c5fc844716ee11b45b645cd839e09145f785af038616840df84f909da17340a9821a8b9b14ec2648f0917f516be1228bef039e139427c84f509da14fc29d88f704be22ac479821b02ae057c0a98bf9088e23ac23688e28b4314ec2d0825904be2a122d0c53b13ca096c4cd457f8abe15a45c042459db6011c0e7853d09f213b429d821d048a070c47b88ab04be03645eb8c3900e62f0c05f8784848b13e4276821d039e139427a853f0a7609144cd8a81150a097c5eb8c39040230340ab815f0a72111c6278a8308f229d2122c4f909da08740e7853b048a096c12c89e4848b13e4276821d09ca14ec5eb8245115615fc0b281350a72313c4ea89e308f227822bfc53b1872150c27284f903de242c11887a8848b30e42a184e509f213b429d8201044a08b4606815702be07bc4af41cf8a86139427c84ed0a763a4c45881c3037e27e413581cf1db608744c2825d17ae30e41008225181a244c0ab81ee839f2fbc2bf8bec81ab13e4276853b01aa3a4c1228f45039e3b6c77b821f02a628dc518820589923d0a0e7c2451e8a061c77581cf01aa2fa41028be5020e05ec13785ab03f2165631a85a11dbd08162a184e509f213d429f853b02ae057c5f181ef088e08144894245839e035412285948b3b09744c2459597de14ec2a184e509f22fb42bf89f90b3a3d2c0fe8be303de2f942ca8f531225167629d8bef17da15fc27c84ed130a255c0ab821a8aff3a4c2a184e509f213b429d825d130a086c0ab815f03de14e4489823314710916749854309ca13e4276853b1db608744c28ed113f209745eb8c39044a08b41008913147230340f7815b0a71073e06a8581039e2faa102c11f1459073e76d8e930a8613e4276853b04ee08744fc898504ba30b206ac54309ca13e4276853b01aa173432285af039e3d141028edb1dee3cdc10f81f102a6091477b81531e8a139427a853f0a76055c0af815d088e13245db857f1dda2e3c08f8b63097a2daa2bfc53b12d62db408f818c840b073c76b82050a86139427c84ed0a762fb42bf89e5123e2fac2ce80c3043e2e345dc8163004e01c40f78043016e300e1d180a4923f14ec2bf88208ea715845c0459d8a86139427c84f50a7e14ec2c0815702be2f8c0f78f4e8b2b139427a853f023a111c0af8bea8aff061c0e78eeb17d22fb476b8f45040a150c27284f90afe04740f78beb175616742ca860d0b4a3b7c5f285c582ba2e322cacbed1796030402284f909da160c2ca8f33005a014c06d855d020209c41348b8d02ba087a2ceceeb17d209bc135821104e22f9476f859d0c7e171c2e280c3171a2ee478e802500e2029478a83a3016d17162ac823a8aff073c2bf8be28b033d14774424589920b9a104c1cb03c1073e10281cf17de061c48f8245183d08160e780d50ba218ec2e281f9039a160476d8ef717ae300c61c82050ea6) (ReplayFast.packedGroup 6 0x13d4111816912d211845db8b450976212a111c3c11769036600781af04d603640c8c1c31dd5036600781af1dae177c5c38045032203644fc8ba081b3003c5db8b910a7a13d4276853b1d1e257a06ac63f0b11003e06a8c2f01aa30b400780d5172a03640ac88511d9201a40398c2b17fe2efc0ff897c81b3003c27c84ed1db6087406a854304ee2e5411181671db6031c0e782e90b4200ec02385430a82139429e84f909ea14fc77d80d9003201cc07981f100a2050c22282a90085088e428853d008e03640398edb18122efc5ff891f02063bcc11148519db62f42111c06b017a02b206ac00f018e088c06a815d044617345cf85df972606442498ba48b8b006c15f4223801e031c0e78223189217140ba8bb28b8b307c2498a851e12312a111c00f008e14ec2e2822285d321444ab4223801e177c17481630446177c2d085a580763a92111c543001e031c76d81cf0a7e088c0d38f470b4a30fc6028bdb1e662f14139806b1e09168601380470a86150429e85a08b4b30942498c5c85d3003c2ef81b11e79088e2a18279001e031c76d84f909da088c0e782e9184630fc7998273114d0ba64ab8edb018e073c2a0853f05c630944b9885305d20cc47a388f51dbe169430689770182310247ac8531776302c5fe88f512fb09cc78249778b0602b40358bc892e72f345ea827303fa229e4b98177114d2146171885105d2214e0ff820718150ba6174898c90a32f345ea827303fa26322efc0c7039e011c29d8b9f03222e942498b930b8b06ac5de818483233c245d0400f83222fac0c885c5001d06460c885df1859213659a855f14c1177e0c88c2f03222e5442682d9001e06445ca8851047e177c01f804290a3173460d484d801e06445ca85cd007e306c11f81590a8614fc0d085df176201142a0853f00ae3a6c19545df8a8214f429f853b004e0094783802b1e6a0ccc428885305c621320c8c00f12ee003c2ef8191001e05742e68ba513c62e4a0c8c00f035a14ec79d800f032225de0ae8b9a8bbf05745cf4191801e177c0ae81908bbf003c784815d1741003e2ef800f17d50b3e01582ce8bbf177c0078c2c85d30ba412d89ae909712e45a145df801e30bc007884b0a8609ec29e8b95186e25dc6198bb1004a177c19c8c3092ef14f41e0855714d203ee07d880892d313d4276853b1e6d212e007884b185d177e1ff84030076177a425c84b067614f45fc800f18660f042a184f909da086c791484b801e30c22efc3a70085155601280450a8214fc78e80571e2a0b4c1954191974a3a3c5d18a21172606445c342e98a7a14ec4c2897d05c625da007c2e9009214ec0d58185001e155403389d517f62f945f98bef0322150427c84f509da14fc23484571096088c5e5820712d2277c198855706722fda2aac2e902ea2ecc4ea82e90a7601240d58185001e13e427a84ed08d2212c11185df13f226ac6088bdb18ae3c941038554935714fc2a08191066213b427a846918ba26ac4dd8bcd03fe302a4ddc20717b926ae0ba896908ae2eb24b4c53d0a76271c4ed82e31355177e27c84ed1096088c4ea84f508d2177c6088bdb18ae3c947858c548bbf0ba429d804903560614007818113aa27cc2768169109613e411189bb0bbe25a250ec561169526ee27684f508d214f44dd8c19182a305c1e08451138d26ee27b84ed073e14f450e89c71376115c5164a1d8782317c22b855493e72e844f989f98672019a425c2e90a7601240d5884b030927ce27684f508d214f45c88ba51d1e3ba45d149d59e122fd47848c4b1e1214ec1748049035606144258c5317da13b427c82231e1214ec02481ab030231641e089698386255a425c019001e13e42768ec48bbf0f044fc820718290ba62ef82e909f213b44ea822309ea14ec234884b189230345428bd708ae124c4b489da909713b417484f508d2177c4f984f913aa088c11f884b18222f6c62b8f25040e260a425c5df05d227cc27c84ed13aa088c50e483d907a09744254a1d847e28745118a3313c63062519c20717c23c845dc4a2389da13d4234853b130a260c2498c1908aa05a46314a1d8a762e445c58c4f1749177e17484f909da27541118c1f180e2f3c1038c2909ea13b42348f190aab154c4ef42e989f213b44ea822305d22fbc5f28bcb040e13b427b8bed073e2fdc1c9855513850ba64ea8a2309f213b4111853d09ee2fb41cf82e9189230346268bd707260f044b489ba85d32fb42ef8f09047e13dc276839f0a82103450e82e918a5287629e897d143a30541038bde85d30f041744a2389f213b41118c1f1846301c5e78207179e14f427684f717da0e7c6138393078226ea4eac9d517d227cc5418a22946307040334a23946214f45118c491da20f0476e8c4c944713b427a8469047e288c6088c5708ae28ca511c53d1dba08fc29d8a23092628ec2ab8bc2944713b427a846918be0f040b48a2295072fa44ea8a3115060ce4625823f18253b1610d80b4950705a47628c4915063152762cec5189a317c11f849317853b1627684f508d20f045118eff09262a12511c53d047e28845118c1908aa318a518c4f509da14ec5c88b9b173e2e9411f84931461176e2ca85da97d33c245fa85df1e1227546258c5305d20f0429e8ec493ab3d0c6148c0717262fa401e853d09ea13b47a28baf184a011401280671e92))) (q (ReplayFast.packedGroup 6 0x7340fe82030bae0902073c1071cda08fc0bd85ab1e5e3b7c0fe8e58811f0414541808f194e348c5f88bf3004a039c0cc8de513e6068a073c0e71bc6058c6e38d6700423774090818701d5039e69181011bca1394073819917e22fcc01381a38442153a0bcc33905b20d4a080cd6702c6371c6ee81fd04e6077c2e4408f820a2a0c0478101044631d401381af020e068c03880b502c607e41078edf0b3e16a40bc8187038a09d4754809f09830294145c3e301dd088e0808223199e2e745cf802d008a18cc64c8ce313e608844258ce908ae3c7c0c38a2100a5088e0168199044601c405b8163016a2cd40214223833200b432289f3044218fc11141998332039478e4223805a27cc1108223035e18c46d7422384ea255a110c19b12bd04061108c75035e163468181631a8a349c0ef8bab0af215f42bd828b0b96164c1388ba502010886022822119c6333c3198c99007a212c0918ce919ca115c2b885a70bc215442604221835e041c075818702f216ac7978edf03f2070c13340eb804a06bc2cc408f820a2a0c0478d5110a231d2047c08f020a041c5418555005a2144736816900860b3c73782c912ee39a2047c105020e2a0c2c48221176203ac6c38e4b00da39b40b18df7004a041c0108121011e061c2bc80570ada0c841408e6881d7041c11f822302f601b42d68d7f0bba03aa5d8cd0300da088c6a8422199b208846434589820e2ec411f817b0b563cbc76f81fd0b112ece083855599b2333c11f81fd0aa92ec606e8d86975f06bc0e24bad83a207ba5d5c06d011d2e962b1823c9743004c05a4b958ace1d625c8c1b103892e3625684a6971727cc2a74973883a1112318c26703f218c2272c1071e3a061c6ee817903fa1392428c107047e05ec2d58f2f02d23b7c2b881fd12e504160828cb68b37104421c41059a5a2a0c0828dcc8b333c7402b83e501da09d40e24123835e27e2082c0251bf6381c6088c0f02c6010c6f58169020a38642cd8d711c2e0b3c4f98e15004610cc5c580e510a204140bc859902452e2e01281631e3a01540cc819b130a2d1605080a900ea07ba59fc4cf099a108c2534b35841e07bc601459b80da037401081df011e15f42cd812508660b4c70a4a8395063322542c0710171212e01e884a9507380c7118d3d1c8a009402182cf1c860b2416d89771c8d023e01081df011d298610080ac94770d044d74215842a083c2804a33837a3a8a516c41d094d17262e48ede9447072c1204a2181ca153a4f9c0e7064601524f1c5030a9d27561c980b08baf175c27049c78032050a4ddc0910252007a4d7c1bd099d21460c3885100ad26ae1cd80ba8b4b00942d2498d894e107421581428517041c77e828b028d26161f0854e92fb04340a14977850211542b9857092e7115472e4969803202da4afc32500ad255e4ab863f8c6618fa4abcc3f187a153a322ce590c663702321c06504dd17262d185c9047119061198796834735143198d12833f068c2a5819e8c7f2f6c5ec854e8c77006403d81f1028518d615484b11d121112319c2010c633b7c77880ac8c573c0c0564629895e0692145c1f904d90a2614582890a01189e2e085b4824304140ef8179024216662cc85aa8c4b02dc295821a844301b41114219843213cc11045738ae60b1230ac2dd02d9183e01385a48bf318ec2fc45f18c7618522f1c6430be1166631a85988adb18fc2b645d78bc6175a2dfc5e30b7d16ce2f185b28bfb183c2fe461f8c5618922f9c62b0be5185e31586168adf19142b7461d8c8a187a306c6450c3917862f086288b9718342e5459b8c1a166a305c6270c15172631385c88003190400045978c82165a270c63309c118b631884e08adf18b427040018ade00022b6c56d000102b603780ac923f012475848f580663aaa0c9c04903250bfe02582fe80b7011402d4057808a015a223c505088d07ce28481f283eb14240fa430180960c02182c04b0609128e29d84a282ab00fc0aa4185809206120bfc04902fd06060248180914f012474341838092060a1e5c53d0795129e29d84a6879b14f41e643cf8a7a0f3a1e4c53d079102ee01e80ba808700ec0214055808a0152029c04500a501660228058817300f405c40b7807a02da222c50508891136282844c88931414224444b8a0a112a1c6c5070719129629d84a4895314ec25444a18a7612820f8c50903e107de28481f683df14240f745398a0614e2069c04701a5035e02380d687a314f41e840d985c20362429c03f1d012146192854e909706f479c40cb80da037406547858852007a2efc0710169176e256854e8b6316ec2cac62b0b610986258854e81d707f4139826081d303ac2a680e88b1b037468140b5807a02d22c4c0dd1afd088e11f8223019515560bd84e58b2a16aa111c22302f50ba61ff840106d20f3a111c7850b1906462ed826081b3003c27c84ed01b23b6c79340d9801e06bc137800f035e09ac0c880d9001e13b42a1854109ea0ba40778223039e15545f68469176e14f429d84e50b1214ec064889b171a22622c4c53b17c515560e781af0a7a13d4276853b02d225a42308bb7176a0f04272cb47168a12f459f42e9801e13b427c821f1dae06bc022806705d23c0400742e9804a011402b8f1d0aaa0d1478a4223801e088c5f68bb709262eba111cbab001e03640d784ed0a7a) (q (ReplayFast.packedGroup 6 0x1bf46d18e27040237ea37ec2e30dfa159c38046f98e5e159c3a746bb8d2e15240258049094a017c02e804b00922cfa34bc24d0cbe1be429c850317b2011402380f10a9e1a5c1f386f90a722e8402f805d002e012424284cf10a213ec1cf86ba8df3148c35dc7150e320fac38f469797b2140c2a7805f009601142468489096e0d4c16883890659197e32f869707ce1aec025804707b20f3234bc64d071e1a545d0805f00ba09bc20086968d2b017400a81550d2a1b0629085388d2f012402386c10dce097c11f866b0156369a32fc38f0c9a2e8402f805d002a011c32f83fb0d2e14840aa826f0d761b04373825f0e4e032434346e79c9e36ec1008e108dbf0324360cddf1b2a08046e746978c9a197c29c8695071e017c1fd86970d771aec39083ef0e751aee1f485670e451a5e5d080451a9234541008d2e8d2b017400a848502a9197e1c7864d0096011c33786710d820f341e783e706ae197c34a85670d2d197e29c82d100be012c0228017000a012435e834d0572197c37c86df1a72354c0bb82970e15197e168865f0ace1aea168c04b008a1b9c16b82d106591b9e02f804b008a005c00286e700be012c02284b11779197e1c7865f0cf91b9e1a982bd06591b061c786710cde193428f81cd008a005c00280490a920f5c35e82b90d821b9c34a87090dfa0a541ac872b1a6a05dc39746c187ae19bc1c786710d7a159c38786bb8d761c0235ec48d0a711aee02f8045002e00141a682b90dde1ade14a8d528ce3017c025804709e210041e8464d8c9a19c435d46b580ba189c2a6868984de09e2338c5670d8119365fa86c50d121adc1d786b5179619c40648013000a011c1d9864d0142010c0448c7c8d6f2f2c338805d0096004c0028049008e1adc33783d3079e09bc27d80a10d7a09e42a584a697eb15642b0875c9787012c02480cd008a005c00284ad17852fce12f860c97e3347468682011a311cae0258049019a129c395840f05362fbe3168bed8bfa0dd2386c5fd0c591c2e38680cd0e152fae1f2833097d3133c2544be58cda192407c869497870ccc198834b05792e565e28bc3047e2e525f1c6170b752f8609a819e97bf072404381e297bb07240f14bcb849a01140238bca972b01140238b9517852f6e20984368d7b2f140bb805d04de1af45e14bc5978a011402480dd19f52f6602e804b04de003a5e5c3df01dd1a862098177092d19be025804707aa2f2a32ac66f0d42192c04686548d43022404386a08cdf191c337808b0ced2f5e28f86088cbf197c2fa871897a316f42fe85e68beb147c0558089072a17d41bb4bcf83c62f362df85fe898301140098005008e13040744bcb86c60f3a5cacb95040e34325cac045008e3462123c177048e125c2e9c61f0ba51cde5ca87369793185c21a4bc5808a01240238d1a8dbb097c36e46bd8d7a097c3aa47278e4e097c35b4bc3808a011c5d9cbb31a3d2efe0b1827e8b1b14242c64bbd86a60cc2313c04b008e0da41e7420b8a26073411481e30c4e082a5ddc54d04fd2ee62b086d4976703746804bb18062015a08bc117023214025d5c05704a601520c7c1ab031e2e96085817e805300a40214b8b8ab22e2a5cec47d08f22ac25c5c56116f52cd6239847708de2aa2541c561145b156455e4a2193e628842ad855f150d28865c28569151527ce2b085590aca2a224bbc4130871257e2b48b4892af15845324851895212b417f478580660292322c4ad094518fe01b801e8c63074412881f08c23066c02b460d82ee12ec718460b86823a422f4c411086d179e1ac837688b3116430686108bcb0da41e540a980e6034a051c0a9000e028a160c1b703250ade15b800b0581178627784468baf16fc0f045cb89fa112a2d6c2f501cd16ae2c08613086a136c1ba45a586c60e322ccc52b073d165e295821c8b27092409c81f68b1b09242a7458983a207ca2c3c24903e115f6157844a8af7161c2e84579883a12822b8c3d705ea0f222b6c09907191556210841f003d15461b183c889cb026c0fa44338b2a174a20cc13903dd0fc620e844686bf072c12342d3838609da162c35b07890a9e1eb83ce844700c402a422187263c5c2f380b0841f108c250420387be03ca0d1c02500a9066603c80b4824b0fe41b483c8820b01e40694101896a0cca07ec423099903ae03f80d281cf0da41e983f30791035672c82011b8103362558a2c8103034c77c80810791023e541808f019a37ec66081631bda040c71380c31aea009c0b480431c6e0b241698e33004610cc22a8281058a17942f485971dca0494113814a819b03346538d230b4a3792066c0cd011e2a0c07380d50c1e2ecc66780fd018231d464c8045007a01c44258123016a02dc6748ce503f20e3c76f85a30c1615441f840d5820a0b64021802501a9039e066808f150606640d18ce31aae00b4038816301d6010c08080e6834739640618d8e8333023c6e080c11cb1061e2158784828f3bf476f412187c6153a082cc870186333a080c0b5016e083c0658c0281d7009c021816303323c7402a8b4503360f84153832a81ab340c0618d44819b32dc69685a51c2d032e12881ee811f023c660808f020a2a0c0658e351a6e066461080250442308c5c540cb9bae35d40b1806d01ba37b408180211c4e2eac2bc80d51dfa15b406580cd06be040c0a381490832) (ReplayFast.packedGroup 6 0x50a608c30306020d8c143838c981f0d040db80668317047c0c54c0d89fa1192605c41d0956111a5fdc4ff043d2fce083814a97cf397473384931c592f9628d85110a2e2df25d5c8150fca0a6c3f74b6788f611d423f8b66966b2acc55a84b915712ace25e84bb155d2aae236847b08f22aca553caab166a2a9a5cac0271d3124de1b183ca8e43109c00f46cf8f5e1e6c11488268d4f0b6c02145cb849e172a351c4ad08520bcc25044c982120552263c4c700ca132222cc4110bd212f422c46578062014a16ac02b05aa010a2c2c3e501e50d361f0838c82930d6c1ba40e58b3e0522057c409077e0fea035c40b0a9d018635182c30d4d004607280850e4200ec668803b007e32d40088ccd050201ac2c286cf08120184669406b8076039401e8c9300d60b24057838f07260d3449b401180760b245cc8b97002231c21a6c03b007a324c32b839317c900465f9806300060c841a68bab0022153a227ce651cb6124c7154001820e0002008c01100060f6c5f342c789f60e32072c06301ca0b245ca40e5859200ec5cc8b971902334420580e518e1018601d803d19260e4c03180610bd60b1c2278457099e335a072cc0b0a9e2fec0724c0b80c63026192834e980f149c2324c05807a00ec64d4c038bfe16fc0f34bff8ab215843ad4bfd89e60e7a5fdc00d0006093c129809e97f3047c0f38bf797c610ea5f9c063063e0d3a5f8c25303892f9e1ee82b881cb000c0724be58812334a5cfc0d9173d2f661658ccc8e6b1cd42b08730978b0b2c6704b9586a62e525dcc41b088d2e5601d8cd0967f17bc2cf44678aba1d7a231c46709de118a367c2c90d9d03960728052926f0b5c1dd486f98ca03746344851823e10ea3a2c74505861c6a419c41108691c8601e803b0e411cee2b3875a8e5f12cc2a7472b8a4614e237cc08b06f91b8e29286f88dab175c2f440fd88ca03f423342d78daa0b5c37147218e421c9e64080c118f51c8601e803b01861c7e05e8c928e1f003400180a104a20292371c06306a61b8a16bc0630756100416b871f0d821c3a38fc06300c200fc22784cf0e3238742288e1e8e33115422b8e7e85af00ec16b8cea8e2b1c742ae87168e1f1d2c2ae872c8e171bd42ae86e48e13149429c47058b6e078a381c3d90a9d1bf604586cd0df72f3412245cb896604f42e581ee8df300fc01e81d1043d1b8e01d8cd1007a00ec36fc0c119351b5633085670cb91b4e20d84648d9f018c1a946cd8116179a35dc10302911ade01280428d6b06e46284697850e0bfa037c06f01611a5614785008d2700d41c482be8d230f5c176812481c7038c054468f84a603bc10180731d8d187630e85b4886316d42df856f0c7a10c429a468d8d1a1a3c3b6808b10dd1a3e043808d0fd51a363c98833011224da1b0c3610d1314ac2804681853219f6209843489af135c26c8ebe8cf30f7c206467786d20e7a33ac29708fa10d2339c53b176e06f426446718a96152407780ed005a015a160c41d019a0b04250466d85ea0cca32fc1d5012a07d2156c29f055a007a2e2c0070b891966018805a8baf175c30d44838a42120c29c464f808a0124259813d034d091e0228049038604c40cf408f811e091c5dc86d68c9b36a470082071c79091e04782470da6159c36a464983fe37a2123c6af17420114009800517960ea433986cf075e1b34050865f0c9d023e5d0864d011e2f2c12383a90cb21a443368045002600141d780a10d1e192432fc089015633ca32cc3a917962e8432c86790cbe1a040bb800500920ecc32380430156324232fc3a90cf2012c00b80050092033433f83af076619dc323867500860af40558299192d196634a8bcb075e196232dc05f00ba012c02484ef0a422fa232cc013000a02845d0805d04de2e52168c0890bcd091e0478bcb0c9a2fd45ec8ba100be017402486990d0a0b441ee8759048e1c943378bc304de1d842668bf30ea1091e34c875907ba2f2c34281cd0092011c06486590ea205dc6e98d93040207fc6e58dd5048e37640af8dd0848f0124023817717ce134c6e8824704ea104c2a784b10e7d19661ee8699009601140028049002a011c06684ad17861cfc74f84a70a0e0d2c211854f0de61d24247824908e21aac0a1811f1b910b465d0805d00960114024804705a205dc3a880cd0cb21c940648d1d1a1a07fc1378d1e8cb31cfc381805d008a005c002866f0e220afc13787610536097c6a742d19742017402280491a62343c0ff826f1a65023e5fa8737011e093402e8688851702141bb40d5849a0114023828a811f023c32f86950c9a2e8406a866f074a0b4433c40d581aa19f42b3868281ab197c34a864d1742035434680c90cb61c82168c05f008e1c541fd86de81ab1a545d08045002e001435a86710e0a14e435e86e305a21bec14a82b901a90b461eb82d081ab34446a182011a55023e32f805f0096011400b8005008e0f9c047866f0d6a19c41e6870507ae1af415c834d0df61adc371408f8cbe19345d080d50cb2023c390867b0cb703e432d408f8d2a012c0238049011e0f04346c047008a2fc232cc68d074a1c6433c80f90cb11a365f28177002600140508bc5080e19f206ac6950c9a2e8402f80490d2e0f9435d83510df2035434981771b4a37f41008e2881ab017c1a8804b0dfa1a3417180d51c2d1bf6025804902ee)))) (q (q (ReplayFast.packedGroup 6 0xfbc3fb4eb1901227be1f487fc931f27bc12f898e9d57097412d8988942728441f78a129d4b14947434ea387be278a03ac07500ee140274dc4af0a76153a743c1d9043504061f281009d030f641e4497f839607244bf4e7b86e20f2a48dc91b07de2462737c50f164139b62ac8a3e9cd3141472ec4af04a614ec1ef854e9cb71fcc2ad87ee9cb3156c45d4e4f9c9e15a42af88249c9f1f2c725c55b0f9d385e0098e169c8f0c542a74e458fb6390e2ad87de9c7b2a6c2ad8a9c8f9b1f342b4882297ef2fdc0f04e37875e3092523ca47131602ac3dd4675882619d271ac50d0a222ca2719c50d0a2627a2718c46f08f22582715c923046e1e6a540c561150112660ba82e1093138a65438231104524ae4b6847b1255389e0b8802902d9388e2388b789c3f0d6c1ac8b089c33381c0f74e17800a02943e14de58ab6252a534cabd0abe29324bbc91b0ad2252a467c8f9023e25b2465cabf0ab62aea1cac3951699180e4bb81488aeb233c465451f82b6087a1cac55b16910a2e1ac851f015615d41ca80c70c0603b42c0828a94cf37940c64a659b4e24b24afc11f12dd03ee4af855f01f5257e534855b14c91e4e7778c148e43257c5334591868e019a2c7c591120e08bc3c9406d80da163a26cc4d9086d109621287209c2b0a841c64e11951608c44134e07825204dc00f4e038a52054c700c42508c937a624384648c47188c6f445758a3e15d2611cc230aba159c5b849d193a2156c4e74a8f85360a645474dfd95c620246d3c1c9044e1b32546c29b05322a324bbcc4b12ed1c36386837a96ab2d546d38b5e9bf7031c0764df788d61b026f6c3eb07da2c226f5c3eb07da1fd26f4c413092d37962d9861a9bc708943d24ddf801200640524345868a019a6eec4710bd1376608f8d1e9baf0a6c0a48dd5989610ea6e9c80d1ba3156c4074dcf8ab62cc26e6c0ed01de372e01680a49807022c6014bef86b22fba6e4c36b1d19371e1f487f886070cf41814dc186d614026ddc337060536be29c85230769233e2ad88ce9b5313cc29c46cd81161b326d3c4b916ad369619e83009b47106c2244d9d8c7214d26cac009003a0ae26c9c4210256112a6c7c48b0889361e1f284b10016013c15986f09aff0cf42004bbd808a012c02f8bbc8ca700443294c638a1a144c28789de932b02dc10c4941928225341f4894692830fb41f5894085c70fac25f82e31cf51f0e023804501e11bc663183328d871b0c4e7856913291b0e11282270f85199637886c30cca089c0084c4f850e0c02230c52902a6106c240846089bf0d5c26f8c4f071935d624286c09ae33c7416f4d67872636722ebc2870609136626c85d68ebf021c3af4d5797c617a26a9c02d00a52c4e1f783eb16253546070838c8b2308a411a87a481bf072404382270b22037a6a4c4210256111a6a2c3d506c634f601b8d3980660e325f6cbed0cf934de1ac82990d022fb65f686189a6b153419a4d318ac62d4a1bac35b05320dd2697c29b0b5534b6044879a9a5710d4693ccc90c31348e292821a8a3b072428e856e9a3f07240f04d1b97c6079a68cc14f04313456294821e9a2714a46714bcf85320df2366cbcf0d99344629984369a1f00bc02d4695839208a40f0428d851a1a5246fc8fd0aba237a686c46b0a7133a60f18cc90b7933965b9855d16a1336630c861b0b7e17f466c81e499c7054c23241a1826a068266cc4df06f533262fe837c99830a3c2164ca7811a0a6c1be495192e215744a84c99866e0c02643c29b1d5d31f619b83529447092c5114c7588f211f4494486588f211f44324c63860e0cdc19a456d87c20ac42b64c5f8496278a311c6230be219f262ecb030ab6156457f4b03960215845814c5798ae156c2ae8ae698af2c042b38ae896bb315c62e855b0ab22d7262ecc5716be15845b04c578aba159c2b18b84983f315c60f4c598ab62d6a62bc55d0ace2e0262aca71129e156c4a94a718aba159c4b74a6f94de158c2b2855914e129be537855f0ad62d82537ca8b0aba29ba629c01b0016029259bc4bf166d314600c8ec6989f02140f14a818aca2a02511c1c30351045608a8a22989b0dec625c5fd0c31312631c85b70b02078c26f8376987b156c4b84c37826a113257dc1c3026a06a2579cafb097a2bca619c4bb097e2ac25aac4bb097e2d52618c4bb097e2bd2617c08d01161dda616c36d0a012c3e1f78b0e8ed30db405985988c0f023404587688b7316e43034c2b89c6153a52acc2b14ae156c52a4c2b8abe15a45804c2189722be255bc93f0ab624ea2fcc5f90c461262536ca6d0ad215ac6104a6d956e15742ad8a6c956f2a242b38a708c0b0a64757457f8afe1812559cab3156d18163028a808ebf08a45ee413f856604fc22547538ea6156c2ac8b7e8ea71d4c5c147578eae156c2b0875e8eaf1d6c2ac8756985330a42ad8569124530a64b7855f1241309e2ac856112dd309660c855b0ac225c2611cb530ab62d3a610cb5f0abe29b260fcb5b0ab62d62601cc0306f9306e2ae8922836704440d98184983325bc2ac896c8dab11b436a468f87be1a3a4ddc137137518ee038863a88b311b422c4c1786721002160c54b058119b61eb866c86c3141c1b04b9d88de2e722fac3590be92f0e1ee8bc2982b11b42f44579895615e20c9c1b50325193e127864e914f06cc4534c13805e) (q (ReplayFast.packedGroup 6 0x3ed623580fd18e601747da40fd80be017407e4fb582a609ba6fbc389057931ce6fb8c729d6f017c75b83fe9f63069c0e24c738ec2011436b8fb10d8a097c6394fb188d614a47d84fb385a6023a7d8c15308ca13f410d4faf8ad21b6a7d6c73f08da1d627d5c4b10889197e124865e858f0f8415782c70af93ea600d836f01a60a9a7d3c85d0ab6217a7d2c2ed07ea0f227d1c049009603327d0c153091d3e7e2ac896e99c7139c2718ce29f3b15644124f9b88de206a718ce3112aa11cc4ac4f9989ba0782573c55b15cd3d9618b8f649f2f1e5c2ad879a9ddf3bbc21a488b8ac21e5a383c70711152bde447856910b521d62398814907321d4045883895df2bbc57f846d15ed2bae239847915d53ac6576846f15e937ae6f58eb1101d3e561f087309f2738346da82071ca10486283825302413e4605482a69f1f04d45adc4b3088d27de5ad801e916b22d453d817713ed3e362a4854b01dd3e2e283853d07aa153a012c02500ad3e2601780569f0f097c0e682409f0b0d0451c4f83896211327c0c3e30719381622a8e049eff14240f885430a01363e2558d8e9c5713c47154f7d94fe27dc12f89989ef7054c0b64d21852e10d2343c0dd1a411a0e343855b0d05347606e8d1c9ef31cfc34c811f0d553dde00c809e9eeb005c15d4f618ab23d827b9c5590ac2227a7b8c075013d3dbe2ad87729edb09340774f6b822e05fa7b4c4430e713d9e08b891e9ecb0cdc1a74c4f866e313a7b1c8270ab6208a7abc0071ead3d862b088249ebf07341214f5d84521e5a7adc8a3048a22ca393c0c30e4d3d6601b801f054a1ce27abc01b057536a600e801b1b513a763ba85610ee536a60ed82889b2f36640fe8d969b3f00ac74e4c7f84a612bc7514c05891a1ada431c86308f622525e8c079016d24de01380a48e530a3c1e783cb08920a1c6d246b989561ae2072c41b0e51000600080e485a7092c16948898d6e05aa429c2f5054d1c16045870489b3135426c473b839208a43664739806e050a2f0c1391b5207bc2a585e08e6b026c318428f89f60f2c1e7828f1b491cc629d84ad13c517862f085388e5b09245d647298902111a38bc2490e2b04e45d6470f85fa0f22383c55b111117566ba84890e12214c0b643c3862e0d420c0c5d5078504660c0817f023212821f8c4ab09160fc2372c4af0916107409a84468d73107425146a587aa24da32ec5810bd916665e88bdc8ae7123438442d7807e158c16b4519890e118a16bc715007e0b5c01f83ed0e75119e06382048207040c2b9441987c63aca16bc2d708cd0e460ff81fd1b3d00fe01f873483f713f4277821e80c7072c2b7403f8a3200fc246870903f61ae201fc06305ae0f9c01f803d0076003400186e5002214641c887170a460e941cf870706ae13fc32e80bf18fe0ddc052870f014217ec06584190a7235d430b811d0e5211ac2f4872c8a33018c01f803d0076323a1c8c39305ad018e16b83e7007e00f403186b90a4a1c2410f8485091a13fc39686e50b320b0c38b406380c6080400886e503f70eac38b80ab0cb9018e32e81fb00c612341a98c0483f70b5c01f803b0e121ae47ab86a502de047409c87390e5214647ac81fb0a7235d4291872d0e621c5c2088c1507223bba7acc03d1b6a1154360872c9eaf07747ac8f5700220ec43724f578d4a00340018707014a022c7ab4f59844e1c2435c4f57807a358c22a8d750e59015602a81a895f7092c57d44598a2a1162080c0510201380e2438e02827f12d409f457d896215f2336c4ad0cd93c8e1e98f229cf70f6473d412d896604b2789c071016d0cbe1268278865b0cbc2a4832c8ae7115c2b98f129eab00d475680a09ea7009c0214f51849e04c40f74f4f811a09127a6c24f0a9d3d2e01a82b89e9300c401a80e89e8f011c02280ee9e8b01140258332985b02cc10f4b5b91c230b25a3cb2516b60fa45a34f4389e213cc0414f3d8cce1b6c11886aa9e5f0f647974f3789fa13bc10e445d88ba140279ac24d04051e7612d879c9e670fd42064f2f824a019a4fdc2b513f53c9e135821c9e4b0d8c1b38ec6825b108409684469dd303cc07780730f093b4601a80a4966707647634b1396263b445994a8b9dd22a2a737c36b052137062958dc097cb2f947374f1984a203cc07780911e3106260bb81889e470fcc2f2471f8e3e320230ec61d092d2fbe20b81cb17dd3c862df863d0a693c7e152836507193c66023801e98a331440bf4eff80963bfa73dc0d11cf51a261b486889e2b22ac2a742e985d20f32785c1ab0362128a784c1ab02fd3c160bb82409e03042c0c148ab915603ba77fc287003d3bf6182841f050e112a779c1b5030904261c683a109e213fc1b38e8302123aae05b821e9b9314147558505185a37226bfcd7f079d01b611f806c9dd3290412c89ea9d57074434446258c4a08624cfceab133d25d612d89749dbf087c76ec07d0a0130b62958c2c9db7024400f4ed783a6075400f49fb84a20a944fd48e183ae3b5a1cec39d0732140246bc8e111ae0fa44694ed783b2007a764c393193d27ee04d8ec8933f27ec12f899e9da30fb45854ec98cbe07d40e9801e9d8b026c0fb436d8a560db40ec85009c5713fc10d4e119d8a38ac70889709d8b1f3c5458235124538ae1198e2a92f7096c12e897a9427096c5094ebf84b21ee26f5cdeb0ffe) (ReplayFast.packedGroup 6 0x13f4277821a836312cc09a80e482f70c642eb414b8db21c7c12e825f0f61048e126827a81eb092476140cf954e2e745558aba8163131c267833f094d02be17784ad041d01be6328cfd02c633dc0ae8cf90e9e3424053803b1a0a25d468584530d76168c2ee8cff00de118c0578e930c7e33ec0d781bf038234040fe82730322098c67a855701a63b1c45a8d0707b203cc1e3854b094902be67e816319ee057467c874f1a12029c01d8d0512ea342c22986bb0b4e17ac03783370672340c6838f111e2e0e3c05b8cf280f31074225406f815e341c067806500de03d467c80af1a0e01e467980691a0a33f409181b1035602c46858cfb0b06115c438406f81ea33e40578d07071e033c6828cfd00ca102409181b103560fec6858cfb08ae2fcc59f806e81eb03d40d68cfc80df01bc67a83bf078e0a1468140f5815e341c067c00d0026019c19c8d04815f02bc67c8cfd02ba3192057ccfd015e342c22b81bb00f233cc03481ab035e33ec680820701ea2752057c0af19f901be67e806f1a1602be0d8845c80df33f4110806502f633e422b807919e601a40d581af19f63404083814b047e081c037838f1e62341c2cf858b1a0a02bc067422182f633e422b81bb80f233cc3ae807919e601a4006801300ce341419c83371a0e0884681417b80f233cc034800d002600640bd8d0519fa06b461c897513f2055419b8d0b1a0e07e40af8d031a121144110417b82f61e74684417b818e01e4235817b037611720bdcf4305c6117c27d8082824701e4679800d0026048c6808c39040e33e207acef117e501e607a80791a1606c467e407980f2167c07a8cfd035a33e40d5845a80f301e467a80f519fa06bc68081ab19f608fc0d68cf9020e0194034801b0b52162c0bd80cf0922124c1df83071a05116e4cd8cfa81eb004c006806708b601e403e845d1a0a0ce419b83d118ca33d468283371a060ce468383c11a1603a467e874d19f2115c44280f510052606183830107ae0f2a22ec00d0026019c19d8d0488b7116c0a9845b04223404059807919ea01f4006801300ce341419b833b0672340c1e88d0b1a0e0f042ab8b0d168611441618eed1a11116e5d38ba900fa01ec00c815508b631942318cfc88b7116c22e406f8726115c037497583623ce2231c16902ba118a438cee517e520d61ed838c8f3b057c67e475d840233fa0a5c1ad035e33e46808107040e01be0a58ef100dd1d5603d8edc8c7f00ec0334289851218fa3a7c16919f91d360b484628e930c44627474783de3b0c01980a08e7f347467f47339efa28d412c89de8e4f276453c8259145d1c96392899704be27d2392c25d04b62602391cf7d04ba096c4c1471f8db23afc3e744c9899205ca36cc6d90f5d1c464cf8a8a8e030ffc3f9439187221b9a36ec76f10e2022c41a46d98f3a1e7a1ffcc2f1a5a20ea174c3ff05d2019a365c25d12e91b264dc8a1b04b2295a362ca1f1386096452f46b18b1a093405146af8e4e1c7a34fc12b18151a76004801d0579194604d86508d373af40f2468b82a605c2328c25107c61f0a327c4b10ca10dde1ad808906ed029e05385610c9d19461f082af1e89193e05385590eb9192e2598afa8c5318a43258629046e1a7a314c233046a19422d8c045009218a2174c53d00be012c02382e8899712d47454247848e023a171c4f309fa117a0d2c35d0a3903f62d88188814f0694235870901fa029c17186991f461d4436b81770d161d2402f805d0092132c3ac84b91c49029e34581a501fa3e8c02f805d009211ac053870903861d443a486d709961d6434c8177097233140ae84551bfd029e34581a501fa11ac38487491f461d4402f805d008a004c0028049008e132c0e287590c9e12cc7c7813508ea12e435586d7034e1134379854d04a60aa4155828f0d0a029c3888725011a03246b5468b834a03f4133c46b0836344a0d2c0fd08d60694133841b0d163e3c047468b88363e3c02e81c484cf03f40d2804508d61a2c32784b315f63e3c27782668d17017404781c484cf14e402e8267002a055436286db0d561b5c3a4822504b238120d2c05d04de0692326c4fd0891069607e8723034a19342af86c90d160b8c34d468b84b23e8c3aa8045009205dc699464d834a11ac3578ba10bc21a74112805d002a14e4326852102a906960d286cb034a3e8c36c86b105c61a2c0bb86dd009238820d2c0450092023c259824b03490b8e022804917c103f663980fd05c61c04391c7591f663eba380c05d04dd1bfe2798c0c85c7017c02580471a1a13c429182e31d6e10041e983ce85c7343402584f1008e0f4402e80150a420554279826f0cb600147d982e30766010a171c05d0026001400a846b05c61bfc2a4854b096a07140b6814303e2010c7a383b101411bfe0228013000a012400a873f0a9a0f841f286ff02c606940a180a103e11bfe02e804500923ec40b642e3898e0b8a07ecfb901f90b8e3a382e30dfe11b438042e380961d343ae87330e9e0b8c391474d88da1d0e2ad87428e8f1d1c2ad874c8e7f012c022833105b22ef207ec46b0e7e1d6423687490a52054c07e4c739f6a31cc7db8fad1f7311ac3844fb788d61c243a44fb598e63ed422a874d08aa156c3a34fb580ba00540aa804518d92fa602f805d009601245f44cb39966124c65f4c7380ba31cc7da852904dd))) (q (q (ReplayFast.packedGroup 6 0xb8e3aa80b685af03046504281951e19246cb8d9a82070a04081403f895a0f742c6403d849a09fa01dc09b05c613fc7c0401181121d3a001c00305ae1d5a001c003007e159c2ae875a801b05dc311400397fe00f401d800d000600443ab86610ca61b8c1d780a50d5d194e35f86c6802300443ab8653075219943548d750e891aa62ad8d750bc21d2c3a0847500c20ebc38946658e36156c38e4061853210445fb401183f2194c008866500c2089c33040619aea0ea403046658cca1aa2329c6f50ab61bb2008c7570022194c1d483ab0e15194e16b86531bf60044370803d0076372437186b30156324a6e4c00d000602946e44dfb876200441d7870a8b4b0f542d2467789fe0e321f9c3f30ced19a6309867c8cc319842ad86689bef094c02884b503512f262368411179137be04d82511f02379e27f81f09b9300f401d86af0ca536f61ac851b08220a6477746bf8ab61afa6d5c0c1192d3686693843a83fb07fc0fe8da08f071e0c7094d99855630ba16bc3ab07660b5a698c41108da10d268bcb751ce533de25084a7036e3daa503c01b001a18c44dd8bac929316141f2854b0669250e2ac8d3081bb037467b4941947a11ec50340dd81ba345a2d9c941128625222a3c54704fd06262d981889b1f0af415c84b1177134ce695855b1a5b2fd43ac4d2b97ea1d82286c5110a193486741838c93ef37044fb4d1d96e6156c5b74d1b8ab2158456a4d0d8a7a14041b8c37106de007a685c24b04fd20fe20e883f16cd114e229800e860f10741834cef9d9233ba684c40906a9320e66580bf1905341e5aa8b58981f229c771821a92a70124607483d85ba360a3c6c83d0f1a215a4a1c95307de250a682c3eb07d22a72485c90b0a69261628389848c9308043244783840236f23bec78305861df2681c42905fa12a267ec2fb19f91c6638c8e1c9a031bec3b9808d0f2d33fe450855b113917d62fa8b2691f32c9c2ad8b2a91df2df45c2846d16e5239e47788f908da239a67ec3d307ea0f3267dc2691c992ede127813103ed2dd65ba8bb68e9f0a6c693874e86570cc432b832a98231c7c6084307826a0c1a67cc4710822348267ac42b02350dee543837a98eb0a64695493d9e420912488c6cb1411217e0028f74867f0cfc17f4701808a067a1ffc3ff0e0221dc043893e9093004c04f483f898a083a0c0c0c906b606047af483d907a1e36424885f04be20fa3b3c9110ece1e32488c0870112244241cc24b19ea28823ccc79910720224043893c8f331fc43ba808d0f311b6636c8822925731d4495484984b609644244cf58752092c5364cf3875229b2671c0eb1d76034a427c29907f51ece2448f8e8ecf1ecc427808b0ecd1ece04680870f6531fe6bd80bd1b552f361be8bcd16711c9e0698f228bcb0e6c08285e48e4b1c94393486590ca223a06bc0d3079d01fe03f80d68a1b144c28689c298e72c4c5a6464d82721932632c48719c5313e1788fa897c312d45f0493b8a7624ea61cc3e11c2930de1e98fa4985f10746c74c158a7631fa5f2c5271c010f0e19b83c2952f14bc54b455187aa15424b9c4ab12e5178624485e082130f6c0844a9f83b23b7a455c543115518ee003863a8d1314f434446298c523cf254bc50d17c90fb654b8aa107da2a7a606c2750a9d2fee2788bfa884b0264049842497ef2a1c3024bf3810a37ea5f0c2a9091630da4cfc48b133d25ae0a9821892cf259c2ad896a96ff0a6c6438a87979217ea0d0c4b30496070c0d0499d886e2f8c59c42339696032444f422d846624844b6822d121908ce543899d0466279a543c22504522a1a5bacb7516f212fc5bf4b75897612f45ba4bb796fa2e1425c8b8297530cec1a94ba785ea3be25cecf2f05f6019a336c2f51f220dc40508035005a19b25b3c4a7094206dc267499b8712266a5b0c0351bed2cfe01a83891d5a029259cc1cb03c92cde68d8c14966312243844b0782d6041e0dc81548003041c0004afb83a2372203cc4ab00f12b061b485709557047c30985b7154f3e6421b4a8f9bce37bc1038d98951711ec23c8abe94cf2a3c5498297158128be2978b5c943f0eac5ae4859810e022c42c4a1b8e3e10b475a8009013d27d60e58bf693ab092413c499f85523e0a4cdc03518a60af24c1c0090032028249cc4850e111b7636e8939011202343ca49398fda021c49c45d384b2097c527449781de00b40764241892e174c120493b895e317a45ac97b13211a8e5898b60819f033c5b386a308fa11dc5b246a396ce1a8c5b74871890e05ca351c42f16ce388a0c1c01d02fe060c0db86a28f63299c21b479d8aaa11223aecb3d166e2ce2326cecb09161932226c449089a13f42a581f48e9f0a6c21a474d85620d32397c2490e5a00cc761451982a6146211fce511c5a08fc6f04729849e04c45d6471f8036002c04f46fb8df6022404588368df721cc043893a8db32274043896c8d77152c13b463f9936322405f8cd08bd70fa459445dd960e0fb459745d7966237b45a545a98a9a09e22d3c01b05fd168e66980c11939167e27884ff0439162e282872e8b07093406944e588461074247449182be09da22ece591179116e25a834e88a714ec7c28bb6831705dc0c543fb811a1bec1be438f8a123d32183c4b308950b8e12884e4850b302c394427b82ee3e1a139c0c706bd088617a8b8c8377) (ReplayFast.packedGroup 6 0x2c3202ac009024e0152391c7230e652c3e26481708bbb17741f58b0e9c2b03ac05481f09a4b363c09b81291a49363e12880cb03ee025c4704d2584a2192447081f083eb074c0fa4ce9875a29ba5dcc11f1a4917e60e685f888ef02346744031950611dc23f80310ea904be097871c806300c45414233896a2612105cbff1b4500c64f9847f006211f44758bb908fe15644b7803108fe28bc1198d8f0a660e842ac824d07b628fc4128b290416095c13c4d8f88fe099c4ddc55913d108ce0188d8f177200c423f8a2f1c2a099c2978559184a27a444f882501be031c4dd8233147d385623580311b1e190620d86409b1f11fc23e88ea9823158c2ac8b5e9807243411a87aa9773029c21085931d96245615281d30d9509ee4b388a3122a09ec4b749bb87b60d8c35283cf07ea3042018ca8b13e626ec6018d8f1c2a04e4297846b1b462ee42588ead0062002c143803d0c220ee47c680e71d8d363e4dd8c03027211ac5dc84b11b463ab412481f7006a0282018cd8f1e9600c479a4e83814601ba601ca831d0604744dd841b0a5e11ac23f8c250ab23a2c60188249d170a4c14a8fab15a93a0e54189bb08fe11ac6d1829304ce14bc61285590a6627a40e48ce901162092726c1cb153138961e980d69c47157c53b4ac982a2389a4ddc5591375296e14a8ac8937726ec556847f16e126ee23c847d157910fe282843f1375162e129858a8a1f1444287856514b5388602b8f8c9c3b0a443ad4e1980ea028270ac52f077919061578faa884304e421042678ac219041338e078a5e28b61d68b5c884f0d941b3844c84cf28b43aa8267084d190629784270e2e15843204c03846a300a320c641151714bc62e46419f3a2a2c2ac8b29046a1902702c3df1d65376e0bb80c91bb51c5e612871714412a2e2b08a8a987f070c01e4a8b945e109c545875508ee15641d38abc945b11dc5164a8b8a5611ac369c1530da5113609d812b003d1086053846b0892113420fc41f08421b2a151c2a315150db6282853b083a0db206cc0d9187d26ee1bf85008e831d0420f89ba9c073ad403a4e019d6a0db221ccc4b087137fe1e9854e9bf7001c02b4dc98d4a0cf46a24497892e015c7b64119823212926a2c36307aa035c03983ce90cb219410f4c658e3a140254dcdeb046a16ca51cc03101e524ae283853d06c61402490c027071921960e880b700e207c2365c09d18c910c61b18d44884f2f9423784790eaa14bc2188be508fa109c365443197ca11e423784310eab15645bd446797a203b2218cbe508fa14bc36580a713e610c40a985290a5e380c2338c2488632f9423c84310ab22ca2218cbe508fa14bc3658be5145e10c41d6823508f2156458086418dfa28fa218cbe508f2190451785330f6a38d421883ad0fdd10c60e583591e9e10c41fd464182a614a45178be508f211f429780a713e62484320875510ca20dc70184668eab029c3aa8a391255248643e8a39153519064f98be508f228bc32088650ee621540e58921075a21ca490c2350d9919065f2847d0a5e029c51c86ca846f08dc3e58235124108de11b864098cb025400f4be58ac223aa51cc24d04f209941a486790e961462503c3f5079230dc33c82f705f632623aac52904a20744053846b0c62281c5d681530eaa087c5f280b6884f11ac0a98be50a52029c6328d130a3213d427e8423084e06ec7c28a3906761da4087804102de0a2416f4d458a0e14f46a2897c9b4b024c001446783a203d42338071043d366e54f8eaa95330d64046869a95171d6c4fb44678eae1cb2105c1cd01562f5c10585c3010a119a4f6c3ed07d60fbc54c48898386222451146cb8ab21b2a1c7c3dd071d232e54188ca9223158455e46cb955a2a2c55e44c58986131403345d38d96262c36585d313d91b2e48882590d96269a608cc111b491e86043893c8bf305dc2fc44198a0e10623c7c7a111fe08ac3c74d9781061d3400f4d8d817e3232697c0310c2134860c384a89a233b1c0784d0d9d8e3db2650c11f13e91e8611282310f41325e6d482ba834f094c0d34c85808605ba5ffc16f17ef00ac0214b9d8d6e080a57dcfa102e507d64c181f48007000c69049538006254a1b8c00306e127de00189f6884b000c2124a8f80062e723cec0030f3928ee0018f0c8513000c1444975800625d22aac0030aa90ba600182e89463000c5184a3380063d62501c0031e5d27ee0018efe8213000c08449f980063c624ddc00315f523860018ed68f27000c4fd4591800616423adc00311c10d1600183448eaf000c70342ad80060ab23aac00313751d2e0018a328e8b000c4fc474180063a32033c00300cd0d260018348803f000c00f471d80063a0a38dcd8d07263572389c29b0fa10e3e25a838e8e1f104428d87928e1734bc6ce44678b9e119c07646f5896a317a0f2c11f011a18bc2fd85ff0c2e16fc0f281e709ba3442376c23504521e82371c24d07ca1cc22bdc0c906ee15ec7af46e18ace280a0c4c18917b51b5612481c304fd069e25a8051034d06260c4861a8d8f2aa42b48a4a8cb3016c32c802d07191afe02d8659005e01e2110c4ad05ea0884252842314751ace08f86d48d63000c1b8870f003d061e00181868d53000c70c466585362912330c0030252381c2148d0c8ca7152c35846498006025c76d4623818603046428f13192d)) (q (ReplayFast.packedGroup 6 0x7043778a75154a1b5401b872d011e09245ec81f7013a3aa40e98db30dd205ac0e084210dde0bdc1ed816f075e13f42798469091e107c181840c85ef0bdc03346f38ac21564412822f13d11bbe01b8bd91d52092436a81f7013a13fc396808f03a63b946d944218dd200dc5528bd907b63aa427c858d02de1b5421046e997b22a9401b83af04921cb437486ef04ee06e413746ef82be32da374caa5006e3aa427c86d503a61cb404782490a1209fc13c81ad020e1e4c035423d9dba279a100c201193500de5ec823d0daa2a9401b86e88dd7054c43246e987b609241c480f503e2023c27c88e11de2163415284b688b31ba437786f708b21baa11ecaa517b20ebc5e2823d196d1b9e65186e71c1908f636a8bc517b22a941d7824907b634842fb809504e214240ee827f04f206bc70a8a3b016e04e40ab8b9f00d608f437785610de508f65fa823c8ff71fec40383ef104d17de2fb827e954b31641dd49a7954a269a410cb35104136ce4708ede87170e2c1508bbd0d9534866f3838c9a0b0f841994ced87b63a9a65fc249177d2f665ec8c8e992312bc5114bd983822f643968c9098db35d41dc445188aa11447074bd999da31b2311c45508a232fa11ec23d17b2328c1658622847b08f45eccbd919a933b60b28709077105460a88ced00ce190c35d4cef9aea31a2676c4c502a2083c673c2f900cd32f63848d75195532ee1a7833b1476017c69040b18162128a0dbc1b702fd32ce25184a50096061a647c24904fd2f9e29c84f31d511f563eb87d30fa2375c3ea4b1d997a32ec65f8c8f1966114458e46e797ce36d47338f291cc50e4675481d318d108e61008238840f0e443738db3040e382a651c0c1193d324613789d48e071c0c40f4bab8ac22eaa315c01b001602822e4c64306a508e611c85c90b8e32443158ca280d701ac2c884b6996f29844654865849207442948864954b156c4d149ed837a09ba1f6c9ed07da34145524c338ab6159c5524b35966a30ca659ccb3196d32ae0b8810704ed2a462ad8a9098db244c4ea4bc584923b62530cbc519d908f611e85c71e062982634cb0704ed319e01a803703ed29866338c6d14c231a2249ce7f1c76124c73c4b0b99ce33bc65583c116152b5e2ad8ad6970b2c9c5a483ef1709197e0148043013a07da210c2491dfe102413f81650cbe3aa45d684ff09fa074c075824708421a9414883151b753bfe124838908823b0c25b808f1de30e241f3c2a107cd3bbe15783549d3312c44c24aa39d322a8a58ac56716293bb625d84b91641316662c85eb93aa092477a45d78bd6175a588cb110aba2ca2775c8250aba20324e6c56713993b9627e82909dbf1b2c0f84edd8ab627aa76dc55b134d3b5e2ad88189d93156c3fe4ec58ab626e275fc4751021349e2ad89d881130224340c2991a4e1a02619cc3315792d7e25c8f1a8baf2c445af83ef0bad37b62b38e988bd737b42f585d69d7b156c5524e998aba2af2572c55d16e12856321840091932324572800d142907be0f781f100663a6275dce0f08aa399a6eac2991baa18126d1c03516c2006c0504c598e1214940e8872d0492056c43245cb8702140209ec5cb027a368c0fb4ab99a4e34c2559c56718b120865598ab88e07156c410465d852a0224166865d06f9155629e870286c315543ad83609d6f034400f4eb3897612fc4ee4859883612047d54665852e1992381c4b30a0a1c0a3dec53d0e050f9e1f381f08c0f181c42c87bc9d2702e43574dc98132024c2aa4d019c06028237dcd010df61fba61cc3a715052f7e173800e928706b40aa403b827200ea20fc57d0c9e107c16343e789fe0f9a329c5430ca5111e4a18ce48077111c328803a807f14ec01f48ab844e2f7a2a0c54111550d961b28c388b431684783474783a21d1a320ceeb1ecd126624086408203069c24c81008de300b43784da3806a2d122c3ca85017207542c347938902368a223c6510f250c062588446837f351418080a91b9105b60df816c8fc30a6414b87e09c0f13fc1b383650eae07ca505c299052e282a5eac59108191cee1288ec48c9b017413545318652080a210c6cb0eae07da1f3c1d30d961d3447042ad849213fc1b383650d510a2e09a8141838605ca097c3df1e6a01cc7b640318ac200c204bc1c5161d00c60188a2e8077026c01d8f81028204ba018c031075a28bc5458031074e108415680970062029c29785591c0e3e74298834b144209441ef803d065e19e40d783e700ce0fd45a5828b165114c62ac8e070a66099c2978a2107be00f40e180bb165212dc0558bd50b19025e517809700620e9c210c52f18ba099c2ac852f184a2ca439d89e8812f0ab4053803113e6164c765864d012e3aca0cac19500ad0ab60188e930a6210842988e930062029c15689f288430aac21042ad8b263b2c326898303aa0ab2703c26713d114c670385308c5b2c642378b1e8bcf3e6c40a45318ab214bc44f8c5d0ab2099c4f48a2f0ab2209404485590a6200c41d38b710ab214bc59485e706b217f475b8753082618b275bc1cd147d3ace14f88e09d27309c5178031075a15840188a2f074e099c746c55913d22c04594873b8e762092576c9d715da205439d8b189d17099c4eb846f13b9381e70380308eab1d542378b70937b144428989bc8e6712ec5b4462f8392261a093c62f0bce) (ReplayFast.packedGroup 6 0x54415681eb03de180c132806700ee188c61b83dd001a0d242b981390c7617dc08e8085074e1bac1f48663065a0a4c2bd466384921d1c009800d04ca0d2432fc33d08190fa613385610ab231740938c4b07d1188e124827f055a04e432d824902a217ac0f581ef0c0600343a385c5002609941a486228cb70e440a846518cd6156c331463b855a04e40a8803f001a17ac0f58249075a1d1c0f780130b8a180c132834904fe188e0b2816305bd180e13b8157043117d65c28aff13ce17d444e45f98ab61f922f3c5f90ac2179a2fccbab1aa915ee3a9857b18ba156c5a6860316e515ee57f8b490c062dba1c8c3ad00190ab60a88249001a14247548bad09f213cc27e83ad05f2386402082ad04922eb40068871072106063ba87fb100e1eb43f881810f6d120e62e855b169a27ac450857b1481065e63187530ac231742ac8ec111d6387c4f48483147d05460068249032e05440f845e989fa13cc6f445dd97d227da087c4291966043c2674197801a065c249c57316b90bce1798b8c8907104c2fc444f89721cca210cd7f0795065e0cb8c8e824b0bec09243e996f617a45b8438b93d215744e741978716065a1a2c29d068a0b7a1e8cca319a9065e124865b032e285413c43518bba2d0c1f48b20847317745ab4197832e05941248129026e091c3288db30cb60edc29c84ef001a120c3ab807300ee04c409c863b02ae058c0ee818f08423a441a882df04721a4a1a8ce91031e055c0b2816306a208e6322898107a2124c0c7815702ca058c138827904ae188c6f58703089e2c7411c8c9c8c47168c31185dd146a2be44ef8b430af6225a249c6e71bd6124c381465b943e0032328c197026e006c050800d073f0ec45ae436b96261a8c63983e9165507d63d7855b0f55065e754800d02a313cc35e8b5c80771dfc2ae878a806f00a401b400d801a32fc0068249006f3d4c0fb400d806e092428481f5001a1cb4397803b17960f7c01e832f04ca054429f8f15032a019c2c883f70cf105461978265007a2f2c07a809103a21cb412485091c0a1d040cb8d251b82019c21483f700d619e201dc00d03ea1cd439683bd178a1c22006c1f5001a00f419781af006e2f2c692803b00360dac0338ecb016a0fdc5fe403b83ea003401e832f035e00dc1d08bcb1a4a006c1b58067016a0fdc33c839f0b2228ec27782b71cdd00760228c76801b091c00681f50492349409881c3003a1cec0a8400d801a17840fa800d00760ef2006c00d191d054667783bc811f0e945ae400d811e00340a8803702ca1cac1de415183ea00dc12483e3013637bc0f88c6702a20aec14381c103aa06545018d108b1b0a5c14c88be801b07d406584f3049200dc047873b1b1e07dc1de8539038235d423581d31e1213f427f80850bbe019c1cf833d068212a414882930b1a37b475e800c8b1b16342b386510ab62d4a328cab316aa1a04464458d801a2b9460f868118ad00365a78d07145223740068b5883eb323c2f581f5006e0e8429581d10e5a09240f78157043d147e36f8cd0855b0ab44ea44e58dc2281224ec56714550e46124839086870d0c03341f5806e09240fa872d03a214ac5ae83a508b31c240f7851e83eb07d45ae80370a462f1429c41f596ba00dc1d2824903ee2d1400281f519de070403384218c86275220fc68700dd100e34b8b6687cf006c15e438b92260cba181ced710290ab63968912806f00dc156803d06061cb40b28708860700dc17cc32f05ef244c01e42ad806e00f419783b90e6a244a0a8c65101360f9a0a2c0bd193d0506201840c806f2f64124865f17b209240a28421028a00dc5ec813902520504123885f01ea00fc256838a828305441248bd9028a04a417b82ad02e2319c0a080371b6610a417c8cab15922e94253826f0d750be600d853b049214240e8841f05110bde633804b050e36ca156c13906062f6401b8151028a055c0e082f90b0e091c124812918ce36cc15082f7019e10a400d82ad031e129c254854901ae034c65d8cd10c161bcc5858e7c85ef092437f82f685f305145ec838901e905160a88303006e2f6412481450e5a3aa40fb817302de091c27f81d3119602740e08db302aa139417c82f3069e29820a2c151006e14ec5ec82490a12047409b8129093a05c42c68cab01ea07440a280950096061c1568501083f084c13b414582e205144b9865b008a017c20f834f14c2116232dc0f5012a09241568db3030e0a422c6c151093a04a409b803706062f64124868b048e0ab46d984e505f20bcc1a78cb689cb108c148449d806e12741248bd9025204dc0258db305f20544179834f14c20c0c465449d82ae04a409b803717b2092424e8247055a36cc2148290893b092407a8865012a02dc0e8821f17f613bc5f482911b65107e2568d04828304c40a0430382a200dc5ec824917ce14e41818137025213c4277865b197a107c6d9415182a22f641248bc508430e240fb4151806e2f6421084e5178a01e424782491d52074c0fb809d0e5a091c6d984f309fe14ec1c3858d02a20a4424e846882a3057c0a84421806e2f641248bc50e5a3aa40fb824709fe13f40e9809d1b6633bc20fc1c119ce0a42181c2490a7213cc17bc38903e100de5ec82490daa2a941ed80370e5a3aa40fb808f09f2074c04e858d1b660bdc1508915096d0bde01b86e902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9a40f5401b832e006c09881ed0742198c01f854d049e04a409b818103d204e412885430a96142416b829d075e14b4298810f03a63c7405d82cf01062e9c74f41d3819e123c13480bb01063be42b884090d1633720c0c00305fa0ebc1bc4131832e006c12782510a96117c2f08131055a07cc27981d303aa0ebc29c82b703023c7401586a713f63a7a0c0c03f0cc6117c2f0819707520ab40f983af04b609a40ea80b9030114c667b831105de0bd40a042ad832e117c09885e1003609441d78da28263065c22f83a90bc2198c01f801b049e09442a682ad0bd23c740f981d5066602e412d826901a62ecc2bd8131176614c46a745e9855a07cc0ea819708be0ea400d80b9007e198c2f0854d0666096c13481818302393a098c76d10b604c4422457b8ee6211c098885c8a630a642ad8876855b065c22f85e10cc600fc1d78f530559126e5b282c316310ab613483a904b62a142bd425b8e4a1c8c156825b00c21a1a21cc19913561a921bcc9f300ba017c30643338cee07ca18dc04302d50bf614e838c85af0aec7ab89fb0852126a148c54d0a960cd451d833283e331f419941eb8e2218ea087c187021e01246594131845631fa088c06501620714088816a8137297c53c8a5700c229fa03bc2d719ad006e03b819707be006c6928015000a01144fc401b807e065c3018131032e01dc28481eb0bc2006c2c9809b176e07c425b82f10a6210e20e3c47b08e2206a00dc19703d6178400d813100ee0f7c04d8bb703e2344427c8ea3096e0c6c19484388303320c64a409b80ee065c0f581c7007e09a41d480370cc61784042809b019604740c0801b017215ea0e3c19700ee07ac1d480370136006c05c85e10cc600fc13481c709e614e4235857b04b61c9439186871b7a174a0f5c6630262131c01f89f304d21c445ba803719bd04c601f82690cc6065c03b8131019607c408e8139010a024404d845f07520ecc05c818103d63494328803705d507ae03b813103e2026c0cb845f0766032c09c853b1d4612b415b84290bd2065c22f80770262032c7a881f10a763a8c2568091026e1b120c0c25b0e4a174c14c8378826301dc33184fd17d23494005819707be1b24098813903d6060417e845f07660ebc15b82908d9301dc33184fd17d2349400581d50a76065c39d845f182a178475183b303020adc14882fd182a002c362cec71c4107ae0f581d51d8e03b2331c03f0cc51836266860c8d53065c01f86a38752288234ccdc50182399a349c55b0bad09b6032826c8c1b012413487510d321b5c3b087590e221832324c5d7047212e42ad8b46893f19246188af2887313fc772425984b239c2179c13900f1060e214818305e50de6392825b0e461a1c1ac841108720de224dcb6700ca03d2087c4c7030e127c24d805d021d0a4627f84fd05222fa4692468b99a2052c392871108fa363464f46878d8a22d412f897b13e1198e6ba8a208cb72ca47768b248c932c046108afc86a33acc4ed423986a208e2100ccd1040232e2323c2fd052118ee24780cf1a2d188e2ad8e228c070ecc51045f79d622bfa12eca6705320a6c548425b8d92263c12d825d12f117d60b9894302dd17a617e836f0521161e2568b8d036e128203bc07707d3065c1d9845e82a3054447743918ace20921a2c46d10450a7627d8be90e3901de01b807684b30b2c735413d8ad2157c55e40a187b6103203bc197007e09a403b800500260fa405083af00ee00fc4f986670db603dc3424077890601dc5db80851ea213e409e803f04d2065c22f83a91aea2a141c7825880ef00fc0cb807703e2075422f83a901721abc7274077832e117c1d48a85007e09a41a28509032e117c2c383dd0bb635d41d48a85090600fc134829d081215ec2f08a85007e052c3c6872507220ab42d1853700ee001c00586a90bea13fc2f48e15079517d6044857e8bd31b24509898e80ef14245a280a100a607ac03b8eb5170e14022edc53b0bb5161e22f81971aea0ea454285e1010a00fc241826904b309642c345938a7a37fa2c3c2690689096612c857b85d6393a12cc7250e460ab42bd8411086a33e414c8a0b13520964528457b8c3217f45e78a548907065c1d7845f807e28821f4cba1008a011c357814b1766191a1c8c14b055a0f421a2c5d31c8a0bae66580c119290606470818303010ab639184710e490a761348cdb0a3e052a124c53b1309091e00d83d503ef0bf406b4197807e29b20c0c4fd05e623820a8c75508e611e45b440f582fe02c201fc24902a2003428482ad0b262edc07a81f703e2091c09b84f909e60e9c1c888e105f21af42c38053007e0d1422f829d189e0d2c19682e105d60fa412b81970302120c2fa445f85f212dc2a783d304f209fc12b81630d5e3d840c0434589fa13cc243845f0bd227b40ab8276807f0ab45db824902a207dc09b80f503e20be4029800d09e61af42c98129048e0e441d3858711c2075427e84ff007e0d142bd85eb85fa38922bdc57b04f2095c0c08bbf0d5d15ee2bd85e78c8609e22bdc3e9123e26bc254828704fe05940b186af0bcd0fa65188276868b13f42798487098a117a156c151001a14241568129026207ac2f583e901220cbc01e8bcb0c920e9c132815702ca058c05b80670692087c33c84ed05be0d141fa8e0517623b1c7c643e9849217ac32d87470026) (q (ReplayFast.packedGroup 6 0x39a40f64247848e096a12ec3631f022ec479a425b827a005c289853504b607b44f9824d07be18e42b085cf04f6173c2db8bdd010a03b40638e6d1e820d7c5c0817711f5096e25581ed0a0a14ec70289f2848f07b41298554843b023410bc4d7189214d20fbc1c3036212cc125850519da164c29d8efd098e2f7a0f9c0a30df601ba0f6c13d03ab005c2b08e330a5e1564612889f13d208a429a86390b6e22ac7b040eb81d610820e8cead1b2a0ae41b885ea837f1a1c2e982c30e45065e19d832a832b2bd456d82c31525064e451882d115a1d7c3c3417191820b0c45b40118022135438541378ab204da09ec46b181600c209cc3d3079504de2b08b010e16346a098c6b90af205fc032869682533c74148411b80b6001c0694111884611a204ec3d704c1026e01781948123159c5a8403f87b63c7a01ac2f50581006e23589730061005e331845f002e00fc679401788be005c128801b03a214943188bad012200d200bc09b0036044400b809d08be02562b983b4802f117c29281d10e52178400b80951d56053417e811b1759044604e845f0036149404d80171d86152c2a68573177a05c41da409d8136117c00d85250bc2142429c83af013a064c0ea853d02be0584680802d18dd027622f85250a7207442f085091d8616242a1815b0c1a027204dc197002e006c394803f08be149425685e1076614e423583af0252075416b840f0106021404d8c7514a9026e0888623013504462b481108253006c394845f002e0ecc2f083af03e61424292853908d600fc0e8853b0b12047409b815b02ce087c6cd8105081e014c0948e450d8e10dc30c8a550bfa04f47d38377149104a64378af7086e18642fe8fa70ad221cc1ba888681c30dc417882a71d02038460b8bea802f005c128803f003607443188bad0122117c679809c8237056c384409d8a4a00d629c815b1d55005e1f480350036074401f845f0a4a005c04e813903aa053c08d82171759046e2a6826b0bca165a00bc01b08be14942f080350a7a07442848017023606fc09481371a0104a628480350a7a006c22f852503a2005c08d81bf0bc200fc1c1814d029e18ac216850104d60b8c2cf411b803614940e8803f1d8616242a68129026e1c240ad81f7043e3dfc082828e802f006c22f8035002e046c09881ed04b504c608d801b0a4a0744394803f175a0e0c2a5814f05ae09ac10e80710a61046e00d83630cde091c04a87570235005e01a801b03a2117c29287290bc200fc76185890262153408e8d0f002e1c24235815b02ce087c0828379053a097452a43798c4621bc448429d883e07bc21d861914aa17f47d38eaf0abe21fa0f7c87b10c20b0c44641398a12006c0e8868906d214f476185890a9a04a409c81ef1c02330406b41ef80363b0c2a686270b1204dc29581d1007e14242ee8661029e02cc1358596813b006c29580350a7a0744284866f053a025404e81ef037d0a7600d813102e107de1b8864d1c5507be33783d5003607dc08d41d5803607441c1821f03da07ba01ac6a9006905c60e88ec30b12150c2a68129027204dc0ea4035890600d400d845f02e2064e29285e103a214244c1862b1d4210b4280854304b62eb20b8c0350036074401f8ec30b12150c2a68129027204dc22f85730a4a1c240ad821b0c9a07541358065069e01940a083b4806b006c01a857308bd00d60b880350036064c0f6845f04b714940e88458842f056c29c4193803605c401a81d1007e0ee42928383029e3c4c7934171803600fc0e88ec30b1204dc510854b0e1214940ad821b032609ac03281bd1966169c2524035806a006c01f857319d100de07a8065080500d6098809d007e006c04a857b030e1ca401a853b03a214241bc8129053a140400d8525091e033c0f6809503a2096c01f803702e2085c1e887cc82e305c4471862486f314ec00d81d10e5214245d6854b05ae366c292837885af05340a780f48263006c39480351d8616242a5854d025204dc16b8130857f0afc2b4856b169d0bce2f4801e857f29ac2b38a76851b13ec21482bb071906fe0df828d1a89005e09b85c5057e005c0fb4111911e03dc40a403583a204e42c4871505e60fc420e80351f46152c065803f1eaa046c15286cb0806010c08842fd8a12027404a82fc8c1b3ad46cd4603868210322eec137025214ec0e8803f0a1214ac2ee821f043610a4059864d0ead17a61b886468707074406583828237162404a809d030e0744065803f06c6091c365814d023605f413586248a6309ac298457b8c9a2fa4298c0b71e6d0e0e0e8821b007e1624471838283ef04a41b881f70ead0e0e10f8b9502d50bf62a685430a960bf4216801f0a020e0c7a241d59c0e000c7bf8eb503a90de62478c8485fb152c150828d00a634120f9c1d10a1219b417a81f30252161c27d84ef10a615c408282fd1e6d0cce1a08b6685fb190411042ad93ae11cc4e94289875a2a0a12dc03f13e509262568248849f296c55641eb8d220bd45b341e99656209c05589ea828b051464641d58a120a240f941d38fa61c4c3eb41819ea617d200dc3e9003504c6199838d025204dc14e410f9e16071200dc03f0036020e534855b0ad2293a00dc131005200fc13481310cc604e400d819714420ea412d80bb05d600fc727401b826204e43318197007e006c1d784c713e6) (ReplayFast.packedGroup 6 0x12a091ca2f024611f454183a7075a1622091c25b02450bf63488a3085133bd413c41238326048c144850705fa014425a8a2f0a8233b217ec2890a0e064c09183e5049a10bc51783ad05fa0a4c15083a116c2143479a80ed0a6a0ca406386391c0a19a40e742fd8512064c091824d078e0a2451783a10a1a0a240c98123010a093412485350c72184c2db82fd17b615847ad855912bd07ae25681ea878f0f941e380ec87d30f941948d50878f3c941a642fd92ce2aac49e88b085f713b461542898326048c1f2828900a212d41268ee914450a2661382890c722aac76042898ab214d428983e9115d07961228bf30409048e2978b5d0246070c01e8192824710bc09184b7032609342148f8b061d048e09183ad0851048e0c98bcb0a5e048c0e081e500ce0c3c17d83b884bb0d8c22c41e597962a3c187412383262f2c09181e504de10a40da81bd05fa0c3c1e3825d1a06034425480990856007a0f2c643069e19e20eac4571c25064e4f980170a5e064c0ea847908fa00c40f28a8316ba092c256853b07ba100c1a5854f01461bec5e341e583ca075423c8c1083cb075423e828903aa11e42ac889f08be25bc47d8b4b03ca2c0222fc03108f2064c2d68e8d12dd0fa608f84d88327005c68d81930a6614bc5ae83e90b1a064c23c821d023a14bc2ac89e91a3e16f42fe8ca708be31722c6c19308f2167a0c9c9f304b6064a2bdc033138e027a0c9c559184e064c51743f3839618ba0c9c193043a047429783f287d315641f48479113d0fa61f4857b0b1a0fa22d3cf211a3d163610e811d0b1a07242898f2103c116362b088468af708a411a876487d3158441b42ad90720952117c0870a2224f210ec01113e5085e13382ac802328bc10e872d0022074e61382351ec1068e3f187eb052a1f5a0cfc7e103a50046008857a826f25ac74380b68023004410e80370a5e04dc1d6819e826f08743968059184e2ee4760401183460874133872d0022070c1d38137090e3dea09bca97026d00461f4801083470874133872d006e14bc10b819f83860b4c0cf8afb02d5067e0e181a3008632440cf80091de5085e0088037056e028c2ac83ff1ada35f410b811f0b1a22e2008c559127e24d441d80110f35087600b821d045e15ec22fc47d051108be11780370b4e117c2b08aec8b4f0874117858988f23a3423c8f9e845f08bc2bdc03717c908be10e847d1871087601b821d0742005c11785610b1e26f4790857a845f08740c9c561002e064c201859f045e38cc29a86390c2616dc2d3867d0b8a0eb42c445c58fca26b4455886a8b4f207c44c88ab13c1167e00b8f9e832708bc7198f9f1b3a08bc2db8aab0325162614b8a828af3005c61343e98ac215645808ad5113e23ec14d83e8843b005c12d821c845f300c11785788af7205444789591156275a2bccf5d1805087601b8017085208720fbc53b03ed130625584c08ad7153432945559df6338a298c3651b2d143e29d8cf689ab005c4be406188f60182025c04b0d611306032883e81b7036c3b3421d8ab2087457844978cfa20cc5bb4483955618e222fc56112b10fce62e81dd053610ec30d85bf07e511665e583df140e019a214c5611c6604da201c5070a7612bc67643f387fe079a1f4c08d17f10f465f18850872f0a6c21d421d912208744ae430f861e0bf2025c04700960f321c1c5610df50de601280e886c3143c29a42fb87ea0bec2a841f79f4601e41b681f684d70d64031424786ba018a105c06504d500de01b89f281cb13ec6e48f80806f039401b82470916082c0d9c1b30341082e072820b049a091c00b852f06c209942608b5d06e3019c17e83490cf20fd41874361865e082e1058a2e857312f444d420b81ca0eb415c41f7856a0a941b040eb86c60f54075892a81cb14bc0728b5c83a30f8c00380991a2103960e8820b07c603945e581f703820bf47928067140e0c3e7638dfb025d082e07281c3048e0b0429781d1006e039412381c116ba2f2c03382fd04160fdc33c833714061da476342fd87be093424b420b952e14bc2ac85610e2e1d4c62e88cb1a362dec5948a3f052a2fba0e8c24704160742160c52909021b4a105c48102a6082a0e8c52f16ba074415cc247002e04f47b0852f0ac21c5c62e86fb046a085a072c24701ca12047bd42a7872e10320d9c1b316b604b477981ba81cb00f42978b5d01ca074600b813d07422a5c2b08559104a227c4b78a3f046a1e82072c03d01c904be1ef812f1a1904162a5827e816714ac39380b307e5039609e852f0ab2158462e88cb1a36227c32e8824806f00dc51740d7849a1ef201bc4ab0a761414702841d1f46091c0e883db19da153c072803705ae041425580e5083a091c03c836305560a4c09e827d04ca03d400c80d705c2156468d82a70bda178c18742a7859a244201bc4ab01ca01e415a8fa3054a1d6c28283db0a76153c676841d18160b5c01b82a7003209d431242a785ae0b540b541059e1609d410c810519fa019a0e8c1d1053b070c685427b8a5e15846128c5d0df6085a0e8c4ab0a761414702841d00f23e8c12383f101ca365416b803701ea07440e0802b02d5091e00b824704b7096c2b08c0284b71584114822f0f2d091e12385611375091e2978b5d03da0f7c282825b0966091c13d89f31dfa3a9c00789ed051f070c173427b84b6))) (q (q (ReplayFast.packedGroup 6 0x9f413c82d30852057c0eb8d228187189c62b40ad80ee02541db407786f610bc2838b5d1aea14941d280eb00ee02b41b185e30aaa035c25b81c3020902b603b837b16ba0e9407585250e1210bc056824d04fe070c0af84b70c82087c27c8418815b01dc075837b16ba35d40c383a50e1215cc056816907fa051c14640ad874a10bc29287090ae635d42838271002e16240fc80ad02ca194c05b8f131d6a030a056c42f002e09c42b983a51df212441fe83551aea131c13285250e12141c173827f0a9a0844056871f060a0d0a056c0170b1207e40568215071901de5ae83a501d6149422f8d750a0e10bc1f0807706c6038411dc5550bc501de1f0837b16ba14941d2845f0e1215cc6ba801700ee09342f5856d008609fc0e1815f02ca0a84789831b1bd61a4c23388d680ef03ac1bd8b5d1aea061c26383a50a4a117c38485730a0e09c400b8589085e07e41b2842d0476070c0b2816901863c4c18d82390bae37ac03b84b91565030e77c83fd015a0b8c5d18b89018637aa11dc42f1aea14941d2845f1df2005c1b2842d07c2131c13287090a0e09c4173810504fe1bd4171823b05220e2403a86f1013d0a4600b8589085e07e422e80ac847714946028161052200ac54f801e815b0ff4357823b1bd631542e38f03015a077c658445d8a4a178410ac15b05e1061e5ae818706f5084605b8eb505c5045e384827d02be0852075c1170a762d74292837b074a117c384846b0ae635d400b80eb07c21cc425686f5085205fc2f4827d04ca03d477c840f09fa08440428f1303f6056c0b0831b0bae16cc34988d7023e267424e431b87fa168c6588c55023e1df422e421186f60f845ae8731074a15cc29d86f51aea149422f8709095a10a4217853104220c6a0a3c3ed0472175c161855b162903ae08b8b5d0a4a0dec1d287090ae6051c075466d9452156c51544078f6a156c3dc428d86aa3922075c187085e15cc29283a501d6099422f87091aea005c082827f0a9a092c0bf80f509fa0a341c68f13043e0584329428d85aa1242075c3d501d6178c05480d3000e0a320a3c35508be09c42c481f9038601640af8f0902d210841fe8ef90ca63c4c203866d0476171c71c81471c3519b60618c8a880f21bc20387068ca70ff41aa8ceb0dbe37aa248c3fd06aa3d5c59f80b70d5e37ac675442187aa108407541878e12061c0af827c830f0e9410a411796ba14941bd83a50e1215cc217824d07c61b8c49d849104fe02661f1824d0a76117c283865302be2f4410f8b33022e061c04c8a3889230934384849104290d9638f83648cc71abc7b1465d92da233c4ce4653838619c4606464187c60d1e7708f1301d904960928a310c8108567528994809f0ea429287091aea140c01e832f0386057c0b48a31025e0c3c1a3804f0cf20cf45cf8e0505e20ca410a81fb1c3a087a10ac503016e3ad410a44258a7a00f412681c3038201ac7998a30884313ec0fd8bd108410c6e3a685e10635097601e832f038607041d6825d025e19442c886b70cf23e142128b75019e123c67844258a52054c23484fb1d12109419488348bd70d9c1bf83810ca5119e2b98043074a0ff4384846b1aea005c0af82a11e26168c11c85b3082217aa150c24d074a14941b2875b08ce087a070c3630ada038421082a11d6d194e001804f1a21171602185c488b312b4177834706550aee05b82bb00cd10a60e0827502be06ec07a440387521c2401e81c102be0c3c178845887eb12b401e8e89038228c42c882ef085219e216bc03d03820fd451842bb84ca3462124c403049a0924328417f8a7613ec16b82f0822f012c2008341030e01940bf82ba821b14ec0eb814d021a045c67a4651807a070412e830e8c83093413b8265151d0bce72786410ab60bcc11886628c83194432e86410ca6018433689468cc31ff43ef88250fe6018440e42f385e619841618a4c8cc70bcc33082c3125115463ed87f907d30b0c40d42f18a4a140c27d84ff1b3503862d2836307aa15b4049801f05e203842a883cf07d2305c19642f3928a08c452e41878b4a0264049818705e50dee5108cf306f51976527823112590dee5108525002e197453683b30a7224e42358e4f0cc60dec2ad866d125a01844a3466d8462022c5278a5f053219ae1ac8669989a34c21bdc411185208c40458a4d14ba0a641ac837a8cc7393c320855b0cc329f411889608cbb288453683af14a9194e52b8231127d19464b782311511193652287d30462249a323c9250fa208c45214641903a25941188a7e8bbb076403885dc8c7738a44b64631823e1c3a317c96d08da258a315c411133918364768b1f156218344b0462794ce159c546461b917a047c496402f805e014a306c11f1ba917ae08f87b08bc70f542f140ad9ad202b46b045e9895a0f841b1857105ea3a5419545e386c610822f0c5070e9a135226cc55909b10fd61ef8a0707ea0da433c8349077117760a98d148b8b053c0b5417f82fe340a2d6cdd514123934433459f8066050a2c6c2ef0231162600b81d28a670ffc289c55b0df5009e5ff816f190a009c41a416d829e05b226cc66b046a1ab2250c16902ce37da09bc1530a5204da088c4c5022111f6024870088bf00640eb814d1d5510ae209899c885312b4250895317190f1e12d89f286670ccc250425b802e048a025c3d91cf6) (ReplayFast.packedGroup 6 0x2dba0e9c2bf03a62cc453742bf83a6007415f42a794e62044118895483a7124c08681c3054204d40d085d5077504360e9810c81eb256411a881480f3107407a8078821b04341538b3114410a9e0868197803a188c179410d8566065c1bd80b386860ea416083a10f32028c1538cff016601bc35f811b16ea131c1ca810d1ad50db656b8ad2854f0d0c16083a101460ea43cc80b3003e2dd42638ef91ad60e5467f810d8192085200fc3dd0a0a12c41a1852b083a0db422c801f16ce364c0868311054d0dee159825d032d0d0e1d4803d0742070451882d707ee0c3c2c8867884bb0ea41bd4249849a0cbc59882490685013e12e804f0771065e159819707b20d2e24583ad030e00f431a81c106e1061e2b987990146122c0c382a9869612c41548d711d2d0f660cb8573003a2dbc2b9801d065b156c19643918a7612ac702437b803a34721a1c65116ea19cc74c4197832e0c6e59882c10636156c55f8b2b05862df218dcabb164e0b0c5bc4197803a065c4ac855b12b9065e00e831b003a35d41a18364809f065c0274365955a2c6c1618b688687156c24d8aa886372dbc2ad831a84bb0ebc124825c853f30bc1f8836d053e1132198c41d01610cb618d895c85670b345ae401f8306007c22682b300f10c6e40c823516e50c164ac8815046229da17ecebf0fad0bce4ae8819046229e2177c525074a117c17881430e7234e20e8c525074a10c422f814318260742130c3e504c103d66ca80f485c7159c40542cd803a2cc461142bb897a2db2150c01d18450a6e4fd833085233c4c10c428d99b210ea121c299150d07c62ae8390831b07c41aa412585862c92070c3e301ae038425b40779ace37e200ec589085e005c03b80050026029c00e86670d5618a436b812517961a1404f808702a2092c0e1847d0b620474215875082a301140028015008e3de40a180dc824b162403b8737003b00741d98125002e24e41d783a905e5049603b8013000a005c00e8bcb075e027c32a804500dd007603b80050ae6017c1a980430039013e28183df009d01de1bd8077002e16240928151065e0a7412b824d07be30947678215023e072c1108b39010a03b4063818d0866090a110c5bb0b2a06320a8c37b053a05420f5c0c90409054609280170b12054461281eb184a3b3c08f8753042a03f459c42159482156c51e4151824a005c2c48c2502a207ae36c855b104e021c4504151802e01dc0928c250b123b3c1108c5d02a214a40a984231bd2047c465829919b221445e6894082a3005c2c4821518ba3094767811f085e07ac0a8855b147a2de459c81cb082214542df84e106b20e9c5934215802e162410a4221844214a413bc153022108861d68017042b10bc06781eb984a3b3c08f81eb0ab628f45bc84110cb907ae520862b16f9049603b837b085e140c09283df032e013e212804e832f0a7429d86e3080504961bd829d00ee0dec1d78017018714cc044c3af0e1211ac1d485731aea005c09280c30112259c3408149832e24b2044c0c3029207ac04485ad153a1a0459240898ab615443068411133a215451b8089140907ae08f89670d02186c0cbc55b125105260a488bd11ee34dc46941498ab6154441688bb011223ca056c5250752117c3848d750a0605240564125875e005c05185250752117c3848d750a0604940a4818780b201ba0a4c3dd095a10a42ed4125802e35d42b983a90e1211ac1d780c3014610bc05682b7024a061c0a4829b1b41061e0c384db09ba1a6a0c3c99d0e9e27fc50782c3141904966ba870908d6049400b811f02920a6c6bc41499266156c49a4125824a1d3c20888ed0ab623c2092c8c50ab6231a056c50307ba02b42ed40c38aea2adc08f80c3133a104457a855b15f1030e5008a1705862842056c3a90a9a149422f8573002e116415d800700ce050c2e2407780ee0a741bd407780ee2d7204ac153002e17743c2893702dd01de09280ad06f601dc21785031aea15cc3848095096e035c0c3409580ee02b41bd8125049a35d42b9870907ca030c04280950a06005c2178c5518ae077c045814905fa05940b48b8f1c023b1c6e64149802e31541f2870908d635d426385730a0610bc126827704ca3b8c1738ecd00ce38043488d11180a052414c882109ca1f640bb8cc48293214430c85fd029220142ad8808818711ac00b80c2824b02b403b837b16ba005c6ba85730e1211ac14e85330187315462b80c306fa17ec30b84970cfa21442ae88da8187085414c841308222aba056c0ad06f6030c0cb83d90249065e1bd80c300ee2d746ba85730e121b8c14e818788d6005c0c3846b085e005c62a8c5703be189c04585ab0faa17b4166418798aa315c313837d0bf6185c428883311b2159c47640c381862d72075c1d91859030e217837b015a03ac6ba83690a56140c086819700ee15cc15b80170146030c2998186832f0da41eb857103d624ec2f28f37123e0882075cb5d00ee0dec2b9829d01d610bc15b801701463be40618059083e1c1c0c3855d07fd061e1aa8d8a81d712b407582650e1211ac2b98017030e153413f8a3105de04645d485330146065c19680530012161c2078d8b042b315462b829909ca267430d811f1cb1065e0c1842f05260af40048587081e10d430c8cc918ad061e25680eb04ca019c0a3c2ef032e0462075c7091aea)) (q (ReplayFast.packedGroup 6 0xca403e816900022dd41338df31c1a040c72a40019c1e399c6fa8e5f1cae38bc22882830046000203ec2df08d601ac2ac85350c72160466b8127093d0086050806d009e009c2b9801d00fa0294132834900ce02b40e1816302d209d407a82d707be0c3c33c80ed1b3e0fd43a5833d1d8e314428c806900422dd41338e608043383c6c28e671bea397c72b8e2f08a20084141800081eb0294013804f00da01f41328573003a03d41a4801d0f323602056c573003a00f405680f584ce030e1c1883c815b00743cc8d76814b01f4050806d004e15cc138832f05a602940b6821917a204444b48f08814b01041698219016e00640a1861480fb0284036804f004e15cc00e80a504ca0d2405681c304ea28c403e82d707be19e41a383410d5e14647b18a9704ce156429a80f50f1501f6013806d0ae60074061807c815b01b400e803d0a663202052c57304e20cbc10c8bd1014a02b40b68111803a07e46b78d7b1aca06446b940ad85a63c2400c81d70c49029616980ad04310286036804f004e15cc00e814f02a602840518c53187e0b5c01e832f1d4205741068213025e0dc46e583f51d6a2e5c28040a18ae60074050815d007a05b46bb40a1814215cc00e80a504ce04440af8cd4822300f4061c3831901029635a866281430284133832f003a09ea050c32f0ae601f600e8799190101b602783ad004d01ae5ba8cd68093131c1fe836b0091013e249802680932dd47324033803a07e47288e2d1b0601b46f040278186054c013803302d2010c00380b703f6344a019c0270186054c024827f0a9a00cc5fd83b90282389a019c0a5016d009e01380c30a52013c14e815304ca012401982751462044403e8d1503f613ac09283b900d60282092c34108d101f606180490066009c05b804f04ea01f45e88f13009200741dc850707b620d460680ed1eae0ca439f81179ee633fa019c29d0a52117c0a9801d04fe00f40b581431826001c01980b70b061abc39f8e9c8187012400e81170d6e030c0b481248187030c2478e26822f007424781168187007406186b702c204960678d4a81870074061815f022f033c66a40c3853a053400e80c281eb2064241879a8187123c06781731826352a056c16b016e026600c80070285009e0278049026e09f41dc848f019e0224014815d1c56009a044c01d19a901766f081911c59013e1dd8049853a02246ba84c70a5e012402783af01461c2400e805d180a05a46bb80e11a99017604485250a0635d4108852f00ba0122044c52f0092013c1d780a30a4a117c6ba8709003a045c132829d123e0224602816902c2041405881fb17a21cfc0f783af01850226024829d0a5e013c056811704ca149422f891f011235d404c805914620ebc00e8cd101ea25d419b81fb095103d666880a31096335c03780e18df60ffc25e86dc8133149422f8d7502d604140a180b1000e02dc0fd4089822e0a7435a852f00bb013c1d780a30d5e0c0c297804f075e35d404485130cc1012638483b5022e0124178805d08320f8c0a08099053a14946ba84c70e120ed41f1814108be140c00e80e107fa334c11c83ed0bae335c25e84b90249026612683b50a4a1c2437184af03a202640b5405d8092149408b8d7500ba131c1da842107fa1c2400e80f502d2334c3248cd681eb045c024805d05e20ed438480f504fe15340a0c04305aa248207ac5250a0635d4108821f076a108400e816b11ea03d202ec29d076a1494132845f1aea1c2400e891f00ba050413a81691f2a0d5466841418a4a35d40b58105016213f475580a5800e010a02ec52508be0bbc0a18549000e02c427e8eaa80931c240af803d0a4a140c6ba8117041a1c240af81610d6a09941da801d00ba029402480f51436172a07ac3fd0d5e37ac66940a584fe1534082829d076a35d400e817f028e0d5432c8d4680bb045c132806680930d8c11d401d802e012407a801d166218a2024c04901ea00742308fa300be01742664049802e03d4023801d0092068459880a505663c8c5e58fa309b2012402381b2821b2cc45ae40a581ea00745988013000a0504052809f0cde2f2c1fe810d0775050600e80f500be3e8c02e84d11662029c0a0848b03a60eb45e586551b2213645ba41d380be10041db810d8916029c022866f021a356a0a0c0f5003a2cc41dd83b900be193c33783db069e050200ec0f5003a1d0c39e40f5802e03d20d9cb75098e3b3c67f82150ea6376c1ca419784ae003a0c2c50504c105b61c18798825b157444f410d95360daa07ac12d02da0ea408680f5187e288207ac0f5025a1a8c0b640f5825a05b41d4810d003a04fc07a8561030904fe09f8054830b04b412e816c827f04d44cf84b3111206840a6814f030a141429d841d060e04fc151416d821a04b4150816d059a29ba0b6c16d026a0a7c24581b282db12cc09a8889029a070c0d085d5077a06840e1813503ee3bcc13e40eb8a5603aa096c10d03a6065c1d98223026a1b94245812d02da0afc510422383a6065c1d9801d05e5065e0e9810d032e2cc411183df065a2882111c10d032e0dec5988a2100ab12cc12581c30342192c169805504460c1c779437b83a6065c08683dd065a2cc411bc2370ab6384211bc2370c750cb625981350a0a068444485cd1d4d065e0cb829d02190bce19680f4857f06140d040f581ea) (ReplayFast.packedGroup 6 0x1c79a81bb0a7203a427883c91d8d01760d481bf0a72148427781b1003a0ea405d83b300ca04dc0d08d9f00b9068600e8b0e80bb0cbc00e8a61034200a47a9844900b906a60df85390a4213b40d8832f003a0ea405d83af0766140c1ef8017039a152c07781a9036507360328bf10a9d06fe00e82f90377005c11b41b1803a190a077c6b701dd02fe00e80bf05ee09a205fc32f017e0ea400e80bb036206ce0a58cda83630ea41d983af0a7204fc05f81a9865e00740df82ea817f0ecc7a9801d07661adc79a82691b3e02fa060c7a7044a1f1a05fc3b30d6e3cd41d4801d017614e41d7813f07be13bc0d4854b04a2111419a80bf00ba068205fc01d0f1e191c2e98a47149619946dc405d803a017412c80bf0e461c9423880c083530ecc5ce41a184d2052c12c40c1803a358c13480c10296362204fc09f0f55011e238804708f606841128a7c834f0c1423a82a6834311c423d89dc824725bc2ae894e81e314bc00e8123045901461f2825300a203c40d340339c6200ca0c8c9e913be12e44f2418795ce2ba2086c417097e05dc0e6810c82ff2e2c066417b82b2115c75d417584a63a6a0b6c16d10ea205a0b6c46f0689058e00b80010175056e16e86b682b332d40ac82d91c11056635b8d2881fb03f4104414d97c608220a1cd7505a6131c14740f181e205d4139413f8a42149c1dc406d826a2f840ac8f8f09de04fc29c806d028504fe28284b3027e04d40ac8f83029a0104536414d8496070c0a6415997c204fc244815b049601040ac415b891228820acce990779055e2b08872829b153c19381a8828720e41dc413f896613dc29d84ed09ea13e429e8543036204d47c784c7016204fc007817b035205a45c3413f851e16ba073c50500a2150426540db8a0a0e42066cb7d0ab62de2059c31106aa0ebc15b40b18a0a112c29f8500813f1e5c11287ca80f30e24768405d9b860b2c6df404788f611c44b040338c5e256a00fc0091eed00567c981fd0f05004e1df83fc8023005c29d801d002600041d4801f03860d0c02e83a1014600cc00a8013002e14ec000801f00ba070c1a1827504ca12ac05980410662063c008401f802e14ec0098001002a099401e83a1008e1074255829f058204fc058801f174a01e202ec52b04ed011e00b853b0026000429582770026005c29d8001007a0e841d480a3003a00ce29983a70065004e5e58005002e004c04f8045008e007439f8682802b005402e407f92ea180a02ec0170a76000400980b71e6e25ac5f44033891e033c6c14015802a00cc13c827d0a9a070451d865f00cd005600b801505a63e8c002814300260ea4197801d0742195404f8bc31ada08747bc403381ce14ac1d482d3065e005c138801d03f20e8405180cd09fe13ac27e81d700fe143c25586bb1e1212a41d384c50066123c0678e0d00ba3942066c017065e0e8405182d301ce14ac138859704363b8445380cd04fa00ce0a983a9002e00740af83a7019e360c11f80db0065052600e86ed003a269411387dc826f04dc0938e43003a089c76d4137826e00340a44137824e005c09b801d0ad2262c11387ba826f15a448b412f82ee045608a8244824f232c3ed812f140a2af40e58aa3024e0ea44d18e3d044e097c5eb85c30e0a04da093c127026f0ebc5494127824e04be00b8928824f1f6c00e81cb07521b3471e4111891214e2086c25f048104260bb861d0489040e002804281df03cc0778073126d03d66678cd307823292061c10b002e050a056c0cd09822e92052c08d01922ce42dc82c48143047c2cd40418a0a0102044c3131c8d01f63fe806b8ab61fe2034c5670efd0156554855b1559013e13481bf1735012600383e6808312c4742402d8fbe207416187fc80470cec267402194da000600e80010042122c08683ad00460d2c1338089004e058c01e80a30185009e4cf8036804730fc5f080548043000459883b9004200040348023004e00a400e802300d2099c00080210582009c0208cd4804f0f6c0138f530059010654b82671662007408e813b0886042404285350c7216dc0f38716805b14140b58037096215f460681ba804300840004023800205340a9802302ba05840ac802d0082267c01b8049009e00f402a81868093267c01b8c0b166200741d682ab0e3a2eec001879d009201cc142402d82c205640a98b310d6e0ee46058b31003a01f42638b751a99008e0008b310a0a008c035848b051600b4051856b076e0b5c130830e80d70004034826700d6022203ec03700db0abc7c1406b803a2cc41dd814f02b600dc2c88cd080d30c6c000403989560cc2011c14f00022cc4011848b051600e403483b700d618d41b8406b803a2cc42458267076e0aa401b8d0f1a9501a61a5804f96620eda01cc001004600b65988a2c8047000459883b9029a0004010803f07b6008c013813b02ae000c3ad843f042609f2013c2c7006d008e000802107b60cb40a98249000200841ed832d02a60534598801d004609f41068213004e05cc09d843f0005009e1ed850502b60b1c02c8027087a0ad463240278072000a011c15f02ae302c263806a80432cc41dd4001803a009c1648573009e01b40508021010a028c2b58291187e0b5c01e83df061e09941a3812f14620d241fa8dcb005a19e4771801900d207642ee874b067a050c10f850b05f6)))) (q (q (ReplayFast.packedGroup 6 0x2c32115c017129a28745a68229154200741d883ab144e2b8c58686fd101108a65a582290ac22d32114c229161a35d41618b42845320241d28229167a005c4a68ae305321be46ba85fb16962f245a142298a460442113c3111e95088e0608f630452005c44541e198aa25fc11f41b187e60782028c08500a105ce2a583291f1a03cc0398078829300c429a41398116061a065cdbb19320dbc09c407d80ca1632002c0051091011e023822714e2011c11381ad18aa064403e848d026e0ea406582c31289032e2ad82c3128d01f60c88047044e06b4242822312c1011e0608173090a011c00e89dd139a011c0b9807d046206c406580c108d600741d483af0292122424289bf13a6375408f829d115106c6060801d090a26620a4c4851365032e023807d046a030406580cd090e0522065c0c1091a04da023c173018212340b98047036204dc1d783a90182007424480cb1a4e275a065c0c108d6007420880cb138226d412182d081970074065801d00c23b120d8c17300fa011c060801d091206c44ec80c1091a04dc12883a9003a0ebc11589c284a300744f441b18182123409b8489075208c400e82510822156c1f989c1075e26d404582990361094600e899705f221120b9c01d00fa08d44f3807d046a05ca03ec0c1003a0944484807d11fe12340d642519aea06b203ec01d018231540d68489075201f448383af120601844804249810e31520f0c1e118310906251833f094d0486257853b0241023e1d0808e847f078462a423b93ea101a11cc0f91b4e061a11bc3d11bb108b618f8354845701844dc42238ab6259210dc55b163d085e2368471024d084e31c85b703ce158460c4211802e00020fec16d002e00cc04580cf037607f2106c21108f2083474542118422085c0558b16842311bc2398217041b02ac31641fd8bee2bac577416d82da206c4088479019907ee6d58ccc83ef259c0188bda8043005c1d2802083eb00745cc41f387ba3b3425a8e4f0286317a0f7c3df0b1505360a68ddc83b3072435941438a76050a0ebc01d0d850176297805c815f130c057406d826a01b401b41d58ab6049a0e9c5230d79074603282fe839b072c08f82090b7616d430f8f2b0d42154c78241c7838e218c44641c788e211d444741c58f12229404588cc837f092c74d41bb875a0e7a0d9c2ab003504c60db813080bb01740dd41b18a2e0d6438641ad802e30920d5c0a30d5d069e00b89508343159c0c8c0c10322089c00a8dd28323005400b8c5481830054023c047003a274203ec0171219017600e825b0b1d011e00e855d0ace27a200ac01d008e07d4023801500ba3dbc3bb405d808e01f402e87e7008e17e202ec1910a7213b429083af0766011c00a801d07ba017437a838f034e030405182690296068411286070f761f142388d8880bb064429c84ef075e0ea402380170342072402e87870fde1fe454c811d023e0c0440a405d8322011c29c852107660ea4764805d0353156c40e41a1808e3e5a060c0c10f2906462c480471ec501f6023807d0b12208c00e8017034101f60c881a70a7213c429083af07660ea4184804700fa06ac2058d090352198440c41a9861204dc15b834f066e0f240d483ef05861fb44088295038e39da0d5c047061204dc03e82b707d20c2476b87e1038e39d20d4c7f510061fa440280611001069e29c84ef0f6506462c480470322208c0c88017008e00740d0c55b0d9d064600a830900b2005400b83af014601bc1ff855b002a005c1d781f2808f00743798017008e06441d48c248323011c1d48227032102fe3cc8e82808f005c2c48047017e089c4b680470b1202fc1138c3c832300744f38173803a3b7205fc01d0b1208f4023c047003a02fc4e080cb8ab6270a05fc01d0d82011c05f89dd0ab6277a05fc3b300bb0b0c09b4047876604dc11380470766003402e89470ab6251202ec0ab002a0ebc02383b3001a028c360801d05861b7405d8d630596357c6ae82cf18f5011e0dd83b30a72148400b801d008e01743c7898a80bb007402e823112120b0c481405d803a26441618998808f089c115891712320b0c48e4015803a06a40dd83a907660ebc00a8e3d002e1e3c32689170f76369c4c54015835206ec1d9801500520ea400e80bb017e10241d780470d5e168c00b805d003a1e1473d80cb0456246c49140cb9206243c1f7890480bb00740ee822704621e144c889a11cf60fbc4c94047835206ec1d483b30a72148400e80bb002a00a402e804703ba030423a809e81830074060405d803a328c02e8097044a011e00b8046812f1e8c16187a680bb1efc16187c6808f1e441618794802b06a40dd853909e6032c1d9852109de02fc00a81730d6e0b3c2248137008e34fa00ac1a9037614e427980cb0752007404b80bb00ba0ecc29084ef017e10240d781ab1d2206b409b834f17fe19142248047002a06840c883510e32155c0ea4047803a011c0d341a1803a39cc34c814a812f06a40dd85390a420ecc04b8253038a00740d08043001205547134097803a0f7c02e81a903760ecc05f853905f6148422d8c0901e6183c04b41a9807a2f2c518805d803a019402e826f065d017602e833907be0cdc0dd853909e20f24290801d04da003c0d48065161e071412989e303361a3a0d4c05d0672019402f8349066e0f7c35b80431ea6) (q (ReplayFast.packedGroup 6 0x17474d413580ba164a098c05d0bb504ae02e839c82270174700410b80ba3812073c05d1b51039602e8f6a81af0174265407580ba01d2068c05d1d4d02c602e8112813b01742a7409380ba1402025c05d037d00fe00b8046806b29044b88b7311fa2e0c12285bb0b2a062a014cf13016e0d9c1c6401b80ba00d404e4003800600a401b400380ba012c01b801702fa14bc049853b083a28bc09d80031ee20e841c4852d090225ca001c17d006e006c0498a2f07b6005c025803f026a12ac056813b05c210747d1811d0de601541d0850d00060a4c22180b1087203440a2847f036216ec2f9855906162b52068c88b080e1564485847f104902c6255841d026100fe38f803e8007000c2d2810b0481024e2978b5d074200dc00b86f300620474286827a803700dc379801702fa0abc00d811d0932318c13d404b82fa035c25580b1006e005c072804b049a039c2218d49054a3e8c1f18a33012603b4068816c81cf02c40be80d70096036c1aa80370de625cc0b38cd0809714bc53780e502fa035c7d180b1006e1bcc00b80e7054a0ad4221812b1466024c02586b9031e229c713404b895610740db824101a2012c204837919a104ae0be803708861a7a073c17d01ae3e8c01b842702fa0e8406b8973003614bc01b811d0de6005c7c080850902084c1b040e580ba035c1f1817481af005c37980370062047429785590ac2309471985a713d102c602e803702fa14bc25880e70ab2158405889f317023c0420c80d71da628fc0bb8d8700862e4a058c64f055e03940738183025500de4f9817d03a21bcc00b824d006e0f94258813d0a5e15642b08c2516ba061417d8e8909d238cc51f84f9016214d40cb863883a307b40be41a787ae01820bec26113e5051e02e8d3d09a903ee02e81731c09033e032814680c303ec03080cf05f105361268ed50309033e0678d75029a08a42ad8b40829b08a406780fb1662005c00e80610ab62cec4a58a25187e05f402a88d5023e05320bec229019e0ecc2ae8dce82f311d402a416d883a12ac1208ba503a202b2098c241026205f45d240cf819e0e52041c3ad00a90186030808302da1f020b2c29900a90186030805502f20ecc0b240618106018439085650106255a030c179075207541d781e501ee21b40d38da710862cc449c88871106018444241e582f20ea40ea83af034e020c52a8da7132624e41618a6283ab020c1218a58834f005c041897682f30944041c08302cb033c0b24083810600740d38179166215cc02a8259144a221c570884f167505e604183b100aa0e940bc893904ba2c141618b2e834f005c62a8179802e08a46f28083003a0ebc1d9805504522cc40d389390022131c00b80a3075205e45e08d8500021d740f2867b109e1b420d3c0171f2e200420387e9109e1daa0bcc087011621b20b2cb490106156c115408384b2020c0678b488107005c12c894b04b2020c1d48b0904b220140b282591b4e27220b2c25901060ebc570408382ca015400b8083074a148c12e8c55110227140c387ff0392011c23b8299034d020e0bc80830451069e0888b2c82f32c142b38b088107157400b8c55110227143ff81c9008e22ac2da85c1010619b20b2c3b107660eac0b282310452069c2ae81790ffd059600b8164834f157458241798aba08d20b6c569100905961d98c54819f156411440cd881205e202ec05d0a8e0a2a048c82501162c0202ec05d012205a45cb40918a0614241118c43019e2e5c0ae81590122115406640918122140c28482231886033c0b2850504ce02ec10641658a0a140c0b640cf8a0614241118b9709ce138c0ae84648123024402ec509008e1414281805d1ec502465cb809109ce05740b48c068123140c0678a6f0a06141404883a7091d033e048850502d21424067805d172d033e048816503861414281848f0a123d8c0238c01074e339428183a7019e047c46f40cf8a060e9c0d340918a0a140c28481d5050a0a2c1478033038607f447380910442079a048c5090a0a140c147803303aa0a2c0e188e7023e140c2828b6f019e0e9c048428f850a310a145c50314410a162818509044507565c5850517ca139c0ea85451e1611bc1428c610046316a142c46f1886140c284801d01e2096c25e8e10824f049c25f84b916e10a0e1418b6283ab00c42638c6103aa2e2a141c44f16c9075601885050a12075425f84b916e203c462141d58a061d4a09bc2b91131049e15d8b6a8107145c12f860880ab07544658d75156a049c61988cb00aa2cc446583a91c7a39141d78017024e156c1414055802e020c14e80551196049c09b855b186624b430d83af166e39140458a9485072a5453289a682570f942be82af027604ac6d2844c841b08345e9427b8a6a18e42db8561036314bc0d84277895625cc0b2844a836306c4613427582ca09f2139c55d112d09c603c8e9284d7146c135421b84362c820f2cadf09762b820cbc5b7048a02141f285cf049a010479a8319032e0792136c52f16ba1584133801d04da38d429a426d84ce00742ac8561104a14d400b8c2704da0e84580426d8116135a130c25b17c909762ae822884b3156c114425184521574426424381ee21e20f0c56303c1088e0238222846b369c4e242318fd226c4436823915b108a600b894d0456272c50e8b4d04522a841d583b11bfa) (ReplayFast.packedGroup 6 0x355c0c14055802e01540238f97075e0054244846b0766003c05b83031cb6059414640b7802e01540238f97002a122414e83030137047c766409790221e044098819021a1e9202bc0b9034501060208d8280ab0ea41d983af002e01541ef824d179603bc01e832f173208444894055875e005c00780a3053a320478e806e808301546be8bf7190100fe00b8532801f080400b800f0a6500de0c981be801f021479a8c3f07be00dc206824d01da003c085803f064a0e9c1d4802500ae3d94003824d01da04840e88399037d003e063853b09da073c61a800f1dee099400e81851e7e3c3c623403f9796084417c4037810a0f7c12680ed018e00fc01b832e807f30fc5e5801d007a28c419e83f7042213b40e784531e1e061201bc257010a0f7c12680ed187e3cd477b81990216025c08e8037004a102431f4037810a042c04b811d007e005c61f820102020f7c12680ed018e01040008c25023e022c7968036812f005c61f8f3507660ea401e809708121adc04d80b700ad08061d78085075a08041d783a107b63cd412686b701da2f440904201823a080404383af022d080600b8e36817b02f46d841ff880e1dbc3b187770eca04343b841fd8a761d2477b800e83ef157c0b641ed85563bba050c18317c6028209fc3b9027e14e20f4c3dd17a9079e0d381b7038d0156165805483cb0b0c02a41e188f601520eec3bf06e507561df8ef883a30efc7634061879601820e3c3cd00c107161e7806083770bb403041b785ea01820d9c3f900c1067e1ea8060832f0f4c030419386d201820abc53d00c1033e25680ce82a30a1c113409f803a027a03ec4ad00f9052616d8ba88283107413b407f80be01fa04fc047013d04f616e8140817310bc0cf40198032007c05c812080c72c0c031825f006d04ee0ed842d0125016e0e581c900b500060008d1c806b000401a4135800208f2093c00111cd04860008662823b00047b141018002071205fc001017d03ee000836c81e300040a840ad80020852052c00103d102460008b74811b0004342406d80022c9a031c001136d016e0008988806f000450c403191f2000600089f2804f39ec030401b824e0a0a001c36300c10006517801b002e000c1d083ad004e2fd4000402780360f6c133858909ee31140a08b988007006c00183ad0036000c01383a30035009e2c4850d0036000c03181b30a6a18e42db8027023a005c0f0401b803601b4018401b945e15642b08091006e04742bc85891c6627a434a85bf0c7a05240188a3f012200dc09d811d151615e429d84ab015a0b844f980db113e02340528061003604d402d856b00dd02462bc858904da18e42db8561147e0244122403180622f92041c5691631018e2978031088d01465608060806303c402881b7006208741e38c3f02020144018821d07c606dc129826d0c72184c09e806302022a045178675010500c608e8031036e0404090811d00c604040c9826704da18e4309843b052e01541d6819304ce09b431c8613086e13742db8017047d00c600b8031078e09b431c86130b6e03ea083c5a500c104061e38a8b04da18e4309826700a206dc4f98063072e047461f821c80c7346c028c15707ae14f40db84b5020e018c02881d10ac22c8a031c05102ae0f5c29e857903ba0f1c13686390c42184c13381b7096a104c33e8bdb052604740808565013a092c156816c80a3055c1eb81bb00aa15e41e3826d0c7218842c085b70c2618dc13381b70a2218140cb855900a2104c33e8bdb05260474080885700c6137c43b40518ab2065c0e88579078e09b431c85cf0b6e06dc2b0889b00a228da0cbc55902ae06dc0cb853d0aca158c33680d113f9065e1e3826d0c7216040dd80550c0a14440ab83d70a7a15e42db86130c6e099c0db84b5039609140428197082619f42b7829306ae0d3404e824b14a9065e1e3857904ce08bc0ab83d703a206dc25a853d0aca027412587c882af07442bc83c704da18e42ce85cf0b6e18dc0fc8309036e01840e3805102ae065c1ae8413082a15642b2889b019208141e2826305ca17bc2ec41578af20f1c13686390b6e071c2e781b700a2055c047856110fa15e41e3826d0c7216dc1228087011e15843fc4157878e09b431c85b70af2071c12285cf036e01442c081bb00aa01841ba8157010e15643f941d18a5e288429d81b701a228ba0ddc1b7037615e41e3826d0c72173c2db80510ab2159461f89fc837715e41e3826d0c7216dc0dd8245038f158473641bb837615e40ee8382836f06dc76041bf879201820dbc9f304b6099c00e826d0c722aac2bc41b18d4a0182078c0170ac203c20cbc511048d03ee55381f6812f01542a585490a7e0ebc5e580fb065e00f40778097035e16420c7c29500a9062e1ae8eb90a3618020c2c4f90a7600746078c1c81a312d41ee80d0820f20e404e4097875e025c33c80170146041a04bc185012e29820c2c9ab003a334204bc3a9075e0614668851f012e260c00b81078a66322204bc01d090a025c64d820103fe041c66d41858752334464d851f003a121404b820103fe057c66d803d04d1060e08f81e682fb071c02a40b7800e02dc31f8cd1195e32240ef8f9682eb21ec42081d9105105b60b68a5c80a30824122811d00a105b62ad8a5e80bb017472e416780ba380a0a2c05d192d022602e8088827b))) (q (q (ReplayFast.packedGroup 6 0xec40068f97075e0d541f08035053a12242358643019e09f40af820700b1015640a87730ff2206c02a80c90822062a02acdc71019007e00c8005020e0ec400683af011e0152002c0190762003401a8005011e007c0fa8210803f00641d8800d006a016c14e84890af6023c24283870702007c29b83af150a018c0af81c11aa601fc13c854b0a8606340728cd1008e038c02f407f8032016c14e8035090a0ec4006801f091215ec489806280db07c46e9405580260152031cb0704f9016e00c8035076200343848d750a7213c4277829d00b604145dd8445071a15ec00f818080b7006429c84f10e120ec400683af011e016c35b804301763d4c3a6810706aa018402380bd0081018600983550096356202dc01900b61c24489405b80320a7429c84ef09e235d438480350762003413c85a90a960e34222801f0af617d202accd100aa33aa01ac019006a09343848288806b00641f1824d076200d409e80431e4a3b9a01ac019049a0ec41d7803500b6179c1a9405b80b6334201ac035011e0354108405980b21e9202fccc31972326c3198ca880b7007417c40598f521de402d8188806b006401a83e3076200341d7808f09ee055c1c680131ea6016201ac01907c609341d8800d075e023c01a89e302ae004c5fb805997322e8c02ac047009500d600c83e3049a00d43848389076200341d786c117ee08b402a805900be334202cc1b900b2132202fc01901820ec40068047011e101c016825f19b5015600c83b1006a0f8c1268389001a016471340358032121404785370a7e0f8c12683890f860dfc1d8800d04222fdc02a80590069016e3bc811f0f49016607981731a5d015600c808f0a7e0f8c12683890f860844220853706fe0ec40068147026608cc0a24035806a31a2025c04b13de203a025c3ef07d61fda022c485003100de0cf8036807b06dc25681e7038a13ec1994039836e2d9a01bc0d3038900d6058816a8067022c050401996ba0004510401183660ba2007c137112500060078257000209f2007c0b700aa00f40228017023a011c0198031002200f414e8019001e00d408d80a900dd00d60cb81c701961032019c0b90b6a3cac0f580ac8063015400b8c25053a015408e803d0022006400b8047006a04d402283dd00621d4c00b8047001e04d45ee8ed30b6a3cac0e48033015a126442c8f0500c60a4c23b4031801e2f742da875302fe105c28e83570b76187c048849505c206fc0d2835b007200c201ac3dd00aa00443a9803d008a005c14e8019023a011c00780350122131c6c28c47000a028c1d08210806b054c0078ed3017202b42da81771e5604541af8257018e032471580608023005c02a8c2500b2004401e8045002e015400c811d008e003c01a85bd0aee04d401b80310156031201bc00f07ba0e8402581b7006d01660088055026a015414e803d00b202dc07d801700aa0474023803d001e2f742dd85f3008a006406f80bf00de0c3406383ad03623d4c1e08c788097011c01a8c5d0b7a17f41bb403d800200f2022c055022d00e61d08c5c8033000400c827c806b016c0f14019802e000402a8019007200d4612403987ba03440258f8505cd00d600c8055000200f408e8017008e003c01a825704de016c0de81b503c616d479580ad1da6045c78281eb0ea612b40db84a4806b095c00780110ea63b4c09780ac80330a7402a8017023a011c000803d00b234ea000c01700aa309402a8035038600640e08017023a011c007800103922f742da85c103f200d402a8017023a011c01c855b1a5a28c41fb834100da02ec0558bd70aa636da01cc0350382005c02a811d008e34ac3a28a3107ee02ec0528db080033b4c09a8011015a1d4c79d80fd08c2047c0004035806a0e8402a8c5d0072015407d800f00aa047401a8017074e01142ff85bf008e02e46124045831e0df201ac0390032070c00b8055023a011c0078045011a0f6c206834f066e017c03f8463173208440b1864305121abc1758cd70b46152c59f8557041e00d420d84810889023602a83b8808b006400b8055023a011c00783ad090e011404a8bc11b06029c10840458072070c02a801705f2016405f40398032070400b8055023a011c01c8045179628c40f480db12260cf40a980d90421011601c81c104de006400b8055023a011c0a980af01d6034c06d8045011a001439f40db838228c41fb81e8815f006429481530382070c02a8017058202bc51881e9042213d409240af811a0014078403987ba070402a8d330b22103400c801700aa34cc51880af07ba07040e1800f0e8a0cf4197811d008e0cac2588033800200d461287531da6073405640198386015405b8ed30386006423580db006601546a48017023a011c0bf81c1001e3c2401c87530122105c08040db80aa005c08e8047006605fc0e1800f09561d4c04884171da604046124019806601540e081c3002e04241ed810b021a024406d8d990022050401c8bf707420064784410d80aa047400b80471cce05a466b410b8c16008c20641098066015400b811d008e003c08480db0146360c0b48c8082130154048875302fe105c05b81c3002e015408e8047001e3b4c080c109015902e60078245015902de02a81ac806701540e18017023a011c000817f001e02dc0938033023e08840c140b7801e30940008ed3023e) (ReplayFast.packedGroup 6 0x2e4203fc0010afd01e60008e4e80ef00040eb407580020952038c3ab003101b629b801880d3149400c40678a460062032c00114f5018e000816c80c30004529405f80021f3a02dc0010f8d0166000879e80ab14e400c404d84a6035c079809d009a1842029c54b1a6900e60008268804312b401c40058002005c010809f0ad200040108017013e0014725404b800200746f187c4804300640108573000200140a58cfa808325242c2802b00921a742a589fb17d500fe00d8165093d00860108cd0807701e44cd80190a6e10f403a4005802e011c6688019000200141d98a6c800b005c0238005017a3d4c6c040058032005c02380050756008635b8d46800b00640008017008e00d46c0802100760ecc00280ff14aa022c60d403b8042005c02380351b022f4435b80e90a65008600c8017008e31041d783b10206008405d403580e224dc0478f12805f00045364029800230a2011c3af0031003600081f680170ecc00c400987520062001ca5500030064014800b0002022c017848d001a005c00180a3008e360c004804109a635dc6c28d810382008a000c009000237442b38009800200340018009030e1fbc07c8872801300240008eea80130024000838b003200d401780030052074c0008239162100d600c800d002e00bc02380290116074c00488470b3221f2017c001001a00bc02d80190002000c6d784891846000c0008c570032005c001800d000200bc37d8daf08d600a40b2837d0bf6185c4288035053a1e1a01ac003002e003401786fb06fa17fc2df80290012011c45583fb130d00be2ad8019001600040018daf0912003400b83ff005e00ec611402f800201042b38b568017000c0008c56801300642b98009003a000c006801701463604001800d007d00260008019001a000c1aa8009063a0c84188800b051217242a1824b1d2a0d4c04080cf038e36bc00c8d7504fa00340148017000614dc13a81690912039c024869d16c210b40ed813b03ba04ac0d5840703fe025c04d80dc80170d4c006835500120c74005801d06220ce4017400b80321c2400e835500120c44190831d001a05a4066860f0292342c1a980811aea0584067873f00160562004c01906aa0034004835300ca00d413f828902d21c2201ac24b0251002600c8d7500120d54006854d0626069c14481d51d2a007407a400986aa0034004854b062a0a2474a801d005f0204007c0f5038d0026004818c80173534007845716be2252004c01906aa0034014801700060c8c1e183531d2a019404081c71d1e03d437a801d008e00bc02980cf0c860024003800b02aa076c01a816f085a11ac29b809303ba04ac203809700b2026c140403b82ca2ae2018c4890031009640c8631104900460b2877a801b093413f81c300320044006824d04fe000c01880251ea6080c0b48dae80630064008800d00020d5400b80031b5e12240188003056e00041aa805719c100c60238cd08023093413c827f035e0042006c24d04f209fc0d7800d002300642b9826e801b0f941268279002e000c077800d003205346ba800300620ed42918017049a0f9470b86e304f209fc0d780550076012c0e8801080ab006437183e5049a005c00180ed02ce3732025c27904fe06bc033803b03a2064c0dd81be8077044c14440378e36077c03b40358032044424484ef1f5500a600b800118a9001609c8c548007000c01a80050cae00640028003070a092c01489e3033609fa002c29d000900a60a18018801b07d477b400580320104001838507120dfc01a83b1001a0ebc0478029007600740238f97045a07b41aa80b3056207f420381cb0096030c04c8147131a034c01b8537000a0152025c03b000600a41678019076200340238f9700060e2403781df18d501066ba80188077000c01482cf18e100a6014803b0f0e006401a83af11ba03e4416403b805200ec00c83af00d2006400183890762003404780470176017a01dc019005200d41d7806d0076012c043855b105d00a600c8003052600d41d8800d075e023c020801d0a4a1c24598845f08d63da4036802900c23e5c2038ca105c500a603180291dd501b600e800307123602031c88f106e328442a406180960064598801d00060e2401a808f188236046f88211010e047c33f404b80320ec400683af18a9010600c8d7500060e2401a83b1001a0ebc031804700961224020806118aa021c3838e6102f209ca030c123010e016e09687068097006403183b1001a011c04780031aea0a4c01a83af009611ac02d806100da25840f2894480db01b407c888e80db08dc5fc8087108d018662a89cf046e2d3a02fc0bd1b01016e00c8063009614dc1d8800d008e023c0018d75070a0e241bf8035075e016c62081471be220ac0f281751061016e0238c55010e3602025c019076200340238d7500060e2401a83af008209240be8e608053021c09140138026205410b881a8027078417e400583fe068439f400380b600140b48bbb0026000c09e40138032016c1d88005001a05a40098047003f1adc69d4013803200141d886b7075e023c009804b176a006404783b1000a040c108801900b60ebc047804b00260ec400280bb00be05a45dd86b7020a0cd4030400580320ec41d7808f000a007c1aa83e100521abc031c019075e01b202fc019075e0ec41a98019080e)) (q (ReplayFast.packedGroup 6 0x14047800b001202440008026801b001401780910002002c01182b7000600740c7801f1999001e001801700f2022c0144001805600bc002808f002e0f740008007098e01d409840078002001c00b802f000a008c051808f003a32040708020800f005c01780050046028c047809b003a05a400a80e11c7d0006002802f0122023c04d800f02c2010400882190002001c006401180161adc0048017006a2f44074400d805e002c35b8005005e024404780230016004c01f8010800f00bc0028091001e010400586b707ba04c400680530086183c00381d101d1003e01783dd0056000c002800b003a00640b2801b095a33440078095000a0074663400f800a0074017800b0006059400d802b001e3cdc04b8cc6801f00bc005840900122f440078f651e2603a2010c005003a335a00dc0050122023c00e84c70036335a00cc005003a2e64010855b005e0014047802b0006024400b802906120024002801d002e0094050801911a223b4208808b11663d6c13585b4804b001404d846b003a00b4045802517f22d92016c815023e08ea012c005003a00cc04940218056000c0028091011e007400b802116f620945b888fb006625ba010c02b000600140178091011e0024010802d011620743fe878b080e0d640e58024805b00bc002808f00420244004802d11e2234c33588e8805b00140178091011e026c2358009001600745fc8364804300bc004800b002e25940f28946801b00ac03e84ad005e0f74002808f001206dc010803d023213f45e8800c8057001404d801d005600b42508036805b00bc002808f00560174263802d0006024404d846b0012002c01c80310036125c30c85fd0076321c32d403b959a2b5425c8ad0805700b40018005005e0244011800b003a005c05183ff00560adc6be803982ca093a015c005005e008c016801707fe028c001800900d2117c048809b001600741ee84b5007600aa016c02f0046005c0168039096a144c0178003000a00e4005800907ba00ec0118091002e028c034845f01360074015cd7d00923204167802a8077005c00280230146024404d800b003a05943468c8102d2005201cc02f000a008c0018091001600e402b8165031e018407b8868807300bc00580050122008c15b8017014600742898d7c805b000c002802f0122023c04d846b0012002c00e805d098e00b40b28031007230ec06b80650076104425f84bd16fe2c8a01dc21b06b201fa01cc0050046002c00e8041056e00de5cc80d680630014011800b003a311c72b80d7056d00b60178005011e017426380030122008c004800b003a006c62380d7056e395c0c78027958a07945614003805e008c001401f800a026c005801d0d6e05a469d4015800a00746bb4001800226ba009c005003a350a008c005003a3532007c005003a003a006c00500d2053c10f4005802a007c006801303320e6c03880090022005c02280b50bbe01ec0028355004e2e640958eb500a203d418b808901d20262013c0170026027c00480471f2e159c03b401f8026019c01880548023003405d8011001a0014353800701690056008801381760032008c06700a90036017804d0022008c00b800d0a66004a006c023002e004400a83ff0012002c36e81e50019005600b80230022028c0058015002e008c00880a31901005635b806e802710140c880310071004602680090016007c02780230022004c01882b7002e00ec036846b05261abc7cb8019010e101c07382bd1e92031c10285d10be22144181401380f2007c008801519a2102400580090046005c357827102a201cc07a802680230134004800b003e013c1ef8023002e004400a805509de00b401b80130d5e377c2cf85f4806f3eac22484451f12152c7744013801600540098cd4805b334420481ef00ba016c016401180620134004800b003e013c1ef8023002e0014204804b0d5e3e5c008825301ae02740798057033a00b401b80a48023007c02586af00620c0c00f804b0d5e0134002840900be00442b4805880bf008c0058017013e1fbc0b2802c8023007c02586af009a06a400b801f00961abc7cb804d000a1024008822500bd004600b8f970046002c01681d90021012e026801f0062001420480090016013c0118085007200b402585a319260e4c031816515ba156c0ca40638106018a02dc0230016131c01f8cd68097008c00b8ddf00163e5c02b80d70032167c656811f060500b6004800b03f636b4729839300d600b201cc0230012002c00b8047013e02947cb800300960d640b286690f4e089402d401f880a005c00f8047032200c402080870071010600586b70046005c167899b008100e60058017003e011c202819100623e5c0258023000605940b480391c81010602082b6809b008c004800b18d9007e00f800b008600240118169027e16847a9815d00721adc1ef804d010205ec0468d40803f002c00f4065814e12f425d856900c9029e5678ad5097e2b2a02fc55b00bd00ae015815b053501fe5f6807e814b018c052855b138608944a340a580c6270411289448143239406b8ac680c305940c78060803307cc00c40018002082a04fc001013d013e000804e81371c2400c409980020ab204bc001021d02560008bae81270004311409196620062047c939003102360008722810f00040a540818002) (ReplayFast.packedGroup 1 0x2802f0012002c047800300560004003800d001e05940088171118500460058005011e026c2358009003a005c5fc892f03ca24c2007c00d005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26020 : (runProg 6 (evenMask 217) (s26020,get4 s26020 0) p26020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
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
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h35 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u16 (R u8 (R u7 Z336 7) 8) 16)
  have u4 := (R u16 (R u8 (R u7 Z339 7) 8) 16)
  have u24 := (R u16 (R u8 (R u7 Z342 7) 8) 16)
  have u40 := (R u16 (R u8 (R u7 Z343 7) 8) 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s26020 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4877 u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1349,(R Z5522 u93 93),Z1349,Z1349⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6362 u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3716,(R (R Z7578 u24 24) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z431 65),Z5029,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5647 u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u84 Z2696 84),(R (R Z6738 u4 4) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4108⟩,⟨⟨(R u16 (R Z781 u15 15) 16),Z5317,(R u16 (R Z781 u15 15) 16),(R u16 (R Z781 u15 15) 16)⟩,⟨Z1920,(R (R Z5787 u120 120) u127 127),Z1920,Z1920⟩,⟨(R u121 Z2964 121),(R Z6892 u6 6),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4544 u120 120)⟩,⟨⟨(R Z1073 u93 93),(R Z5425 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u108 Z2166 108),(R (R Z5870 u120 120) u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3427,(R (R Z7132 u40 40) u92 92),Z3427,Z3427⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4900 u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1392 u92 92),(R Z5559 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2542 121),Z6470,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R Z7634 u24 24),Z3803,Z3803⟩⟩,⟨⟨(R Z488 u76 76),(R Z5056 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1743,(R Z5686 u127 127),Z1743,Z1743⟩,⟨Z2766,(R Z6763 u4 4),Z2766,Z2766⟩,Z4276⟩,⟨⟨(R Z885 u20 20),(R Z5349 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1963,(R Z5810 u127 127),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z6924 u6 6),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4624⟩,⟨⟨Z1124,(R Z5442 u127 127),Z1124,Z1124⟩,⟨(R u108 Z2269 108),(R (R Z6012 u4 4) u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3501,Z7225,Z3501,Z3501⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4957,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5586 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2598,(R (R Z6552 u40 40) u92 92),Z2598,Z2598⟩,⟨Z3868,(R Z7697 u24 24),Z3868,Z3868⟩⟩,⟨⟨(R u16 Z552 16),Z5259,(R u16 Z552 16),(R u16 Z552 16)⟩,⟨Z1764,(R Z5714 u120 120),Z1764,Z1764⟩,⟨(R (R Z2851 u23 23) u39 39),(R Z6823 u4 4),(R (R Z2851 u23 23) u39 39),(R (R Z2851 u23 23) u39 39)⟩,(R Z4360 u120 120)⟩,⟨⟨Z910,Z5382,Z910,Z910⟩,⟨(R u71 Z2023 71),(R Z5829 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R (R Z6992 u6 6) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4690 u127 127)⟩,⟨⟨(R u84 Z1213 84),(R Z5478 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,(R Z6132 u92 92),Z2310,Z2310⟩,⟨Z3572,(R Z7278 u40 40),Z3572,Z3572⟩,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4996,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5625,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2661,Z6710,Z2661,Z2661⟩,⟨(R (R Z4038 u76 76) u120 120),(R (R Z7761 u40 40) u92 92),(R (R Z4038 u76 76) u120 120),(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨Z683,(R Z5297 u127 127),Z683,Z683⟩,⟨Z1871,(R Z5765 u120 120),Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6858 u4 4) u40 40),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4478⟩,⟨⟨(R u84 Z1006 84),(R Z5409 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2112 121),(R Z5852 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7050,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R Z4732 u127 127)⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5503 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z6232,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7360 u92 92),Z3613,Z3613⟩,(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4882 u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1363,(R (R Z5531 u93 93) u127 127),Z1363,Z1363⟩,⟨(R u108 Z2485 108),(R Z6408 u24 24),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3739,(R (R Z7592 u40 40) u92 92),Z3739,Z3739⟩⟩,⟨⟨Z453,(R Z5039 u120 120),Z453,Z453⟩,⟨(R u65 Z1694 65),(R (R Z5651 u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2707 84),(R (R Z6743 u4 4) u40 40),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4196⟩,⟨⟨(R u65 Z840 65),Z5322,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5793 u120 120),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6899 u6 6),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4564⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5429 u93 93),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u108 Z2177 108),(R Z5960 u4 4),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3441,Z7143,Z3441,Z3441⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4928,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1398,(R (R Z5569 u93 93) u120 120),Z1398,Z1398⟩,⟨(R u121 Z2550 121),Z6492,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3825,(R (R Z7647 u40 40) u92 92),Z3825,Z3825⟩⟩,⟨⟨(R Z492 u76 76),Z5217,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1750,(R Z5695 u120 120),Z1750,Z1750⟩,⟨Z2771,(R (R Z6774 u4 4) u40 40),Z2771,Z2771⟩,Z4306⟩,⟨⟨(R u84 Z892 84),(R Z5360 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1969,(R (R Z5815 u120 120) u127 127),Z1969,Z1969⟩,⟨(R u121 Z3059 121),(R (R Z6961 u6 6) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4650⟩,⟨⟨Z1128,Z5454,Z1128,Z1128⟩,⟨(R u108 Z2274 108),(R Z6032 u6 6),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3519,(R (R Z7238 u24 24) u92 92),Z3519,Z3519⟩,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1539 126),Z5590,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2610,Z6580,Z2610,Z2610⟩,⟨(R Z3984 u76 76),(R (R Z7724 u24 24) u40 40),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z609,Z5270,Z609,Z609⟩,⟨Z1818,(R Z5742 u127 127),Z1818,Z1818⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6833 u4 4) u24 24),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4368 u127 127)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5390,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z2061,(R Z5835 u120 120),Z2061,Z2061⟩,⟨(R u126 Z3207 126),(R (R Z6998 u6 6) u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4704⟩,⟨⟨(R u57 Z1239 57),(R Z5485 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,(R Z6152 u40 40),Z2342,Z2342⟩,⟨Z3585,Z7318,Z3585,Z3585⟩,(R Z4834 u76 76)⟩⟩,⟨⟨⟨Z387,Z5006,Z387,Z387⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5631 u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2665 u99 99),(R (R Z6715 u4 4) u6 6),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R (R Z4046 u76 76) u127 127),Z7770,(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨(R Z699 u80 80),(R Z5302 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5773 u127 127),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2952 121),(R Z6873 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4492⟩,⟨⟨(R u84 Z1015 84),Z5413,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u121 Z2121 121),(R Z5856 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7065,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4738 u76 76)⟩,⟨⟨Z1319,(R (R Z5507 u120 120) u127 127),Z1319,Z1319⟩,⟨Z2402,Z6248,Z2402,Z2402⟩,⟨Z3649,Z7492,Z3649,Z3649⟩,(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4889 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1384,(R Z5542 u93 93),Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7602,Z3775,Z3775⟩⟩,⟨⟨Z472,(R Z5046 u127 127),Z472,Z472⟩,⟨(R Z1706 u99 99),(R Z5662 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2719,(R Z6752 u4 4),Z2719,Z2719⟩,Z4220⟩,⟨⟨(R u65 Z849 65),(R Z5330 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R Z5799 u120 120),Z1951,Z1951⟩,⟨(R u57 Z3021 57),(R Z6909 u6 6),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4584⟩,⟨⟨Z1105,Z5434,Z1105,Z1105⟩,⟨(R u35 Z2200 35),(R Z5980 u4 4),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3454,Z7172,Z3454,Z3454⟩,(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4943,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1406,(R Z5577 u93 93),Z1406,Z1406⟩,⟨Z2563,(R (R Z6516 u24 24) u40 40),Z2563,Z2563⟩,⟨Z3840,Z7659,Z3840,Z3840⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5231 u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1756,(R Z5699 u120 120),Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R Z6803 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4320⟩,⟨⟨(R u84 Z901 84),Z5368,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1974,(R Z5820 u120 120),Z1974,Z1974⟩,⟨(R u64 Z3076 64),(R (R Z6972 u6 6) u92 92),(R u64 Z3076 64),(R u64 Z3076 64)⟩,(R Z4662 u120 120)⟩,⟨⟨(R u71 Z1165 71),Z5465,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2282 108),(R (R Z6060 u6 6) u24 24),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3531,(R (R Z7252 u40 40) u92 92),Z3531,Z3531⟩,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨Z293,(R Z4971 u93 93),Z293,Z293⟩,⟨(R u126 Z1545 126),Z5598,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u35 Z2619 35),Z6600,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨(R Z4000 u76 76),(R Z7739 u92 92),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z632,(R Z5282 u120 120),Z632,Z632⟩,⟨(R u108 Z1858 108),(R Z5749 u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2877 u127 127),(R (R (R Z6843 u4 4) u40 40) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z950 84),Z5401,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5841,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u64 Z3219 64),(R Z7003 u6 6),(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4716⟩,⟨⟨(R u121 Z1265 121),(R Z5493 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2347,(R Z6192 u24 24),Z2347,Z2347⟩,⟨Z3593,(R Z7332 u24 24),Z3593,Z3593⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5016,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,(R Z5637 u127 127),Z1606,Z1606⟩,⟨Z2669,(R (R (R Z6721 u4 4) u6 6) u92 92),Z2669,Z2669⟩,⟨Z4064,(R Z7789 u40 40),Z4064,Z4064⟩⟩,⟨⟨Z703,(R Z5306 u127 127),Z703,Z703⟩,⟨Z1902,(R Z5778 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z6883 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4506⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z5417 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 Z2128 121),(R (R Z5861 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩,(R Z4747 u76 76)⟩,⟨⟨(R Z1337 u92 92),(R Z5512 u93 93),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6270,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3672,(R (R Z7526 u40 40) u92 92),Z3672,Z3672⟩,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4893 u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1388 u92 92),(R Z5549 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2521 57),Z6448,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3782,Z7621,Z3782,Z3782⟩⟩,⟨⟨Z484,(R Z5051 u120 120),Z484,Z484⟩,⟨Z1726,Z5673,Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6758 u4 4),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4248⟩,⟨⟨(R u65 Z856 65),Z5343,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z5804 u120 120),Z1957,Z1957⟩,⟨(R u57 Z3031 57),(R Z6919 u6 6),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4596⟩,⟨⟨Z1116,Z5438,Z1116,Z1116⟩,⟨(R u108 Z2219 108),(R (R Z5992 u4 4) u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3491,(R Z7205 u92 92),Z3491,Z3491⟩,(R Z4797 u76 76)⟩⟩,⟨⟨⟨Z87,Z4950,Z87,Z87⟩,⟨(R Z1415 u20 20),(R Z5582 u93 93),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6536 u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3859,(R Z7679 u40 40),Z3859,Z3859⟩⟩,⟨⟨(R Z543 u76 76),Z5248,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1760,(R Z5704 u127 127),Z1760,Z1760⟩,⟨Z2826,(R (R Z6813 u4 4) u40 40),Z2826,Z2826⟩,Z4342⟩,⟨⟨(R u84 Z905 84),Z5377,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2012 71),Z5824,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z6977 u6 6) u40 40),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4670 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z5472 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6108,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3566,Z7257,Z3566,Z3566⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4981,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1554,Z5617,Z1554,Z1554⟩,⟨Z2635,(R Z6680 u40 40),Z2635,Z2635⟩,⟨(R Z4016 u76 76),(R (R Z7754 u40 40) u92 92),(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5293,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u108 Z1862 108),Z5753,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2941 57),(R Z6850 u4 4),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4456⟩,⟨⟨(R u84 Z999 84),(R Z5405 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2086 57),(R Z5847 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R Z7028 u6 6) u40 40),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4724 u120 120)⟩,⟨⟨(R u121 Z1277 121),(R Z5498 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2384 126),Z6210,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3608,Z7341,Z3608,Z3608⟩,(R Z4845 u76 76)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5021,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5642 u127 127),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨Z2677,(R (R Z6728 u4 4) u6 6),Z2677,Z2677⟩,⟨Z4088,Z7840,Z4088,Z4088⟩⟩,⟨⟨(R u16 Z771 16),(R Z5310 u120 120),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1909,(R Z5782 u127 127),Z1909,Z1909⟩,⟨(R u121 Z2960 121),(R Z6888 u6 6),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4516⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5421 u93 93),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5866 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3412,(R Z7120 u24 24),Z3412,Z3412⟩,(R Z4769 u76 76)⟩,⟨⟨Z1341,(R Z5517 u93 93),Z1341,Z1341⟩,⟨Z2438,Z6288,Z2438,Z2438⟩,⟨Z3710,Z7543,Z3710,Z3710⟩,(R (R Z4873 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4878 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1350,(R Z5525 u93 93),Z1350,Z1350⟩,⟨(R (R Z2453 u79 79) u127 127),Z6368,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3718,(R Z7582 u24 24),Z3718,Z3718⟩⟩,⟨⟨Z436,Z5030,Z436,Z436⟩,⟨(R u1 Z1666 1),Z5648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2700,(R Z6739 u4 4),Z2700,Z2700⟩,(R Z4112 u120 120)⟩,⟨⟨(R u1 Z814 1),Z5318,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1921,(R Z5788 u127 127),Z1921,Z1921⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6895 u6 6),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4548⟩,⟨⟨(R Z1074 u93 93),(R Z5426 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2171,(R Z5871 u127 127),Z2171,Z2171⟩,⟨Z3428,(R Z7135 u92 92),Z3428,Z3428⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4901 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,(R Z5561 u93 93),Z1393,Z1393⟩,⟨(R u121 Z2544 121),Z6472,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3805,(R Z7637 u24 24),Z3805,Z3805⟩⟩,⟨⟨(R Z489 u76 76),(R Z5205 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1744,(R Z5690 u120 120),Z1744,Z1744⟩,⟨Z2767,(R Z6767 u4 4),Z2767,Z2767⟩,Z4278⟩,⟨⟨(R Z887 u20 20),(R Z5351 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1965,(R Z5811 u120 120),Z1965,Z1965⟩,⟨(R u121 Z3047 121),(R Z6926 u6 6),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4640 u120 120)⟩,⟨⟨Z1125,(R Z5451 u120 120),Z1125,Z1125⟩,⟨(R u108 Z2270 108),(R Z6020 u4 4),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3503,Z7232,Z3503,Z3503⟩,(R Z4804 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4958,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5587,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2602,(R Z6562 u92 92),Z2602,Z2602⟩,⟨Z3875,(R Z7706 u24 24),Z3875,Z3875⟩⟩,⟨⟨(R u16 Z558 16),Z5263,(R u16 Z558 16),(R u16 Z558 16)⟩,⟨(R u35 Z1773 35),Z5719,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2863,(R (R Z6824 u4 4) u40 40),Z2863,Z2863⟩,Z4362⟩,⟨⟨Z915,Z5383,Z915,Z915⟩,⟨(R Z2024 u99 99),(R Z5831 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3199 126),(R (R Z6993 u6 6) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4692 u127 127)⟩,⟨⟨(R u84 Z1219 84),(R Z5480 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,(R Z7285 u40 40),Z3574,Z3574⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4997,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5627,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R Z2662 u99 99),Z6712,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨(R (R Z4040 u76 76) u120 120),(R Z7766 u92 92),(R (R Z4040 u76 76) u120 120),(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨Z684,Z5299,Z684,Z684⟩,⟨Z1879,(R Z5767 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R (R Z6869 u4 4) u40 40),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4480⟩,⟨⟨(R u84 Z1008 84),Z5410,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2115 121),Z5853,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7051,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R Z1311 u30 30) u58 58),Z5504,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,Z7364,Z3620,Z3620⟩,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4883 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1364,(R Z5532 u93 93),Z1364,Z1364⟩,⟨(R u108 Z2491 108),(R Z6412 u92 92),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3754,(R Z7594 u92 92),Z3754,Z3754⟩⟩,⟨⟨Z456,(R Z5041 u127 127),Z456,Z456⟩,⟨(R u65 Z1695 65),(R Z5652 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2708 84),(R Z6745 u4 4),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z4204⟩,⟨⟨(R u65 Z843 65),Z5323,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5794,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3018,(R Z6900 u6 6),Z3018,Z3018⟩,Z4568⟩,⟨⟨(R (R (R Z1101 u6 6) u30 30) u54 54),Z5431,(R (R (R Z1101 u6 6) u30 30) u54 54),(R (R (R Z1101 u6 6) u30 30) u54 54)⟩,⟨Z2180,(R Z5964 u4 4),Z2180,Z2180⟩,⟨Z3443,(R Z7147 u40 40),Z3443,Z3443⟩,(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4932,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1400,(R (R Z5571 u93 93) u127 127),Z1400,Z1400⟩,⟨(R u121 Z2551 121),(R (R Z6496 u24 24) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3830,(R Z7649 u92 92),Z3830,Z3830⟩⟩,⟨⟨Z503,Z5218,Z503,Z503⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u126 Z2803 126),(R Z6777 u4 4),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4308⟩,⟨⟨(R u84 Z894 84),Z5361,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1971,(R Z5816 u127 127),Z1971,Z1971⟩,⟨(R u121 Z3060 121),(R Z6963 u6 6),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4652⟩,⟨⟨(R u71 Z1158 71),Z5459,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2276 108),(R Z6040 u6 6),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3521,(R Z7248 u92 92),Z3521,Z3521⟩,(R (R Z4810 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1541 126),Z5592,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,(R Z6584 u40 40),Z2611,Z2611⟩,⟨(R Z3988 u76 76),(R Z7735 u92 92),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5274 u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u35 Z1821 35),(R Z5744 u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2874 u120 120),(R (R Z6839 u4 4) u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4372 u93 93)⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5394 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2067,(R (R Z5836 u120 120) u127 127),Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R (R Z6999 u6 6) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4706 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R Z5487 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨Z3586,Z7320,Z3586,Z3586⟩,(R (R Z4835 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5009 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5632,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2666,(R (R Z6717 u4 4) u6 6),Z2666,Z2666⟩,⟨(R (R Z4048 u76 76) u127 127),(R Z7771 u40 40),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨(R Z700 u80 80),Z5303,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1898,Z5774,Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R (R Z6875 u4 4) u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4496⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5414 u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2123 121),(R Z5857 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7067,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4743 u76 76)⟩,⟨⟨Z1322,(R Z5508 u127 127),Z1322,Z1322⟩,⟨Z2404,(R Z6252 u24 24),Z2404,Z2404⟩,⟨Z3651,Z7495,Z3651,Z3651⟩,(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4890 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1385,(R Z5543 u93 93),Z1385,Z1385⟩,⟨(R u57 Z2512 57),(R Z6432 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7603,Z3776,Z3776⟩⟩,⟨⟨Z473,Z5047,Z473,Z473⟩,⟨Z1712,(R Z5669 u120 120),Z1712,Z1712⟩,⟨Z2735,(R (R Z6754 u4 4) u92 92),Z2735,Z2735⟩,Z4224⟩,⟨⟨(R u65 Z851 65),(R Z5336 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,Z5800,Z1952,Z1952⟩,⟨(R u57 Z3022 57),(R Z6911 u6 6),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4586 u127 127)⟩,⟨⟨Z1107,Z5435,Z1107,Z1107⟩,⟨(R u35 Z2207 35),(R Z5984 u4 4),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3470,Z7176,Z3470,Z3470⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4946,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1407,(R (R Z5578 u93 93) u120 120),Z1407,Z1407⟩,⟨Z2576,(R Z6524 u24 24),Z2576,Z2576⟩,⟨Z3841,Z7661,Z3841,Z3841⟩⟩,⟨⟨Z535,(R (R Z5232 u93 93) u120 120),Z535,Z535⟩,⟨Z1757,Z5700,Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z6806 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4322⟩,⟨⟨(R u84 Z902 84),(R Z5370 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1975,Z5821,Z1975,Z1975⟩,⟨(R u64 Z3089 64),(R Z6973 u6 6),(R u64 Z3089 64),(R u64 Z3089 64)⟩,(R Z4664 u120 120)⟩,⟨⟨(R u71 Z1167 71),Z5468,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2285 108),(R Z6068 u6 6),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3534,(R Z7254 u92 92),Z3534,Z3534⟩,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4975 u93 93),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u126 Z1546 126),Z5602,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R Z6656 u40 40),Z2620,Z2620⟩,⟨(R Z4002 u76 76),(R Z7745 u92 92),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5284 u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u108 Z1859 108),(R Z5750 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u64 Z2883 64),(R (R Z6845 u4 4) u92 92),(R u64 Z2883 64),(R u64 Z2883 64)⟩,(R Z4396 u93 93)⟩,⟨⟨(R u84 Z952 84),(R Z5402 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5842 u127 127),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u64 Z3220 64),(R (R Z7011 u6 6) u40 40),(R u64 Z3220 64),(R u64 Z3220 64)⟩,(R Z4718 u127 127)⟩,⟨⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2377 126),(R Z6194 u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3594,(R Z7333 u92 92),Z3594,Z3594⟩,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5018 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u16 Z1612 16),Z5638,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2671,(R (R Z6722 u4 4) u6 6),Z2671,Z2671⟩,⟨(R Z4068 u93 93),Z7796,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R Z704 u80 80),(R Z5307 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1903,Z5779,Z1903,Z1903⟩,⟨(R u121 Z2957 121),(R Z6884 u6 6),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4508⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5418 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2131,(R Z5862 u127 127),Z2131,Z2131⟩,⟨Z3326,(R Z7108 u92 92),Z3326,Z3326⟩,(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R Z1338 u92 92),(R Z5513 u93 93),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2428,Z6272,Z2428,Z2428⟩,⟨Z3675,(R Z7529 u92 92),Z3675,Z3675⟩,(R (R Z4867 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4895 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1389 u92 92),(R (R Z5550 u93 93) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2535 121),(R Z6452 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,(R Z7624 u40 40),Z3783,Z3783⟩⟩,⟨⟨Z485,(R Z5053 u127 127),Z485,Z485⟩,⟨Z1729,(R Z5677 u120 120),Z1729,Z1729⟩,⟨Z2746,(R (R Z6759 u4 4) u40 40),Z2746,Z2746⟩,(R Z4252 u127 127)⟩,⟨⟨Z859,Z5344,Z859,Z859⟩,⟨Z1960,(R Z5806 u127 127),Z1960,Z1960⟩,⟨(R u57 Z3032 57),(R Z6920 u6 6),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4610 u120 120)⟩,⟨⟨Z1118,Z5439,Z1118,Z1118⟩,⟨(R u108 Z2222 108),(R Z5996 u4 4),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3495,Z7206,Z3495,Z3495⟩,(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1419 u20 20),(R (R Z5583 u93 93) u127 127),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6540 u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3861,Z7685,Z3861,Z3861⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5255 u120 120),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1761,(R Z5705 u120 120),Z1761,Z1761⟩,⟨Z2827,(R Z6815 u4 4),Z2827,Z2827⟩,Z4344⟩,⟨⟨(R u84 Z906 84),(R Z5379 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2013 71),(R Z5825 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z6982 u6 6) u24 24) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4672 u127 127)⟩,⟨⟨(R u71 Z1174 71),Z5473,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6120,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3568,Z7262,Z3568,Z3568⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨Z298,Z4985,Z298,Z298⟩,⟨Z1557,Z5620,Z1557,Z1557⟩,⟨Z2652,(R Z6682 u40 40),Z2652,Z2652⟩,⟨(R Z4020 u76 76),(R Z7756 u92 92),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z652,Z5294,Z652,Z652⟩,⟨Z1863,(R Z5758 u120 120),Z1863,Z1863⟩,⟨(R u57 Z2945 57),(R (R Z6851 u4 4) u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4464⟩,⟨⟨(R u84 Z1000 84),Z5406,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u57 Z2089 57),(R Z5849 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7034 u6 6),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R (R Z4726 u120 120) u127 127)⟩,⟨⟨(R Z1282 u93 93),Z5499,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,Z7342,Z3609,Z3609⟩,(R (R Z4846 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z5023,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5643,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2678,(R Z6731 u4 4),Z2678,Z2678⟩,⟨Z4092,Z7841,Z4092,Z4092⟩⟩,⟨⟨(R u16 (R u8 Z775 8) 16),(R (R Z5311 u120 120) u127 127),(R u16 (R u8 Z775 8) 16),(R u16 (R u8 Z775 8) 16)⟩,⟨Z1911,(R Z5783 u120 120),Z1911,Z1911⟩,⟨(R u121 Z2961 121),(R Z6889 u6 6),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4520⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5422 u93 93),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5867 u120 120) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3413,(R Z7128 u92 92),Z3413,Z3413⟩,(R Z4774 u76 76)⟩,⟨⟨Z1343,(R Z5519 u93 93),Z1343,Z1343⟩,⟨(R Z2449 u79 79),Z6292,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3712,Z7572,Z3712,Z3712⟩,(R Z4874 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4880 u76 76) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1351,(R (R Z5529 u93 93) u120 120),Z1351,Z1351⟩,⟨Z2454,Z6380,Z2454,Z2454⟩,⟨Z3735,(R Z7588 u92 92),Z3735,Z3735⟩⟩,⟨⟨Z440,Z5031,Z440,Z440⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5649 u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u84 Z2701 84),(R Z6740 u4 4),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4116⟩,⟨⟨(R u1 Z817 1),Z5319,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1922,Z5789,Z1922,Z1922⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6896 u6 6) u40 40),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4556⟩,⟨⟨(R Z1075 u93 93),(R Z5427 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2173 108),(R (R Z5872 u120 120) u127 127),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3430,(R Z7136 u92 92),Z3430,Z3430⟩,(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4902 u76 76) u120 120) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1395,(R (R Z5563 u93 93) u120 120),Z1395,Z1395⟩,⟨(R u121 Z2547 121),(R Z6476 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3806,(R Z7642 u24 24),Z3806,Z3806⟩⟩,⟨⟨(R Z490 u76 76),Z5206,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1746,(R Z5692 u127 127),Z1746,Z1746⟩,⟨Z2769,(R (R Z6769 u4 4) u92 92),Z2769,Z2769⟩,Z4286⟩,⟨⟨(R Z888 u20 20),Z5352,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1966,(R Z5813 u127 127),Z1966,Z1966⟩,⟨(R u121 Z3048 121),(R (R Z6949 u6 6) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4644⟩,⟨⟨Z1126,Z5452,Z1126,Z1126⟩,⟨(R u108 Z2271 108),(R Z6028 u4 4),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3505,(R Z7233 u40 40),Z3505,Z3505⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4960,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5588,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2607,(R Z6564 u92 92),Z2607,Z2607⟩,⟨Z3881,(R (R Z7718 u24 24) u40 40),Z3881,Z3881⟩⟩,⟨⟨(R (R Z570 u4 4) u44 44),(R Z5265 u120 120),(R (R Z570 u4 4) u44 44),(R (R Z570 u4 4) u44 44)⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),Z5738,(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨Z2864,(R Z6828 u4 4),Z2864,Z2864⟩,Z4364⟩,⟨⟨Z917,(R Z5387 u120 120),Z917,Z917⟩,⟨Z2057,(R Z5832 u120 120),Z2057,Z2057⟩,⟨(R u126 Z3204 126),(R (R Z6995 u6 6) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4698 u120 120)⟩,⟨⟨(R (R Z1232 u72 72) u120 120),Z5481,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6148,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3575,Z7292,Z3575,Z3575⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4999 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1584,(R Z5629 u120 120),Z1584,Z1584⟩,⟨(R Z2663 u99 99),(R (R Z6713 u4 4) u6 6),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R Z4042 u76 76),(R Z7767 u92 92),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z695,(R Z5300 u120 120),Z695,Z695⟩,⟨(R (R Z1894 u5 5) u39 39),Z5768,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2950 121),(R Z6871 u4 4),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4486⟩,⟨⟨(R u84 Z1009 84),(R Z5411 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u121 Z2117 121),(R Z5854 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7058 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R Z4736 u76 76)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5505 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,(R Z7383 u40 40),Z3644,Z3644⟩,(R (R Z4856 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4886 u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1378,(R Z5533 u93 93),Z1378,Z1378⟩,⟨(R (R Z2504 u80 80) u128 128),Z6416,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3756,(R Z7595 u92 92),Z3756,Z3756⟩⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨(R u65 Z1703 65),Z5656,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2712 84),(R Z6746 u4 4),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z4212⟩,⟨⟨(R u65 Z845 65),(R Z5324 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1948 u6 6) u40 40) u46 46) u54 54),(R Z5795 u127 127),(R (R (R (R Z1948 u6 6) u40 40) u46 46) u54 54),(R (R (R (R Z1948 u6 6) u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6901 u6 6),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4576⟩,⟨⟨(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),Z5432,(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54)⟩,⟨Z2187,(R Z5968 u4 4),Z2187,Z2187⟩,⟨Z3446,Z7149,Z3446,Z3446⟩,(R (R Z4785 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4934 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1401,(R Z5573 u93 93),Z1401,Z1401⟩,⟨Z2556,(R Z6500 u24 24),Z2556,Z2556⟩,⟨Z3833,(R Z7650 u92 92),Z3833,Z3833⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5219 u120 120),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1754,(R Z5697 u127 127),Z1754,Z1754⟩,⟨(R u126 Z2806 126),(R (R Z6796 u4 4) u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4312 u127 127)⟩,⟨⟨Z897,(R Z5362 u127 127),Z897,Z897⟩,⟨Z1972,Z5817,Z1972,Z1972⟩,⟨(R Z3069 u127 127),(R Z6965 u6 6),(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4654⟩,⟨⟨(R u71 Z1161 71),(R Z5461 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2279 108),(R Z6052 u6 6),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3522,(R Z7249 u92 92),Z3522,Z3522⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4968 u93 93),Z290,Z290⟩,⟨(R u126 Z1542 126),(R Z5595 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2612,Z6592,Z2612,Z2612⟩,⟨(R Z3992 u76 76),(R (R Z7736 u40 40) u92 92),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5275,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R Z5746 u127 127),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z6840 u4 4) u92 92),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4384 u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5396 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2078 u72 72),(R Z5837 u127 127),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u126 Z3209 126),(R (R Z7000 u6 6) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4708 u127 127)⟩,⟨⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2345,Z6184,Z2345,Z2345⟩,⟨Z3589,Z7326,Z3589,Z3589⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5013,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5635 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2667,(R (R Z6718 u4 4) u6 6),Z2667,Z2667⟩,⟨Z4056,(R Z7782 u40 40),Z4056,Z4056⟩⟩,⟨⟨(R Z701 u80 80),(R Z5304 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1899,(R Z5776 u120 120),Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R (R Z6876 u4 4) u40 40),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4502 u120 120)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5415 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 Z2125 121),(R Z5859 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3317,(R Z7085 u92 92),Z3317,Z3317⟩,(R Z4745 u76 76)⟩,⟨⟨Z1331,(R Z5509 u93 93),Z1331,Z1331⟩,⟨Z2407,(R Z6256 u92 92),Z2407,Z2407⟩,⟨Z3653,Z7506,Z3653,Z3653⟩,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4891 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1386,(R Z5544 u93 93),Z1386,Z1386⟩,⟨(R u57 Z2515 57),Z6440,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3778,Z7606,Z3778,Z3778⟩⟩,⟨⟨Z476,(R Z5048 u120 120),Z476,Z476⟩,⟨Z1723,(R Z5671 u127 127),Z1723,Z1723⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6755 u4 4),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4228⟩,⟨⟨(R u65 Z853 65),(R (R Z5337 u93 93) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1953,(R Z5801 u127 127),Z1953,Z1953⟩,⟨(R u57 Z3029 57),(R Z6914 u6 6),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4592⟩,⟨⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R Z2212 u44 44),(R (R Z5988 u4 4) u24 24),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3473,Z7185,Z3473,Z3473⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4947,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1410,(R (R Z5580 u93 93) u127 127),Z1410,Z1410⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6528 u24 24),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3854,(R Z7673 u40 40),Z3854,Z3854⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5242,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1758,(R Z5701 u127 127),Z1758,Z1758⟩,⟨(R u126 Z2818 126),(R (R Z6808 u4 4) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4332⟩,⟨⟨(R u84 Z903 84),(R Z5372 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1976,(R Z5822 u127 127),Z1976,Z1976⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6974 u6 6),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,Z4666⟩,⟨⟨(R u71 Z1169 71),(R Z5470 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6092 u6 6),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3563,(R Z7255 u92 92),Z3563,Z3563⟩,(R (R (R Z4823 u76 76) u93 93) u120 120)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z4976 u93 93) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1547 u93 93),(R Z5614 u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u35 Z2623 35),Z6664,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨(R Z4012 u76 76),(R Z7746 u92 92),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5289 u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1860,(R (R Z5751 u120 120) u127 127),Z1860,Z1860⟩,⟨(R u57 Z2939 57),(R (R Z6846 u4 4) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4412 u93 93) u120 120)⟩,⟨⟨Z969,Z5403,Z969,Z969⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5844 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u64 Z3221 64),(R Z7014 u6 6),(R u64 Z3221 64),(R u64 Z3221 64)⟩,(R Z4720 u127 127)⟩,⟨⟨(R u121 Z1271 121),Z5495,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2380 126),(R Z6196 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,Z7334,Z3595,Z3595⟩,(R Z4841 u76 76)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1634,Z5639,Z1634,Z1634⟩,⟨Z2672,(R (R Z6725 u4 4) u6 6),Z2672,Z2672⟩,⟨Z4076,(R Z7810 u40 40),Z4076,Z4076⟩⟩,⟨⟨(R u16 (R u8 Z769 8) 16),Z5308,(R u16 (R u8 Z769 8) 16),(R u16 (R u8 Z769 8) 16)⟩,⟨Z1905,(R Z5780 u120 120),Z1905,Z1905⟩,⟨(R u121 Z2958 121),(R Z6885 u6 6),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4510 u127 127)⟩,⟨⟨Z1023,(R Z5419 u93 93),Z1023,Z1023⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5864,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3331,Z7112,Z3331,Z3331⟩,(R Z4749 u76 76)⟩,⟨⟨Z1339,(R Z5515 u93 93),Z1339,Z1339⟩,⟨Z2429,(R Z6276 u40 40),Z2429,Z2429⟩,⟨Z3707,(R Z7530 u92 92),Z3707,Z3707⟩,(R Z4868 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4897 u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1390 u92 92),(R Z5551 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2538 121),(R Z6456 u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3784,Z7630,Z3784,Z3784⟩⟩,⟨⟨Z486,(R Z5054 u120 120),Z486,Z486⟩,⟨Z1739,(R Z5679 u127 127),Z1739,Z1739⟩,⟨Z2748,(R Z6761 u4 4),Z2748,Z2748⟩,(R Z4260 u93 93)⟩,⟨⟨Z864,Z5347,Z864,Z864⟩,⟨Z1961,Z5807,Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R (R Z6922 u6 6) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4618 u127 127)⟩,⟨⟨Z1121,(R Z5440 u120 120),Z1121,Z1121⟩,⟨(R u108 Z2225 108),(R Z6006 u4 4),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3498,Z7207,Z3498,Z3498⟩,(R (R Z4799 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1420 u20 20),(R (R Z5584 u93 93) u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2589,(R Z6546 u92 92),Z2589,Z2589⟩,⟨Z3864,(R (R Z7688 u24 24) u92 92),Z3864,Z3864⟩⟩,⟨⟨(R u16 Z547 16),(R Z5257 u127 127),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1762,(R (R Z5706 u120 120) u127 127),Z1762,Z1762⟩,⟨Z2830,(R Z6816 u4 4),Z2830,Z2830⟩,Z4356⟩,⟨⟨Z908,Z5380,Z908,Z908⟩,⟨(R u71 Z2018 71),(R Z5827 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6986 u6 6) u24 24),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4684 u120 120)⟩,⟨⟨(R u71 Z1175 71),Z5475,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6124,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3569,Z7263,Z3569,Z3569⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4988 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1560,(R Z5622 u120 120),Z1560,Z1560⟩,⟨Z2657,(R Z6688 u40 40),Z2657,Z2657⟩,⟨(R Z4022 u76 76),(R Z7757 u92 92),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u16 Z653 16),(R Z5295 u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u108 Z1864 108),(R Z5760 u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2946 57),(R Z6854 u4 4),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4468 u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z5407 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2095 57),(R Z5850 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7045,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R (R Z4728 u120 120) u127 127)⟩,⟨⟨Z1288,(R Z5500 u120 120),Z1288,Z1288⟩,⟨(R u126 Z2388 126),(R Z6216 u40 40),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R Z7356 u92 92),Z3610,Z3610⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5026 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5644 u120 120),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨Z2680,(R Z6732 u4 4),Z2680,Z2680⟩,⟨Z4096,(R Z7846 u40 40),Z4096,Z4096⟩⟩,⟨⟨(R u16 (R u8 Z776 8) 16),(R Z5312 u127 127),(R u16 (R u8 Z776 8) 16),(R u16 (R u8 Z776 8) 16)⟩,⟨Z1914,(R Z5785 u127 127),Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R (R Z6890 u6 6) u24 24),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4528⟩,⟨⟨Z1062,(R Z5423 u93 93),Z1062,Z1062⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5868 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3418,(R Z7129 u92 92),Z3418,Z3418⟩,(R Z4775 u76 76)⟩,⟨⟨Z1346,(R (R Z5520 u93 93) u127 127),Z1346,Z1346⟩,⟨(R (R Z2450 u79 79) u127 127),Z6352,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3713,(R Z7573 u40 40),Z3713,Z3713⟩,(R (R Z4875 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4881 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R Z5530 u93 93),Z1358,Z1358⟩,⟨(R u64 (R u16 Z2464 16) 64),Z6404,(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,⟨Z3737,(R Z7591 u92 92),Z3737,Z3737⟩⟩,⟨⟨Z452,(R Z5033 u120 120),Z452,Z452⟩,⟨(R u65 Z1692 65),(R Z5650 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2702 84),(R Z6742 u4 4),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u1 Z823 1),Z5321,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5791,Z1923,Z1923⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6898 u6 6),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4562⟩,⟨⟨Z1076,(R (R Z5428 u93 93) u120 120),Z1076,Z1076⟩,⟨(R u108 Z2175 108),(R (R Z5956 u4 4) u6 6),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3437,Z7139,Z3437,Z3437⟩,(R (R Z4781 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4903 u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1397,(R (R Z5565 u93 93) u127 127),Z1397,Z1397⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R Z7646 u92 92),Z3823,Z3823⟩⟩,⟨⟨Z491,Z5209,Z491,Z491⟩,⟨Z1749,Z5693,Z1749,Z1749⟩,⟨Z2770,(R Z6773 u4 4),Z2770,Z2770⟩,Z4294⟩,⟨⟨(R u84 Z891 84),Z5353,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1968,(R Z5814 u120 120),Z1968,Z1968⟩,⟨(R u121 Z3058 121),(R Z6953 u6 6),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4648 u127 127)⟩,⟨⟨Z1127,(R Z5453 u127 127),Z1127,Z1127⟩,⟨(R u108 Z2273 108),(R Z6030 u6 6),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3506,Z7235,Z3506,Z3506⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4963 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5589,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2608,(R Z6568 u92 92),Z2608,Z2608⟩,⟨(R Z3976 u76 76),(R Z7721 u24 24),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z599,(R Z5267 u127 127),Z599,Z599⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R Z5740 u120 120),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R (R Z6829 u4 4) u24 24) u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4366 u127 127)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5389 u127 127),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z2058,(R Z5834 u127 127),Z2058,Z2058⟩,⟨(R u126 Z3206 126),(R (R (R Z6996 u6 6) u40 40) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4700 u120 120)⟩,⟨⟨Z1235,Z5483,Z1235,Z1235⟩,⟨Z2336,(R Z6150 u40 40),Z2336,Z2336⟩,⟨Z3581,Z7314,Z3581,Z3581⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5001 u127 127),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5630,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2664 u99 99),(R (R Z6714 u4 4) u6 6),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z4044 u76 76),(R Z7768 u92 92),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z696,Z5301,Z696,Z696⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5771 u120 120),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u121 Z2951 121),(R Z6872 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4488⟩,⟨⟨(R u84 Z1012 84),(R Z5412 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7062,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z5506 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3647,(R Z7491 u92 92),Z3647,Z3647⟩,(R (R Z4858 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4888 u76 76) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1379,(R Z5537 u93 93),Z1379,Z1379⟩,⟨Z2507,Z6426,Z2507,Z2507⟩,⟨Z3763,(R Z7596 u92 92),Z3763,Z3763⟩⟩,⟨⟨Z461,(R Z5044 u120 120),Z461,Z461⟩,⟨(R u65 Z1704 65),(R Z5660 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2713 u120 120),(R Z6751 u4 4),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4216⟩,⟨⟨(R u65 Z847 65),(R Z5326 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1949 u6 6) u46 46) u54 54),Z5797,(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R (R Z1949 u6 6) u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z6905 u6 6),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4580 u120 120)⟩,⟨⟨Z1103,Z5433,Z1103,Z1103⟩,⟨Z2189,(R Z5976 u4 4),Z2189,Z2189⟩,⟨Z3447,(R Z7158 u40 40),Z3447,Z3447⟩,(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4936 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1404,(R (R Z5576 u93 93) u127 127),Z1404,Z1404⟩,⟨Z2560,(R Z6512 u24 24),Z2560,Z2560⟩,⟨Z3837,(R Z7651 u92 92),Z3837,Z3837⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5221 u127 127),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1755,Z5698,Z1755,Z1755⟩,⟨(R u126 Z2807 126),(R (R Z6801 u4 4) u40 40),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4316 u93 93)⟩,⟨⟨Z899,Z5364,Z899,Z899⟩,⟨Z1973,Z5818,Z1973,Z1973⟩,⟨Z3071,(R Z6968 u6 6),Z3071,Z3071⟩,Z4660⟩,⟨⟨(R u71 Z1163 71),(R Z5463 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2280 108),(R Z6056 u6 6),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3527,(R Z7251 u92 92),Z3527,Z3527⟩,(R (R Z4812 u76 76) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z4969 u93 93),Z291,Z291⟩,⟨(R u126 Z1544 126),(R Z5597 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,Z6596,Z2613,Z2613⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7738 u92 92),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5276 u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1857,(R Z5747 u120 120),Z1857,Z1857⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6842 u4 4) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4388 u93 93)⟩,⟨⟨(R u84 Z948 84),(R Z5400 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z5840 u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7001 u6 6),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R Z4712 u120 120)⟩,⟨⟨(R u57 Z1254 57),(R Z5491 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2346,Z6188,Z2346,Z2346⟩,⟨Z3591,Z7329,Z3591,Z3591⟩,(R (R Z4837 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5636,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2668,(R (R (R Z6720 u4 4) u6 6) u24 24),Z2668,Z2668⟩,⟨Z4060,Z7785,Z4060,Z4060⟩⟩,⟨⟨(R Z702 u80 80),Z5305,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨(R u121 Z2955 121),(R Z6881 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4504 u120 120)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R (R Z5416 u120 120) u127 127),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 Z2126 121),(R Z5860 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7097 u92 92),Z3319,Z3319⟩,(R Z4746 u76 76)⟩,⟨⟨(R Z1336 u92 92),(R Z5511 u93 93),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2413,Z6260,Z2413,Z2413⟩,⟨Z3663,(R Z7522 u92 92),Z3663,Z3663⟩,(R (R Z4865 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4892 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1387,(R Z5546 u93 93),Z1387,Z1387⟩,⟨(R u57 Z2518 57),Z6444,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,(R Z7618 u40 40),Z3780,Z3780⟩⟩,⟨⟨Z483,(R Z5050 u127 127),Z483,Z483⟩,⟨Z1724,Z5672,Z1724,Z1724⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6756 u4 4),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4244 u120 120)⟩,⟨⟨(R u65 Z854 65),Z5340,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,Z5802,Z1954,Z1954⟩,⟨(R u57 Z3030 57),(R Z6918 u6 6),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4594⟩,⟨⟨Z1115,Z5437,Z1115,Z1115⟩,⟨(R u108 Z2216 108),(R (R Z5990 u4 4) u92 92),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3489,Z7202,Z3489,Z3489⟩,(R (R Z4796 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4949 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,(R (R Z5581 u93 93) u120 120),Z1413,Z1413⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6532 u24 24),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3858,Z7676,Z3858,Z3858⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5247,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1759,(R Z5702 u120 120),Z1759,Z1759⟩,⟨(R Z2821 u120 120),(R Z6812 u4 4),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4340⟩,⟨⟨(R u84 Z904 84),Z5376,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2007 71),Z5823,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3105 108),(R Z6976 u6 6),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4668⟩,⟨⟨(R u71 Z1171 71),Z5471,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6100 u6 6),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3564,(R Z7256 u92 92),Z3564,Z3564⟩,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z4978 u93 93) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1553,(R Z5616 u127 127),Z1553,Z1553⟩,⟨(R u35 Z2632 35),Z6672,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨(R Z4014 u76 76),(R Z7747 u92 92),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩,⟨⟨(R Z650 u93 93),(R Z5291 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u108 Z1861 108),(R Z5752 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2940 57),(R (R Z6847 u4 4) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u84 Z997 84),Z5404,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨Z3231,(R (R Z7022 u6 6) u40 40),Z3231,Z3231⟩,(R Z4722 u120 120)⟩,⟨⟨(R u121 Z1276 121),(R Z5496 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5020 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5640 u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2674,(R (R (R Z6726 u4 4) u6 6) u40 40),Z2674,Z2674⟩,⟨Z4084,Z7815,Z4084,Z4084⟩⟩,⟨⟨(R u16 Z770 16),(R Z5309 u127 127),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1908,Z5781,Z1908,Z1908⟩,⟨(R u121 Z2959 121),(R Z6887 u6 6),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4512 u127 127)⟩,⟨⟨Z1032,(R Z5420 u93 93),Z1032,Z1032⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5865 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R (R Z7118 u24 24) u92 92),Z3337,Z3337⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R Z1340 u92 92),(R Z5516 u93 93),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2432,Z6284,Z2432,Z2432⟩,⟨Z3708,Z7533,Z3708,Z3708⟩,(R Z4869 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4898 u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1391 u92 92),(R (R Z5558 u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,Z7631,Z3801,Z3801⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5055 u120 120) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1741,Z5680,Z1741,Z1741⟩,⟨Z2758,(R Z6762 u4 4),Z2758,Z2758⟩,Z4264⟩,⟨⟨Z882,Z5348,Z882,Z882⟩,⟨Z1962,(R Z5808 u120 120),Z1962,Z1962⟩,⟨(R u57 Z3034 57),(R Z6923 u6 6),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4620 u127 127)⟩,⟨⟨Z1123,Z5441,Z1123,Z1123⟩,⟨(R Z2241 u99 99),(R Z6008 u4 4),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3500,Z7224,Z3500,Z3500⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1461,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1461,Z1461⟩,⟨Z2596,(R Z6548 u92 92),Z2596,Z2596⟩,⟨Z3866,(R (R Z7696 u24 24) u92 92),Z3866,Z3866⟩⟩,⟨⟨Z549,Z5258,Z549,Z549⟩,⟨Z1763,(R Z5707 u127 127),Z1763,Z1763⟩,⟨Z2836,(R Z6817 u4 4),Z2836,Z2836⟩,(R Z4358 u120 120)⟩,⟨⟨Z909,(R Z5381 u127 127),Z909,Z909⟩,⟨(R u71 Z2019 71),Z5828,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),(R (R Z6990 u6 6) u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4688⟩,⟨⟨(R u84 Z1209 84),Z5476,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R Z6128 u24 24),Z2295,Z2295⟩,⟨Z3570,(R Z7267 u40 40),Z3570,Z3570⟩,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z4990 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1566,(R Z5624 u127 127),Z1566,Z1566⟩,⟨(R Z2660 u99 99),Z6708,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z4024 u76 76),(R Z7758 u92 92),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R (R (R Z677 u6 6) u30 30) u46 46),Z5296,(R (R (R Z677 u6 6) u30 30) u46 46),(R (R (R Z677 u6 6) u30 30) u46 46)⟩,⟨(R Z1867 u99 99),Z5764,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u57 Z2947 57),(R Z6855 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4476⟩,⟨⟨(R u84 Z1003 84),Z5408,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u57 Z2100 57),(R (R Z5851 u120 120) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7048 u40 40),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R Z4730 u127 127)⟩,⟨⟨Z1302,(R Z5502 u127 127),Z1302,Z1302⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,(R Z7359 u92 92),Z3611,Z3611⟩,(R (R Z4848 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5028 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5646 u127 127),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨Z2683,(R Z6735 u4 4),Z2683,Z2683⟩,⟨Z4100,Z7852,Z4100,Z4100⟩⟩,⟨⟨(R u16 Z777 16),Z5315,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1919,(R Z5786 u120 120),Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R (R Z6891 u6 6) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4532⟩,⟨⟨(R Z1070 u93 93),(R Z5424 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z2164 108),(R Z5869 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3422,(R Z7131 u92 92),Z3422,Z3422⟩,(R Z4777 u76 76)⟩,⟨⟨Z1347,(R Z5521 u93 93),Z1347,Z1347⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6360 u24 24),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3715,Z7577,Z3715,Z3715⟩,(R Z4876 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26020 ok26020)
