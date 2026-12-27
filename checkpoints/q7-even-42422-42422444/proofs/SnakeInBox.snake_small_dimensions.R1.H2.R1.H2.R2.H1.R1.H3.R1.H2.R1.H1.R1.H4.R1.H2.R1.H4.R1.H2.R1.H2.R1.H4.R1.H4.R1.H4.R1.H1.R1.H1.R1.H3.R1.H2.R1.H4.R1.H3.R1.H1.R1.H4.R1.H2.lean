import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s35692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 7305604289999667413014) (lf 57349)) (node (lf 1482925) (lf 1035947767908483083) (lf 1482925) (lf 1482925)) (node (lf 1630279) (lf 1053936877918847020) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 1103503963624030216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 119852807421963) (lf 7453250308979743342630) (lf 106507)) (node (lf 7449485359) (lf 94563100622872) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 8634058110177997701172) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 6124985639985762959368) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1026915282369413164) (lf 104465953521726) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1026940568519524376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967005383) (lf 1053947873035124800) (lf 14967005383) (lf 14967005383)) (node (lf 3318163) (lf 7674701293364533772296) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1053947873035026443) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719070564040734) (lf 1035913683047907356) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 1026943867054456908) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 882806691430170636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3342703) (lf 7674638250666331865110) (lf 1597573)) (node (lf 10847144912193109417990) (lf 1053965465221333003) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 9150593961442522431532) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 1103492969447112726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049477) (lf 139647037456408) (lf 8781505954281794551846) (lf 95118293049477)) (node (lf 16040583343) (lf 1053941275965161496) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 8412580088802280210486) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 7231799291609604079624) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004497941) (lf 954862086109429812) (lf 122058139566174) (lf 29139004497941)) (node (lf 135802505322663) (lf 1144042956669141016) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950537) (lf 9150593972437638709312) (lf 16711950537) (lf 16711950537)) (node (lf 3293453) (lf 909801898499457032) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 1026930675263766600) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8634085118581622439964) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 9371927890719907987540) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 909804097522712588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 7674728322658879438870) (lf 1409392645)) (node (lf 1515657) (lf 1144039659006836836) (lf 1515657) (lf 1515657)) (node (lf 13490512009) (lf 9371765743541136310324) (lf 13490512009) (lf 13490512009)) (node (lf 140203773485263) (lf 134704134553680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 954848892238331932) (lf 936849888971980842) (lf 1187975)) (node (lf 12953460909) (lf 981890277923356696) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 8486457137089800208438) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007229) (lf 6272640657369000624136) (lf 2007229) (lf 2007229))) (node (node (lf 7822230220957683957892) (lf 864791188308672523) (lf 891820485338775620) (lf 7822230220957683957892)) (node (lf 136902151184565) (lf 8264952078723155656732) (lf 136902151184565) (lf 136902151184565)) (node (lf 990912328639266970) (lf 1144024264971223112) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 123151745384455) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8486313016404165951532) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 8634103167064992415834) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490121) (lf 7453178241490100633620) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 94567328481304) (lf 7453232287984164061210) (lf 188423)) (node (lf 1417261) (lf 774704900767711256) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 954862082686812212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811091) (lf 1103496271203270726) (lf 811091) (lf 811091))) (node (node (lf 139277) (lf 810742500255236140) (lf 7305766433879904206896) (lf 139277)) (node (lf 1466531) (lf 116553870311448) (lf 1466531) (lf 1466531)) (node (lf 186922681532436) (lf 9371999931821271629878) (lf 186922681532436) (lf 186922681532436)) (node (lf 1153061708850118846) (lf 765686710423339016) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 900825487919087680) (lf 1071967769371410506) (lf 1269787)) (node (lf 104465551409306) (lf 8412580074508629049372) (lf 104465551409306) (lf 104465551409306)) (node (lf 12913288357932668928030) (lf 9371972920119112007752) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 1026937269984591883) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904130) (lf 8043645201829859950636) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870067985174806694) (lf 9371999954911015813216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 855765300040679444) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 8781343815899115896854) (lf 548869)) (node (lf 1876149) (lf 1117012562409111563) (lf 1876149) (lf 1876149)) (node (lf 12027736542807803314182) (lf 8265096202707324796972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857655943338) (lf 1103490769752735756) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1155211) (lf 123154631229464) (lf 7453277330577507614758) (lf 1155211)) (node (lf 4228243495) (lf 1026915279751708696) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8486511179185817124916) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 1116987274648551468) (lf 936856486981271620) (lf 5570224147)) (node (lf 11437512784544503480342) (lf 1144034160575987736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716375) (lf 8412670166292385923136) (lf 16577716375) (lf 16577716375)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 1116998270033264704) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114341567) (lf 8043735265026314502172) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212113) (lf 1144037459110920268) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 999900281742016524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3424627) (lf 882806692101259286) (lf 1597575)) (node (lf 15503581351) (lf 1117015862219309152) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 9150611975841031946284) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361574202983892762670) (lf 1103489671180615706) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 774704907479523466) (lf 810733698323546123) (lf 891803992664358950) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 900819985864507416) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 8412616117599299239990) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 8191029983444245594120) (lf 2039929) (lf 2039929))) (node (node (lf 83418980732527781374738436) (lf 1008905281637974068) (lf 882809987549134910) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 7084324429206577840156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 9150611986836148224064) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 999873891047030792) (lf 3244303) (lf 3244303))) (node (node (lf 778271) (lf 1035937874786959432) (lf 778271) (lf 778271)) (node (lf 106115691389105) (lf 8634103132980131954716) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 9371954912317672259668) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 6272568606372032331796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 8191246163922941165590) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 1117019159478976523) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399305) (lf 8043645206227906461748) (lf 14027399305) (lf 14027399305)) (node (lf 17248936145) (lf 1103489673596534846) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302667) (lf 1008892087766876188) (lf 7453367404769078444074) (lf 1302667)) (node (lf 12953460881) (lf 1053947873035026456) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 8486484158687564480566) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 7231871349203642138632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84022336846697872777953286) (lf 100060658843655) (lf 1071964470836527172) (lf 84022336846697872777953286)) (node (lf 12819341483) (lf 9371756723147742019612) (lf 12819341483) (lf 12819341483)) (node (lf 14832853149) (lf 9150539933640156676168) (lf 14832853149) (lf 14832853149)) (node (lf 3326235) (lf 828744804203675660) (lf 3326235) (lf 3326235))) (node (node (lf 4362313753) (lf 126450682920971) (lf 4362313753) (lf 4362313753)) (node (lf 14161600707) (lf 7379517379178834346028) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 9150621008329054142554) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 8191102047635353419796) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 100059182202891) (lf 891813891624452122) (lf 1237127)) (node (lf 3288702989) (lf 85767007469592) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 1035926877187440692) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 5460866824533992112136) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 7453376415266868084784) (lf 3288473609)) (node (lf 169328347856916) (lf 126450682920984) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832803989) (lf 8043681241621995257920) (lf 14832803989) (lf 14832803989)) (node (lf 2105599) (lf 792708308187611144) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033136959498) (lf 954868679756480523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548445) (lf 9371810766343270563868) (lf 1548445) (lf 1548445)) (node (lf 140202833862875) (lf 9371999941716876279880) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7305658327697637818380) (lf 3162411) (lf 3162411))) (node (node (lf 1466531) (lf 1053958870366240852) (lf 1466531) (lf 1466531)) (node (lf 117111478853827) (lf 8633941012189639344172) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 9150639028225121796196) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 7674737328758622568468) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3391851) (lf 7231889371298733047830) (lf 286739)) (node (lf 15369347205) (lf 1026943867054456839) (lf 15369347205) (lf 15369347205)) (node (lf 127007083520195) (lf 9150539918246993887276) (lf 127007083520195) (lf 127007083520195)) (node (lf 876621) (lf 1103486372243030036) (lf 876621) (lf 876621))) (node (node (lf 1155085) (lf 126450682494987) (lf 909828290939273254) (lf 1155085)) (node (lf 11879702695) (lf 864790088797028376) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8634103146174271488052) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 8191020976244990836744) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 819754097288069172) (lf 999907981276201030) (lf 14161191059)) (node (lf 105015777091735) (lf 1144037459110920216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745097) (lf 8265123235300205346880) (lf 1745097) (lf 1745097)) (node (lf 3211529) (lf 8781532959386884407304) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 954873081225707592) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 9371900838335818137628) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 1144039658134208588) (lf 15101305041) (lf 15101305041)) (node (lf 3162431) (lf 7453367388276404027404) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3408249) (lf 999900282413105174) (lf 1335443)) (node (lf 1450151) (lf 1053967664244621319) (lf 1450151) (lf 1450151)) (node (lf 57729796874249) (lf 9150638997438796218412) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 134702523875376) (lf 16040943791) (lf 16040943791))) (node (node (lf 385041) (lf 864776899690758172) (lf 909818391173873702) (lf 385041)) (node (lf 106114751783085) (lf 1008906378532012056) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396576851988690042896) (lf 981884780365316150) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924200) (lf 6493947543058389352456) (lf 25233924200) (lf 25233924200))) (node (node (lf 99516339626117) (lf 1026919680415924276) (lf 8781541996272953114686) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 8412490002516081475612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350227) (lf 9372062987713613070400) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1144024265575612488) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620096901296) (lf 9371999917527620468764) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 9371972926716181774420) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7453160227091591118868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 8191264178321450680342) (lf 10000375941)) (node (lf 11745468587) (lf 1144040758518464614) (lf 11745468587) (lf 11745468587)) (node (lf 58829979639883) (lf 8633941016587685855284) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181819088) (lf 134702925938750) (lf 17181819088) (lf 17181819088))) (node (node (lf 1433735) (lf 1035913685531148316) (lf 891806191687614506) (lf 1433735)) (node (lf 3557187603) (lf 954873077803057176) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 8634085132875273601078) (lf 1794259) (lf 1794259)) (node (lf 1720444884026638398) (lf 747672311913824264) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10671546515) (lf 1008906381149601846) (lf 8781560015069509140550) (lf 10671546515)) (node (lf 12819259563) (lf 8264961085922410414108) (lf 12819259563) (lf 12819259563)) (node (lf 1008927827197329564) (lf 9150566955237920948296) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522845) (lf 7674521151578461880332) (lf 3522845) (lf 3522845))) (node (node (lf 4362280977) (lf 136347495530507) (lf 4362280977) (lf 4362280977)) (node (lf 8338874188302428700867) (lf 8264961094718503436332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 9372063002007264231514) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 7453277320681902964756) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 109960223064088) (lf 7453340374375221149722) (lf 9739988966106397196292)) (node (lf 12685025453) (lf 1026906483658555416) (lf 12685025453) (lf 12685025453)) (node (lf 5167996941) (lf 8043735278220454035508) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 6272523563778688778248) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 94567328743468) (lf 7674755358550294872112) (lf 5436219409)) (node (lf 103916265447573) (lf 981901273039798296) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728711) (lf 8633977051981774651456) (lf 1728711) (lf 1728711)) (node (lf 17249018081) (lf 909828288926007304) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 1008911878707740736) (lf 14698127515) (lf 14698127515)) (node (lf 12685058205) (lf 8412616103305648078876) (lf 12685058205) (lf 12685058205)) (node (lf 14967070927) (lf 1035944469373550668) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 828755799320117260) (lf 3309867) (lf 3309867))) (node (node (lf 15235080355) (lf 1144030862645379156) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 8486403088396713525292) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361843598295112) (lf 1103463281693196296) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3539291) (lf 7674755343157132083220) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 765694407004733462) (lf 1106053)) (node (lf 56628540137507) (lf 1035951068658057312) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503843527) (lf 8634058105779951190060) (lf 15503843527) (lf 15503843527)) (node (lf 630829) (lf 1103512760522489876) (lf 630829) (lf 630829))) (node (node (lf 81000833945388945089052676) (lf 128652189450264) (lf 1071957877524906022) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 981883680853491736) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 9371999930721760002100) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 6272568599774962565128) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 900818890580885556) (lf 999910180299456586) (lf 12013756563)) (node (lf 135802102669463) (lf 1144039658134208536) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040009) (lf 9371927879724791709760) (lf 2040009) (lf 2040009)) (node (lf 3326217) (lf 891787499989942280) (lf 3326217) (lf 3326217))) (node (node (lf 990895282651873428) (lf 981894675969933323) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325151) (lf 9150566931048665137180) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 1117021358502264908) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 891789699013197836) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3506553) (lf 7453340372176197894166) (lf 1089541)) (node (lf 11879637129) (lf 1117018059967332363) (lf 11879637129) (lf 11879637129)) (node (lf 13490512069) (lf 7822239241346715402292) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 1103503966308384816) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 85767007469579) (lf 7305703380186586021930) (lf 647199)) (node (lf 12953460909) (lf 1144014369366392856) (lf 12953460909) (lf 12953460909)) (node (lf 15101206735) (lf 1053942375476985910) (lf 15101206735) (lf 15101206735)) (node (lf 2105589) (lf 7453178234893030866952) (lf 2105589) (lf 2105589))) (node (node (lf 810733704834072708) (lf 1116991671687872523) (lf 1071961172301643838) (lf 810733704834072708)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1026930672914759752) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 119852807847943) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 7822230229749414133804) (lf 5033746499) (lf 5033746499)) (node (lf 134155788370116) (lf 8486511200076538052698) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 8781325800401094754324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 85763786211339) (lf 8781587010278994346006) (lf 13221666949)) (node (lf 129204361715875) (lf 1144042957273284714) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 8265042163909842763828) (lf 129206509461699) (lf 129206509461699)) (node (lf 17181573296) (lf 1103503967650562116) (lf 17181573296) (lf 17181573296))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 909820590197129258) (lf 1695919)) (node (lf 12148170899) (lf 1035937872303685656) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 8634103147273783115830) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 7231889363602151653384) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1677910037) (lf 1026920779927552054) (lf 1071965570348154950) (lf 1677910037)) (node (lf 104466222563498) (lf 864776895462899740) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701903) (lf 9371954905720602493000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 10625612833327407104016) (lf 981901276059746388) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 55530505183301) (lf 9371765739143089799212) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 9371972933313251541088) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 936849887495585812) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13490004101) (lf 9328754712) (lf 8781541976481743814682) (lf 13490004101)) (node (lf 1433647) (lf 810742494416699416) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 9150539922645040398388) (lf 5167947789) (lf 5167947789)) (node (lf 1859763) (lf 7453115184498247565320) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 981879286095626284) (lf 891817192172601406) (lf 11879456905)) (node (lf 1499191) (lf 1053958868151468056) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 981890277923455040) (lf 1826967) (lf 1826967)) (node (lf 17248821441) (lf 1071957875511640072) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 1035933476472012864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216672815) (lf 954848888547278876) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612319) (lf 1008926169741606988) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260721) (lf 8191120057635816423436) (lf 3260721) (lf 3260721))) (node (node (lf 1482915) (lf 1026940568519524359) (lf 1482915) (lf 1482915)) (node (lf 1026930679425286276) (lf 981879282807177260) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 1103489669972656136) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 936830093333495828) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7453178242589612261398) (lf 90117)) (node (lf 1417349) (lf 1053962166686400523) (lf 1417349) (lf 1417349)) (node (lf 56630151028807) (lf 1116987273641558060) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207851638955) (lf 134699302060040) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 119856096296984) (lf 828759099599880230) (lf 221195)) (node (lf 3154468903) (lf 954857684640038936) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 9150566944242804670516) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 6493920521460625080328) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 1035922479140667403) (lf 1071961177267748926) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1035947767908483096) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967005335) (lf 1116998268757835840) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 8191210127429340741640) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 1053947875249963072) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 1053928081825824796) (lf 12953575607) (lf 12953575607)) (node (lf 6510338129) (lf 1035951066443415628) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 891813890684928012) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138823) (lf 3482023) (lf 792716004769005590) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1053965467436007520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 9371954890327439704108) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 1103496267982045206) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 882796793409601574) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1116991671687872536) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8633941017687197483062) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7305586267904576503816) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 954862086377865268) (lf 1071978769453793374) (lf 46731190542357)) (node (lf 135802505322647) (lf 1144050653250650136) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354475966664) (lf 9371954901322555981888) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326221) (lf 8781559980984648679432) (lf 3326221) (lf 3326221))) (node (node (lf 253979) (lf 1026930675532202056) (lf 253979) (lf 253979)) (node (lf 4362592305) (lf 9150593952646429409308) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 8412724220483030745172) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 8781559983183671934988) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 882787997316579350) (lf 4630618117)) (node (lf 12416589961) (lf 1053968763756265483) (lf 12416589961) (lf 12416589961)) (node (lf 14027399365) (lf 7379562419573154644020) (lf 14027399365) (lf 14027399365)) (node (lf 140203773485231) (lf 134705074077790) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302673) (lf 981870486713761803) (lf 999900283755282474) (lf 1302673)) (node (lf 11879686289) (lf 1008911876090232856) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9371900852629469298742) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 6494001586253917896712) (lf 1810621) (lf 1810621))) (node (node (lf 954862087519248516) (lf 864791193341919286) (lf 909834883848290372) (lf 954862087519248516)) (node (lf 16711622837) (lf 8412526031313100505116) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 8412670170690432434248) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315))) (node (node (lf 999903581552459926) (lf 123151745384459) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 8633886968994110799916) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 9150612001129799385178) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 6494001592850987663380) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 98965106622488) (lf 7453250302382673575962) (lf 319495)) (node (lf 26941055131661) (lf 810733698323546136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173398212746) (lf 981883680853688372) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 811059) (lf 1103503967784779846) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 819749693805658123) (lf 7453340386469849055280) (lf 3288473613)) (node (lf 1466515) (lf 119852807847960) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 9372062982216054931510) (lf 14295916741) (lf 14295916741)) (node (lf 1153061708849987774) (lf 7231916385199915925512) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10404098780955983101962) (lf 105562176585792) (lf 999913473465630800) (lf 10404098780955983101962)) (node (lf 1581245) (lf 8486367050803601473564) (lf 1581245) (lf 1581245)) (node (lf 12913288357382577569822) (lf 8634112164368642523208) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 693631315408535564) (lf 3260711) (lf 3260711))) (node (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 97926090784102505085681668) (lf 8265006130714777223212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 8634112179761805312100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 7305793440084505690132) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3228009) (lf 828753600967917590) (lf 155659)) (node (lf 1876101) (lf 1117012563684425818) (lf 1876101) (lf 1876101)) (node (lf 12027736546106405347334) (lf 8412670155297269645356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 129207784521898) (lf 1103475377126588436) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1269899) (lf 125353386082328) (lf 855785095410728998) (lf 1269899)) (node (lf 7449468967) (lf 1053936877918584856) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 8634085131775761973300) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 107764488405060) (lf 10134659219)) (node (lf 101717107957927) (lf 1026943867054456856) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577519767) (lf 8486457142587358347328) (lf 16577519767) (lf 16577519767)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230805) (lf 1144019867529101376) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117047) (lf 8412670146501176623132) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321425) (lf 1035953265466703948) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 101164465848332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3506547) (lf 891813891356016662) (lf 1204363)) (node (lf 15503646887) (lf 1035953265466703879) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 9371972904725949218860) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943847) (lf 134702523793446) (lf 16040943847) (lf 16040943847))) (node (node (lf 774704907278172292) (lf 810733704162213916) (lf 8781541983078813581350) (lf 774704907278172292)) (node (lf 1369121227842879504) (lf 100060658843672) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 8633977046484216512566) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 675614717875765256) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 99516339626131) (lf 1026919677798285319) (lf 7453376422963449479230) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 774704902915325980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 9371972915721065496640) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 1071931485487693832) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1053952273028038728) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744825) (lf 9150611967044938924060) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 8486529211176512684116) (lf 15772442819) (lf 15772442819)) (node (lf 3195205) (lf 6493929535256949604372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 891795196571336726) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1117019160754192486) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 8265006135112823734324) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248936113) (lf 1103490773108179006) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433739) (lf 1026906483658555403) (lf 882798992432857130) (lf 1433739)) (node (lf 1466419) (lf 1116998268757737496) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 9371927874227233570870) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 7305658325498614562824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256524826167014998022) (lf 100064618446902) (lf 7674755370644922777670) (lf 10256524826167014998022)) (node (lf 12819341467) (lf 7084369465202851627036) (lf 12819341467) (lf 12819341467)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 7231799293808627335180) (lf 3375389) (lf 3375389))) (node (node (lf 6509797401) (lf 128649974611979) (lf 6509797401) (lf 6509797401)) (node (lf 15235342531) (lf 819749695282135084) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 9371981937213971415130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 828755799856988180) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 105562176487448) (lf 909828290133966874) (lf 1368199)) (node (lf 11879686315) (lf 954848888546885656) (lf 11879686315) (lf 11879686315)) (node (lf 5436448843) (lf 1053941275965358132) (lf 5436448843) (lf 5436448843)) (node (lf 2007267) (lf 5534653800828964536328) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 864785695783780396) (lf 7674737344151785357360) (lf 5435957257)) (node (lf 20669964308) (lf 128649974611992) (lf 20669964308) (lf 20669964308)) (node (lf 14295802005) (lf 8265042170506912530496) (lf 14295802005) (lf 14295802005)) (node (lf 17249067233) (lf 855785093397463048) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671595675) (lf 954868683447631936) (lf 10671595675) (lf 10671595675)) (node (lf 12953559221) (lf 900805692481929244) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 981901273039798348) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 7453232280287582666764) (lf 3195179) (lf 3195179))) (node (node (lf 1859747) (lf 1117009264881107028) (lf 1859747) (lf 1859747)) (node (lf 125907571876035) (lf 900814488574951468) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621361843598311524) (lf 9371999957110039068772) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440987) (lf 8191246162823429537812) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3441003) (lf 7305676347593705472022) (lf 548883)) (node (lf 15369412741) (lf 1026943869403299936) (lf 15369412741) (lf 15369412741)) (node (lf 127007486189767) (lf 8265123224305089069100) (lf 127007486189767) (lf 127007486189767)) (node (lf 876589) (lf 1103490770289606676) (lf 876589) (lf 876589))) (node (node (lf 24740957921293) (lf 126453166161944) (lf 936849888703545382) (lf 24740957921293)) (node (lf 12819243183) (lf 900818886352863256) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 9150611980239078457396) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 666607518621007880) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 864790093561856052) (lf 108864000032838) (lf 10403111059)) (node (lf 135802505339063) (lf 1035953265466703896) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040021) (lf 8412697187890150195264) (lf 2040021) (lf 2040021)) (node (lf 3227913) (lf 7453376393276635529224) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 954873077803057163) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 8265123215508996046876) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 1053968763756265548) (lf 17248821457) (lf 17248821457)) (node (lf 3211583) (lf 882782499758440460) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3424633) (lf 101165136936982) (lf 1597587)) (node (lf 1515687) (lf 1053967666190827620) (lf 1515687) (lf 1515687)) (node (lf 12101532530700077023240) (lf 9371999926323713490988) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17114718439) (lf 1103489672657010736) (lf 17114718439) (lf 17114718439))) (node (node (lf 647185) (lf 900805696441352220) (lf 8781559997477323096102) (lf 647185)) (node (lf 11879702701) (lf 1026920777309929496) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 1008906378532192310) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130745) (lf 828747002958528520) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 1035926879402246196) (lf 7674755366246876266558) (lf 117108525670533)) (node (lf 106115288719541) (lf 8633850931400998748188) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610379350219) (lf 954873077803089992) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 6272559594774731063308) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 116557292929100) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 9371981933915436531796) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 98965106622475) (lf 909809595080851478) (lf 1155205)) (node (lf 11611234467) (lf 1117021359509012586) (lf 11611234467) (lf 11611234467)) (node (lf 99739700883462732043010058) (lf 9371810779537410097204) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181819056) (lf 1103490773510832196) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695879) (lf 1053928083772227612) (lf 8781541985277836836906) (lf 1695879)) (node (lf 12282405043) (lf 981894675969933336) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 9150593966940080570422) (lf 1728707) (lf 1728707)) (node (lf 141304358953151) (lf 8781397851398063046664) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282159251) (lf 1008906378532012043) (lf 936857581124190278) (lf 12282159251)) (node (lf 12819259547) (lf 8412535038512355262492) (lf 12819259547) (lf 12819259547)) (node (lf 1826911) (lf 9371927884122838220872) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 675616916899020812) (lf 3178785) (lf 3178785))) (node (node (lf 6509764625) (lf 136348770959436) (lf 6509764625) (lf 6509764625)) (node (lf 1613893) (lf 8412535047308448284716) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 8486529217773582450784) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 855785094202769428) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760533807327459983364) (lf 109960491499544) (lf 8191210137324945391642) (lf 79791760533807327459983364)) (node (lf 11879686285) (lf 1053928081825431576) (lf 11879686285) (lf 11879686285)) (node (lf 5436448837) (lf 8265096207105371308084) (lf 5436448837) (lf 5436448837)) (node (lf 2023635) (lf 6493884492663606050824) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 954857684640038923) (lf 8191264192615101841456) (lf 9731940489)) (node (lf 12416622741) (lf 1008922871206674456) (lf 12416622741) (lf 12416622741)) (node (lf 1728663) (lf 9150485886046581620800) (lf 1728663) (lf 1728663)) (node (lf 17249018049) (lf 936849886690279432) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671579283) (lf 1008911876090232843) (lf 10671579283) (lf 10671579283)) (node (lf 12684992669) (lf 8486403079600620503068) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 1053958868151468108) (lf 17114587355) (lf 17114587355)) (node (lf 3178801) (lf 7305676342096147333132) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 1144030862041055243) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8633977040986658373676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 1103478674856214536) (lf 1925227) (lf 1925227)) (node (lf 3162463) (lf 8191264177221939052564) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 8781415873493153955862) (lf 1138821)) (node (lf 56628540203047) (lf 1035951066443415563) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 9150566939844758159404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 134702523662358) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 136348502523928) (lf 7305766428382346068006) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 1008905279020367896) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 9372062981116543303732) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 6493929528659879837704) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 900818886352863243) (lf 111063023288394) (lf 14161240211)) (node (lf 105015642841255) (lf 1117019159478976536) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101239497) (lf 8412724209487914467392) (lf 15101239497) (lf 15101239497)) (node (lf 3195149) (lf 8781541966586139164680) (lf 3195149) (lf 3195149))) (node (node (lf 990895282651873420) (lf 1008916274136809479) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140200551833775) (lf 9371927859933582409756) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 1144042956669141068) (lf 7181492323) (lf 7181492323)) (node (lf 3326271) (lf 8781541968785162420236) (lf 3326271) (lf 3326271)))) (node (node (node (lf 872488965) (lf 3539321) (lf 8191210135125922136086) (lf 872488965)) (node (lf 12416508041) (lf 1117018061242564708) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 134701986414640) (lf 17114718383) (lf 17114718383))) (node (node (lf 647215) (lf 85771235721244) (lf 7453277332776530870314) (lf 647215)) (node (lf 11879686289) (lf 900825483422728216) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 1144014369366573110) (lf 15101206729) (lf 15101206729)) (node (lf 2105565) (lf 7674539163777948139528) (lf 2105565) (lf 2105565))) (node (node (lf 954848892909928580) (lf 1116991672963498036) (lf 7453376426261984362564) (lf 954848892909928580)) (node (lf 136902151184567) (lf 7379508363183486566428) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 1035937872303718472) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 119855827861580) (lf 14966579355) (lf 14966579355)) (node (lf 5570617411) (lf 8043591158634331406380) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 8634085152666482901082) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 6272586620770541846548) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 85771235328024) (lf 999881587628425238) (lf 1613957)) (node (lf 15772016811) (lf 1144042956669141003) (lf 15772016811) (lf 15772016811)) (node (lf 129207314800843) (lf 8412616116499787612212) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 134703328591940) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1116978477548142603) (lf 855785096081817648) (lf 7600842271574581133446)) (node (lf 1499315) (lf 1053952271081603096) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 9150611981338590085174) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 7305676339897124077576) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 13745439023113) (lf 1116992772206690358) (lf 8191291228506517274698) (lf 13745439023113)) (node (lf 104466222563482) (lf 7822284264148849655836) (lf 104466222563482) (lf 104466222563482)) (node (lf 69825498701855) (lf 8486529204579442917448) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326241) (lf 828747003226963980) (lf 3326241) (lf 3326241))) (node (node (lf 10625756948515482959888) (lf 981901273039798283) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 55531042054213) (lf 7379562415175108132908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 9150621011627589025888) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 101165002719252) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490069641) (lf 116557292929048) (lf 8191264180520473935898) (lf 13490069641)) (node (lf 3288719403) (lf 819749693805658136) (lf 3288719403) (lf 3288719403)) (node (lf 12248998395249496195084) (lf 9371900851529957670964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1008900883591462956) (lf 909831590682116158) (lf 14026940553)) (node (lf 30239992635415) (lf 1117009263874179096) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023623) (lf 1008911876090331200) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 1035933474257109003) (lf 1286173) (lf 1286173)) (node (lf 69823216672799) (lf 981870486714155036) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587343) (lf 1026940568519524428) (lf 17114587343) (lf 17114587343)) (node (lf 3309873) (lf 765688909446594572) (lf 3309873) (lf 3309873))) (node (node (lf 1876131) (lf 1026940570868416602) (lf 1876131) (lf 1876131)) (node (lf 8412670170696942895236) (lf 1008900880974053420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164155175485482) (lf 1103490769484300296) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342687) (lf 999880488116797460) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7674539171474529533974) (lf 155653)) (node (lf 1876141) (lf 1053962168901124186) (lf 1876141) (lf 1876141)) (node (lf 12027628456416746422278) (lf 1144008871808434220) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857656139978) (lf 1103463281961631756) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 352267) (lf 123154362794008) (lf 7231916401692590342182) (lf 352267)) (node (lf 4228243499) (lf 981879282806915096) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 9371927873127721943092) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 828743704423596040) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 891820490707484740) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1053962166686400536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14161600663) (lf 1144019866924712000) (lf 14161600663) (lf 14161600663)) (node (lf 3449251) (lf 855758702970912776) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 1116998269764829248) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575599) (lf 1116978477548535836) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1053965465221333068) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 909828289194442764) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3359091) (lf 8781442895090918227990) (lf 1204359)) (node (lf 15503515811) (lf 1117015861950873696) (lf 15503515811) (lf 15503515811)) (node (lf 57729796874311) (lf 8486529189186280128556) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538449985582) (lf 134700241584150) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 702640716170477700) (lf 774704907143184412) (lf 7453376409769309945894) (lf 702640716170477700)) (node (lf 35737416622125) (lf 1144013269854748696) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 7453160220494521352200) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 981883683873701940) (lf 130854232637544) (lf 46732801155093)) (node (lf 135801968320663) (lf 6641602571436743295004) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 8486529200181396406336) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8191291192222633558024) (lf 3162383) (lf 3162383))) (node (node (lf 253975) (lf 1035937874518523976) (lf 253975) (lf 253975)) (node (lf 175926223028272) (lf 9371954881531346681884) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 8634085149367948017748) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 1071933684510949388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 7453376400973216923670) (lf 4630683653)) (node (lf 101166882275464) (lf 1053968765970890854) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912455598217) (lf 864790089602433076) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452495) (lf 16443179112) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433745) (lf 981870490002604060) (lf 7305766430581369323562) (lf 1433745)) (node (lf 1581233) (lf 1026926274868150296) (lf 1581233) (lf 1581233)) (node (lf 6107603027) (lf 8265123229802647207990) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 828753600028393480) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1237015) (lf 900819990092513334) (lf 936856481612562500) (lf 1237015)) (node (lf 16711688377) (lf 8633886960198017777692) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 8486457146985404858440) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 666609717644263436) (lf 3277083) (lf 3277083))) (node (node (lf 6510092319) (lf 125351037075467) (lf 6510092319) (lf 6510092319)) (node (lf 15235326147) (lf 9150395803058917769260) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 9371972930014716657754) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 98965375057944) (lf 765696606027989018) (lf 581639)) (node (lf 3288703019) (lf 819740897712504856) (lf 3288703019) (lf 3288703019)) (node (lf 1053962173196812426) (lf 1008905279020564532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 679987) (lf 134703462809670) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 819749699509993516) (lf 7453367408067613327408) (lf 5435957261)) (node (lf 1482805) (lf 123151745384472) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 900825483691229248) (lf 14295916693) (lf 14295916693)) (node (lf 1153061708313116862) (lf 7305703361494888349704) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590831888008332066826) (lf 105558217064459) (lf 1071971067906293840) (lf 85232590831888008332066826)) (node (lf 1548469) (lf 8633941003393546321948) (lf 1548469) (lf 1548469)) (node (lf 15101321435) (lf 9371981927318366765128) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 6272640659568023879692) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 1035944469373550603) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8412580083304722071596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498697) (lf 9150621013826612281444) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 882786897804951572) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3309929) (lf 7453232285785140805654) (lf 286731)) (node (lf 12148121733) (lf 1144034161180262490) (lf 12148121733) (lf 12148121733)) (node (lf 12027736546106338197510) (lf 8486457131592242069548) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071985919098699946) (lf 1103478675661520916) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 125353654517784) (lf 882806693175001126) (lf 1400971)) (node (lf 7449600047) (lf 1116987273641295896) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 9371954894725486215220) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7453151213295266594824) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 909835988728627270) (lf 10403094675)) (node (lf 101717107957911) (lf 1053965465221333016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568218308758) (lf 8634031095177303195712) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3383707) (lf 8191237149027105013768) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 109960223096904) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117039) (lf 8634031075386093895708) (lf 140200686117039) (lf 140200686117039)) (node (lf 17248821471) (lf 1053967664244621388) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 7305766414088694906892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3252619) (lf 909828289865531414) (lf 1335435)) (node (lf 127005875364007) (lf 1035953265466703883) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 8634112148975479734316) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 1103490771766001706) (lf 17114718443) (lf 17114718443))) (node (node (lf 139275) (lf 819740903416971292) (lf 7674755353052736733222) (lf 139275)) (node (lf 11215908654132681342992) (lf 954863182198259736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750363153) (lf 9371846809433940754486) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 6125012661583527231496) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670547) (lf 1026919680147488820) (lf 7674737351848366751806) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 7822194192156302082076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 9150639008433912496192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 1117002667811340360) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 9371972895929856196636) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772442787) (lf 8634103163766457532500) (lf 15772442787) (lf 15772442787)) (node (lf 3227973) (lf 828744804740546580) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122437) (lf 3506559) (lf 8781541974282720559126) (lf 1122437)) (node (lf 10994736874783114616842) (lf 1144040758250029158) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 8412580087702768582708) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 1103492972131467326) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 1026906486276390940) (lf 7453376411968333201450) (lf 1695883)) (node (lf 3691421747) (lf 1144019866924613656) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 8412724203990356328502) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 7453232278088559411208) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632915856673923078) (lf 100060658843659) (lf 8191264204709729747014) (lf 10256632915856673923078)) (node (lf 12685041835) (lf 819740899189112860) (lf 12685041835) (lf 12685041835)) (node (lf 15101304989) (lf 8412697192288196706376) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 7305586270103599759372) (lf 3391773) (lf 3391773))) (node (node (lf 6509797393) (lf 128652189450316) (lf 6509797393) (lf 6509797393)) (node (lf 14161633475) (lf 7822239236948668891180) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 9150639022727563657306) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7453250299084138692628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1630343) (lf 105557411430411) (lf 936849887898239002) (lf 1630343)) (node (lf 97318390292621) (lf 981870486713761816) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1116991671688069172) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 5682227753418909384712) (lf 2007251) (lf 2007251))) (node (node (lf 401425) (lf 900814492534374444) (lf 891809490222497840) (lf 401425)) (node (lf 103916265447603) (lf 136347495530520) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002017000365523092) (lf 8412616123096857378880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067201) (lf 882806691161735176) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537361555) (lf 981890280943468608) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 7822320292945868685340) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1008922871206674508) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 747674510937079820) (lf 3244331) (lf 3244331))) (node (node (lf 11476983971) (lf 1117009263874179083) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 7822320301741961707564) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621353597059760200) (lf 9372063007504822370404) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473755) (lf 891794097059708948) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3457387) (lf 7453250300183650320406) (lf 548899)) (node (lf 1026919682631024772) (lf 1026943867054456843) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 15503794375) (lf 8412697176895033917484) (lf 15503794375) (lf 15503794375)) (node (lf 827469) (lf 1103503964429336596) (lf 827469) (lf 827469))) (node (node (lf 42334217805837) (lf 128651921014808) (lf 999900283486847014) (lf 42334217805837)) (node (lf 16040468655) (lf 98961147199512) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 9371972909123995729972) (lf 14027448519) (lf 14027448519)) (node (lf 17114800375) (lf 5682272789415183171592) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 864790088797028363) (lf 1071965575314260038) (lf 12013723795)) (node (lf 101717107859607) (lf 1053967664244621336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843401) (lf 8634058116775067467840) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 7674737322161552801800) (lf 3260681) (lf 3260681))) (node (node (lf 846763051944411276) (lf 954873081494143048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325175) (lf 8412697168098940895260) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1117019159478976588) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 7453376395475658784780) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1071957876451164182) (lf 1597603)) (node (lf 1368201) (lf 1053967664244621323) (lf 1368201) (lf 1368201)) (node (lf 12101532530700077006856) (lf 9372062976718496792620) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911055) (lf 1103490772168654896) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 900805692213133323) (lf 936839988938145830) (lf 253963)) (node (lf 1450159) (lf 1053942375476805656) (lf 1450159) (lf 1450159)) (node (lf 12396644407632502259728) (lf 1026920777310109750) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018041) (lf 7010456377123196321800) (lf 17249018041) (lf 17249018041))) (node (node (lf 117110136348821) (lf 1035926877187244043) (lf 8191264200311683235902) (lf 117110136348821)) (node (lf 12416639157) (lf 9150359765465805717532) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 981894675969966152) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211543) (lf 6493920523659648335884) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 116553870311435) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 7379508371979579588652) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 9150639019429028773972) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227975) (lf 8191029990041315360788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 100064618266635) (lf 8781559988681230073878) (lf 13221601413)) (node (lf 129204227498147) (lf 1117021358502264843) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 900818886621462580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973613744) (lf 1103492972534120516) (lf 15973613744) (lf 15973613744))) (node (node (lf 1433759) (lf 1053928081825431563) (lf 7674755355251759988778) (lf 1433759)) (node (lf 1482931) (lf 1008916274136809496) (lf 1482931) (lf 1482931)) (node (lf 1728659) (lf 9371954895824997842998) (lf 1728659) (lf 1728659)) (node (lf 141304358887615) (lf 6494019600652427411464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282224791) (lf 1026920779659116598) (lf 8781587036667273412678) (lf 12282224791)) (node (lf 12819194011) (lf 8633895967397272535068) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034767) (lf 8412724213885960978504) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 8781325796003048243212) (lf 3211553) (lf 3211553))) (node (node (lf 6510092313) (lf 139646433067019) (lf 6510092313) (lf 6510092313)) (node (lf 55531042021443) (lf 8633895976193365557292) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805189808295) (lf 8634103170363527299168) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 891813891221798932) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205138888510980100) (lf 9060319256) (lf 7453376403172240179226) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 1116978477548142616) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 8412670159695316156468) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7010393326728413020168) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 909823888732012592) (lf 11879456909)) (node (lf 12685058197) (lf 1026937269984591896) (lf 12685058197) (lf 12685058197)) (node (lf 1827015) (lf 9371846814931498893376) (lf 1827015) (lf 1827015)) (node (lf 2105569) (lf 999900281473581064) (lf 2105569) (lf 2105569))) (node (node (lf 14698143899) (lf 1026926277217255488) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 8633977032190565351452) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1117009263874179148) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 1008926169741606919) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404162) (lf 9150485875051465343020) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960523) (lf 134702523547656) (lf 7449960523) (lf 7449960523)) (node (lf 3244383) (lf 909808495569223700) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7305703369191469744150) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1035951068926492768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9371927868729675431980) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1103489670912180246) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95117487743109) (lf 136347495104523) (lf 7453340380972290916390) (lf 95117487743109)) (node (lf 12819226791) (lf 1026919677798285336) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 864791189114060854) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 828744803935240200) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 900818890849321012) (lf 114361558171728) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1144040757645852696) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950549) (lf 8486511185782886891584) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 7674755336560062316552) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1008916276754251848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551833759) (lf 8412724189696705167388) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504023779) (lf 1144050653250650188) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7674755338759085572108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 7305793441184017317910) (lf 1409359877)) (node (lf 1515697) (lf 1144039658738401380) (lf 1515697) (lf 1515697)) (node (lf 14027399367) (lf 8412535051706494795828) (lf 14027399367) (lf 14027399367)) (node (lf 140203773485287) (lf 134703329247300) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 891813892698193962) (lf 81605370723245044590002182)) (node (lf 1450157) (lf 105558217064472) (lf 1450157) (lf 1450157)) (node (lf 14027399313) (lf 8265096208204882935862) (lf 14027399313) (lf 14027399313)) (node (lf 2105533) (lf 8191047997842755108872) (lf 2105533) (lf 2105533))) (node (node (lf 954862087519248530) (lf 1144013270459334708) (lf 7674737355146901635140) (lf 954862087519248530)) (node (lf 16711622839) (lf 810733699934355484) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 1053952271081635912) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 119852807847947) (lf 12819095703) (lf 12819095703)) (node (lf 6644359235) (lf 8264952087519248678956) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616135) (lf 9371954915616207143002) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 7231817312605183361044) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 94567060045848) (lf 1071939182069088278) (lf 1105927)) (node (lf 15771984035) (lf 1144050653854679160) (lf 15771984035) (lf 15771984035)) (node (lf 129207314768067) (lf 8486403092794760036404) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 1103512763743715396) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1116978478823964700) (lf 891813893100847152) (lf 1187857)) (node (lf 12282388643) (lf 1117002666804314136) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 9371972910223507357750) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773386943) (lf 7453250292487068925960) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1677910025) (lf 1116992772475125814) (lf 936859780147445834) (lf 1677910025)) (node (lf 104466222497946) (lf 8043645193033766928412) (lf 104466222497946) (lf 104466222497946)) (node (lf 12913153249393756454942) (lf 8634103157169387765832) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 7231817308207136849932) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207314882576) (lf 1008922873824018516) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 55531042086981) (lf 864785691555921964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 9371981940512506298464) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 7305766418486741418004) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 116557561364504) (lf 1071941381092343834) (lf 900799099506311300)) (node (lf 3288719399) (lf 864785690750451736) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8412697181293080428596) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 5534689829625983565832) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 936853188446388286) (lf 14027202705)) (node (lf 34638307581975) (lf 1144030862041055256) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630359) (lf 1026926274868248640) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 7305766411889671651336) (lf 3195139) (lf 3195139))) (node (node (lf 1946378261) (lf 1035933476740448320) (lf 1946378261) (lf 1946378261)) (node (lf 11732417495893667069982) (lf 1008892084881031196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 17114587295) (lf 1053962166686400588) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 7453277316283856453644) (lf 3375413) (lf 3375413))) (node (node (lf 15369347235) (lf 1026940568519524363) (lf 15369347235) (lf 15369347235)) (node (lf 1026937276495052932) (lf 1026915279751970860) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411962059) (lf 1103492968507588616) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375457) (lf 828747003898052630) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 8191048005539336503318) (lf 286725)) (node (lf 1482885) (lf 1117012563415990362) (lf 1482885) (lf 1482885)) (node (lf 98531217785703672605851654) (lf 8043735273822407524396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 1103475376589717516) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 614411) (lf 123151744958475) (lf 7305703377987562766374) (lf 614411)) (node (lf 7449468971) (lf 1008900880973791256) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 8412724202890844700724) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 909834889216999492) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 1117012562409111576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966907031) (lf 8265096213702441074752) (lf 14966907031) (lf 14966907031)) (node (lf 3457285) (lf 7305793433487435923464) (lf 3457285) (lf 3457285))) (node (node (lf 86322065875085) (lf 1116998268757737483) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1144000075715411996) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 1117015860944044108) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 936849886958714892) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3391859) (lf 855785094336987158) (lf 1335431)) (node (lf 12282355879) (lf 1117015860944044043) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 8634103141776224976940) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 1103512760656707606) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 810733703893778460) (lf 7674737338654227218470) (lf 774698310208405636)) (node (lf 35737416605713) (lf 864791188308672536) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 900819986133090358) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 7674521149379438624776) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 981883680853491723) (lf 7305793463174249873470) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 6715389547731715719196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 8634103152771341254720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 936823496263729160) (lf 3211535) (lf 3211535))) (node (node (lf 516127) (lf 1035937872303685643) (lf 516127) (lf 516127)) (node (lf 106115691421873) (lf 8486529180390187106332) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 9150593983432754987092) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9592613174099549683717) (lf 3408255) (lf 7674737329858134196246) (lf 9592613174099549683717)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 7822284277342989189172) (lf 13490495625) (lf 13490495625)) (node (lf 9372022478413690945710) (lf 134706147819630) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695889) (lf 1008892084880637963) (lf 7453340383171314171946) (lf 1695889)) (node (lf 1450129) (lf 1035933474257109016) (lf 1450129) (lf 1450129)) (node (lf 6107586627) (lf 8412697182392592056374) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 7010510420318724866056) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 900819990360948790) (lf 999906876395864132) (lf 30238650343447)) (node (lf 1116998273120780468) (lf 9150395794262824747036) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832853205) (lf 8634031099575349706824) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 8781316788803793485836) (lf 3293467) (lf 3293467))) (node (node (lf 1946361873) (lf 125353654517836) (lf 1946361873) (lf 1946361873)) (node (lf 13624729795) (lf 9371756731943835041836) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 8634112174264247173210) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 7453232284685629177876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122439) (lf 100064618266648) (lf 7453277323980437848090) (lf 1122439)) (node (lf 3020251149) (lf 900805692213133336) (lf 3020251149) (lf 3020251149)) (node (lf 8634058124478159274122) (lf 1026919677798481972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1666396739890462770) (lf 134705073422430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139273) (lf 864785695515344940) (lf 882802290967740464) (lf 139273)) (node (lf 20669964338) (lf 125351037075480) (lf 20669964338) (lf 20669964338)) (node (lf 14832804037) (lf 7822320312737077985344) (lf 14832804037) (lf 14832804037)) (node (lf 17249067257) (lf 7453277314084833198088) (lf 17249067257) (lf 17249067257))) (node (node (lf 10404368998033204142090) (lf 954868683179196480) (lf 1071978764487688286) (lf 10404368998033204142090)) (node (lf 1548461) (lf 9150449837458353291292) (lf 1548461) (lf 1548461)) (node (lf 123710025195727) (lf 9150639012831959007304) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 828753600296828940) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 1053958868151468043) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904068) (lf 8486367059599694495788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 9371981942711529554020) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7453376399873705295892) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 7674593214670058078230) (lf 548875)) (node (lf 15369412781) (lf 1144034161448697946) (lf 15369412781) (lf 15369412781)) (node (lf 13490512067) (lf 8634031084182186917932) (lf 13490512067) (lf 13490512067)) (node (lf 876645) (lf 134702523645972) (lf 876645) (lf 876645))) (node (node (lf 1663115) (lf 126452897726488) (lf 891813892429758502) (lf 1663115)) (node (lf 11879702699) (lf 819754091852234776) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 8486529193584326639668) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 7674512142180183867400) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1144008871808172043) (lf 936857586492899398) (lf 12013707411)) (node (lf 105015777091751) (lf 1117015860944044056) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 9371900858127027437632) (lf 1843413) (lf 1843413)) (node (lf 3178761) (lf 882780300735184904) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 109960491532360) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117023) (lf 9150539909450900865052) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490641) (lf 1117018059967332428) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522871) (lf 7453340366678639755276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3375481) (lf 936849887629803542) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1035953267949748324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 9150620983040286703660) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 1103492970789290026) (lf 16040943823) (lf 16040943823))) (node (node (lf 253969) (lf 864776899422322716) (lf 8191264187117543702566) (lf 253969)) (node (lf 1369129474381430800) (lf 981884780365135896) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 101553310987325458780586000) (lf 954863182198439990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 6272586614173472079880) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136283283) (lf 1026919677798285323) (lf 891817186803892286) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 9371999937318829768768) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 1117002668079775816) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151792) (lf 9150638988642703196188) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8634112179769926238370) (lf 9150611997831264501844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342661) (lf 7305586274501646270484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 7674755344256643710998) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 1144040757645852683) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 58829979623499) (lf 8486367063997741006900) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248690353) (lf 1103503967247908926) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 7674737340853250474026) (lf 1302663)) (node (lf 3557187619) (lf 109956263641112) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 8486511180285328752694) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 8191102041038283653128) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256632915856606773254) (lf 954863185621057590) (lf 909835983359918150) (lf 10256632915856606773254)) (node (lf 12684976283) (lf 7822239228152575868956) (lf 12684976283) (lf 12684976283)) (node (lf 14832803997) (lf 8634058121173113978952) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 7453160222693544607756) (lf 3440925) (lf 3440925))) (node (node (lf 6510092317) (lf 136348502523980) (lf 6510092317) (lf 6510092317)) (node (lf 15235375299) (lf 8043600165833586163756) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 9371999951612480929882) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 828759098391920660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 105562444922904) (lf 101165405372442) (lf 1122313)) (node (lf 11611234445) (lf 1008892084880637976) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 1144013269854945332) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 6124949611188743929864) (lf 2007219) (lf 2007219))) (node (node (lf 663569) (lf 94567060308012) (lf 8781541988576371720240) (lf 663569)) (node (lf 12148170901) (lf 139646433067032) (lf 12148170901) (lf 12148170901)) (node (lf 1827027) (lf 8486403099391829803072) (lf 1827027) (lf 1827027)) (node (lf 2105593) (lf 891813890416492552) (lf 2105593) (lf 2105593))) (node (node (lf 120407060603027) (lf 981890277923356683) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 8265042150715703230492) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 1026937269984591948) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 8781397853597086302220) (lf 3260715) (lf 3260715))) (node (node (lf 12013854883) (lf 1117009265149542484) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 8412616112101741101100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598311496) (lf 9372063008604333998182) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3490139) (lf 8781541973183208931348) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 7674611229068567592982) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1026943869671735392) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 8486484153190006341676) (lf 15503777987) (lf 15503777987)) (node (lf 827437) (lf 134700107366420) (lf 827437) (lf 827437))) (node (node (lf 80999653353768227677749252) (lf 128649974185995) (lf 101166210678822) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 954862082686615576) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 9371981916323250487348) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 6124994647185017716744) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 864790093830291508) (lf 936859785516154954) (lf 14161207443)) (node (lf 135802102669479) (lf 1117018059967332376) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040033) (lf 9150566950839874437184) (lf 2040033) (lf 2040033)) (node (lf 3293449) (lf 8191246156226359771144) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 981894678989979720) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 8486484144393913319452) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 1144040757645852748) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 7674737324360576057356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7305766419586253045782) (lf 7158066364012550996100)) (node (lf 12416589991) (lf 1117018060974129252) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614661) (lf 819754093328646196) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 1103492971191943216) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 85767007469575) (lf 1071947978162110502) (lf 385055)) (node (lf 12953460911) (lf 1116992771199516696) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 1035927976699068470) (lf 14027448521) (lf 14027448521)) (node (lf 1153058410315284664) (lf 7305604282303086018568) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136283269) (lf 1116991672695062580) (lf 909831585313407038) (lf 117110136283269)) (node (lf 136901614297269) (lf 6715425576528734748700) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 1008916274136842312) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227927) (lf 828743704692031500) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 116557561364556) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 810742496027377708) (lf 5033730115) (lf 5033730115)) (node (lf 15369789637) (lf 8412724223781565628506) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 675621314945531924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1220741) (lf 85770966892568) (lf 936831192845123606) (lf 1220741)) (node (lf 15772000427) (lf 1117021359777448042) (lf 15772000427) (lf 15772000427)) (node (lf 99740291233317385788735498) (lf 7822320306140008218676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753461969072) (lf 1103496271069052996) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695903) (lf 1053928084040663068) (lf 8191264189316566958122) (lf 1695903)) (node (lf 12148170915) (lf 1026930672914726936) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 8486529194683838267446) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 828755799051681800) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 819742003734659206) (lf 1026920777309929483) (lf 999907975907491910) (lf 819742003734659206)) (node (lf 12013887643) (lf 7379562406379015110684) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701915) (lf 8486511190180933402696) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 6510092305) (lf 139647305891916) (lf 6510092305) (lf 6510092305)) (node (lf 46734412161093) (lf 9150404810258172526636) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 9150612004428334268512) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260753) (lf 909828289731313684) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205143287027277830) (lf 5100470283) (lf 7674737332057157451802) (lf 9740205143287027277830)) (node (lf 846773498580123788) (lf 1144000075715018776) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436448781) (lf 8634031088580233429044) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 7305541231908302716936) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 981879282806915083) (lf 1071953475720249392) (lf 14026940557)) (node (lf 9002857885867424759956) (lf 1035944469373550616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2023647) (lf 954868679756578880) (lf 2023647) (lf 2023647)) (node (lf 2105537) (lf 101164197412872) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 1026926274868150283) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 9150485866255372320796) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 1144030862041055308) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244337) (lf 7674611223571009454092) (lf 3244337) (lf 3244337))) (node (node (lf 1417379) (lf 1008926169741606923) (lf 1417379) (lf 1417379)) (node (lf 954873085387358340) (lf 954857684640301100) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7181262891) (lf 1103486371437723656) (lf 7181262891) (lf 7181262891)) (node (lf 3277151) (lf 8781559987581718446100) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 7453277321781414592534) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1053965467167572064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8634085127377715462188) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 1103490770423824406) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293082253) (lf 136348770959384) (lf 855775195645329446) (lf 95118293082253)) (node (lf 16040452263) (lf 1035926877187244056) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 7822284278442500816950) (lf 16040714443) (lf 16040714443)) (node (lf 2089207) (lf 7010438362724686807048) (lf 2089207) (lf 2089207))) (node (node (lf 1220629) (lf 98961147199499) (lf 1071971072872398928) (lf 1220629)) (node (lf 105015642742935) (lf 1117021358502264856) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711852233) (lf 8634085138372831739968) (lf 16711852233) (lf 16711852233)) (node (lf 3260685) (lf 8191264170624869285896) (lf 3260685) (lf 3260685))) (node (node (lf 990895282651824268) (lf 1008916274136809483) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9371810785588483047582) (lf 8486511165991677591580) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772459235) (lf 8412697198885266473044) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 8191264172823892541452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7453367393773962166294) (lf 4630585349)) (node (lf 1450121) (lf 1144039658134208523) (lf 1450121) (lf 1450121)) (node (lf 114912455614601) (lf 8486322028001467220020) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 134703463465030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 954848888546885643) (lf 909828291207708714) (lf 1187979)) (node (lf 106114751766673) (lf 954868679756480536) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 8412670160794827784246) (lf 15101206673) (lf 15101206673)) (node (lf 2007261) (lf 693629116385280008) (lf 2007261) (lf 2007261))) (node (node (lf 954862087049461892) (lf 864791193073483830) (lf 8191246189211708604484) (lf 954862087049461892)) (node (lf 12953526453) (lf 8043591149838238384156) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 1117002666804346952) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 119856096297036) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8412526040109193527340) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 8486529214475047567450) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 7305604288900155785236) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 94560952975371) (lf 828753601236353050) (lf 73735)) (node (lf 8633859947400709554314) (lf 1144050654123114616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 9371846808334429126708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1103492972668338246) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 909828291610361904) (lf 1140957193)) (node (lf 12282388627) (lf 1144024264971190296) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 9371981917422762115126) (lf 186922681647124) (lf 186922681647124)) (node (lf 1153061708850118878) (lf 8191120055436793167880) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1677893641) (lf 900825487650652224) (lf 8781650089261079969866) (lf 1677893641)) (node (lf 103366039781530) (lf 8265006121918684200988) (lf 103366039781530) (lf 103366039781530)) (node (lf 105785658228184424664121374) (lf 9150611991234194735176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 7305604284502109274124) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207314849808) (lf 1026937269984591879) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 55531042021381) (lf 7822284272944942678060) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720617126) (lf 9150639026026098540640) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7453340371076686266388) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138699) (lf 119855827861528) (lf 828755801064947750) (lf 1138699)) (node (lf 4228259887) (lf 900814488306286616) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 8486484157588052852788) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 5682263782215928414216) (lf 2040053) (lf 2040053))) (node (node (lf 936845489248239752) (lf 1026915279751708683) (lf 999903583229689918) (lf 936845489248239752)) (node (lf 65424633159703) (lf 1008926169741606936) (lf 65424633159703) (lf 65424633159703)) (node (lf 2023575) (lf 1035933474257207360) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 7453340364479616499720) (lf 3252619) (lf 3252619))) (node (node (lf 1946378253) (lf 1053947874981527616) (lf 1946378253) (lf 1946378253)) (node (lf 11732696719620923834398) (lf 1026906483658948636) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9371954918371161129118) (lf 1117012562409111628) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 855785093665898508) (lf 3391797) (lf 3391797))) (node (node (lf 15369412771) (lf 1026940571136852058) (lf 15369412771) (lf 15369412771)) (node (lf 1026937276696404100) (lf 1035922479140929580) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407411962027) (lf 1103496267042521096) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408225) (lf 7010456384819777716246) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49541274445809e111296ec29b0c8d087e031821ea5b7125c32b52d980ce4b62395c72b01794b6628a807ca5af05ec0b152d581fa125406d52d381fa125c06d52d187460762967c08524394b3616392bea3af1ec43874725817a475c39252cb856a036a964d20d0f654a9e1dc92a6a413482405e52c7850647ca962c0fd25814b0e3d987c3907e1f0a960c08d051e036a231c08f08c51ed602f80bd0e4a20f43878075000e47d2161c2c301b51ca605e87250e5220f4416870f0f6a01cc0048404a57702f43928729107a20b438787b525761012233c08f08cd4afe035829101b54af621684aea577002403a52b985fa1d9295bc2fd24394ad6127801102c54a8e074848725454ac623f805f07724ac2959c05f2563109c20352af81d212342e092a28e5f1cbc05e43818d920e02956c0bd0e4a20f43878074a55713ac29152a980be05740a552a78bf2115a8c2c58323094a9692687d4a54710a437fc05f0dfd4a8639280bc8df702f41d186faa53f109c25a529d84c20aaa8fad1f5043d209e42088270ccd4a6e1df929989d60fda8c7c057231d4a5e9268776a52b039c949c05f00ed4a460ae80e704fa1d92947c05f007e10bc039522781d2486e1d182aea3ff160c25a476580be486c3fc8765043a004400391fea437017c38b873b244d482690d82208f2f20743cb46fda43e1d0a00bc017017a482437e528d8ff21dc2945c2950c8d4a160d6808325091eb641687aca513079c13b52878216495a3ddc79d0f754a161be81630f321fe43a352838e4e02f2905c0bd2416058a8c2c0bd096a46143925281852a194293fd24f03b149f602f80df012e01cc93dd24d0e3949e60838148849302141245277903a1dba93ac7d90f3a1c8a63bc7710ff21c8257cc08901ea09cc91d4aa195f22a8463b812316892be657c8121024a2e3257ccaf9024e29ca8f4c4c523d11c2638487e2a4e71a243565271908e1fa642087e8906720d4419472d8e5a02f23eec8410fb949be0ac82e8a4db122c914526b8536194a934d1db05cd499e16283aea4cb20ec8b75263858a0eb2930c2e724bf1e1c3d3883b0d5d210e422884323b9497624c80daa4b712942bf525981e61d728f6c0c3019247b292bc069037a0c440ab5255817a48243b55253907a1da2928c82d0ec1493e3ab924d905a1c4a920c0632481487603080bd243a053a925c0bd0df71c9437d8773055d4926132824aa48f0b9c922d1db0d59490e12592258ed648941555241807a01c291fc0ed24511c6e41f871aa47b1da4127523b80a6028a916c08500c6078c916824b24731d7c91bc83f0ed5486e90d8760a42f018c916475d8112012405147038f7602f4381872e8e031d743b286fb0e021c3c3dc9216a46b1ca405e46ff817a1c9439486fb0dfe1c3c3da9217a42e01d2919c0bd080e1ca4918c82d0f6948be3bd82aaa45b078c10f522b87721032914c0bd0e4a1bec3b982aaa44f01c400281488553025c154871b244b20fc3ba5223811e124c06d5221a43a02f290cd2190179487e4168736a43b1cdc90dc82d0e514866395919502911dee380877aa42f00242034733907a1cca902c061240947be03880bd23de1c3a90ac81d0e8947ee8fd875ca42706ac0a45211853a0cb2907c83d0eb9483641f87408f6320f43d8520b8e82482641f8726a40f1d4c0ed5205820e480e05e87290dfe1cdc0a552018216055a39cc739103a1d8a8ffc14900e247f639991fb907a1c3a398c83f0e6147e616283b0a3ef1c043b24811908220428fac765017a1c0439651f383c608728f8c2a9017a1dcc8f7c83d0e4947b602880a2a3d713ac09f5179a2ea1aaa3c7c68922f11c2e37486330dc107c6385878e83df07bc0f8867ca3d3137c8f3c7e30d5e1c263848838a3cb1a248ee870d8e1a210a8f1c2c523c31bdc32c51df8d16179c35551dd8d121b3a8edc8310eff21043bf51d38d0a474a382c8330e0a1e8c1d2470d8e1a20bc35751d985460e928ebc6fb0fa212c28eac3710d89474e16982f6a3a3047c17451cf8cfe1bbc35b51cd8cca0ba28e5c6890d5d47268c88036a38f1f7c26f51c58d221b3a3c4c8450f11470e2c287dd10821ffa8e0c843108a1df28dfc2cd05d120a641486668fbf20d43ef51bd8d2a1b828ddc7db0fcf21143f351b98e0a1e3418251b78cce1fac41a8828a36b0d6c1ae82e104bd46ce3a78781906a1e0215bc2c9056e036a8d8c031006616ba8d7c1f50536097a8d6c36f0d8946ae14b825ea35316144198835100116e634085b8a34f1b9c35b51a58d220ddc18151a3803a00cc1fb51a186b60d7c04681e70532097a8cfc38906b51406283850102390bbe177810f0271163e1e3858ea33b023c24d83c708cd1e461b3835e855b09fc156837f0ee620f43c8519b86da1b128ccc06d0d46106a8cbc7b7232b207439c5193819a034c01b519183d207ac33e518f85e604e28c6c44900f9462e3288659052a462625280daa30f11fc25947f3907a1fca8c2c83d0fa1163e047849b08bd16262c785890d8945fe04783c122fd460e24a806d086e0efc20d518180ce125421f841a888b019c07d844500f945fe249845ea2fb084c0ff8036a2f70dcc36248079082201a8bcc6ad22ef1b348bac82f22e721144215171823605e28b7c68d0d5d45b626684cf006d45ae357865f05cd45a60f68297045d) (ReplayFast.packedGroup 6 0x59e04181668447018c111422180c608820a7c061029d052e030814a829b01840a6414980c20522229c08708a5026604080988137020404d424f810a093a22bc08708ad0936042824c901720d4414478d906a1e323e6c8410f991d36420874c900b20b440547a7907a4a823d2c7a70f491e1e3d387868ea31e9c3a84803900a200a3f7c8050fdd1f8e40287e28f8320143e040479046011a40ac82310291f3e41187ce8f7f208c3df4707908a1c1a3cec79d1041203e3ce880e8ff71e743fd47d98f3a1f623d7c79d0f5d1fe63fc881e901b1fe440647f7903a1fda3acc81d0eb11eae41f87aa8ccf20ac3334707904a199a023c707008d3936073805f24fd38de0d6828506f91dc602f81a301d2057c01e817d24fd1dae03192c68ed3041c03092128e27068c389475d811a46ba3a3c08d23551d0633f91a68e4f015c177445f811e117a055c0890155029e04480a688c3023c2304465811e1192117c06b045d097e046825e883701b420d415780d2055a03ec06700f9028e04480a28153022405444ed8d0613b217bc68505ed1ade33f86b68df7022c8b84179811605e20cbc06b22d102f6150925c80ef01dc0cb909d21c641c40d190c70106490c77f86fb1fbe042c0768e4d00d2055c0df9135017a098497990fa817b078c13e806304961dac41f8727017a1c8624687208df703b40f1808304fa057c37d472189fa44aa37dc7692481065e03b81970df61d048338ee71c6e422485d8f7d010606b414481e301be093c3b887f90e8e437c0bf87130e423f4413092f28e8309fc3a090611ec2418c040826303c61d723a0c27f010606b491d92d71dba38bc7ba80e900760e8c0bf874105523f3413090bf25e70bcc02b810b00d2055c06484fd09e613fc09f919109d6085401b85a107a149fe93f8070a5af018c0d6808304fe01a40f192f7049e055c3b581bf107e1c9c3ba92d701d202f407492f304c60aaa979cf9f091a13f47ca52d784fe4be473c523b810609fc8408ecd25e63daa900ce8d030239e2879c06924011bee0cb80770df6419c77390892176020c0d6805f0512078c127876b0ee220fc3fc87270e8e039c05e87131fa2042c0348157037e43cc24684fd21d11c4e041810502fa058a37dc19700ee1bec83187131db9489e2d580368e8303a40af817d24fe4902389c1ad0106420413f84fd09f2433486b92af21b11bee0cb807700d21d0403192271d721c4c7e0810b02ae06fc83d81a701d2021413f86fb091a13f483a471381d209fc0af87132481489e0f18063010a09fc034824f0ed620fc39387752476489c085815725ae03a497ec3a304fe0aba96bc1bf035a09fc78f80ed017a123427e8f12a47709fc0f1810502fa49e2913c27f010a078c127876b107e1dd49138e8c8e83021413f80691d9a418407481ad07461d847e3810b02ae030c0df90af25fa20fc3a0876b049e48ec00892d6a5fb017c39380bd214b123427e90a48ec3057c0be876103b14bee07492408aab1bd432c40a5811202920cbc1970482437a0cbc0770e6e15548f94195832e1b0c0ca455584fe02140f1855525f63d84131875ca5f7078c13f82411f0a4be6071826302fe1c8297bc101021649e4972c17f02fa3cfa390c085049e1dc43fc872124f2001404b45558aaa0904835475da5ca092a2aac1e3010a018c13f81ad049e1dac3b8883f0ff21c9c3aa87470eba49e40b38101048209fc03480ed074607740ab80bd037e155488c475d81e605ec3ae826125c94bc60be8fd6a5cb1dac41f877525c703b413f82aaa56b04541b05279810a06b49788162a493160c8574761810a1d643aa881d107e1dbc3a092b480ef01dc3b09243848243ea3b0c76120ce422485d901f010606b408380630512078c17e92f68ec31cdc3b091f3848242fa3b0c1e3010a09fc127876d105a1d84031827f23e60904971523d835a018c17e92788e6f09048484077a5ca1cdc84e90e320e2431c77f903902ba48f47ef805101d2078c041827d00c6492403b924301ee44cc2189136a493020c3b4c70f107a1da4924524381d2490c97ac08904c2029a91ec0e903c6020c13e92410e1e20f491e52eb8fa212ca39bd2eb211242047669061201a06b4083815d25ea1db4416873725514bd6074805f010a09fc127800700e21c4e389882d0eee486a91dc08501120934130923aa5d70a2497582fd2006407c7529015010603a40f1824f0ed620fc3ba921aa5d74bd475c9067200606c494852e78ce2182a972d2e525d64b9c84490811d9a41847b5827f010a4bce074803b04c609343b887f90e4205fc04b52e785fa4b9c80152eba5ca4bac9728083035a4bd484490811d9a40347b5827f00be041c13192f304994bd60d6808300c60a2497a90bb203e078c08392f7849e4bce979876ca5eb0a24031808325ea078c127876d105a1d848f952f5835a40549488edc8f2b487c3ca52f3905a1cdc0a752e5a13a438c83890c71dfe3e3c13e808325c94bae83090671ec2418c031828901024baa978c745049d4bbe1b3835ca5db15fc2688540a5d747cc131923904994ba631692778dd21b923a2d2770e894b9e041828905fa407c75290151e9e4b9607481e304c6490a3ccc7f90f314b8e84882fd20591f2e3ce87ca8e7f20f439f52e1820605640a452df80660ff28c6c067231948ce2129232a4ab)) (q (ReplayFast.packedGroup 6 0x100e1278283010a018c3b69237249a494494180712526485c23e803f0076107420185bb1f224b1c7ca53158c961b12989d31300ed4ace0d192b325ff3a94778928725fe3a3294ec1e325394c4e11f823d1de1481e3999206a623167c2dc53078c5a18228c4c39f06d24622975c28303c602140319254a5670a0c0f181ab253b041c3a24eb99d72090c835529ba1f6078c42081051fad3c8e3268f22a10301240524c7782fa3a32133d061210209947668c771ed605fc06f803b00e21c4438d8267012d193e32786c4a493036426050b38a4a05a263bc07701ea02241328ecd20c24204073929b253a42741498c77007209cc0534c7781ce068c02f808300e21c3c38a924d0e7e1d640ed8c77201a42b6083816298ef01a40de80db08fa48d414390b3017a31dc92490aca53b4a743878071000a001c420529d850a1cfc929923b0022093a94dc17b15f148ee0d68162a45f0e7c8c4c2db06bd43d6906875503b109961329090a1e30e1c06d50df8526070496950c9838231da85dc5a50c1542261da84049fa318bc06d4265848601de03b826521bd02f60de80690179099603b8265217d3f3613e85bf0c4531de15091888ec3167c30547378ed648bc886424da49e076a03bc0770ec2093484490bb1efa09047738fd10076037c864424d8ec201dc39b8c7701da418c0f1827d1ec2098c1264c7798ee4bac7ba90f102be05747e69287202943c601d817f01da48ec0384c7798ee090476e50b188ea026263bd0b118ee090473c8ea500824a1c74650b183c609f412090b0a1ab3e542e08fa0a163041c0d18e7902fe1d1263bc1e304fa31dc1208e7898ef03b40bf826318ed1cde830873721011d8603b82412162422483390bb1dce3f443b090d521e14396173877f0f420e9286acfd101ce068c041828303c643549598070a1ab03dc14181e300c600e401f90e5014e0984125881d0eda48dc2dd924d2506460c949840321d13f460af815d1fa24a1c80f476181ce068c3b0901f250e3f4401e90d48ec3041c3b0870f252610c487a50d7892a130286ac0eb21930a0c9578070a163090403b826521023b74031827d01d242c47e69287202a057486b90d521b20144074827d21921c5c3bd929d248543260289293251e107421490c92536433286bd287202a418c0d58083260e120424190cd09ea435a983c15d0f4e1c3c949843121b142c6831815f25f61c3c39f8712832703dc0c980a484cb4c1c13290b0a61f0efc1fb530d806a0fe2957d2af0e1d4c2e0af815d1f614c2635e8658a31b0124079918ca60f1cdc83053058f4e481a981c03104294bd609581f9006d42c607690b0a54f4bd4953530182961bf40b252ff820a1d1297cc519068d4bce305859f0b5a0852957c1e3255d48be8fb922ea5d703a413290b0a5c305ec3a2c1630e8a093a96bd19104294b5625192c7877e106a95ec6850cfe0d1a959c70f255f494c12752a98e0e1df2953c81d2547446c2e0910ca5431e9c97552918d3e1b7a942c1bd21e549fe25d8658a4fb0a8425180daa4f31b74150839ea45f123439650e38062045417b8214a163078c13d824c8e6f03b403b87371d9a42c47b5826302fe00ec04b871d2122493487180711f8e0574943900ca16342c48485225a49a4a4a8ffd24d00e139360d1817d007a3932858d0e31f8e4a1c806815d00a203b48ff8261244a05ec9179293216242b4921c0f7014d42c621890b0a45f041c0d1870f0e7e058a912c051015547fe076827b23fe001c12651ff84f603b40ae807123e748bc38b50e381da09ec0af803d00e21c5c3bd8265055531de04b8c770495431e8fe80709c5f0f141e1867c8dab0a8436a839e93071bac34f856d0dbd1d86399814a85531e243be424da44a092a03bc077049a0aa485d90e303c60a143b042a9a3e6093403b91ff218e0aa485f431990061612154cf750746418c0bf80e31c5e09f417c82411dba00ec4108771055240547e6826100d20c64186810b00ae0bcc09c813f0a9e13940cd91910cfa0dbc4c18214a48313141eb84dca4771c4438d8269012d260e2d0859f130600da916d21f029d48ae3b19195029d4826085918ea3e7093403b82f923e648223b4c15d0ed147ce8f9824d00ee47fc83190c71dba020c0d683a30ee23f3417c8821202a01447178089217e13e486b922b219a211486c522b821601a418c830d05e604fc272867d23220f2c01b476185f21d82909c105108147ce126807705f247cc904d0e321760cbe14291ae864f0c9c33a832ea3e747cc8ffc24d04fa01dc8fac2f9235f078c3b0c76b0ebe48dc127424da13a420484482850ec23dac13180e3244a09323b0d061213a06b48408285211201dc17c87371d9a03a41d1837d0ec21e4c7e3923700a2093c126801104c24a140bd80aa8ec3068c3b051ab835e4812154c0810551469e03191f4a2e3018c9045169810e4a8a422c27d255d1c06032870090830a1493c483f81d64af241ec48323fd20d604392a6905b1224915482b810249f2414c1a525c1209603692d4904706949544821834a4a4240fc48125652076141922c80eb017c03a407180be01c2039c05f00e5058e0418162843b018c10e424b810a092a0b2c08302c905a6041816888130194204440780ca101a04bc081012d11560438454880b0194202440d80ca1032205c0650815) (q (ReplayFast.packedGroup 6 0x4a9e26291c7a38e1faa94fd00d149e1a24357811f10621f74270847313914a760c288cf24ab15248a65227a01a472c52751f98dee47e2909c6f70d89482e3ff88010fba20cc26f865d0d5d48061748934a35f168c2d08036a303132c29d515f8d021b12161c2b30585456e1b386c4a2a314bc500514d82e214f28a5c63b01b544de36289c9226b18641b38902a2670da43625119906645ba857c127030941ee04180870a8a152c83d500da05a28b44e486110c32290c481859f201941ee5008eb913c941ce0e58890a05b18544e4500d8c5a400e12b86069fff095c1ac4ff383ce097a7efc83310251b6e36d835a9f231fac791c8330d5d3c7624b84bf01b53ae6262852e9c6f018c3dc923123ee48d4006821e9bfb01540524c779bfa06ac63b4dfd9bfa3ffc0d990729bfb06c40d681b5200d31de0d781ad2075210638d87b28f33101c39bd1d700e90df613f83a306f91c8601f80e9085e01d21bfc5a50c090cbe13f83a30e5a1e641be42b18a9a067a13ad1d700e5099e2a28179003a0292132c57109a214ea0e9c1b105fa05220e8c4d10a8a070e2b2853a80ef01dc99081c301ce01dc75c81c304ca099c03b82b1065e074477881c32302070c06e804b00fa10fc953826483a302bc06e828303c6090c07081d1038e074c73c82751d4a4a1c0858eff049e1dbc3cb8e3706fe0be40ab81bf1e3e1b24791427580a2064c1218dfd1f223bfc1d4920116be028c2c98274865f0a0c0f18c770486112406e807d00924602158c1c300ee40b412180ef1e39070e132828303c6018c04282672626070c0af815d20d63f04801928709f241c483d81a709fa41d4246925483874c4c132828300c60214133807705620cbc0e187211082042c94381bd02ae446417c84fd03521cda420c28303c602140d1815d20a2414c90591a70b7e42ba390c4f90346057442092ea838701dc133826526260cbc158828300c602140d18ff31fbe070c80691350e421cb48fb921709fa44ac2e09136a01b0cbc1588fdf0386068c0f18063080613f4326900d092212348a8500da29a123c8af4fdf9fbe042c0ab82f920193f7e0d181e300c63f7c201815d24253fce03b826704ca4c4c7f9832ea0c316b49134ff389f23fca806c283235d3fce0d181e300c63f7c201815d108313d4822848f215d0cbe19782b10506018c04288411fe64a1c88c91170352120c27e87a7221a1f44213883c9fe7068c0ae900d25d5210627c81a310824baa197c2b10506078c031808503460cbc7f981bf20c244cc89a848324a941860f18063080613f481cd039090612348a55039a2b612048a64ff385620cbc0d181e300c63f7c7f981c29fef17242e7867c865f068c1418063010a3fdc085815705f213e41979133226a120c2c187a709fa1f4494f912a9fef068c0f180631fbe100c7fb815d20193fde0f18fdf0346018c7f9c403108305744204fdf82ba40e2420d04f090213d482242b18506078c031930b00d24a74158884101fa3f7c14981bd0622495c1cf802b022a1a7c86f80bd06be1af436f4fdf83c6018c0af930b09f213f47f9484180c6078c141930b010a093c91b84f90346057c7ef928285634a7498583a90346210483082b1037e057c3268ff6a53b057c7eb5061a616068c4208403056206fc0af8fdfa0c23fc2420c15f1fbd0ac61d080690806093c23e876f0f2e38dc17c81570056007408092f7108203d40bd80db0562028a909d05124171244857c64d20a942962d7867ca13b1a143624ff39fbe3fcc7f381ad091a100a7fbcfdf1fee3fcc0d68491080541862418ff2a01b413c241905084eb09d43624fc78a9e1b127c8c1e30506093c3b78797020e0bf442081c91c6d31de0d18e8d18ee056497f921284cb099c03b906104ca3b3402f80e702be05748488fc7201a4a1c27c909d215e42947c843c987960f2433e4f918346100c008920b02f62be47c8520b810a0a149054403810a0a1492a42678806099c94e80e71db94a8e8fd821ea47b0bf491e873904394a7603b92af04cf100c0738266a5370bf4081876b0e720522900c1910c9d1db671783f68e8b125420d426780ee3ae4201826700ee1db43a2929b2545207609f854f03351d1640e823f1de201449438ea5020e078c05780b101ba1d140bd80a4903b078c058881d25364804959529b848646060708f84903b20747468c77016202bc08281e30e8940b60779116903b0374058824301120a4c0f1902d037a03bc88b80bd104a4a6c130824b103a1dbc90a871323014a6e02480a6a3033fdc2e38fe6a05b02bc05892f1253a40b23b6c40304ce01dc94d876d23024a8e0708e78a303012c8c0476da536099c20180b100ee4a8c0778f1d03c6093c3b69251242e3c842df8f22a54701448c0c24303c602c4127876d24a202c406e92170b7601f407792a3081e460488b529b84ce01dc991929b04ce078c03b93230486484e77f92131d194c8e978824318ed4c8611e90bea63f18e436f4403880642fc11e8076a63b47ec10e5319888201f2957c243217d100e133807726264c640d192af08054b8624187a6a55f0a0c95792e0a63701a40de80daa5c301c4002828303c64b8457c5319847a41aa98bc69f0dd615b437152c7807610b423a807324f749ec04c44038506078c2014f91a5ca3e440bf8f4e9f2305ec904817f1f09) (ReplayFast.packedGroup 6 0x4fbe166812527bd4f9e9f38695271614649f6c99d10e207544af53e7804a00643a083430a2604fc19e806927ce4fae442886710c60b342c287ff27d31dfc17353e782ba057c7db842920e54f960ae815f1f654f8e50c93e1911e07544bc53df85d21e0440053dd80da01ac31985dea7b7411c9ecc42920ad4f5e0928e80a7ab4f1c445539b86c60eba45ec8bd27354f4e2a486c4a7a301ac0348395279f0b6c19853cd90f627740ea8966a79740ac0ae8eeea79301ac03482d306594f1e036806b278b16742ee47418d2a1d02127c5f9049d4f0e38a87b7084e1014004807286fb069c1be53c184fa469a380c701043d4efe12f82db277b0d9c1ad53bb8516087a9dcc04901e601f29dbd19308354ed6251841aa7671694306531f8dd24c7a9d8c6dd0c8d4ebe1e0845ea75b1a8437053ab8a4e05a21c0c1b5051a0e029d4c06103661cb29d3c4d3079e19f29d2c28304454e8e0d8814ea60306ac083817d02b24c029d0c49f0bfa0f3c230539da73a4e7c538812517154e7e090812715e94e7654e8b43024631d29cdc85710f6049c43148bda736229c09288bca737048c0908920a7330d8c36253978c661a7436f53958d161aaa9c9c4c927231a9c33e519b8df2466a9b4c65d0cbe4da29c7c54d0b294e36268853b07fe14329c5c34526f94e262ce85b8934f16e402d89a6a70f155c294538587d60fc401b52df803a4b7a85dc08f011a42ea9c1cec5211a108c84752a3a54601d2973c08f011a4b9a9c0c61312191c2e34e870aa6bb185c51d48a5a6ba22929bfc08f0116152429f537d8de61ada333c6670fc613729b9c54f06de4dca9aec08f011a4d729bdc2c50cb1273630c89cca6f3186c36653778c56194a9bac90111e14dce34192129203023c0468900a4bf497c17449018c2a18444808761120d4dc6166812105d14dbe1b7808901164dba7ddcfbb02fe3eec044808d02fa3cca9b7c54d03352736047808d0c26185c4e6536d898a137a491c08f0116151c9b0487da6da248c432812710f9248e091812112454db642d88ab024a23027d3cfa702fe3cb29b5c4c5024a4da626f936785d24d963c387e4903b0224015801b011620740ca53638112023413b5361899615029aac36d26a93eee044808d01163d640c18fbaa6bf0af413b535d8c26235c3b0861711994d56044808d26a927364e68761138d4d6e047808b26b313442b98542a6af023c0469306a6ab0ae413b53538d1a4d4a8dcd1b910914d3e9a78304a6a70c149a8c6af269f07c441d52018d0a48029a6c5570a554d2e405884893cb0db44f25349a3fa05220fac055014d07ce0f981f50cf94d1e042827b0e594d16921837301494b0e24383b9081a4b0c22b534389160ee42e3840ca683021c24487a6a67f0a240da9234a67b03d413680a6a6771a3c366516b8f421e8c3bf883322d54ce6026807c9087210c417514d89a2453299bd32b01b6022c1af51338a9a19fc378913284eb09d4202430989461b7a180c3010cbe0c2299ac03b08da0262999c52708a54cc602b813ea65f1bc4362471fa42a1c7c04c50ad835642b2996c513027d4cae046829901b54ca608181071e5d480e0309202a44f078c124522180b600da8a8c5a7226b1a9433e507b891e16f420343ff89360ffa839cfb509ea3eba816c1a524420532806c2d306e20bda524c5850ffe20043ee883309c2137c210865d0d55290e287851507ed286e07a80a694030b6c1ac4827908e166c41349e585720ec24bdc6f30d89233e2a586c491231a248f4414389a214f209ec143003a04f2107c20f1492286c4489073119d24d62dc83d309b922465218a01041e2924448851313c922461078a49201a25ec37992af0d322244092893506821ada806c20f1492403450dc517143540360ea8890949f0a641cf4a4386d215241078a49145b19fc51643ff878e106a1fac3f500420ffa516c6ef0d89272602a89a787820fda107c20f205a28b2481c2d506bd083e10789c88f9b132c276420fa44e20c489a87e9041e286c83d868125fd083e10783d3139218449888a42841f083c4e4474b82e20672107c74b244e20c43e687e9134e27943ee84dd0cca1dfc30c8903041e0b9c49a49a7a01a293c0418087010245449598a010a8e13b41e983ef134e2724255847aa64f1a9c28653258d4e0caa991c6f7058a194a905c2cd06ee0c121e1c6770b72016c1e183f6a4030dac36251378aa647723a5c11f010602049058a1b226e28043a58185119e4c8c49a854d06d248044f2868325fd480604180871d721fac3f3c78105d51d2e89b8a01023e020c043874f0e961e043f3852f0cca48043a58083226e280404387e71d722794341920b143641ec1b292fea64744dc500811f026a4abc4f2532184ae1e42985c36925ff1bd43625137a416286c2a2902d145a1a0437a9136a53f167c302529d86ea0d6a905d2ff13ca047c905811f253e4bfc4f2930b255e28042c28553244e20c43a6808301024a72989c5a10b714c2e95784d114014bfe94f900d149e4bfc265915114021fa42ab87ff0b094bfe08f808301024bfc46781850e9e20cc91352ffa53e403452786890a9e1abc41c88030b0a154c2ab914d14014bde2cf92f187de16e294fd29f13ca14444d384ab13914bae35e8650a567155c29651518106021c26184cb22a14abe04180871d72)))) (q (q (ReplayFast.packedGroup 6 0xeee17f8979112a177c18c8a25083a01b403580670bb63fec854852309ca13a41dd8f0f083e50c479350a99dee108477645df884e177a44ac9790632289417f90a9112a10c42f385df143122568548979110a01b40348894a5571a9c9e750a992f20c64512806d00ce0eec78c4ffb883a4aaa1dec8310efe46fa17fc2ff00da0ef47f4806d00ce292674584311fd90ef64bc82ff00da3fac7f6858b063228941ddc5e707750bfe20e80d301820bfc21384291ff23fec2c584c085ff019c17f8e90877717a450c93cd14250bfe03383bb00ce278c17f43bb8b160bfea038e8e85f7171c14592352462103400983bd0776487417f82fb0d561c1c4174a1f8b4a284c3078a1e92f3019c2c084a9215225e44f18e8e8f6f1edc9189195246a002c0a549e3883a416a4bcc581063242a4254841d00da01ac03389791e2a37ec77792ab0a46139427489e314924ec42ed93e0a403009400c94169493019c0368581083a3c5429184e909ca4aac035806d00ce3b2c78c93b10b7e3c6a4f1c02500321bdc362920106de04e24bcd0a90952278ca098979285a171c52449798c3601b403585bd0bb6223c0ea932312f1504e20e831900ce4aac29184e509d2504ca18942ea8671084785543186324ec2a09cf2b08423c429d8c68301a60344036806b00d2009400c80270c921b14178813906e6504c353850d042a4f1c2dc86790b3e4ec4198542d80d6019c7684a498c360c64254806d00d6176ca1649e3a152019c77b841d00ce42a4254806b1d8a0c6401480190842170477684eb07f64f345238a4913c54f5644d86af23be1ac4343888f0bd24f523e0c7c1107150be78584211e4d509e14492b8a153509c254942f0bbf177c035806d0bb6186c20e831900d24aac85484232856428c8a2864d27ba50c487350a9863201ac03685db0c3601a48a990a9209619349ee90ed286303a413e815d034a4ae444d878f1141177e036841d063201a42178429255644fc81e84f702ba4f1c2ef542fa84e12a4a179431085e107418c806d00d24aac81e815d1136179c447543180da01a4825831902ba223c44d91a9272950be254841d01a603042118429285e13048a2542fa84e107418c92aaa85b508c523542ba556410aa13c4a9083a034c0609427085213047fc54298efe0baaa13c4a9083a034c060806d09823fa22efc89b0bd2222a2edc5df0ce2176aa12c1a51e5940a60ae9028a84746a43585421a84210bc2119112a8434414214910aa83f443ca0ec423221142f685e826321b9506e374915aa7ef0d9c0514f5f830605f47af50738dd21b1275fc6e922bd12a675f842d0952107418c806d00d24fdc83992ab02ba40f2839c4a91d7e4fdc034815f02ba41ca9fbc4ab10e94f3635193c6a6031a243654ebf883a0c6403684a900ce01a475184ab1e3210ac78392ab1d16056443a44a9895212ac2568425084e019c18c841d083e3c3c9558e9327ee500c06980cf26021ba42bf81591d7d4c0618c93f700ce1094213841f1e1e1074a0192ab1d26040c0358ed1094e034c0678651034a05649e68ebf051215fc36e8f049d7f109421380670632107420f8f0f25563a4ca0193f7034a1494081930102963afc39a85390f86505479053dd8d3a4f72a0cc6c5282f0bc41b48138a82b0ee4229520583564812816c67b0a19215602e82fd05122154816541385e20dbc1a35411835648a2a07c683273139fea068e6902fe39faa06c18302fa39b2a05c6f727314f3642892028d6b4ff47774319a7ea0c6435a85190a264fb40128019279a500c0ac9407027e0d0ca04c06d00ce3bbc2128ef6a80f01b40338e93084a3a2aa02c33d27cd1e6600a80070f31500e036806900ce3aac2128ea2a79b01b40348431084e22560ae904a8d6b4f34a0086b50632129c32c86510c5a225415e861310b94f369e694018dde4fe2740c3691d014ffe03693ff084e10b47f153ff80da019c745841f1d114f6e034806727b54ff6213842d22094fee38787b108090cee34d833b26f94fde036806727ee455c2188f16a7f31a6435b53f7884e109479453f58d324e2a9f9c12509c1439616690e4a7b73c94742806900ce3a760ac8e9c9f5b009400c813b06e204fa792c15d02be3eb218cc3190a324f6c792522ba456088a9f8cea702b23a3a9edc51309ee473c82d8345005200641fb93f100da01a40ae93db27d94fc603680671e4e3c54785842127d9416e06980c109813c9634c91cf0a320c6403380d30182416c2608f24a0b70d140ae806d00d2416c824842927d94fae03480671d52056474853e3868604fa489c697239d0c669f193e706321a649be431990ce221448988a110d60ddc8e2831910994f9e03580690d360b6c19653e392264f3645086b327994f5e1d287a5109d4f361a1938b067a218c4358867265b0b341bb86910d9e4fa442349138e820d0c19e891327d53a062a4893f82e20662489d3e70e820cf434a938b068601b40358067004a006449f891303aa24a47408513027e4f349fa93f1024a4f8c74886dd0bbd3a06035806900ce009400c8e9702b24cb474049138d2a1d049c593e7068601ac03380250032244c9f989790a2604fc9e693d727eb01b40338025003204fc9e681251d16170474953f38d2a4f729f8c06900ce009400c813f279a049473e82fd1d0d24fe4a881d5127d) (ReplayFast.packedGroup 6 0x4f6c03385931e9250247794f4984ce019c7a4859321513d2620e80d3018200a400c93b09493034c060801909824d1437a8a490d89164e07382f5007a01c403694210b260bd4034870f0e66099c213902f1c3f069457cc1030295164e20e83bb01a6030426087150eb20bd403485810b2616442c586c515f240c40d481db030605f47a48e1f1ff93f8e0d9814a95f30bd40818af89f2f3f8c216842f22a516362178e5285ff3fb426042678b1a12a4133843105fe0bd4073803d1ff23e5a254c58109513e5e0368069209516362c6826705ea01a403690470206057c073803d00e22be6387873310450bfe2c6826705ea057c07380c100da01a400c817b030605f417f90471f2e41dc0d280a304c22be4034806d208e01ac85390eb20024bec95c870f225a494c1aa9227219d0bfe17a817b04ce10c40c1806d05fe3e62800c06d04fa0a2414190e106aa42e27fcc1a52279387e0608019031a4fda2c6c06d00d216340d281a3034e400481b834b0b1a0694034806d0352412470f858913c5163620e80d30182130413382f502be039c01e8ff90b193fb62c88fec9ff347fc3ab458d8b02099c17a815f01ce01b4035806903b6060c2c68f691ebe3d347fc834b069e3e3494d8f729ff3033c0bd802500da0bd42c68f5f02f215140c1806d1c123fb22c6c17b05ff030400c80a484cf01b403382f5018200646fd8ff904ce3c542c882ff01c239dc9a28fec85ff16442c0806700da01a475181591bf60bfc7f642678b02019c03680691d46069408181590296487c3ab873d0ff637ec06780c1004a03bc0ed82ff02f6060c0be8e771d6e05e413385250d8a163478b84830ab93fe6033806d00d23a8c17a81a5020605640a5921f0eae107482d8f1501de12a40ed817b03063fe473b44a98b0612a27fcc06700da01a475181a5020605640a5873b0ef6030400c80a304c240ac7fc8edaa057019c03680691d460694081815902961cd491b806b1d960a0c9134ff981820064051826100d601b40338ecb04da3b9413e80ed05553a260c180e1013137c63538330949300a400c854b07ed0bfe033806d00d23a8c0d2810300d63b2c17f81db0eae1d5490f920d03a63bf41a587131d6d0bfe0368067030639dc060801902f64fda17ac41d01a6030417f84c105e921562e0827d01da38dc206800f002a4f0217aca4905ea01b403388551e0e3c542158f1890ab3a3c787841f1e4d0bfe17a8a4900da019c17f90a91ddd0bfe17a8a4905fe01b40338df11d12215474592010aa644147f6c5930d89215652482f51d1221527d6c06d00d61a8c2ee4e89804a00642c8854b0a9a04ec7444e8f884a50ca42aca4905ea37c442a92fe9d13019c9ff8e8e9be3019c01280190d0a1a0c09f8df090ab3a24033842110a93a260338e930a1e3eb242ad2011d110bd642a803f085e3fe417f806d22824f442c085910b2606a47f68fd51c7e1b1481582f5004a006409c502b80d201b481580e7280d3fb607385930b2216040368069004a00647328fed20961b141788139280f05ec89e53d193c6450642a842f085a3fe40369152a27f0bf4410513d82ba09361268070a07b1c3c03848559ff2292442a903ca20b1bd42ca503d80da3f8e89e84312281215620e80d3018213040368a491ff244147f18069207a009400c815d10aa428c44d851d27c5428e2f385e9111e4e24445485594923fe4036914090a315743fd873c85f70174073815d10a2226c42a82fb11413fe6214842708460bfc2468a49083a034c060806b00d201747f291451cb6410c85184c1036616440ae8851227e143c8738fad0c9d292620e80d3018200a400c8a4907ee13ac9e8842708524ec47fc53d180ce1074014801907ee13ac06980c1280e3a3c9d8ca43098139f673e84291f6d2926036806727624f445248fe8a7a310749e847098e121ac29f0c06d00d219dc338850ca76310744f193b127a313ac2ef53b18b2201b403383bb0b261b14060806900323a2c7d7815d268a3cf443a836910ae02541b3885ca5330da40bc52178fca1e1c17551638cf619d4286513f81d209f4785c7a724061c3c002807085f70bec3c7497983c6469a44ac283242d210e42192728b0f11bc22943bb80520064341868107f50bfe1dd82ff00ce22542c3858b0b22164c77a80671c024ec22c3c89505fe019c4bc8f0b1e520bfc1dd889512f210742c3858d22c6107c0338029003244fc94c8eeca76348043625163877616342c382ff112a019c01280191bfe50647794ffb82e20b6c1ad4f0b883a019c0148019084a108494c8f0a92f3225417f841d00da019c01480191e2a25e421592991e0d398e35093d092f32254033806d1e3122561dd82ff12f2143c211842d07a601b47fd858b0b22164c73188949ff701b401280191ff6507a4bcc3bb05fe25e42c5841d00da00a400c916325324ff4884516385fe0eec4bc858d0b0e44fe0128019227e1a0ca0c513f804a00647d6909d027d25e60368025003225e489f911109d63fee179813e92f31074213842922c616442c9897909d6451a4bcc5df1cb222567d686c48bbf00a400c83f687770bfc4bc8319112a0eec50c85df084628942f3841d110a01a40ae942a8bbf25e444a83bb14320c6451285e705fe107403580671ff63bdc7948ed11e1e13bc2e3841f0a463cac79384e92861)) (q (ReplayFast.packedGroup 6 0x18546b954b79ade18446d654b58c2a3402a59c2bd0cb152c630794af024e4734a50c6151b3147369b486af10621dfc8e694a0a95f18545c154ad8c2233f2a55c6a30bad52a6a4e94a79922529630a8c6aa9470f1c24d8460a9431f7426f84dd024e527c5d483dd1705527e307861116fd5276308860f18cd4eee1b3854902e214f49dd84d9079a094c23091930142066a917c179245d526e16d839306b15266344868f1bc9511e24f9446a92f09344ce5495859a49a2a49c127255d524634f867c8bc31a5c2f0548f839e0724585548d8d461782a29d4530d5d522e0968036a3b7476c3585489839e34b29ffc08f006e04e49ff542da85a2d82a43c0d7073d521632e86cea907127c32a5481839e29caa3fc3cf0b7151f601083c109da043409c541f8dce507aa3dc24d1359257e126895e935709344d554798c3a36faa34c02928d14cbe33f932ea8ef134c01b5475824a47a2a39c60f1b8951c63078dc2a8df1a441bb86cca8db08ac2ed546b8066008409f546981a6119aa33c6f50ca151963f7884d0d95518e1e783c10b71516e34494339f225142954c2cd255246fa40bc68f0c3a50dc40b881506ea50ca40bc4c50b361a3ca1b8813102e202c3f782cb28b63ae2a30c1b7022605e28dbc59b236d505e418877f0fba505aa2fd2690d6151761c193bea8b705849de5459824e0baa953d2a728a1515e3078c94a8ab0f34019867f0d3214349d382db02ad514ea148830a8a313149c3544f806e5136171944b89aa19f2a24c695263d511e15e8654a37713148dd8eb8a88b13149c391bba3761372a21c55723b9510626a8153264d50fe2ab8842a87b1e043f5543b8dd21b8c33486c4a873479c270497b8cfe25eaa1bc59b0c3a17ea1dec3bd22dd50d63f28787237d50ce42586cca863073c6284e199c2a38443648e189f270b047c94a6f824a049c5374fdf8d1218742cd8fdf0bf524661268918a85f20c4355542d83962b12a15c29b0ca950860939216916709344595217a42e13824c8c24d1321298e0ea8a62a83f1a54371541984a205d406d5417a39a137a97ac20725e9100e0d68402a1c7042c87149e3893e278a9e1c0eb27854cfe031933ea47b0a2491e52378cf248da853c4a7214d3a3e2148e8ea75706bc9d553938d064e4a858c0e5216149fe37a927ea58f03949634e4d82be3932a09c28504915026077883ca5fb03b497e4835890e20d2416c065105920ae01d882aa74b151c9d243b788fe0eda42ac1bb10a9501e0dd902a9d13010474449e58dee2792a01c377238949e60e09278a68b03dc9a2514d8a924532414c0611051467e1b1919e87171bb41c5525385aa494a480c61912014e5e3749396832701440c9475d8bfe1d728dec6e723794ec69d893f7014d4ffe1e084eca7ef007c01093d984be036423053d58b8e1c029e8c171277714f433d835ea7630314063825f006a11828d9d1b305d14e960b89042a5f70b6c19452b9868a1d0294dc69727150e2e1c593aca4a70d941ac47298e52000c0078274a46f0d6c1b083670eb93f7e7ef86aea44f19e42ee520185ce199426e51ff834a45e60ae9426a28b03a438051418cf60cb289ed1fd00e5438616a836506b51e6607b80a88e031e6438050cf894a070436e857ea18f078c9d250b98ae6050a85ac057028142a66b58619180d429e2138f96a1471a94840c59d0bad416e1af826b2341412e0799080a087132c29e503b8b5200da803c68922f21b2a7c9c6f70cad0ede1db846908a529261cf836306bd278e30084608e8f07b43a34855893a14e42bf48378226495a37ec54d06e64bfa2c9c1bd073d0eee0f2822e85f73f3c11f8e8485eb1bf40b442678b8e4eea126c24d00d2019c17d8267083a034c06082f50776130475343bb85f6500a17ac069084e10a44f19056849b0bec13382f5083a20dc2c98423049a3fb403483bb1c3909362c58069049a068c0d381a9200e0d2c81d424d8852108c20e8069049a410c0348a491ea509360af80e7007a16040c1824c8b2701a403382fb106e162c75481a91d56019c17d806900d63a5c133848d0b2608f442a8e9a906f0bec41b806900ce500c753483784ce0bec034842727b10bee13388370846109c21482fb1f2645127fec6830cfe148a7c9c41d01a6030426082f5106e056c1338429084600f417d8103083a16042c580e71ffa3e4a41bc2f502b220da428c66d0cd2143241bc2fb05ea107441b904b0a460c64428855327c1412e08f80cf0182019c0128019099213b42a7854710ae05e4052940c90a3019c2898fad10f6223c2dc888b07b617947874837906e145c44d483785f6428c17a810304ce143c43d86b110621f7441b841f090212a42c0806710fe159478681b310a23f8a41bc2fb21461ac441b87bf086a143c43d83d710e912a626284dc85f7412c17a815920b64f5441c8803106e1efc44d8581083a148c27181a509520f4c13380d3018201b40358069098216142a9848d27c214347d686a70d3e223c2f3843505f642d282dc41d0052006428983f6a0970bd40ac888500520064521470d8e1a1b2a254c2f5005200640ac84a91486221281bc62b0bb540ae29c8178a003069407692029ff3092494693469f2706940818ff9243e1d5c0ed81831f253ff60738a49218e3fe67f1914694930eec5244f49884645122c9c2f5023e) (q (ReplayFast.packedGroup 6 0x205ca6dc6f729b6118a917c179245d205e3f3817b233a1134231846501b2035c249849f006605e430894cd18de318ca6a836718d2205c123922fa45e0d72a84c61b0ca9541e9b384e0aa0b08f432c434ba1720d2c3715503858e1962a80c805246953fea7f95010c2e36b2a80c61329ff302c3078c0ea5034a0432c528ba5161962a7ec23d0d6d53ee352832ca9f3476432954f78d52148aa7ac6790b7153ce6f48ba906d228b2a78c12514cd53bea4a916ea4c30b3493054ed8dde539aa72d4e517872f0c30b8c90a9d719ec1b052cb858e4b2aa74c1cf03922a6aa73c69b067a1adaa72c60f0c262efaa71c6950dbd538625394df8c3619429afd46314651f9e9af87e729be303c30c8d72a9bf4d7c3f386130c222fdaa6ec4a70c36195a055c0530155533e1518654a6bf4d7c9e887e7299e2ccc3f3935f27a2533c30986111655534633a938aa7a315241b493d0a99f1f9ca678c6b29a2518c2308493093e535c5ba94b8a9a31f9c61394cf8fce533ca68946308c2124c24f94d716ea536630894d8a9b70b144bd54d98c26300aa6bc6ef0ca153562ed94d384621952a68c7e72951533e3f394cd8c2618445db53f78d6e4eee11b8652a7634eec9fb93b106d205c409f819ca99718445c2535f8fce4eec9af92fba952309a6c6c6a525f5309e61386170c2a3002613cc270c323632a63c6130c222ff2599cb330c322e0aa5ccc310c323662a5ac6ef136552a6308860f0c262ff2a24cdd527b3185c60f53bb806200cc9ec535fa7ee518c23081e7232531ae5e1861918d5343602980a48fcf0d9c04793bb0fce52e468686ef145a14dc1ae835f05b64d7ca5a944908c200a416180db295209daa5ad4b9296a0e7a9afc0c301ae118401080a526bd377e16682e69a1b377c1b393bb0fce52d4a638d73171a343430a8dad039e1a045188da4a98f377c10294c18c22183c6b754bb8c222d627efc5e32729377e9dd94bb1fbe377c5c18ba114621a0430a8ba89bbf377c5188681294e049c5a2945c9bbf377c5ba8c8a9fbf52ec9dd8fdf2981531611585dca98353045188681293d53063088b7c9fbf3f7c5188681293a049c5a291f09fbf0d9c9dd87e7296a3f7aa5dc36727761f9ca5a85811fbf08147ef54b9818a0364159846104ee008405254b58dee0b048cf54af80a60294a54c0f70cb13f7e7ef9489a862520e6ea86151b0950c6308860f1b013f7e9dd8fdf28615176a508de8a8634804a0cd4af175148060e794b51a4d47c6308860f1b1d3f7e9dd8fdf293d467e13b8659040603dc0524fdf839e3866308860f19f938463088c6e902b0f3c2d747e7902a1f9c15e86e904a625ec230802900660f3c469cc51134d1f9e40a82530fce234a519c4611367124c24f86508fcf094c40a8a330fce1a04518824727761aec37b884b1c2626cc6868b8d039e36924d9c9b30c2235d24d9c611089a35dc6b889b3286e31444098d331066477a697c61118c128ce37788d39c3209aca6347e7902a1a04518825327761f9c4698baf146638646978e111a5934be5d781cf1bbd28ce3408a311bbe1bdca4448d3902a1f9c519868104a609449dd88d322b6386429b8b751c222ec43448b650d5e20ec3d294c705460e941ba8377277e2d525bac127168b4da4a2948d3902a1f9c519825327761aec4258b4511a62ec45c186890d5e20c43bf87dd16ea314604793850b720f3c108803696eb2dd41eb9200968b1aec37b826b0d0228c4a608b4502c2049c6288d2f0d123f7a628cc510d12049c7efc6af10621d343ee818508f21382628c1cf1bc12d1629e83cd08c2124ca414a338d0228c412993bb19162d145198e19039e3144708c2c1298d28ce3408a3119162d1437b94308fcf205451987e71c213866709803304d625ec2304e1184d638423f3c61104a61aec4258e130dee1a045188247277611343f38e159a062e140e78d869c2716742dc82110782464c23047e78fce2e1c7ef8b808fcf1f9c6c181cf19fd1f9e0938e13286e1f9c4094e139b12073c6824a338c22205451986f7058238464bd8e0da8c61182519c8150d0228c463293bb167a073c6224a318dea15148ad497b8926127c32b484b89b205dc29e4815909652e440a484b86ce52ec8cf82c10dee212c94d94c6909720541b393bb29760b048cf94a90c1e185437b8d9b170636640938689109650ec65c481586ce52ec8cf94a905821bdca5193bb102a28cc6d68deb1b1a2ea451a8a31024e383466c869112f637a48df87850fc613841eb85191ab925ee093943a902b53141b394bb233e0b0437b825304a21134708897b0a6e517494d86111b2232d46c58691102938461b394bb233e52a416093bb0c22532a706c3a104a60944130808f07064efc29b915b027a4e7470a8e131c22383470c848d036a09fc8f8849f01ba5062a65c6f71b1e2dfc6c88689024e212c65a943b859a497a425c383075d2056123861d286e205442586cd06ea0eba8cfc6f7071250ec37185370cea467aa64c49308c1531e32c865309264b72a62c6111add530e1ca86a10dc552fe6338611192152eea5d94a9277652fc30794b10a2e18545c194c19a02073c6c254bfa9524eec8e6d1cd0a2e52f6a5e86111a4e2ea40e78dd4a97b2dfc67e81cf1b014736a5e86111bd247345d454bd9b1e2dfc8e6c127239952eea5b94b98c1e) (ReplayFast.packedGroup 6 0x320634093cd0d464644a6d4a9faa2612aca348c810b0a200441991df153d32066408e110aae2a640ea8c48990332642ab8c80aa272a540ea8c44aa1f18645da549d88c64d7e24e849f11a5168e1b4854f1d7e0da42d184cb274a05c4a4e45a38a9e1324276813506d220742dc854f099213b4099812d0b4616849af9193019e15fc9f04c8b98ca184464554f586d20662a71c35b06ba0234a6a54e1811602341ae54db86d2535401b816d136547461b4854f1d7e4742a6cc369298e067c0cc81f502da030401b54d585c20b8c01b54c7811602240ce51b586ba0d6c0468675236952ee147825ea36b1bb41c491b506ba0a6c370522f85b60e54350922f066152e61ac875d0cf952d637683890dc547462a7836923a2132c9d281710a821274a45949d89ee51f4a7a89b2a9170f0423054838d12497aa3ec68105c2168c33e51d1a3a230ce61986110c263012619cc330c32366a900c2330d6d4746500854f06d247441f7947d0a9e1a0434494830c22184c5fc855728162f74357882f22e65444a018bff24022f2aa41c6890a9e502c60f86af1072200c9eb85570b0a0754575861909562fca8e8d1d10a9e0da4a3eca2d28d35364a5c51d1a3a22802a23c6a5045616742ec51d18a9e0da4a2386110c2647445fc5447a3a24f5e60c86191af947462ab86890d5e20c4417877f0fd245cc367837523a214ac0b094f506b54746261866523a14ec69eb86cca6bf153c33b85a30b42522c2764a019402184c3088bfaa40316749ff51d1a3a213b28edc2db072a0d626c2c54927624f42628c12105d5309e1e0846491a71b9ca714247a3b60baa014c2470052511a3f3c6151971091e0148465048e518c61340298fce151c46984cb10964e940144b338c36194a469c7e70a8e1a0ca0582470fce4e942a3884b11a64e94a0c92012905234e04788d307820fbc1f989ab006e07f45008b33183f340430c8be89667073c5994a019b0a186460f48d3811e518c23080d328a2314401b424791a6543c12348d38fce151c9d28247099614f4a3e94b508c1091e500824708ca518c8f842479402091c469949c953f313c64481d5153d48be3a3835898a3168c2dc49b386be0d6c14c825e848f2804a6d8a0108c6091c37489b2848f183c500935f0fce31441234e1389561612628c46507820f342a784ed023e00d4019861118a2514c34495151c2636428cec68928a53146a3194c6848f52ec2328033006a118c24f849328d246749178367089a1844a4f8b8729aa31445c08b6b048e477a9ffc2db27254d7e50094690fce118c2328033079a008401a849f09264d7c35d8650a6bf05ec9ff522f88ca00d423180d904be00cc06b922f0d7a4d7ca5454cb8cf20d62500c7e70d06151ca058a00a3670b3409091b3030928c602c83f894031f9c265854710964e945008029299628c40e786111a0528c63088d86940328c4a8987e70a8e4e944258683089a18443098b5916560d9c8ad94e10dd22e04a8a8b870d5e091e30e8831105e20448b99437267651bc123837514022d32a89ca310fce151c4258683089a1844309951317ba0d9c8ad94e10dd2545468286af19fe187426585470a7a05d44258831105e20448b994372676091c1ba83590cea0b6c28881572719544e30986110fce132c2a393a5109600a4a8981cf17f5544e30887e70a8e212c341844d06ce456ca7086e92a2a073c6c48d830d5e18743088831105e20448b9943728de4cec123951319655456344868b1b2d53860fe8e12a94f1a8c33e545d8cbe517a518ca31295100a6a2e8461006a00a401093fea8bb124c882545b85b60e441ac4a319c321f9c3418a3128624e940e7949ea8a3151c26592a780b6015c276529d8aae1fac42492b3102f47740b0929c8fcf1f9c40b92a71ae611941e083cf0c2a16e46d654498cfe0b6c34d867c8e0b1c1435652a78fce234c95353d985b60d82872c37721c94a9ea6088178fce205c37492a727b21f9c40b86e92a2a309aa19c6e90ca14f669ec87e7102e1ba495353d98fce205c374846312f60af4a544deb8ff21ee240bc7e72a1e1f9c40b86f5254e50cc6f58c26a39b049426f4debaa2e205ea1988170fce5484469844d1bd651748e694a728921a24a2885570fde1fa442687ff0d9653842c251cd9832185c6e04deb9bd64734a9193d90c2e516c61855238c2e3062a90c7e7288f118c2499446a9e718546be4deb8d7637046f594f328b63752a8ec3db09b950cea1987e72a1d50ce3f394330dea4a9ca8e94a8aa3f124c231551da866545e3f39516aa370af493f551980b60feaa8bc6f52a2b118c15e897aa8671f9c4699432aa270dd450055118c3a1a3c3654d8d84563632a86c613183550ce3f3950d089a47c4a1886892866183ca58c6111af52f0e0928b44902f1f9c40b88d3a8c6119240bc8170fce234c5e194b12a1f52d423154b196ea529e61886171bd151766f591cd8c2e30ca469c7e728d2119401a8033079e234c3f3846508c6035c40b919d239a5154a2e51cd8fce205c0bd84630926127c7c994a70d5252c48e652a7a8c626cc23348178fce119440b94632951205e3f384650066118c24f849301ae036440b817b06ce3e4c9178b75254e09ac4bd52a7824e113437a86ef0c2236746bf92a71b0d543630786111b21542e34c867c9f1302547c448178fce))))) (q (q (q (ReplayFast.packedGroup 6 0x573e2bf88552b9b07041ad55858d7a194a0b7c16f2b094e462689390ab974bb429f55c9851e0a543034d8581863612ae3d59b0ca55716acd9598ab87016c2dc50b1808642c2ae0c2d505ed56fe0db811302ad56f61e08036ab77518c22f5039891240e2adcc3cd08bd55ee33d86792af556a61b895a8ab6f0a84323520b8d22482aadac2d3272156ce3a293b50ca9464e2a484d902de464ca928540a3271524ac4853d08c205bc8c942a99bbe0aa490555b192f6118aad7c675278e5352a7ac12d02da53d2accc6592b32194a9a7c689269e472aad4d17d05ae56a2ad6cd670c2234faad5c6a52b2e19f2ad4c12b05ed569e21284311ddd569627784f72321568e353944a85b304ac01b42d785ae0b6401b559785ba565aad0c0552485567e186867cab3b13fc279867cab3703140638646ab331264260559785be00daacac49709813c8e3448f228e1b1a24386511f8cba137287ed11f0d9243f2ac9c6a709aa0b7c33e533b8a9a4bfa6f8d0cf0afe06fc6f846d18da24cec6e485571bb51ca60328728ab230554993558f9a2e155c690558d821e044433e558b8d2e17720ced331033956262a4853aab0f47043654c4383c6100a413cc4b188631246228c470aae209aac2c4d90a7917162e28706aa870ddcaa150f1870a43c2ac1c54d23350afe1b9809f057e09daab3c02b2acd560635185d8aaff0934476557d818a030c1cf557b87a25352abcc4b9097e4cdaabbd33904894c2e2a68683261555d62d186aaaae70cfc8fc557185260e7aab7c3950e1555b60ff909d8dea0da42a6909caad70ddc1d2555f87ba557aab4c56d272d559e00d813f298d55961c49316aac715948a6556198c20f6462b555f87b634faaaec3970c761b82aadc54d265d556630a8bf8aaaf185463155558c2a3012aa9c5e918855546053819aaa9f1a8c33e903b8b4e40ea112c5a90449499e2628817906220bc3f49173102e14aa8eec6f7105e45cc8ee837524cd55362a7940aa4c70ce437b9262aa970da40b8914d0aea293aaa4c1f9040e00daaa3c39f05420a742ed554589a6169ca5355438aae4d3493891c4aa8330a43098de8aa7f49d4257553d8c1e2a2aa9dc6e90c664e5c32990df0ca130c630b860f18613fe613d8ff89833185c3078c18aa730b1c25e8654aa6f0f741ed8d36aa6b1cac3fb855caa67377c6465531859a049417441ff83fe4bea9b0c54f02e24d82a95cad726fa32a2a86c3430e8153460cc819b00a204fa9ebc125242d4df6166936aa36f0494a8351778b72110ca824f23a2ee1aba0ffc20903fe31aa6c2c0d7098135f6269840f07a1202e24e84628a07134c33e446b8aae1a2479187eb10924d348ee816106ea43821a0c6f306824fe20ffc1ff06d20b9423581710a92361428189b329ea007c018813e8a0715240b883690cf60b8c2a0849d08c2008409f819888d70b9423585032572202a413c3d70956470c254480b901607fc172846b0a062804413851906d235f40b094d09afb303c9eb861918662fcc9a683d70fd61f7c25448278c22202e0ff82e508d6140c50092b906760da441394d102c2202a413c36929a205846be8519104d35f619d8c3327ae303ca868613269a131434882cd236e2ffa413c697271254ac9be480b9b3635f46b98cb9269a131416686910fd6202c3ef85971269140e41391d10a051f9602a819c8a0711ac41381ff0d02140c3f293d7181e54343088613059a4dac54053678aa614323f2c82708d607fc34085030a3254341668c0f27ae4d9c30c8bf307ae12a43f2878705d204945455367859a2bac09293671ae6131426f812515d5209e2358369104e54be2a48a2caa5b4e142dc482788d607fc37788270d2e4e2435b85192a57016c2ce83f7077e307e11985dc904f11ac60f8a0103fe53b461993d7181e543430886130aae1314166869117ba2ffc4139402983f280423594ed18664f5c60f950d2a53155c996522f8efe377a527c35f149e0d6a281c6e706d20b6c1ca922f23b6530c8de875d0a065242a68d4d12341549e15382a50e5546d61c491b488d711ac0ff81710a920da46c291a10cf61504a319525893a11826c2c1710a92361429f55238aa61612a90c12526d9545e31c84b70ca1543e351950e844b08942ee551583ce52eaa55c4152955544e352950f882a1772235cc6b08d6543a3f0c7cf0fc1543ea3494ef2a19533634694ccaa1b543430c861117a9543665c94db8c262f2aa6cc3d7299b479c25451a9a3521aba607d4cd0c32184460754cd9ae6184c5fb4c6ba99a31aa235c46b28d144d600f803507ed11ae1b4868108d648bc8ed86a1072a0b6c37494c3275a1d74281867c9f2333a41eb8cf888d711ac16d8369234205847c88c32a1531a0489a446b83fe0b6c1b48c331b4a42a42ab86890d5e20bc41c883322e6200c94e86cb0b0a17d42358d72a26b167489a4f918d1228049eb8f9126994f5e9eb86110c262fe29a6c4c5269936966b686111b4947462b9914c9c2354346e64c99859a1a341814871849a21c2645c08b0046538a640c68128152a7ea6a83588b471a24346868b19bd07fe1b4854f145a168c1f983ed0a9e2a7c09a81ff29b12a7e2d183690a9e320475f8a9e9903153c26593a502e2150424e948a953f47442d183f307de0fb42a783690d02502c264881d1902322ca898a9f2a1d) (ReplayFast.packedGroup 6 0x56479b47af8f5e1c8ab04c04b027d348e71b840716d3003c566c015234d29de53b8d23159a072c5b44a7794ee2e940e48b1094ef07540e78a76a4c3184c3114deb8b7a10346f586229803124424285848c531244314430780c2018c1834bffa43e2be2478c29f077523beb1e8c01176e58e46018beb0bd22ff447888ef0bce2ffcb048c050d124e242ce926117964ffcaf4563f88fe12c2b1ed639180630045db851115022f0c5fb563b80b60852b1cd401068a2f74540851703aa2fea600cc0118061bbc6008c032c6b0d0c9fc4c01ac6a08245fe85e917d655cc5ee8bfd18022a040ea8bfb28cf12eca334c018c56183c6005635ac6a2ffab1bc5a7082e1772b1ac5e304122ff2b19c6770a7a15041e79524a6974d2c367562f8d3e1b7c2b9962d893a117a5cfc5a50bb125ee4bd862f0c092d7e5af93f516be2e7c417917310621dfc5d186892c5e58b45ce562fac5e2d7ab18c45d0a7558be16286f717461a245cf882f22e6194c30d86cd06ea58ac30b8b2eac5b1bdc16286530412186c5a086cd05ce0dd4b164b9f973e2cbc30c8b7cac5b0d8c16683ad06722d425cfc36d057208145ce962d17463f7c5cf86f70ca618ac3078ba0ac5b0d1437983b086670ccc8e9562b86da0b0437b83aeac53016cade562780d2538c089803685531a4415456258b8e16fc889514584fa45128dcc69123724712b0ec25b04a207faaf8c18702f14ab602f92aca92f00f4082817d01ce0594af88072a7d7121c1dc8404a7b706cc0a7524f889203ec8eec58b2b29410e07b8493014a008422f4fab82be05747d54feb8b3e181a7e4c62d0ca53ed6316860694bb151c8214a4786de28963418fc6943f03a403a4a198dd21b8a476c8ed10e927ee38a807293bb1694801499d80d24fac0af815d1f6925564aa8330914f18544ba46db8cea19cc0b8925506d21b6a392c48503ae1c922e2c8a7133a27742e28319126e1a9c34f895b265a29722e2c99d0aa61a6434386a70d461a7ca3d8a470a2217124eec69913092676453802500321aa44ce886b12be1a9c2888347027e4f6a4cec99d110a27ec509887f0aae2772509c1d5110927ee4ce86730aa622140ea81cf24aa215a4cec6a7114e267412686a9004a00641a393db027e14449f649f1a062057477a499d933a229c43591e506ee1a9c43349dd8d3e22824cec69f110a229c4ce49d982e226ee1b4835a933b262c0ea88a092e31134302495586ea47924a8c5492359252e084810309bd23b630a888a83b3039c0ec924f00e5229e453824d0a22034c06084c1131a186447688d98dee0b0432c48bd929618544aa48a78d3e1a8c35386990d0e13dc4538a470b8b24dc4ad82cd110a29744f5806d00d6009400c889b027e1714503914d039623622e2c1250aae54842628fc91fd617143ed48a789ee1a7c3438675110a22f4490893d0d5e229c1b7914d124a24a62ab9266914f218c44281cb114d22f635388bd129e2f0c43348bd8d0e221435788310efe1a7c45e836f1252254441887dd12e227c4a9088a092e3155c8ee49518d0e1abc41887dd0ce2276443f812509c20f4c2dc89fb07ba26ea494c36f0cd2152490948bd917a46fa47dc69f00da01a42689624910b23ec4a886a72c4e22142889496910b2774494961d144a2f0c44248fb91f609344ce961d144a287c50c868b0a2222144ee8a1312e20cfc494943b824a50eab12c5730a19284e17c961d0742284c1a348fbac3a289450f8a190d1601ac0338245057a23ec93089290412589250fc6a31f5a4f1c50f5627866a4f22509c2090402284c30b88faac4b185c509562380d601a433c8671065958860358067058a0912b0fc5470d89587612685191339586e37493acac3318b494f56178dee0b043294fff86ce3ffaac5c59d00da01acac55615a006095ca655613a81649e29dfc29b03e64efa9e1c4812785387e0ac8e1ea073154c81c555d8dd25572ab9c36b2ae515962a2856482df15240b755c186ca570290cc06124310cbe0d3832ea357020c8d547b780c21edab08c42d007e01ca3b1c7630e2a01c4003821e84eb05749e18427232a208c009800504e948160419204ac1f18ac230560dabb607fa2b4c6eb0a8a15a221ac15d0869556e1b9955aac17012c03e5609aa761c2a92fc5b903f64e128a5c12124bd0e3e31c914a871b0e3c1c680da8ad315a42ca528ba5161942b03c557238955fe104957eac0b022c044819aac07022c0478540ac03054c196432b865608cc19855ffab2e568aafec2b50c6e1952afdc6730cea04728c4c2b50c621952645c3690116023406480cb2312322aabfc2052afd57e607980a6abef16841f685b8ab131524ac455f582be056474d55f384620c9aaf8d20d0e2157be2e8867cabdb0dbc15855eb8efe0bac63555e98b3a08acaf2820b261d5626ac4854104ca06ec06d55e789261302af2c6a50bb955fe34083692bb607fc2cf85b9041607ecaf283ed103a53d4abf824d0c322632af2c6812bb6148a5e7cbcf0c3232c2a7ac54f29ea00daaf1c059027d578601b816d29c5577e26983d0abbb36142bf45038d4e140aad4c557102d084e10995a89d3b18c430345658aca050a742cf251d3a3a12aedc3692675576620d857f0a19575e3158606abab18643098d00a8971a8ca2555d3811602341af55d18d7a067aadec08f2b79)) (q (ReplayFast.packedGroup 6 0x24c0b1816708a703240158157011e022c3528311063e579433b8543239e282a0b3c3b9090e16ec064802b011610343dc91f702ae0be418f90c71d5a149c76740e382c63aa40478ea50772022c74a848d0a4e022473585bb02ce115c229846f01c65a8c7504167891a1f14918840c81c7023c75280891cd600bc00d846f1d420fe428f83fc812721bc2dd816300ca023c044807f005e006c046808b23563c5c73a898f105a31dc0718e951cd63a647548ea50a4e0a1424683b9183e3a9c049845308de3a8422183f881270a1429387c90f8e1f2c94692150e5e4eac0b380930022504a60fc06501ca48ca416c181019a00bc0648023011e006c045882d25da1b0ca71482d811e0234045854529d615020c0c0cd0192145c2bf40e39e2e244c73a898f0b760224015808b01c639ec75e882d0f664834856817b0302463c748482d811e3c7c1dc8487005e006c203841d08420fe478640e3836216ec047802f00360234246882d1dba0a14071840d08160ed420e8f0913df144c1fd40e3811e022473c848d00ca01fc918923501c608f4773482d8b760224045882d0f66483460f89ef1cda041c9d54c1f811a022c7578107183d27be2dd882d246212340d8806500fe022c14289ef246a038c0728eb11d7608dc32685da931f16ec047808b1dfe3ad44c78e9f13de3c0a73ac0c90056055a4c7c08f1dfe022473a802f00363c04290851d07f6162c4c74f01811e3bfc0448e75019a00bc06480bf003615fc491851909820ff44c7cf011d1e11b44c749ef820e27ba78bc697067a3c5a8d5c08d01164f648d58e8b068e022c87051ab90de297c8d586a51e2d46ae4ae8f1b1d16262278dc3771dd53c5e11585dd0cf20ca276bc08d01164bba745c08d011622261b1835c90df21bc444874114ae023c0468ed71de218cc2fc8ef89207023404583651205307e046808b1d5e3b7c4f7c82d138f4b249d54959811203840768e72911308cc31985da90df1a742d2966e82c7023c046808b1e263b6c75b816310de28ec77789c70d8642eca708a570bf2222478d86dd2c92282c491895913dd271e60f869d0c66271a60fce8b1e2e1a8c8d58679183d46ae6fd867d0b4a222452b4f1781960324046808b0ce619dc33d89c70bba46ac36e8f16a357022c04683609e2f0c3c5244e8b81163adc047969c938f023476d808f1e263c6c2eb85f90b4a295a4acc9d32d465a82444c08f1e2628ecb4f966b13a65a8c4d783d91e0d21be34b91cf0d2e0d0c119808b011a006c01685dd0cf21e4410a416381960324015802d02c65a9497389c712b217941a28343067a055c1178ea31d9616fc78d886f0056006c0ac91eb1d1521be0468edb03c60a0c064802b02ae3a8c0458eb7011e3c4c439923d10de59ac77e888924f23c5c0eb848923552566973808b1d6e032c064808f005600b41a2833d02ae08bc4ac8ea31d960bf42df8efd1e360e7c9ad92792c9227fa4e3c08f011239dc7898f0708de271c2f28519131d5a9651d85e5135e59acb4f935714ae183c51d56a3805e006c4e983fd089e248c505566b805e006c25d966b08955a7e51d80cd019200bc00d969f0afe248c4e983fd13de5a861ee8f06ad3f022c75b808f2c92282c2688542ad3b14fcb248a0aa5cf1d048e780cd019600b4973869b0c8e08bc3afcf1b0b7e3b2a0b1ca4b01163adc0468edb01960324015802d29da08bc76588950ebe483444981571d46041c0d58517143a072c0b1569b8d7a52cab4cc3672d2e094c54f5697806e05dca7156958b3e00cc12b82e320061d843c8849f02ee117ab46c08d011e1d82948c57325212a3eb468c7894cb2a3c556812714c95a4e35f92ed0116036aa62c66b0cd21054a6256918d721962b47c1031fc55a361ee8c6ca7d3201c9f486630b69491634692451bbd5a2e8eb93eaad1318545764ba58c2a34ca5afcb5f17491ea63d887a8ac2303acb084e9d8cd63a72ab0c6810d061a14ab08c74ad0f15ec98f48bb8c2222ea5c7c6151a7d2d1e5c78125168d5a1608f86bf0d821a0c34294c710f95a0e30a8d94ad0318ec329567f8d72540e25e9502acfb19bc36095d2acf70ad41138244acf312f432c524b81e2492ab3bc6a5066159d62868511276959ce31686e729ae598c3295101a12e40cc17e91009f8f1a0c1b98fc683e707cc12f567184a61e42b37c63d0bad4c3600f930cabff57fc01b566d8d3e15f437155cd83765732adcc4d12b7159ae1fe851b07f159a602f806100ca3a8a0eec58303b9599e02f80e904f61caab32c035005a009c00f8369153d587e341961eacc7234c86f91bca603155c98056618306010407080970c323a22b2fc6c304ed57e602495f8acbb014c92155d78b4a575ab2dc051248559662a784ec86ff18ac1bf5657a1f21704845422185120882832c08501064192b2ac6a3044a58dc01b53d5891e4f52b29c0df00e959460d380ef0e5d3d760be81831eb93efe79e817f1f7d593e083814a8c7f167cb2742598c7e0964303564fab924b4ab26c49d0a724ebab25c755241a1c4ab24cf170a4e3c4a7f0c52502f13f761e283f89d0f3a1c7ee84291fc1591e2e08700ac8b00ec039548b8926522ab1ec6f9273157d604a8a8ca81f0074b1e4fab8df2152ca074e839f5657d47415643810a020c7ac56418b6e58ea925c281249558f601983f8ac73) (q (ReplayFast.packedGroup 6 0x13c427a8343272e150c43e839f0f8a194c2e98ed7030208542d885eb1012483c44a8fc304c63cc242dc6970dde53f23e2cfbb10b622c40ea88c88b0f145c4e9808d0b0e575c3e2482d857a194a2c3c023005e006c016802b276e12ec4e9858712011f163088a568b0f0af4b4d936288a30b1493f40239206008a124c08f011a4eca011c7c50492008c2c3890d08a2008c2c3935d1219203e407871888a3008c2c384508f8b008c2c3893b019200ac00d889f02ae1d7c46e813902420224045815d1f4d1ee60ae90268b0f161c3afc36910391a762148f968b0f161c289887c8b0f006c01581390112022c2c3876f08521a7428c88728d3b1a7421481c90a3225822c3c01b005604e44558587074f0e9ca73458790b60324015808d0116055c4568587059a0ba43be87850f121f8c3af837506c20d7433d86c32c06144c462936d11811d7e037808f0ebe039c0ae83011f623ebc73e8283090e1c023afc69302ba0c1234ec0c900560cec1a281571e49161e0468fbb1f52057442d45319fda19621d3c6bd01270b6cae9402380460e9cb4687c501260334046808b27b20b6c0b195b72b0a0d7a1d3c023012653b415e83a688a35a343098a5686070dcc40e4249811a022c16d87908127008c1248093047e0b1418182310d390c0e385823d0f7225744c48f1b14bd024e124808d0116024c3af83610dde19d4a7e40938196092404980c9073e08f418143a7ad1a161a181c249047e032c016822f0e82292c76285c11ddd024e124823f011a022c74583a70712024c1af424980465a3406580c9011a022c29887c508a209241818389149219d49c58587a702295a181c45112060dd406580c9073e161c044808d12ba24ec4868a4b0d260b341208ddf0efa1e2418185c10f9342f47c1476f9ebe3efa228c089011a147a124c023040a1f143e480cb005a08bcb4680c9011e01fc015808d0116055c4ac8451120a1dbc1248ee51dce3b547588ec31d36121c14181e30356469a124d66900465a342d8808f00fe023404582a504c609247578edd1d3217ac0d584872a011dbe047808900fe02340458e711cf239dc7368e731cde39ac0f1848703564f02228c0890ede114473b85c11cdd1dbe77285c11d851146b34808f00fe023404582490b823b047668ead1d2e098c13d848728210926b34808f011a022c7898edb1d6e3b2c751828303c6098c0d58107120e09247fc876f08a248540b447c98f8a14c41ba80230112023448187c90712250c48b897d059a1a4c10288eb05ce1df43c483030b823b6c73b82631dc91f263e2853101960324046808b073e2924049c0930cea4e2c52547c5804608143dc890d0c32274a34ec0cb0192023404593c506361a7452445318a621d7e011968d14ae3b5c9c04531804614c4745875f0f7225f404991bd2d1a1a04044808b12063b5cb069237122e22c42dc940d07a6485c289896a8ebf008c3af941f0dce19643e287c91dae22923e4d68d0d023b5cb0647c5ad1a162c3e28613039e3b5c47e47c5839e288a3afc0232d1a033406587b90c8e1bbc32940938196008cb4680cd0c8e00b411780930ebd1ee637785628127170404945638b3a1a5c90085dc8a63158c298458784821d022b1c08d01160d841ae86750d7a090435b4531ad1a295c10293808047008c11f8089003602340168903042a147e1b38276863719d4913418191ca23e443088e126fa23d20b1c08d01160e549ec402380460234045890305b61e4400d802d0429008e01181630302024c2e08a2f0a3e0c6c047808d0c11147e06580cd01920234045851e8127032c06680c9011a022c049851f8c8e038c33c8a4906c1024e065802d045e023c766808d01263b4c2de860914890606065802d045e023c04681810a3e3b340498ed30b7a4c1c522451f8b82292c2e0808f005e006c04685190a2626a41fd84211db23c247888283090e0ee42fc8dea830306042e08a2f0b824d5c18dc60f14890606065802d045e0604525802f0036146428989a907f610847644181819600b411780c9005606040ab8e968303032c016822f0d8e0c6c76786dd011a3b040458ead1d8e0a140d58107011e3b3424380891cde019403f81810a3e10749f5923101c248d228fc02f0036147c2f28421147627bc764451f811a26bc4a392530a2621cc48e937d132906060478ecd0772121c0458ead005e006c0b481810e850c6e0458ead0356023c76683b9090e00bc00d85270ac61fd40c0d231080a107421083f91d91038e047808d0c15024e76085f91da5008e06580c9011a022c4378093004619d43528a488047008c0c080e3028a0c6c229c6770a190c6e011818101c60514816808d0bba024c43780cb0192022c2294023812621bc06580c9011e023404580230a3e150a011c86f0126161c06680cb0192008c05f808f01164bb4b4986c30a621a8c85d831b0cf2574a18dc0c90bba19f418d954726aa4bea2c3c0cb0192023c046808b0a8a150428fc6730cee19ec2ee845384562922071c5bb02c6038c27c8181124614940478ea50772121c0448e6b005e006c20687b307fa1f0c2c38ea0830321bc0b180cd019200bc00d857f0302143c28a858b07f63a3c4d7416782fe076a071c093011e023404580e31d5e3b7474c8edf0a4e114a071c0e301260324015816702ae023c1888ef082cf) (ReplayFast.packedGroup 6 0x101c525c5c11e8929160758074948309fc79c4a3b84863cda517c0f1096917b62f68f4494470a6c24f86010c8e118423186e9006a14dc8ad825e943b0c5479b430f861e3cda4bcc08512f1099e50e89ee802b00541334a1d81e20a2c21393d4942f02140418f3311930d5479741e184fa018c8d3872d245207840f187f904c23ccc311834906aa17cc1a889b2900b16fc40288c8940b126c03685bf04fa4cac79988950ece1e7431185f3294527be734881984823cda402c003001a4a8a2f6c28101e227bc15585bd090217b440c92608bdb0a0407889ef055616f421288050c2e17b24f7c5bd084a12043bb9231081527a679a828101e2109c9ea89bf9e6226a61198f36931f044c79781af12fb13e47a1496b834656fc79749618b8e0ed4247840c92bb1ba406d838f25b64c7a4acd1d300ae04ea4a3c61518dd1b4636686890da1250e48e893b9512186457349238c2e555248ec617122f18545404907899259d2482c4fb09e219f2480d16f19b90bc61b382f091fb1854601450b8a1619f247cd597264923d647a88f9165a049459248f98242048c5dc48f5950629840938a7891d71ba4b3648e5a0523bb20a6c15d029923861da907a91af008420d415b89fa056c70d48d180a20502466c4692c7d232614587b4918b49d425848c18d2e1ff63158b9e8bbf480c3db801308090bc63c881b906b107be33f889f03de162446487fd05e210d612b827685e31bbc34c86b706861bbc432889f0cfe07bc2c486990d6e144c3fe86530bbe18c446694ed048210d409e862b0c360bc427a84a70aa629dc46088c503aa073c534861914c1233643286ef0382539c1cf48c981ee56523fec89f03de19fc2c487fc8bbf1bbc432889f0cfe07bc2c484ef0676177c32987fd81fa56522efc67f0b121a6437786c50c6219342ef85750a6a0ebc3de85330bc11ef633c85ff1491178633e83510c15177e86783ae85e31bbca7385e110ca227c28981ef0cfe162421a84a70aa60bc46618afd18f636a45c882cd0b0a04849ef42f185e2177a2f0c6ef2c6910d633f8589092e54bcaee42f18b0a1ff48b987ff0efe0bc464f8ddf188d0bc6a0181d5155907be289889f0aa6219437786990d6e162ca76938b068607bc17884350bbf2bcc6838c73197a0ddca0182cd2372211c3bf926e886b10d455f81cb06d22d6a21ac1d5155a4cb454b42f19a1e2bf40ea8da883df177c0f786ef0d32227c2c586b709ea178427c8343271653b417884a70aa6219446484348bbf1a6427785df0cfe5a342cf9311041607ec33e944f069a0f043054435919a10d43de85850ffe1dfc4688c5303aa2a92468c1251bbe2ae23decb11024a323221ac8d10f7a1ffc2c28b111bba35642f283db086a3eda468c77f0fba137c270866507b60ba462f48cd9bb22c6466e8c9527de1612464c1ef113e13d42f0924f119114a626291c70a51178631585a50bc1232637786990d6e08f43778699113e162c35b84f506864e2ca7682f10d86129c2a988650cfe194c30d961306d2230446285850ffe1ff43bf917328de1b2c32f868f05ce30fa462c8c516822a6c62c8c3b02460ddc74348c594de0bac9b49586918323045618c4b16be33ac091921707a60f6c9888d1a918316143ff87fd0efe45cc365865f0d1e0b9c62741818afe060406d41ef8dde1a6435b93bb0c6218ac277867f03de53b411742f18dde1a6435b82f10a260da409e48bb81f6582a458ca710c2a29a2456d5c90c62194a455c6170c2a2faa452cce50c2a33b244fc6ef0cb2226634c94fc9127013c03e4883884e107c787486f934e0fd22efc86f0a3a09342ef898d262221f630a89a090df219434c83190aa622140368069049a26c42ab850d09a2265a432c6ef26ae18b4b3988d30ca2154c2c5831890b71324a534437886e16e23afc1350ebd1f1611582448ebf0dc42a794c68bef023c046808b06ba0d84361867b0a810c0e262812309bd008e2fb83030046240c455875f10b6245a3afc1c910c917de10087c480470b94015801b10de248c3af817b0272224c43e886f0a1e1d7c00d802b05ca05ec09c85f70396008c0468a232d1a575c50b85e3143917de09085f690fb008c046888310f2113c44c968d10f9224e047808901164b9444f81831ec11d7e044808b0ebe5a3444981951176235a449c2e50056006c18181388ebf0b943af830386061f123afc08d119a1d7caeb860f11ad21f644695d70bc6224a437c86f05ca0224045801b005604fc0ca887d0046023c04688a5260e575c8ce802314a2178c52048a581160b94044801b005604fc0ca887d10de008c5a294c113d121be01182e50112022c00d802b027e065443e886f01160b94044801b005604fc0ca887d2d1a22945a289e8914b0b9400d802b027e0224045819510fa17de44f85f71f75227e047808901164b947e0486f968a2302430c9bf0c22281242dd3550f89202600d802d0bd51f164e6890111dd1d7e01188d10bc623322c3c36f12062072011c0230b0e2374481875e8b0f008c44f8587039628a22f5c2bd0429060606680c9011e022cae54023804600bc015801b005a060428c93b683031a5c0c083a70d6e060400d808901160654015851327c50e9e35d86bd2c09060628983a7003600ac09d929b00461a5c2dd8587019603240478089005a022c42d86ef0d6e)))) (q (q (ReplayFast.packedGroup 6 0xc7e2e685d50cf90c3e7028117022a00c411785cb1e8e16ec0898f2f016e0c7c65e8e69061e123c08080ef1e82124c24b8f3f1e863d141dc8429138e101a187ccbd061e39a218fce05022e0454018822f0b963d1c012802b0342036c18f8e69047203ec7a0431f805600940d080db01ba045c08a8031045e044c79780b7061f38142e58f47091e16ec0418f45085225ac37f40b784f20c7c3db8f47006202dc187862b045d0c3e05b8e1b1e6a09fc18747b79a0e02da18fc0b7063e341c7a347499e860c969d58f3e863f02dc13c810100621d2424c84a3094a127c7a08f3d1e863cfc3fd822f05f2297c18f8f2d27b6465c9f5431f806202dc13c87fb045e38140898117064a0c7c79c93bf0f6d1fee3a484a31e7a127c79f83b9094a3d0c24c8f41016e02ec0808033003a00940158e050b763d1421284070f664834a6a93ab0b96046c7974749805609e401281a101b602dc019801d00623814a6a84d50b9608bc32382c7072a290479a45cb8b9657ba3a3d3bd0e8e0d8205bc279004a00ac01881a11e6209f41418f351e66294405b82c304bd02de79882831e660a2479c8355006600ac012801d29aa0a2c7a380311c0a17fc05b8f4309aa513c284811c816f3cc41418f3305163d1c3008f3f05123ce41aa8f2f004a2a6c7a080bb016e04042c1852727561d243fd855c94a33cc41458f47093e3cfc2518f3d077212947a1802515363d041418f3305123ce405d810106aa3cbc9d587432462297c5284a9b85163d1c0d084991535348e36f86710c0920de702883724ae3cbc080811509aa13f427f8f3d0cfa109c6918f3f138e4faa691d2570066348c79a8e771e8e0a2c11b8f309cef127c739c5fd08c1348e140827b1a463d1a596c7d9145d27be0d48b2c8f6f0a1479947b5852a497210fc7b70809074e8fb90c68343074c0d0821f1e821da62188f448343087c7a081a109063d0c4f7873f89ea3cf20d0c1a103a739a44f78f3d0882030c99c41a1843e3d0407789a91e620684041800300163cbc0db81b91e5a3ce40ae913d03a5068610f8f4101de1da44d48f3103421cfc3da8f4305123ce473b92931cdf1c6451dc7d928111da62dd89ef1e7a1da473484411475348e4f18f32947727bc79e80d70186106c010807c8ed316ec4f78f3d0342035c3b48d2308360ffc1df8f3f1e76021c51d476993523cc4144821b1e7239dc73987689a4716ec4f78f3d13523cc40d080d701aa10e47a28f3b100a00fc7a392ad010a021c0418f331e7e3cbc30081b911d6191a51dc03f255927be10f8f4113de3cb407781b71e5e020c0d089a91e62018c0de8f39051206fc7a18a3b1cd2109c5964a3b93523cc4031821f1e8227bc79680ef090206dc7978083034206f479c8289246a48c40618a3b00fa013c79d8c8d883e422251dc21f1e8227bc79681b71e5e020c0d089a91e62018c07781bd1e720a240df8f43083a2cb24f7c21f1e8203bc24089a91e62018c0d08a3b1e7206e47978083191a27bc91a923114be102a4f7c9a91e6209f479a821f1e821204077827513dd32364d48a4b1e6128ee10f8f41090203bc4d48f310512292c11149ef947639a210fc9ef1e8a039c10f89a91e6206846468f3d0b8210a469182891e7239dc7378e73a3fa4a4a646c9a91e621cfc7a1821f034239cc79f8087191a39dc79c933f24a239e473dc4fd1e5939e614482fd043a004490e4e77837a39d60ae8f2c991b39cc79f808713523cc439f8f43043e068406780c91c0a32347a38e75251e01c479d8039077e460c35184f10b92535433e4e7593523cc403181a10e1e39d49a04e73887a39ca73ac27d0c9a3cd2402c28b100939ce1e389a91e62035c1ff91990b7639cc79d803f085e01d4387920f112a3ccc23085a50c021762739c3ff1b0a528c28785a510dd087e06b80b3188e3d1c39f8f43091a122479e8f3f078e087c20e960f07fd087e6238f4701661cfc7a1848d1e7a087c38784891e7e0f1c03a8039007e10f479d8a431b091cfe4d48f31034206fc0e08f2d22f23ce210fd20f0e7e1ccc05d89a91e6239cc2dd8895043e3ccc0088e7510463cb273ac1a101ae06dc0df8f2f1e86122479f83c70c0242cc2334e738e6602cc4d48f31034239d479c8e731e8606fc8bc8f2c9ceb06f40dc8f2d2652208a739c4891e7e39c621e83fe9cdf06840de81b91e5a4ca40a54e6d85020aba3b4c1bd03721da4796430f861e3ce2735c4fd1e791da63b48f2e9c3708dc79b4ddda4363cd2683c281198708c479a4c8d80be0a2c2df91a70f4e001c81e4a0580da008c06d932b04f20a741498f331e623cd40f18c8d043e1d9c3ce8fcd0bf2281479f45ed81d64ab211cc2390bda3cd265ec23b1e6d327e1e4841a991b008c2e085bf1e7a49f47a344859e8e121407885bb04f213f479680610362088c79882971e664d1c3fc86270d9230fa111c1b100c20bf463b9235243a4944008822298ef002c006922a84cf0a741338f3098e73d1c623c48f09223cf461fc4f51e8530ee60181de983f0ea493c4c0382ba2e7e0ab8f2c97230a74702803102322e4433e95a30d4608ba5c8c031053a172c187822e96b7141c7a14b2d89064612592c43d1e812bce008821e957f019c07c80da9573109c2c58f40955b069c13f87a6953709f41418f35258a3cca54bce2f2441297e2128f4494a3) (ReplayFast.packedGroup 6 0x5479680b71e6e078407385cc83c306cc0f045018a02100e0e68f2f0066100a280c50b1e6a0a5428080151e5a06cc05b810124060574b1c85cd848639a22afc5c703c10df63ca837c8a1703b400a8f2d0366001c79e80b7081b292c0f04403810a021c7998f3f093e18040bb846683c338dc5b4840c839b00ac012801502c200cc00e94d50c51001e70281cd000e3cc42ea85cd2899001e00a8f2d080600cc0158025003a0054796800705fa3ce405b81cd0b76142c2af81a103c23cd4a6a88251e8203bc4bc8f3306aa18a626a811c83c307340f085c90b9e00cc00e8025005600c4702944e83c302dc076850b039a16ec4bc8f33002a3cb400382fd1e723d1c0f080831191157e14982991e6a3ccc07689788a170734019801d004a00ac0188e05188e3d1c2e785c9289d101e79c932b1e650c3e00a8f2d004a00ac0d08406839b00cc0e6841b061e2c92203d0df01fa3ce495f82fd1e610c3e61f80ef0066073420d80151e5a06cc241830f088239a2187c033039a106c20e80151e5a02dc080830f0296480c8ca800313f50c3e00a8e74839b001c17c80151e5a02dc080801d00620364063847d0942126c24a84a3045e3d0c79f8f411e8e3cc40d9808701de480c0e6807d02ba39a20e6c41d088207347344007802a3cb405b8101000e11f4250849b092a3d0c79f8f410366021c077921c800f0074003830f1e82101c73480fb00f9101e2038f350066001c26a841b002a3cb408084f51e8606cc0a7919502ba03b42dd80151e5a02dc70287631e620c7c2e981191e8e3cbc2489204880f0c3c7a080250056068420380fd0f6a31ca187cc3f01de00cc003841b0b76135400a8f2d016e040470281b3090648740418c771e5e3cc408c831e800f142c8ca8715088239a40038f310abe3cd421c830f1e75157e01581a12599001e2208e690a16465438a873b23ee107405b855f000e3cd40598406800f107405b800700e9157e50f8007800e0872285c0151e5a100c28541af835e3d1a285c0151e5a04040a74407802a3cb403080b7020200cc203829105260a3c7988f391e6606c4042922d246a03bc7a0843d083616ec9d18739218d101e00a8f2d016e0404012802b0342036c4128abf01ba3d04734815d034a052490c919500061c543b48072880706cc61f43259c363cc2191c4a109363d0c2938f3e861f1c847a242b785fa087200ac015056e3d1c14d82a102264ad215bc015056e3cd40898293051e4ad215bce6b056e3cc41878e6900be044c7978015053a3ce4076898f010602dc247872d0ef60e8c0768e6c861f0adc11a8f30856f03b427c8f430922263c03181131e5e020c05b89c6839b20147a241c7834206be5028f44802b39ac0d78f47005600940d0801501b603741878f3102263cbc04180b70b8e123c0d18e370ff506be0d081cd1e720c3c7988113022e045405b8e05080606bc2f981c70cfa17fc3de91f51e65071e20180151c0a06840898115022e073479c81af038e3cfc015802501b6037479780b702020c8c1cf83a1056e3cd41578775241a4eac2848f42838f17f430081c70cf906be2018015039a3ce408b811500663814adb8ff71e7a06bc2308f3e835f00ac01281a1002a036c06e830f1e62044c79780b70202121c4be8063010606bc1924403805600940d0801501b603740e68f39061e3cc403181131e5e020c08b8115016e04040198e050db21b7433e8f43035e39cc79f8489064b1cac90a93aa838f1b641918a48802b00541878113022e03bc2808f41092e124c2a18f2f01de3d042498f3f092e3d0c29384951e8e06542ed8f3101de3d0424a8f3d0b8e2e5c0e38b02802b073479c80151e6e0c444b5401588fa0c3c798806302263cbc04180b7003a1cac3969235242a47dc91883251e8e142c24d84931e7a3d042e3801508fa031c203881f0805142e0898f2f010602dc23e830f1e62018c3959215064a3d1c91a9231018e040400e8f3f27563d0c25084971e7a3d042e383b92562101c201ce69083a01f2192c101080507360898f2f020207342af9215064a100e252849f0e910c9601981cd064a14040898f2f010602dc0d6830f1e62018c08a81170a161cb49468375006218a437f8f3303c6504c30984028c53018c70285f30a1219f42ff8628864b073428081131e5e0c3c7988033022a045c285855f242a04047a183251e5e118403185f30c0218a66218f328a1738143148f43091a122479e8f3f1cee142a314ce050a0e3cf431484871e7d18a69d085090cf9157e0e6850102263cbc0d6830f1e62018c0418117022a02dc019872b0abe3d0c31484810a0e3cf2314c033022a045c0e681131e5e06b404180b7061e3cc403185010e5600ac01281a10abe3d0c3bc8f4125a637722afce050906123479e8ff7164a4ed2280c0250056068406e80ef01b612647a041cd82263cbc0d68375061e3cc408a80b702020094015803103423d1c28080dd01de036c7a08495092e124c79e8f431e7e171c3648527039a206c3e38629106a17cc37f8f32839b03bc7a084971e86124c79f8527016648543fb8165039a157a280cf4702263cbc0d6830f1e62018c04180b70a02271e91a923109fa3cf42e387fb959a10323dbc5bf1e89140608a81130922123c7a185011e791bfe9de825e861f287408b811500623814117830f1e7a)) (q (ReplayFast.packedGroup 6 0x2fc0038e051e6e0c2c18b81e183ca2a5a0e3c169042e4aaa0d7c5830ac105a60b48325001205a407e8f41103239a427e84f91e7a3d0c24081a9035e0a2479b88371e7105a67358f3502d23cc44be827d091a06a40d7c00901ba10320b4c007034228740ab400980123cf40b481af09420c3a0d7c0091e7a05a40f08f2d03623ce414881a103563cbc045806d03663d0c86481ae82d3071c7a0829100123cf4036823913523cc413e88191cd203b400381a1049e3ccc0b48f3b007e10b411192ad0e1e021c006920f1e7e087424d82f926560a5c79c4169849e3ccc04681c71e820a440048f3d00da08e44d48f3104fa206473480ed00be06841df8169246a021c79f849b2656036c79c829b1e8e12144d48f310f6e083a0b4c24f1e6602340e38f4100123cf4036823903420bd40b4841b2656036c79c829b090905a692888191cd2017c11c80ed052226a4798827d00123cf424d8f3f010e4a0c90684a11e864d043b982af074203641278f330342100c79c84070d8e0e7c17c8355043a3cbc008832302d1101e11c89a91e6209f407688191cd2017c14880091e7a126c79f80870e5e1e742518f472452098406c824f1e66381431285f309e213ec0f94403847226a4798827d01da2064734805f00123cf424d8f3f09423d0c9a0877325f9093e0e38f410522002479e823913523cc413e88191cd203b402f808503c625e49a392350b764a3492682231e760efc17a83ff276a3cfc1278f4685eb206473481c71e8249341118f3b001210e479e4223807e10b452241c78522002479e806d047226a4798827d103239a4076805f034212540e38f450046036c14d8f33010a088c91a8979249a16ec39091831e75088e0e380091e7a01b424a81a11e8a008c06d82a10445071e0048f3d038e0bd4187c1a91e850bd62839424838f071c79f808700123cf424a829100da08e44d48f3104fa03b40d0830f12f20bd4203430f847226a4798827d01da071c79f8087103239a402f829100123cf42dd91831e7600fc27e8e7523dd0bd6148823913523cc413e80ed000e06848b882f9052f0bf45cf42239e7206c40da8b5b1e59071e0048f3d1ce216ec4d480091e7a08e47a381c71e720a44798827d01da088c73d41c780123cf424a81c70523002479e806d0342311c7a382911e86120c2448f411e7e10f4911863707fd0a46004873e83c339ac004c1e1017200220f0c9a91e62292c40c8e69047209f407681e11e89002614b80690522121c2468f3f00123d0a148c23913523cc413e80ed081900261488f41092e206473481a12446002420e8ab90981002611c89a91e6209f440c8e6901da4f547a38f450536170479988950ece483c3dd870f0812002450f429785223d0411c89a91e6209f440c8e6901da3cb414b85bb05ea3d1c7a281e1091a005217ac23913523cc413e80ed05e90a5e11c89a91e6209f407682971e8e0bd6247855e852f3cb41488f41047226a479888191cd23d142e08429041e45144228015802a3d0a148c23913523cc413e88191cd203b4213848114961c02133c05f257508e611c8f348477109c5224239847a3cda0f0c4290e01074e21588cc839b0a0491a414f890630fa08dc15709e613fcacf40af83524d0200ace6902ba02cc05c80bb002a01ac0578f311e6a3cdc08d8f39183e0be43b2411b816602e403580b7a84e3cc200ac0b70342005414a92d2816f008c7a240af82ba02cc05c8007034201ac0368f311e7a208489f8487049a0be479c8f3f252649e436e8715074202bc3ac93291e5e30ec2c0811a802b39a479a89bf002a0684410913f1e6e0be479c9279075602dc9948f2f1e3a046e05c90cf0a4a0bd441140b78342381478e90cf0a6a4e62057c8552bda501a00ac29f05423cc489f8f38800f381401980071e7a073479781190236005423e848f091a121c2408f471e863cfc7a0853908ce17f433e86d70b16215200ac0af03c23d0c28082391e62001c79e80151e5a02dc0d2840c815f08e479880071e7a005479680b7047602bc1488f470b8e088c79c829305323cd47998267112a3d043b387bb2686258479f917f1e7502be06c82391e6207847a180071e7a00547968101015e03bc0768f411e6a0c3c14a828f029e3d1c799873b0b8e074a148c2391e62005479680b702020a8414d8f391e6606c417e92ce847708e479881e11e86073479780151e5a02dc08085391e7e021c11d82911e8e0a8479c81b1256d0a4611d81cd1e5e07847a185391e7e149411c8f31000e3cf400a8f2d016e171c11192c31e7217e414c8f32847703640f08f43002a3cb408080af01de03b47a08f35061e0a54147814f1e8e3ccc39a87c3080508e611c82971e66021405b82911e6a03b400a8f2d00c20a7479c81b1246a487c0809203104658e411d8e688807073479780071e7a149429c88351e7d08e60f08f43039a3cbc08d8119002a3cb405b81010062381428082391e8e172c201822f05f248740d88b911e7108e628582391cd2001c79e8e1b13d108e600382391e79173624e853908bd142e0f08f430a0200547968025005606847a0849701b6069407d8e6902ba07847a181cd1e5e001c79e80151e5a02dc08092030e52021c2118f3f1e7614e48bf4501804a00ac0d080dd01de036c24b8f4083c326fc2858f35000e3cf42808f470b8e) (q (ReplayFast.packedGroup 6 0x1c24a8e4b65893e117a5add4850a552c8659085b8968f054c08e4b3f99d217a46894b258c1e207a590c211235d2bee0fe952c91f3032cacb88f8953307dc101803691f31a9c90888f88447088c578812715312a8e5518b470246048463c4aa395f629d40938aa2961b321c5a181cf18990a16144828520fd20d641a8d1f174207245864197832e08bc14f8fea960718b494843098af60c22579d4711b99059e0d181668abf153c2af473f83461cfa0a6c1a50299220e212888290b71a0c42d4acd810a599a55fc0e9252527a601889e8937f26fc3854ab9890e50522ebc6f70bad2a6e2408c8c86d71ba41b5430b8d460c2a12cc5a904b107ae0f5964094bf037cb224a518076594a525c6a32c6d263e017898e9493151c8c04a45889222ea520c69f2d0d28960409642943f03dc6fe4a1d893a573a50bc3692bc128362528df0940b0f1ca2a49fb8c6a583a4f4c01d2325271e8e8954a937f4f74a9d49a9803a438a4c7c01b191525f634295b492f30d8c8da496b8dd2545a4b0c3bb04890c7e1ff84f1063e560249ac0572391059e0708166835706acb27422180d202340f3810b00ae00dc14c81bd1fe60d4411090f291c301541e083f8919f0a6c3008ff2919b10f42c7856521ad232621088e0908b19cc8a046b58d6a443a41bc133025a40ea41ac835039607545b24835a9022b22416c5e31ac520a6261867712691fde2a387f6904f1bdc410c2c92cf1207ea528c91040a31aa1c5c6330715206e1c4962a8aef15dc98f48198d2e08cc9e2480586e628b23fdd5e92711100e34184028fef00a48c047c78eea065c1ac47b98f723baa3ded03502ba3be23dbd58908b6001c06d47b586d254ba3d7c05909d6468c09f4795a01605747624775853a08ba3b4c1b9073d1d9e3078bf289631204258465b80860f8c3d780988b2f165c32d93790c0d1036032840c8ecb1bdc0604763a0c2182a13ac48104e91d260d281da8e7f057ca4b42dd8cf20b7c16e952c803f08e42d791b1003e04e239dc6ef10591ce6098812b20751c7e17993308e07447c3574701904e314a37fc49308bd1b4e21186d28daf1224999423b847612049fd46d38e6e4faa314c11128ed189696e95b706b1175e1b6961e8bab04340bc4337866e474a2afc55f0a9617546f081cb164117562af854b0c2236240e58aee8ac31aec9bd455f970e18445d8450b89b2135c8be45018c5a128634f86e90dc1122e30c8615182912166bf86191835119e24f93ae881b238424787028813010c070817f0e3e0592203c1c10e150f3e1e7846488071bd446743ab80b64c421becdc528f237021b5c62d0dc10cce37482b52d010cbe92f820b235d0c966ef91c128dd0bd63188fd0852f0bd43458db9052e1a3466294471b6e0bd430a8d7885eb0bd414b898286470dcc0cc42f5852e1a243458dcb0d1a332c17a830f882a51b217ac689061e321417a8dc51aa617a4a2e430f8d121a1c506868d19961a2c6e58a0f05a60c2c11583352c025522185c5a7082e175a17ac6890d1a332c34594471b950a5e345868d0d121a1c14b8a0d1996372c507862b1b9e0bd4340859d2712016c11581fb2c6e57fa17ac68928e50a5e3198296856f4a641ac42978d1636e4345868d19920a462b6824f8dd6530a11cc033004204e2111c2231712048463842238246049459f42218b56140a10ed29f1fba18120f0c06b03c107b622e860483cb472c1bb883b1e461e9430d94cf0749073612b95d6838f095c30541b186260eac369839e814703dc05141a186d228920b4c13d1d09053e08695f0829303b40e640ff85fa20a439c822081830dbc1d740b780964c6201cc6bb2ba100560dc81948023490c01094c8801b03bc970400b86d60cca004c0552b79001e2ba9254800b26fc79b800504fa08f479a4005800e2064008800901fe002c79f800d1e7a05a47968e6913523cc4002870f0e66483c21e83ff0b762bcc411400b82d23cb440c848b0912002a002c9a91e6205a479688191cd20574008800901fe0054003800d1e7a03740388149000a3cec8c185bb0ec646544114011800e002407e80111e81005600382f913523cc400881691e5a002440c8e691e8203f44108f34802300340a78f3c801b05a479688190902123c2468f41001700547a3400782d23cb440c8e6902ba001c50b81691e5a00240d280dd103239a402f8f0a800f05a4796800901ba20647348f390362057405b8cc30012037440c8e6900be05a47968f390362003491a9251243e001c79882fd056e00449d14007801605a47968f3903622064734805f0012037400687a70e1e052479d81a10072079400480c5018202fc40c8e69000e08bc2dd80372b7a0efc79f8f3d22d23d120d0c00b02d23cb479c81b1103239a402f800901ba003400381a1180647ba0a4c8191cd200fc0a4400d80163ce40b48f2d000600340a4870f241e0adc4df41498012037440c8e69000e0684601807080173ce400480c1000e071c798821d010a021c7998f3f03da002cb148f3a80170874005800305f205a479681b10012037440c8e6902923cd407e8f41085a05749a480728293087400582f902d23cb40d888191cd205741be8148843b0be40b48f2d0362002406e88191cd2017c3d3870f047208741118f3a8473002406e88191cd2017c7a080fd065e3cd210ec0090182) (ReplayFast.packedGroup 6 0x4db45038515110a17142688ba0804f09340128019004e093425d8018804f129c2e288850a22033c19c806d00d601a437b80270aa64f8428691770bba130c069805d11d9009e013858481a72484a77894e80bb22f48b788310fba473426f892d1266178c06940278ffe20043ee88330d5e1974346891110ce47344a7401980320096067806b00ce0cfc1224019804e0934067806d00ce009400c884510f60ce4488868d0d5e20c441788390fba45cc401851110c6248409f8515110a171473e868d10a6033c1d0806d00d2019c02e84a909ba249426188fb0a1a24f42a991c50d9616141bd8c0124963a0a422c027049a215c06788450672219c2888bc3129d215ea77802790ae009c51b4857840a273c30c8908804f093442b85b1019e01b4033802708962364b1d487bac42033a42bc0cf067e5882126c84528f6033c1268339128a0cfca778918908b01ac03382448f9b154c25391a88aa315443624729826a5962348c54525fd0c662a387cc81a701a4033815902be3aaa068c6812bb5033e18c8515110a034442b869101a6223c34586af105e45cc354884500d601a4067811f1d0221fc39483470b8a0b6c7318331114221c61ba8c1a8e53034c39440cf908a0da418c80d30a2221ec06888570d22223c34586af10621f74067936d168a21fc43188fb02e20cd416a8a4e90d70da47fd485d89021012069c0d312be0c6242bc3190a320c64069895f1135211618c80d30a2a22140e783190a2a221406981d510ad1ca610482011116185c42e431981a621c418c81c911650c66068831906860dc4473824d0a46153437a915f10fa263218cc0d310e2284c287824d063226b448c88711786264218cc0d1123221c4126806d00d21acca028513128a2644a9881250f0a1f8c9b689970a2e134418c4691849a01b40358729108a51ecac58697134217742d2886a860b0b34348837728de211c424877f0f1a49bc18248458e5214643518fad278e169442247298b7601b403585db0c364f744578fad27c2154c386860f0e5122be9ee806b00da176c30d93cd1f5a4f8451e85530e19229e89c90a10b8244c243ac199268a0652435c60f13552116529860f146d1ca6036806b14b240dc52640d192c60344457887a864f04d4ae040d192c621ac44d80d111ca2212068c0d12c4601a40358845064e258c4be886281a3034c193896303ae0714431886722de20c441787dd22e61e24068811f2b8103464b18867114e107406980d1019e01b403384df26da199443f88fb11420e7ca01946f0ab20ddc8d28eeb05161ca487c432792c6229c43580d30a2a2214036806b00d2226c4b3855310ea1a24346868b1142219c44783272c461b74a464875a3521abc418882f0fba45cc4b688a111f621fc254847310e9259e4b394ef10cd25d60d481da92db01ac03491e528060dd4193886692cf01b40358069108a4c9a4b1c0d3114e257e28a8a1291cb145445348af8a22229e43580d3115e0f4c4af88a711ca22cc0e48870914f148c4c888a7023e51ec1268025003204ec4b188310fba4db4ab1899692c709348b789450d4e4f224afc8a7023e21aca3d891911ce2d144c848e7849a143c9f648e5826a0dc4b2c867b05ed22be45788a72c4601a40358845004a21c447284eb12fa578a472c06900ce2392457c06900ce229c457899109d63bb48148870915f229c08f886b28f609344a2868d2871229e03480671d0a21c2435d3e70a3203440678741073e034c3a0806d00d609344a289b106ee1bbc43586b70d2e595c4d24319a6ce0c62069c0d300d6019c12282bd11ce18644b1486b80d601a488040d381a625d430a896281a7257c069898b0dd245dc4b1859f0c2225fa069ce7b115e221406985530aae45344b640d392be14644c288850d1222bc45386af10621f7428889670d8e034c067886b0afe3a040368067023e3a1a435c86b004a1c7c4ce48a792be258c25386892352154c9f084430b72229a457c8af1cf622140e5886a9d0f138473ec3d3089539ee28a895e9cf319ec6b1825d06bd1f9602c87e49cef095c990835d0cde19e416d81c10d8a1b548014e7586ae19f2441c8831e4e3d248a94883a14e220c78c4e738c360c92736c68128fa513a735c39d11d539a61ca836a9c6f00cc01292f5187d386e35c865087631ae436083b09c0b1bdc32945df893656e210fc5df001e087a6f8c081010e3d826f0c48f081537761b383589b9f45b427645038a0657fa6e6cdcd208a12248244dcd891a121c8284db98cfa358e26c84d7006d354e0e3849f20050a0e25f86568497078c141824a9a3f10e41ff42558b5a09543034d0786ce10d215bc2b706c133a60bb84d90239074e07881d2998734ec6b883db1b1532f607491f30e41326e06f93d499230e241b18358991b45bc8ba946e9917452486585f9228531e6a6a8a4e8c1b033422d853f0a82432433b860c98ef465c0d54c73807a039c0af807098e302140408f72988f1ba47e44b21964207f49c24c4384ae3faa61fc3352019133626684cf2a9130ee33a86790bb123f647e8c299b1e186461448fd8c2e23f2618cc312a81307e30b861511dd306e34785570d9d300e30a8d7e976318445344ba1aa4614325cfd36526d92e5e20d850c8da31b4464d4b918d3e0efc184841a97132d3430a8b5296d3185462a47098bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c59f830f0a450c6e03c831b106e15d48e5883b0f4a1bd44cf837529f1267e1158c3b0bb6106437a80232cee05544cdc9eb0ca520de18d807904561a94011861b0c6a18dc2ba8f2306ea20dc4c5c6f500460b6cb3b815501b6255625f8658906f27ac0aa93ce8aeb39e42878bc31cf50c6e03c82e50d4a08ac3fe80230aea560461d85db0cee16a418d91cb10761e9428394f709fa0cc41ba91e51e460e9424881a901da0a044aa81d50392262c2f48b6f133e266c41b498b8b5219dc0118a1514222e7441bd2290a9e20dc130963b09d925564aa898b15a925568f282e50aae3a5a283c5530a0e25524c5c5e9161515d61158a4b0d4a1ff4011861b06363c8c1ba82db2cee054c51b92fa8a0b19dc28295e4863701e46ac81d51cf10c3e11586a50ffa1fda03cc6a504561054a62830f1d22089418d86330c6e01e42ba802301b601ec25e844b0a224b7c4d645758ade15d45064079861e18dc64d867704563a4420a8023288256444c580db00f212f402d844a9d33554c6264e979d2e17a43fb8ad29d2f1fdc5804e958c1e2e32748c6350827104c2ed4c5998b217a46434e8798ae17a463a4c5f98be17a464a49a9866a26a273ecd1b0bd233aa6accdd90bd2356273dcd4b0bd236c273ccb190bd22b7a67accf50bd234aa6dcc4cb1b7139de09294529cdb51d48f48c8f023e30fa731c12f006d373e26d82e5273a2d126dcc68328a24b5a6c6c12d0031358e8b583a49a930e0c19c8d8c9353081c10083650d0a0b6c01186a504560cb44d4806d13ba0f24af2400b85a6002c0368d2382160cb264dc22b2a252fc64af8502939f36ac6478b75174d1ce61b39614867f0cfcae082d503f2081c10086850c52326c4e787390b4a04bc5f84c9b8c52529a63cc4d3139d2fc616a8363067e081c8d095c1174b043409d4ba181420fe25c7c9671309083616a820d264205b44504b578c564c8a3afcb211951030616280c0899b1d7c2664b218c1e32aa581c54b2335030637c80c0914b0b6c0df81bb0e8e0cc2034c8a506c601a254cc61717e12296452806906ce2a644528ad680d31ba4034961f160622ac476887a96071ba4034961f1a7218643088bef1aba23b634f88ec9533185c53f48a595322292476c6e911d92a660e48a9895f718b43284a9f8d3e15cc3714a9995322a7c5ab81d516dd2a7e03486e903412a6654c8b710c2a2daa54cd30b00d12a5e26489ce8af715ec06d4a5994b22a5c23684691f012a5e88384751f0929667c3911708de4422459c27b20fd223e0de850c90c706e40cc406980d24ae4431488b915e53c2431c0692aca148a2a8c2c507121bb4060406980d22e946a14069916629644478a9710c621ec34a867f0dd218b4581836b0aa2234c1a4806890c734e44458d390cfe0d9c2a88862952f474454b887b153222aa54bd1d118b62a5c6a64a998c5a095c03488d2952f53b4a954a59aa1a223a2a8c6e91606154200cc0191b9d294e00c8db8949b00646b145038032140a51ec0191cd924d600c8934899b00642664a3780322a6250bc0191641183600c860c91f3006447c4a13803231e2503c01915f520de00c88368f6f00643db49eb80324b2a3b1c0190ec50b7600c82dc8a1700642854629803218a24eec0192075273e00c954e8e73006439c42f580320bd24d8c0192445002600c8008935b006454b49ab803258a24aec01912b9269600c969893430064ad5499d80325a5a4cbc019235d060600c818093230064a27498d8032598a31fc0190c7d262e00c9654930b006454f438d80320e321c7c019071d0cbe00c832e9307006450b497f803255ea4bec01929e925b600c95bc842700641094967803243c216bc01905ad258e00c957892bf0064acb495b803253524a7c01929c5251600c9384927b0064960493780324cda161c019058524ce00c92f4925b006486f492580324b4a490c0192315036e00c80da806f006401b4919803245b2447c88f11f72e3c6af488f91f6223a488cc5b17862b5a447c9111232185444749198d3e1ba48e8887b11da22aa488c69f0dd234e462d8b7516e2474430c861117de3574476c62d04ae23b2484c1cf16e123ee47282011155239669c8201111522ce28b88b311ca33b2476c0690dbd239e30a8ace916722cc472c87b117b18b44c148b391662dc40e48ad69167357c56b88b31786316a459c54d0dd221fa457c12702462a4a1eec3dd159d22860699002913721ec442488f98aa2dd45b5488b8c322fba43dc61510f522164318d3890ff1a148ea487d96ea316a3b3c6170ecd01a698380691f6921ee3078d3c90a7311c429865090cf006431686e90ca2311c9ab8d230c0a437c338836a90c718446ae4857857a311a429c0190d424eb486f86de908b045492b480186ce39da3a5ca5d0382151c26585410d06502c12d83510c064e441cf44c384ae532c0e341318a9200641b28171098649540988e788b8b3524aaf8d5e89bf00646b19631006d130e1b2893e85b30da43a5424d8cfa034e00c9060819f18f44ee406d80325522035c01903f255242d58db880d316acb16406780324f4492a82531ac5017600c813105b100660678019068a21ea013c28b193500961da83e28033033c162806b00ce09140678339004e256c44d8025126e093400c84a700da01a428889eb024a46fc3c287e31006) (ReplayFast.packedGroup 6 0x1fec10584b9097e1a0401186a705ba30fc0a9807d01b6265cb3d85b9061a1db261fc15505b92fc6308861311dd2ee61e98c3323962ee441842dd89720f0c2c593270836460c989406b80d614440058205001601ac011832f00660b740fd801d0d4e2fc2615c6810b3e564a5f8c68103fe167c4c842dd8016081416e4bb983a22ee216ec00b041201ac0058023065e13540a98033003a07ec16e8681027a2fc408e859f02c233a461991cb18d628046078831168a2dd43f48125269a29b25efccf70c322f7a612c44326210a3e12f828f28552f6e31793ae97731f742708c0e96c71abc41887dd09c2514c697881e958f318430c8bb88bb3479c26e422d8d4a18dc11685d880d7002c354957f133629dc005806b133607ec0118ac717b653dcafb820b1232257c5b1803697b7339430c820517b52b1e354800b2afe01ac4cd81fb0046148cafb820b1232257c01b8ac70d52148cafb8b638d4e054c5b1837506552d8e8e5883b0f4a3092563c5e716c634740e58ac6984b47942a9932723b256ca56cc4e30cf92566a92802890a7343413b43a98dee0dd41d48b331e45074647a8613154101ae354800b0b3a4ffc291400b80d6002c42981d12a364bea181d1b12b19074600580690bd22562005c30300d607442a586830dea002c28d915b15b2179c5b943038bd2178c0e8806b0016146c1814b6f985618646c849118c322efa472cbc318cd224660586191add21fe5f2861919f90746035851503a121f608f8e8083a321fc03580230d4e21f447285e71ac2350c488868505a630fc71b811f00da22440e88d4c9223179c48848e590fa1a9c005887f00d6008c6f38dab0d12239434282d31c6e2c4c0368e6d1b7e07469d381d091cb342c647487d90fe2dbc2f388e510f92dce5f786191a7121f62f38d4310fa2dc25b7c00b10fe2e9c6d58b75191e080456ccc9b18492a6669285e719d921fe2f4800b0bc635943448d4500d61bd454c854d15b221fc62e4ad9801617a42f18e7715b12a662f4800b0bc635145b98b7518ba080454c43038c2a34ea035c30300d61ba40d08b6f00d6214c6c58dad162a2f0c40f820125f5362e5b78e63298218445e18ae69ab318446c54d578c36586a67ac61115cd0c0e0358b6f12b201a4288830292b3002c2f3895890a71ba4011885292b3008c7358a4113d6362c62386111bc50c0e4ac8b6f00d6002c6e985e700d20c0ca188dd492b32dbc03589590bce01a41818cf5293e2ea267acd5700d625642f3806906062dbc67a8b751ab2398e30894a90402319a6acc1d51629355e03589590bce01a41818b6f1336273ea568d2692b32dbc035800b139e080461286e90046184c6f188538c5a214a499c6150c1e364a1cec61517010c0e35086e9004618b41b5839d0ca101ae5b783031aae179c6aa851100d523e62bf925b092e1942181c06b11f2355c2f38b6f0a220c0a47cc06b1aae179c5b7899b0a2233b2235c61116290c0e0ea8ad680d7355c2f38b6f00460b6c0358dd91aaa368c5858303190e1a1419a95c106ca0804499820703f2047c4ac8503112223e46db43039786368a035c2db1aae1a2c2f38b6f004601ac6b08b191b622f0c3578c9510621a1419a8365040224cc3ee820703f225645d683030a0623e46e2406b80d6355c34585e716de008c6ac846b1266373e0ea8a9c92670b6c34283352b82080410381f9126607fc2d5850288d733d40ea82db00462b5c54e8685066a0d94100846b040e07e44ac8b0111f2140a6acc2db0d5e356467a836917862d1408f8e8112522c026accdcf19eb075457a406b85b61a9c6ab868b0bce2dbc4cd802319da34ac6848cf5189a1a1419a83650402081c0fc846b0a06344c47c895900d607fa47cc2db0d4e008c019817702a6267447c835f065a0e4c282875d29a533d6562947516ea1abc6898b61105e33d44354d5796de002c6e9899b1a4a07545894d0b97862c4a64dc6191b152dbe2f1800b16de18546c14b6f8bc6002c5b781d50c2a2ba25b7cb6f0bc6266c0058c9b0a22342a64dc00b0bc6266c56385e31336002c5e18c9a99eb45348b98375226d33be30a8cfe97cf185c5f34c9b8c2e313c1008be696df002c2f185e9133633bc6ab81d515b12cfe151927e9527095c1ba8ddc942315143624a0d804626a6161865893370d8c1c1926293171324286400789a2001a3e2c0c3018e15fa1cec39d07361412283c683099619f2282c4b7097a036a1d8c3910726036a18dc2db06520cb41c8931a861f24b43284137826e398a03cc6f50b221942005c6a5004608ac525807906720b1400589e50f8a01344af832d0a0a0ec496b407980f226a4187850718b20c6c0ea8e988a0f01e418789a90456008cab48c5f0d12472c41791730a0e186c31a86370d9a0dd416d898b2cee05544f545078d4a08ac2ed8419187613f419883930dea008c4cd431b952617a454e430f804626fc03c82e50456292c35287fd063633d43448575061e141c2ed841908c20744506450785ca0c6c18780790aea33d4344822b14961a943fe8507141b2cfca3a850f133f339c2f48d088a0f18d423081d0861f01e467a86a504561ff43548e7d061e30ec2ed85070a4613f4198837523ca155c3fb8b3e906f1a242ab91a88e1b1aec3294575958a17a455d430f80f239f48e5882f22e61aa430d870d2602)) (q (ReplayFast.packedGroup 6 0x9442ed8c3b08221e44550c16d146d2a2622183d0871b01ac100838d018e01ac15584bd0186283437488d9040a2a821c6c06b05560e3425b88d912d608145b1438d80d6008c1028a8916aa0e34b154b5580d6080403582ab040a2a2401189bf2a36002c4998b0d29de2d52544c06b15122d8e035820115430aac035951b14ee1a245c485b30c1e2a845b14b89a73a514c5864b5597122dd465f49338bc624ca544c02312ce58aa0b9c367006600744c2894f04a205cc06d49cf8dd2008c161838f0ca523aeae68a4e88a70d1c4b0411d88a616e2035c06b05564bec4b586e900460cbc0fd833304be0474171839902e60d82250c6e92cda0e3c250482d873223aa035d2fb0d025834035475f962a184c544431b80160c6a035c2ab0a2a01aa1c2c00b19ba178c66f431b999e178c666406ba5f6082418d800b00d628044e78bf103aa2ad218dd2fb05560c6cafb820b25e220b41c2802326460b143ae91e1096e1d7a1c2d59b2a710cfe1bb946f0c3a16fc64c881e863730cc1c2800b105a168c357882f25f6303c035831b22e60cfc1048c6a867f002c5ba8b5506ee51bc2df833e870b30cc1b186f7001620b42d182ab0d5e20bc8b982c5070a0eba5e0c2e319d12d565a6861116a915ae2b589ea971f081c0fc837100ba0b5c17b45db8046176c32a82290a092dc65b88bd30c1e2f525b8c6130c2e33623b4c2d506ca2dc43b491a096e30b541b28ff306b120b615592fb00460cbc9c483eb07e2167435184d514791d7e1b18b8e870b008c1ba8387070a1b34282950885570aac1008c0b0556080467342ab97820aac3af8c5d0bc6316c1028d0a8ebf2f04354875f2afe226a3afcd0b040a2f04155800b0ebe2dc4155882d1ab92dc600580690b46330c2f18b71059a452c56b4d0b98162f061558d0b0bd2179c64782050bce2f02685c5e70bd20aac3548d0b2afe378c2f385e90d5255fc6ac4d0b99ce0aac10285e70bd2002c66b8ba70d1a0b348a58b1299cf0aac2f3831a9987183c6ad4cad824e541a64dc967075d2fbe1eb8cc29783207c3098bc085572fbc10282aa934b2694acc42ab8556226a62cc61b2601302e6058beb0c222fca605c6130c3234f219fd35119310aae155868317de0cfc2a58a978dea456a19fcbef040a0cfa4d2c0f704ed0cfe5f78201067d1a763418a968b97377c66e44178d3a3a3c783842b1e290cfe5f78c0b055631645f7820303ee0aac2648367057a0cfc00586a9068e172c2d38417149608d462f86491349317ead38ef30852443a4d2c6832c3e1b14ad884e707a1172e26486a306ce1a0c011895b0b963fdcabb80c32afa2694b13925b1315316610184c906ce0af419f800b00460c2c3868655146e256c1fc8d8509da04345274c1781ee3432605cbef13ca1bdc155833f0d06456cb1583a90abd2ff62a5963c97df4bec155938907e657dc2ce80232b5e216a5dacbd10c3232ca590ccbb0c322f62155c2ab040a2c825d4c77d0f124692590c2ab04122c82598d4ef17692c8615581fb004626fc9c4805b0b3a1a0435189911c5e0b2c61991cb24d231aa56cc613103d273ea778c6a933f0d9c17882770cde1bf468642ab85560cfe01189be85570aac100833e8fff45bc41d87a5191a1244ab58777835248fa155c2ab1cf6317c73c8777001615d466e4777801617a465685758d1a50ea155c33f0aea1ddc15591cb10621dfc417878915ea31d43ff86eb133d0aae3bb82bd0ffe0aac54e8c4d191a186c32986f503aa3162155d1cb10761e94417878922e620c43bf8261139e500ca9882aa8eef002c3448c3d156639dc65f4575867e17a48e58831105e1dfc3c487770aea3a1c56887ff19ce1bae8df8159241515d63bb86a9057a1ffc2ba8c8d0c36194c37a85228aeb15d474c81250dd51ffe4f283a92c551dde2f4800b16410aae64684912ad606a4076828105561ddc90f87ff125e24ac91447ffa37e2be490547678c1e188a19fcad900461d9c19f800b0ffe2ea45f78be518162a248b788310fba2ff40e48b3097fb07fcab18c1524822ff25d4c6850c2658346938b1503922ea25f4c3bd19b91d9e2f4876695b32fa43b38ad918b52fa62f494e515b3002ca7787ff97a6184c66c46eb859a520a20cc6350832176a32ec6810b6e2b6231dc5050cb116160298057033d01aeaea88ef0c222fa2005c00b00d6008c251c6e91cd629041cd811daa06036a005c6eb0992002c31d83f3004601ac1f6895f2726265c0a984a309d604740b084e70d4226b42878bb90dd239ac5208ebf172227ac1b393091316129c2a98a010b0a46a43ff865d0d161fa42958dc70c26305a4d6c5730a8e4e32375c00b094601ac3508681004618eca7b86eb262e15b45c8944103f601f44d684d3063a4c9a31dc06b0016128c35080230dd239ac52085b9041627ac33c85a1132e194cad9815328821b74195439b873618ecb0d44a380161a042ce95930456292c2514c3f8a9a1be48d64c2d8c3a3c8a29dca4d0a752ee6353868100464c4461581fb05b626b2251c02300fb07ec105803680d701ac28a807d0a1e01aa18dcbf11b26186461642dd8c32315203ec00b040a01ac37a807d0cb208f411882c70ca2008c35382dd0c5e0c6a16ec00b00d61bd403e92810ca21aa4abf87fb04160824011864709461294a208997177216e203ec00b00d6) (q (ReplayFast.packedGroup 6 0x1a8c17b412f840204bc325d4010a450f4652780d72b9a2e5a097c20703f255cc3428919026e00cc2d5812f267208fc07d80c30cb21aec16a8c5117aa19f20f2cac5162e2c640f28ab2825f081c0fc813712320b5410385ab03f204bc1e887c708ba587c302864b04890f46ae0957305aa1a142d581f9040e04bc3e38209120a00cc6288d8523da573462785ab09d60f442d38c5d0f72299c56a855715a51ee6ae689f10f2a1ee40dc835f0c021ef462f85c72795317e69d86151ab51ee61ac835b0f72288c36487bc98bb248c4964c5182f2293a627d5bf250a0d6a625cb1f0c222bb261dd689162d30ce33a867b0382223a616c0e30a052f5627b84de88b701ec122426588b6099258dcdc916362f546ed4bf19dee05748194be39b460f5c6c04bd58aae27c25c4c3d907b635b25b8d4a32bae0ffa5b1c03b04752d565698adf0aae2b525a0c15f02ba3eda59dc5a516751dbe3b78e7f08463d74002817f1f792ceea258c79006d2bae7a8901704c6408242dc5a510b529fe2a783f494f705647554a6794fe2b3c7c48a6685af29ec762413785ae04da556c6191a7d2a2654485bf0b824452544d08f0b7a4262540c7bd2c4a1e5253dd08f084e424a1fdc6070c12023c069405980b20fea394c72915690abe13e80e9055e4a5c0384a63a10a108c8434a1b8066008409d46b58bf2322c21186b4910709aca8a41df81ce077a20bc417110517e67908ee10bf23caa35ad159229e17e486845a9943616a4218842b1dd916a677b842d2215139662f84e48b4f1ad4531941d1de50bde34282f689cb3bdc88e842722250bde48182d52b82139433c85a70b5204de09b82f694c74ff420f8eec94374474779842f22111396272867c93bb15248af49a1a2a227744d04a198d422862509c29f0dc1271e0468089101209da2e5c9830b9600da4cec61519ed26163088aaa91cb184c3088a80915f072c5f147e7826604b44cb45cb82da218c509437d86fa172c3f3820513091f9e1be85cb19b20df43f385cb86fa2674100837d0b96001c35888310efe08143078b53187a314455945cb86fa172c100820916e1172e2e58a1b0b960df45b845cb86fa001c10285cb0a1e22ba2e5c2050b9622be30788af197d172e1b382bd26c6080c1028683139e172c0fb860f187a517c4be82cb006631e22e5c2050d6220bc8b9860f187a33746668cd728be54441658557138e331a1c2d1b129210df61be820925f608041bec0070d1a0df435588310efe377c40f437d86fa0824472437d94c629ec1c286a9068e001c2e5868d0d5620c43bf850f1bbe0df21c2c6a9068e001c5318a7b0d1a1aac418877f070a172e09e85cb1fb50e162878ddf070929ee10288e494c723941028a1b8d025832472d2fb04022392506d33b0a4523963078a0d0c222392506ca0d040252a2506d4c10c1e33d40038e190c1e49140ea850f190d15ee2be857a93d3186457548af987a2f0c55946578dd2195a445c8af11162cea472c8e515cd1ca63098a7a899b1334394437da9d20df24e7c6e91f8d26ee65186111939267630894da930b32e430c8bd4926f152c8ad438d871a523ca168d1a82e700ac0b948a587262292106c903041904c69bf813085071bd414141af890606ba0eec0ef03b909d6073827485b3152416c44c386ce130a184c69f061124ce01989e8925b01a46b048f5810637c2247c48f1bd51ede26887b68f2310a4b23423b884e08ea369c03f0da51a760768aac801b06a400641af835206ba2fbc5f7133918fe14593d483bb06a40ee4629a9c2589a2edd68d0c7d1746a7089848b97184c47a4411906a183ca5e438d96c229c40ea8b9c870b2ce454881cb18950df65318b40867f1844622431b956604845a942ada28e455c2118f28855744bc7828423225109ce1ed83d915c104be48182d52b8204bc34e422987320e5c49b41e184e6286a0dfc92d0dbd01ae1d182ac800f0aac288806b0402001a0ced0e124a605acb0e80da80cf06fc0de86e2800f01ac1c683730556002c3548023057a080c1028007018a030c06384bd013e59fc03d9539141a236413b83470d761ba41cf81f7048a566c4c185d10ba600cc225819d06ae0782003c06b071a080c155951b057a002c011800711b2196432a86e90c3608a4033800b0b460c6c357406786e6019c0b884a524f24b741ae431b905e45cc18d833f103e515c6468c4d0bc6313a19fc82f22e6525418dc00b070a0c6c9808cc90bc6331a114c06b057a001c32a86352bfa196435d838d0406008c06d816b06e60aac0fb86a3082a08a40de81c110c618a4286422986e605cc1ae826f0339001e03580072c56008c15584b712cd0896346868b19ad001e035800b05560e341b9800703ee12dc101951b0046104406d89cf04a208942a489c702e208a2112c00b0b461abc418877f094e0aac01184630bb60dd4112833f103e0df42f18c89192e155c63f437d992a30b4647433f9266002c2d186af105e1e248b988310efe172c791837d106e0c6c68d833f1ba5176e4c1835909a6103c33c8a88882301ac1c68373057a03540b5882d0c8e1c340cd826f05e208a617194d0844b46a48f295330635001e15584b700d60e341018023045205ac3518415000e08942318411037a0704286866d0cee134c4c844119376110c4bf4229857a008c06d86370452) (ReplayFast.packedGroup 6 0x2f6c7f547e78cee1f9cb2c43f187e20fac4c14a33803231aa509c12726d2505c3554a0d87121402491c1bb01b51a8e35189908c4b18941618654923b1be450849038c2a185c5e548eb97a6186465a48918a8a14f23dcc62b28cd1dd604f819a8897105c22580688ed738bc1c24763932e294a32bc6bb2c6516be016802f0b5d191631994aa8c8718f47f5424b8ed648e41254641960e113c57645c587fe4ed430444138c8a104a2aacd031a5a113c68b4385a32242921b2c6430c82036a0f0c05303c10d0e06282b30532214a19acdd71756073c694420181fa130202cd311000d0066100801900b2543400cc0190aa90166a768058853b0f442e24207853a1282100c201040d0cb626a8384843b4f949f84209845e1dd45094207868600643dc41f98c5a195a09bc6070c1216ac22f40198402082400c406d858e087200cd2fb00320cd409b820703f20b4c34286a7185a0cb42d58153120601b209bc20703f2006416983350ec6240c1b281370b564e4a3b1c2310032089c10381f905a60cd4354868512060d94ae08c2d01a604341ad835f07261d742ff86550dea1414291468785ea181a2ffc2310ca5172e4918b6e87f700dc22e876283db0fec04680d303da00da266c61716550066ab98018872f07542664335aae60cd400cc37d003222f41b280190d0a1ba436285cb2b8213a400c85010732240c1cb862d0dd21944282864a8b97006411e8c46899b0724597448f83ca04c222cc62b15a50fa630a861717f50bde17b8b0f03aa2e8a10ed59b05050066100801883cb47c4a504131a3e237a200cc209003255b400c8a992ae601641b282d514b2240c1a1868502624cec10e81a10a9e04d426681f9040e09042e583c51c5e0f041f486870c0a186c32488fd0d5e20bc8b987691122079430b89230c2a2fec9808bf883cb0f740f2421d80b20d0c47e957300320d940988a9905aa168c35788310fba087422c8631143618042ff88eb14f635f41e9848f0f7a185c30a84a917f1123e3de84a90915116610e801900b254e41798207047a029c01c8652843b01641a1868500320d945064019953255cc00c84590412087222cc2d506ca189406c8a32843b1164288821d00b20d0c47e421d80b255cc1b28a990032186c16a8a59091e1da444882f304820872247d57306ca1164201838c88b323ac22c8059047a49fc120957306ca0b5452c891c8917122c6bd445980b255cc1b282d50d0a2b5c00c83f50dea18c450d85ff0ed214c4247824308b1006610480192ae601641b282d514b2519c1798241123b0e3460f821d87ba247203cc6150c2e2f7200cc20900b20d0cab9811106ca1a1400c807925fd0066ab9805906ca0b5452c890306860bcc0fc8207047a1c3432a8b1b0a4600648bf821c9637081c4818bc100da034c0f64b0f95960bdc5b34a99840201641a19573153201ea577c0d504be22aa56bc0590686148a569c5a529552a662d2862b295601641a183650d0a18ac2d29581046e1c3497f852305aa216a540cd671a7e113c6a848eb85e60162098c2d506ca05c4475813094f7081c0fc82d506ca240cab9806d130605b4abe8a4f014e0052533c61515dd2966adf8a4f037a0d6a519cff314370d641cf88ab86b206e41af44d787fe4b54302448f8d0a0d947f64459920a105a097c12f14e90f765a08a7b1d250aae1ee82aa80b30d9402c43dd87ba3bec214912687bb10bc2108efc864f2b441ee8ad686170f4445585e717dd0676adf84f914b901ee1be946880b3016484e807a8257185458b407b83f20b5402c832712062e3cae08c4f040207fc2d5807b0c0a081c09583fb08b20c2c3e38685274e1a1c2698a1d078e17cc1d9811f04120f643259539033a029c1ba835503361c3411f848f14362c7426b8b230bc62c6250dca811bde372c8f48db2891f123c26b8c1f1275135e52c957510621f743de936d15c61854580448f95022fc458d8f230f2a0a2c24793ca89a705c42a484d708ba1502207c0d9290d0f66269950a80f7286c28c82d5040201640ff890314365704ab983d90c6201ec17a816b06be233cae68b8f0b56313c08f8209064e103c26995df0a1a0f4c3438a3311f929665f88c3a94671abc41887dd09c21ef203dc07b058e258250dc059064e192a4e6c5bf0b7a426a455c5e70bd236aa448c5e70bd22a646f38c8d19ad1ef644886150c2e2fda3b4c8ab16e50f6631586370ed10f461e883d91b5d1ee610488fc8a8727349ba43d987ae0f6c6c743d187b20f6c6ba411186fa30c202cc0590a2a016428c8110856b28cc2a1411184120804ab98111123a0e32088c2d5056a081cae08ba506b60dd410091a12ae60444627890300b207e43428b3b04020824ab983d1047e112432a861b071a23f460f85a78f1e248a1e8c2092ae60e3406a8961054655cc5f8820107a21556104820111f90f462d185e30d5e20ec3d283a517cd0bde0e581c91a410ad62888058825f2c3c0e78aca80b304bc02c813ba67203e407d855482230b54ae08ba5149d0166097851705aa57046278207041207e41008903025e55cc34282b50276286c02c8111021a15948d08a4f1676035c8f683d1083619c437a86c508be1644302861b14b2169c6538c5d19ca323469f42b5880604be48182010c9604bcab982d50ed2031499c82b503f20bdc3e3824485ef)))) (q (q (ReplayFast.packedGroup 6 0x127c9d085b9275e016c2b085450a7244122b0c56b112207ec52643f187e2309422d43f183f6116c2cf931109264ebc43783f114ba05dc4d5449d8cfa464408c89aa88b75324a45947e87e34c4402d8681011e0f042cf84f72b4a26421a4c6e906924ba4316849d2622194432993af0af2176a1a4d46308c2549424f9276868f0194043848724690c8604989a0853315441be4039809a145401c405d8c5e194201cc1ff2c3a01741b5805700a601340468038836300641a34039807206540b585050c760b1c62a405d8d02576c02681ff2622110c02681ff2622079c04683f103fe0134533808d03ce4c444a283eb07a61f9c1ba829906aa0d24380861b0c5618bc0d886bb0a92196486782a3047e07840ca811f00ba042ca81823d0ac20ec428c832108b60e943d0879f0efe45cc17586d088b73c8c6b18c41190a533463d4321864227c422d958f1a61116e7918d0f168a314a190ca91154e53bc56541b1a622251402d859f0d021b14a058199262a56340d880c32aa106c636a82f503620c8422d47018ca2195435d81e10335009e8458eeb21f23dfc0139102809b01342a686f506d2457c2c2836a85b352ec935404d809a55fc02682d90a9e148a280d3b50e8a194216cc36b06d21612026c6ef009a19fcb0681a10b3e4c441d583f7077e468c0f795db07861bbc33f93f9047a1acc32c850d0563361408d404d86d6015c02983690562227c00c94ed06d6014c02b804d00b6008400e86ef03fe096c0d082d910ca361437f837f0e8a055c9fc823d068a0e7c4a183dd1d061da415583a30e0214046508d1326fa3422280c5e519dd0dae0f38019042906fe31686e926ae219c6238a6701fa124c280893d1f6a19c40df836a927b24f42bc839925d114064338a670926311c07e862d026e24f41cc8500999f4c8433c81c692070b041b68277182e3e4a41fc831105e1fa48b9890288ff11fc234883e8963107c2584ac381e248a413095f895632c44558837715852bbe9d3845e93672bbc0bc89b2999303149244cc383960724675498d8c9a263211cc2390272257c6914ca38c2e0e3231fcef5212a448c88880e70c7d3276018801d0429325e847848d2129322e005878e8fcf0fbc3f385b89233084448c4c1f8aae470c9b644d58d4e307a16fc2df09a9322625c967b01b531fe0fd86810b3e31a263ccdcf189931a616d8c5f8b72016c2814c5d925a155c6a64c5585ea1942628c3732a5d30de16d82bd1a0e3ffc9908257013e0e4c3438aa18b562a8260fc2df2c012f8e16286f72b8a4c8a5edd3a708c92cd66108a8d03962cd23f2c54f02661f94b2c4bc185be042c5e04bd585b63ffa5e9c2db072a3ffa5e0c22b29f52d1e02b821493430b6c4d047a98f52009226ac4d5168d094e129966495f7035406b864694cf1ba457d4a37a54a4a4a4a3d191006d07de0fb82031b1a28da2a8c0190aa11d962a4816f09bd15462a8800700461ee44a396170eca0bd41c3962a928f307c2a84937857e259a2d3c937130515462d385510f71169e3dc93730b4d1d9612b82be8b4f1ee42d396170c361d941ba878f128e299c30a8bc31aed169e3dc93230c361d941ba85a68ecb0b143b24b8f9eda171c7cc4b6fa25e171c84f4b2f84ae286a4b8d357137d24de12e85d092074c044b893868f7300643dc487185aa095c9908b2f05e200cc0bc47b98c2a21c43dc89371206178c2f494ef17c5240e9228cb3169a073c64e48718f7218545b787b9248a24dc3dc861519662d343078cb916ae32dc345860f19722dd49238fdf195e240c165882f0bae45cc65888ed1ffe21c465d49378c2a24dc5c785e90bc6001c5e98c5117812e3e49b87b90c2a2dbe2f1800729de2d5c65b49378c2a24dc3dc924506fa240c5b781cd196d2dbe7ef88310efe0d9c175840317a924de49b87b90c2a183c9228cb8926f2d5c3dc8615248a32dc4818fdf160620c45ea94288f731ee430a8b6f17b51ee65b7837d0c2a24dc2f185e918d21ee462a49378c2a2dbc1be8c51186e1a343568831100e31a42cc8b670b6a546c37a8c5507b63184ab0893696df18545b786150c1e207c5c785e31fbe16645b38b0318c220c440385b507b6114462a4c518dea4ddc31585a504625602627c4ed00ae4c0c09c4c3ba61a58ea616c25710a52fde0058a1297e301a46a04bef86ea0a8c3824be7a45e1e2a5f1c37d196e11646534bdb988a2cf663281cf16792f565a68127195d2f066cb8bc11a752f4e2f485e306fa1bd400c8bd30f724ddc6728ca718aa0a8c8724bd3803233fc6348cb71a7639cca334bc18c5a519a5cbcb97190d2efe04a844f1f412e96506800697472eb466e868d059a452c58c4b9796162e749b88ccc971f00645ab8c6897130ce44f24b738c322f4a5b7cc65152a072c59e4327990e2a740e58b4284e709cc1934b678c2e18545db4b4198ea46fc65f41e58b6207921ecc67f07b1267e061899e9677006496b474b86aa1d2a206c421081927be07789ee935b1a7c4d644df8a7e137a306c0c70c19088e0bd82228813068c2044b2f838e354c22f4b038d062c0a595d30129ba20da591c35112c52c6e5df861918cd2c3e5a4809518dd2c1e07d959895af2e245f1453f8116023c29f448b8916185caac49dd86e62772569c36923b514ee4b6853a95331a8473449718c3625c253dc59f0c16) (ReplayFast.packedGroup 6 0x149407c81df20be043c0bf8f66821f087c0d7852503be297482f80f902f605f47e2810f05aa23420efcc2f2126087c84a8483035e030c1a9908b06ae0b6c0da907f050a3d9c07980f51d8a420c566858307461d6458781de850b06bc07c817b06ae41fc042835321160a1410f9095036a13bc1778ec489df30bc849821f212a120c212803b0bd903e636b8f67185e424c10f9095090606bc21280dd0186160c0d480f9211613bc80587a7211a15743fa921f1c3e27ba3d3c4752a7e42c207cc21f212a06a461790930b061b5c7b380dd0fe6076c0ee83a3210603e4762879509fa1e9c84747f3843e42546179093084a28ec3ad46d7985e424c10f9095090606bc06180f52106160c0d4842b09de422c1d181dd0ea61fcc2ae44ef822a0c740ab442b985e424c10f90950b0603cc06e900b0f2a1d243ab924d09dd0bbe0c18fc500960bba10fc6d7145e087c84680f31ece010c617909308ea2a6c3d987c30e3610aa10fcc2f2126087c2408a2f89ea423a277cec5084a4a5210fc1af185e424c27784f509f2423c8058a2f043e3b149e1919503560d4c82f421f945e423c0d7842501ba03e484181a5043e09ec1a8907e945f28bc0d744efa11606bc21280dd034e13bc76280f9210609fc27a84f9211e402c10f8a2f82b227be7e28019021e2242277cc2f21260ede27a83b7211d10ee6178477212510ae0798f671d123f1406e80c3013210ac0bd817f0a4a08862ea905e835f30bc84980dd0442423c21d8f67035e423423a84b10faa48c454d41af93de06bc7158447009e13dc2778e2f0cfa16dc1fc49ef835e1b5e110908f1d8a30bc1db9092896b417cb269090885703740618e8901322ae4215443b985e424c0d78221211e03cc76283b789f209d4805422189ea06be0d78c2f2126160c84a41afa12a0884847843b1ece02040328c2f212610944f781af185e424c24187a71d8a03e4841827f04f6422c83f84b50fa61f0c38d83b721220ee423686d7157d0ede617909301ba03143008a2f1fe609841aa83b7013528be23a89e3078242323d3cc2f2126120c21280dd0f4e1f5423b84ae8f4f01bc2128c2f2126030c05f8e2b2462493452f879502be2c3c7e2810b0d4e13cc42e83b3126906be84c8065084a30bc84987a728121f543e88a2f0fe618840d74a2f884a48c46f047a7810230bc849842513dd10ee07a80f30489088684a87a7044242441e3843b1ece03d4517443ba12a1e9c1109091078e10ec76280f9145f420c140827b2132278c83f443b985e424c2418425096a1f549268a50876f05fc82f4221985e424c2418425145e1f543e9924d0f861c6c110908301ea03e47b38ec518ae297a110c425185e424c715827f050209ec845909920fe08847b3846d03ce0edc846805b14a23b1421d8b50876f0edc2938abf86aa417a21dc0c7017e0efc21d8037083646642e4958c844341fc2128e2b01e63b1455f8c730f2a3f141378220945f1094617909301ba12bc2368f6701ea28bc84147a7985e424c84a84830f4e3d9c07984b51d8a30bc849842501ba314c62bc4fd0f29314e02f87d50fa24934006800300e512d62128c2f2126037425a47a7985e424c84a8483084a037404084fd201601840d987a72a6a1f4429284af08da315a215cfc518a64242212c41d185e424c0638e2b084a425c218842b1d8a423407c80f3077e13d48418f67083613f427890950b0606a4805806118f609fc140827b2116426483f83511fed31ee61790930906020406e92a12a6a11b42928c578b1e424262ac183240e387a212cc2f2126423c212909698a705ec0bf905f021a40aa617c0fb01fa0912612c7110e3659825b6c1a9034a2db484a4bd189f21e525b6c4f920152d467448fc4961f3b143ca815f21e63f121d6ce170d890e0e1c183ac952305c412b8a9095a3006463a4acb8016210a558c1fd04221d8a1a5c6bd0ae60d2a445c88b15a22db40908c56954f131409392a8952320049e84a7b94f64c42545d0cf143a18224f4d6831bca365410289e8886b0e24160836d11b2585c24c89672b6e03dc21a4a4d84a209da1fdc17707f51f9e3f3957e93e31a0461f49e98c3230ba106cb2f1ffe0a8410649e58d261a3c67149ab8d86023400d808f26c64bca2f5c49f2742117c2dc8035004217aa4d0c9e9151524f606b86fd0981224627595e28e97185454a4701ad1a31fa376d31106d51b5634b86b685d31dfc3ee82e88da31dfca2c465786c60e2437683ae8cab0e2437682c527350ba61748665239918fe94f859f0dde535c98881ef0ca6124c8bf89eb134e05d452e45d1868a27922c4ce730e750fc61b191f886931d2c01342718b125772013c349011e0fc42b0946304e2163c232962d08be4c4406380d7093e016c53d8c550caa4bac0f3826b047e4cf401c86f70462253c314823d0baa57cc74284e5004e18fc53b8ab10b0643f2138d46307e209c432a93092742278c2dc805b0ba1142628495fa8ad7186463744d9842207f401b427184e214dc2b0834910aa518c047884b00f909c632b9463011e15ac35e86c304e2136232bd4630cee167ca9286570569176e5878bc68af32d4404a8bd08ad7518c2b585b889b314f426c807c8ad7016c4a7427187e219449d085b90a7214cc8af8271119e0f0404785b900b6256c1b0456187e2023c37a86590ca2)) (q (ReplayFast.packedGroup 6 0xffc27a858f29461d9412c87b6801300046fe800913922384289957e8013423c02a80011bfa07d41e0800d1f8a00ec20e8447088614447629093212e0ff401e80eb090207f403980090e1e04043d881ab020e402c27c816e80270f0401d80df083a10e42238443211e3b148498a5f0902004a06fc00d1f8a00ec00080df02ce13d427e9095201606cc57c91950e2a297c0798ec481bf037c04c909281bf037c0e98ec481bf03940d1908f090200347e28041078200ec03980138e1e1ec420280130356402c27c9095001a3f140c1858301bd06ae01d93c3232a06ac7f1905f0b9a42520e9c0011125068e253800101e60b5a0b3c167083a0f0424d919907fe38aca5185df0b4a12720b3c4f5083a0ffc1e0849b08c216942c78a5d10dd04160068fc51c3e1cd438d84711d1102668478493000238ac08280991d8a112492784c1212a074c7b38049014e1bf48254099820a423c0068fc500de039c0b2870f0e2a1ec43ac809902f6060c7b39043143e14e48469383192e422204cc03b0002059c8469097119242643268b6d0442420c4d882130131059e249803b00020f0422185cd098242542c0897482cb00346398fc4820b00347e2803b20be04140be81a302ce3b1401e80e704721d5c3aa924d241a01cc0b2821f270508e60b38ec501ce00347e2803d20be068c0be8493007600040ed858109821074039924d0471059e82f8493001a000422484c10b22059c7b3804910ea029211cc00d1f8a1d0c389422180760a5415090830426422a10fc52522fd084e07692d083a71604040848d00ca00347e2803b000206a40708183260a076c13c87571362487c0db8af92015059e0068fc50b0200ecb258166832708fc32c419188da0fdc02a8f6683135844952847e8137006409c40998372422a006c099001a143c04d410b89ea4252048c431212d00367158099001a3d9c00080510dfa029a006c09902f61604006908d03223b14048905f011604340c4909301be107416b83bf1462084c44840df81be00ec52f810b0e2a42543ac89748313024482f8189013238ac7f6409183223b14006908d012202642a68581007605840b3819b0eae0dc49268a5f083a1eba0c8c00d211a000407940b7a1320a04841400d801a039406f8191212500360bd80990b020004006900b0326291405b960b2126423c20e84810f4d064e0bd858100763b140c98748801b02640bd85810076000427c9095001a3b140d481db03271d5c926928f212d0036b05851b001906465228ec481f3297c06f927a8133425c07c81911ece08840bd8239211a087c20e803b0132423c1da8a451d8a297c415870f04c21ec483d90990c9a420c131803920fd02667b380e1008605ec20e803b087e3b1452f87110e3611e404c4191844203e411c908d043e38ac0c9965b0322061c13086c50c9e417c0d190970c92420c041909901da0a0465e840d03a508e607c8443043d042e077803b14be1c4438a871b0eb24cd40b384b4809703bc01d8a36801b042c025800c821f3b1401d922481f3424c10f841d004a00ec00080ef01f2423411c8ec5016e012c8478019076a5824087810b20be402c63b8a9a8473088401d80f9211a584438a875901de05ec9638f67030e417c0d181db0b060edc84a40f9847203e48054239843e10e4847844704ea3b12110c0250135087e012864a83bf0b345d491be835f535c0f786ef0e82129436a928a82972a6c02184750f51009628881af2126077c0d7909309d6423410f84db0076000456a960b1d8a00fcb08870f0e221ccc3d5802507c60f9c84780130b6201a427a8adf09fa42542ad814b2015087e000841f085a423c05b8ec483bf13ac239908c835f00ec00084eb035e144486b84c12b2a42545248a45270629045aa41d3a11e10fc76241af8002124c28884c082ff10a484b4107a11e4fac205909108ce2a2207cc0190216224207ac0e5118a026201dc00100763b1407a900b02b23f1405b80f300962914847908d21260ed420f8481003203bc84b810f20be041c0d78f6702fe11d43d390b101f210240ef85830e4614a484187d903a506be07a900b02b23f1401d8ec500960004079908d148a424c05b908f076a107c00c80ef021e417c0418481034a01840d741df8076077611f8ec4835f0004053823f21062b0c13788b2821f043409c813f02f6061c26d8f6701f311d432d40f580763b1400080f3211a13e484a80f508921104849908f01de107454d92310faa20f207ac001267103ce223823f2aed00ee037879509fa00ea04dc019027900ee0378bd1192e423c0af8fc50f2a042c0738019112242349c1803f0e6e4222006c019027d000605f80c3035e19d40008f6701e63b14006817b0076057c5878fc505a6014411c403b80023d9c0798ec5043e42546179093084a39bc94a400d80023d9c07a9083043e425461790930b06120c212800d165a1d6a006c0011ece10ac07a908301e6087c84a81a9185e424c2c181af01ba030c0ee81db0746422c18e8b0e8003087c84a8c2f2126160c241842501ba020421d84af0fa61f443eb871b0eb203e40ee8099000200ec0068ec5047e420c152809a81f3043c7e280f9018605ec0bf8220821f30bc849821f212a160c241842501ba01040c187a7211a043ca9f8098821f03e46179093018e11b49d7909081f3) (q (ReplayFast.packedGroup 6 0x6ae28787fa83231454abf805d000e1bd40bf837d0322441425f84b902ca143c16d868107861a9c33e85a10a025104ac881790a86059a0c8c6810dea1b0c2a58531047a06447ed41a387ae508209dc5150275064600c805d03a105fe02e817f28ce49fc25282950ada191c2ce82312a1d05fe02e880b0dea162c328865923c6129415e81910ade15b428789eb2afe4a2c3fd808902fd064637a858b0cb208f40d7417f86fa05fa0c6c3a32261062693995eb106105fe011890d11ba295c4e98bbf1415032e06580cd0c8d05d657695f514e901762cf86810032576c0bf82a300ba0dfc94f81c70c9a02ac2dc823f00b608f4287813d0a2a290c26b83b309ca222c00282fb1fb22d8c7ea405d82fe5a3402e85450aca05d413289ea80bb1bd4add84b900b905fe2cf86f512f606240bf95bb0b3e5a3434086910aca05d41a7868683131bd49bb87010032145c2cf968d0c164a7c12d817f05ea16e402d92d908a6060e1c3939a82ff1bd44aa416f81ae11820b3c3b127b105960f3810a8253021c243809882471b143378358821f1b04337835e82170b6412f4107803200a2082c1710a92506c36d866f0aee27643ba822881f34c440ff40f58246048461c40f380322a92077c59f038e07f4108969508ba00da075c4c5107d0396028810d030e04e206fc39505b60ada05bc6770b6e13b2053cbc31b6100d601a8021042901160538045040a3022058c81b06f902be6d28da7008a30245e98bd51b520dd4645861b1886029e6d186151ad9024628289a880e71524548404d93361542025c3772761011630c8d6c80830eec14f85fe80771a2c4f24013a2923e942379160801b1fe43114009894a1b74adb40018076000402581a90026424c02080ef0b063d9c026908d1bfa05ec0ed8757015e012c0d480132126160c01d80ef00823d9c026908d000201cc6fe817b03b61d5c90f8055014e01140448009212200347e283bf03220fe42a783230122387c805409182261362039c0732016024427e80af808a004c0208f67211e02bc9dc82d6815f002484883b92462004c42e90928123004c02590930b0603bc00490910faa461a039c00d1f8a012c00990930b0603bc0049091091212cc3ea921f1c3d0136022801300823d9c02590930b060024848803b03120132022c04b0026424c2c18009212200ec039908f008a42340c484411d8901ce20e8073008a4232039c00921220ee402580132126160c077848908d212bc3ea923110b9011620e801300823d9c02590930b0603bc0d4803b0002111c087875701ca076a009c073211a012c0049091001a3f140098f6708de3a2438e871b243e024406f908e802701cc009908f008a46349c1401380260024848800d1f8a012c24481a9010e00ec27e80df2016465403081030e56400407381dd21050116009804b035200248488045068e48c49f540a5a1ae02949a2933a8123004c0049091009612240d4808700ca0114941404da7723b12022c0e101ce3d9c8c68ec4802702c40068fc500e642340228009212200ec009900b009a3b1427e908f27060242026c0132016013484180af20fe0a1c3269098815f004c805804d210609e4039908d001242440068fc5011a193484c828d211606f4412908f231a3d9c23790971d122104464404d800209fc13d8281211641fc84c808d0179004e004909100e642340068fc50096387c0578ec5020a3d9c009823f210609ec83f826f009a4962009c00d1f8a040c0049091091200ec20e843f0026423a057d1950e2a0592039c0af201600347e28e1f243e1d5c075803b01e602c43a4858100e610740049091000204147b395a109820af424c80b681e7012c057900b001a3f140818009212212240d480870076480c80080e101e502be03984451d8a425c21484fd211d01ce07c905f0116041c0db80f500124244025800d1f8a00ec000805f007a039c039870f0f6202bc13c80db092a4fac8474107801a3f1401d900b088a3b1401e80e700e61c3c3998e1e81f3012c0049091001a3f14293873f01eb111476240f39ece420c15e95a081d700347e2817b0306287c7b340e582f637f204cd2fd0d3a1dca025c04b212a13d4847809901ca423204cd0950002012c27a908f01e605fc762404b80964252020c00d1f8a060c020404b89ea423c0049091001a3f1427c93eb01d6402a004c0090096042a004c0091ece00347e2818301320102025c1a900123d9c0068fc50306010424980e10076000421e84fd201631542c084c0801303d48498009211a00347e2804b09ea13e4847900b0902107c84480eba32e387a025c0f5212603bc004908d007642540d4858301d6076c0bd904b1d8a10b4025883c81d703ac3a940f5801242340068fc5007600047158099087a23342c783ff21ae0c649c4869104e600640c6939c81d7002484687b10e662a6c84784f501be4252072c421212d004e7f1873d0f764222004c00900263d9a048d68b00e5013e260854b07e90106849800d1f8a01040008091009e423c07280f32119039624080e4809f00347e280410076110427a84fd212a402c06f81030e6a1c6c39890b10252423426d804f261d039623a841f01e90246849800d1f8a010401d8ec5012211dc07c4091a126024476240df801a3f1401d84fd2d1e402a004c08f000237f402a80090872) (ReplayFast.packedGroup 6 0x1a9c1b384c92726216c2d685ab021a143c28895d326422f4c12b8bd51156171417b8037049a510217bc01d00b65144b2c8178821b1a9c9c985ab06ce132434195d32642043449a424d86ce132434195d32642095c54581770632016c126412f85ee04ba08ec339178101f61c386a10dd229047358163137e27ac0ed8653188e0e9c2dc807d0cf2054c08e832a874f058c0fd86810b6e31a21cbc5a12bbd0476004811c870f128c102854286e35674992425384a607fa1b2ce0f0d890d3e1eb93f281eb299407a8b4f024a2cda1a3c36306be21141ae43238c2a35da184c309193d0c7618e8a6114fa073c543431d872e22bc594430b94c63b0a17dc6e705670accb4042f38dde52ca0a6c3db27ad052e97b837c8027136c287801301c24524021814b11763cac211915909fa435c82e80fd02ba01c43878733029a0be470281b0829745248b2842d04823caa009d149002645940a5847522b234dc2c184f522cd004e8a4852309b603446c2801305e23cac01f82f30982435c23e915921120ed43d987ab10f60f92179d1490992037407e80f70e1a3e94276808102ba417489284f909fa43cc943916722b20c5489c848d211242dc918933e8027148c068801301f60bcc79540138be6361466491490992130486b9595136211f48ac916722c229243029089076a19c43d9850d0f86115422b80130a4e41f4a30814f2cb10bce02f80fd01ee43dc7028fa501020574892905d036213e427e831122ce456489c848d01310bc607d933885df1bdc34081dd2c190b665208e6b0736036a16bc00b0d610b4e1eb80d083fb0b5c308860f05a61dfc2f9800711ca2b9c43c8a6903fa0064036927316ea4914173882f15c22aac1659173123242a4574861d2a224c042a987f715c50b5e308860f0be6001c354858103fe0da457388792afe1f9c50b82d715c249cc171892915c50b5e4ee8933074e285a169c6890be6001ca1742b7922e1bc415e86590b2219fc54b40d191ce099400c806d01a253bc56e40d181a22b6c47380d9056e0cec988859f0dde22b45ab82c5068a478c2228960856f034456d88e701b2219456f887315760064a76806d15520c9430d863e854b183c06c4295973e46fa110c62b044103beb4680ee8297107c0a540e381c61a1a143c3730ee90a1637a853085071a043b1427b883a0c2a13cc53f0a7509d602e852284cb036412d8701040a302a12dc0d9040a2f2430c8ca683eb002c93940d98ed2268c06c8ced110a0b0468381f50cde19e40e390030c62236412ccc1701ee24f44d841f5839a10d47ff40d984b2268c03483a104b6357c1be81cd04ae099413a823926420bc406280d90c6207d4343825500a619dc33885ab11420fec08995d884eb0e8412c825b1abe0df449682751951099603483a106fa32a4496826504eb19e416a90031ce6316a132c25f0dfa0d9c11c83431ffd097e12b866f1d3a08e212dc259195224b400c858918b50966a7682db1abe226c549800b125a0d9c3c78acb0c362e2467682591aaa096c99d866b2006226a12dc367125a1e3c30d86890d5a20ec3d283a505460a0c616889a84b3154c62e914d1211093e21a962a84730d9c59742298422319430a8205190d088634b86ef27ee230210fd2f72afd084e56c8bbc84232ef430c8c6483eb0d9c1598a4c83bb1a0401c895114f5076e374841b17224c4a0e9ca130089070e1b682c1134a23620dbc545265d06be5c78fa4835739942118e5a83232a345e281251821062655187b9273905fe1b288a082eb185ca9e4167803201b654a874b153a18641028a7880bb01b40ba927f097615a402e859d271210e40b38673046217720b3c06d0a8a059a0bac06d0a8a04ec0b3c561038501f62dc85a100f90176036854500ba1bd42ca8567251504ee26583c282730bcc85a4041a9ce0102068c611159d02a61cc838e80db145c09d851500ba1bd403680a901a22a0409c93890b72105c2d085008273017403686f502fe02a49c780d1031200642ca854b0d8614541e991a3226a059c3088c6d027235d20b3c81f1b6a04e665682cb040a26ca068c05d00321bd405486510cb204e40bf938f00da16542a58aa3027a145409d80d12b5904e661385ea81a33fd47f884311d1902a634095db00da0174054818902ce07242aa8681027102a602e845b00da006409d80a90a1e04f45518e8c8153017428a801900da02a422d8c4b0d02057c0ae80d116ee072467981398b22502a068c4290a1e04f47f384fd1f6102a602e845b032204ec79080d1097e01b400c820501523e840ba815f02723fd20c8c05d00da059c068859103120724640855483132ebc5cc844f1709059e3208b1e80db0814036817f00ba059c127837c82cf5594036c0190a2a55fc03681398a1e04f2036c06d0322168c09c851500ba00640d581af2afe02ac00386ab10621dfc0b38188835f1a045fe41ab80da06442d1801900ba001c355872910621dfc6ef8c6a832304e47d581908313001c0c4800505d6176a0c8c59d2b864e2409c85150dea0fdc01782c52646478c31b8635097e032e0c180da80db14540d5813900ba04ec99191e3067201b40658afb1911059e607812518d504e628a957f0dea01740b2801902fe0df40c88057027a1c9c09c854b0056133c0869105215201b425c8166832301741be85150322))))) (q (q (q (ReplayFast.packedGroup 6 0x242c08689f103c10306060810d821a07dc0d7889d03ee04340d78a09003224e40d689ed03964dcc46d41e18c2e28e20d7c01903c206bc0438083041a14b495985530a261a64a5a89f2841b021c04087ed0f9e14642898993136a12ac23d861507a62784308931113cd06be0d7891f010e020c8dd83d70a32246a0d7c08701063ae43f587df237654840d741e1924e2204289851913b6266409289bd010e02040f041f7821a289c4fb83410a2608a40228887035b0494957410d821a06b400c86f30cfe07dc4a8885883ef0d8c379961f00da07dc4da86190c22185447989e701de27820fbc0830102049c857874f0fbe13840d7c51905a621da0d6c01906761bcc33f81ad12a206bc28c81cb010e020445488b5117204940f0c4ab07ae13843f0847a835f020c040822912a646cc46341ad86c61bcc0d6961f008906b61b186f30cfe587c0e58951117d06761078083010202140d6819d1eae3d947b48a230b7a3dba0d6c20f02a6020c04080851ec63dec51181ae833b02042df85c11f3618046384153810e020486a8f6a821b0434485812d8c322742086c9d10c22185452a80ef1471033e30a86170f72033c2a78683021a2fec1b481530aa64e945fc85570259054e3dc86170aa204345e580cf11de1a34356882f06d245cc5ee854f0d06500c096d0731809043606785510b6203863548024819f033c07080452a6e18546598d3722de17a441888070fba137433085b481c31854070810d019e0a6430b85b1025a2fc45f581cd02a504b607083db0e1219842f486b11062201c2da411d976e01cc63140e1819e18546998caf0bd24914070410d819e154430b899d05321ee42a8861517ba339438484c500e633e2070c01918c1033e30a8551019e0a643dc861701c2341467d8bdd0a2233dc8e580eb86e601cc67c855701d619e493340e18a2203842a880cf083a0a643dc8617023a04b40ce8cbb29de04320cec5510f7204b414c81531ae232bc2f183771086155c0398d6a82a70a643dc8551239620c441787e922e6054c65b8949129a01cc6589301269a20dc60d8621035a1c920a9c299191a186c12a91cb105e45cca01855b0aa620e44018c0106ee581c41d87a50f72075cab58281026a26f44dc9228826b0dcc2a485850ec904b66028bcb06ee47942a98557229a2fe208ec459053104361b98c6f01cb0b5410640e1819e0a646c4845919660ddc30b89c11386360c2f18fdf10861e3c41d84910c421e943bb83a4819f06fc14c40c592b60d7a03bc1152b39010e0e788a8804b007c009850f019d007e00f8077004a153c1b380e10a2213243f29659298e0474a0780d3018a010a070c135025a144c2648367004a1f942a78511002655fc00f89c7008603842d581c704ae4c8440083c706ba4a148b140e1803e01de28985112afe01da012c2bd01ca04d40c380b106ce09dc7e386f5004a215412b8028804b03940c38367251209dc9b980131f8e1444058826104ae1bbc0d886f506aa04cc096808b006e061cadf868306ae55143e3802501c2566cabb40e186fa06c40708153206a0bf4086415386fa27a42df81b1220204366528ab703aa334a070c063204e3dfc87d90db2206069404080e104fa49b2072d3730992153c009851106ce0394086811d0662067a08ec5130a2255fa086c51306fa1324b2c83ed091d039628984c92cb2087c07283c1078a071a072c4c92cb2153c28892a707f1033e09787b9071902c605880cf0a22004c476819d135903161e081c68163144c00980b1139e206c287812e81370314061863a812f18546e1407780260df42474043806e256cb3840138a22004a00fc6f71f8d004e04d820505b6043435384c90d061dac00f854f0d4e043416d8205023a0d9c00c881d03ee090434183c902a6043428982050136078400f86830a9e1a9c08682db040a04741b38019103a07dc9d38fc70c920f242649659046608f412082f904c2025c23e849713160c44009826f01ca092c44d805f20ca08d415586b5013201dc87386d321d9004e08e82410a260814353810d05b6007c11e86830a9e0d9c00c881d03ee0f2411a8097092e262c1888fc70c921324b2c823302f60be41308043002508d607380ed1dd1025e341801f0a9e1a9c08682db0a26081408e8367003220740fb93a7047a09041e4850f1f8e19244e784c92cb208cc0bd82f904c2130406e809f050e09dc009936106aa09c4021c89b05560ab41c0828d0d9212443c9879b0f2e1c6c3ce87790c4e4b8c0d790e70086025a0a9c4171135047600f820509921a0c35382db2322043404d876b27262054b2c85af070a0f2c289836702a604740f0c00b13d204c42f295ac82a74ce411a8a450186031c19483950c49047677b911322360cac885401f803e0434102850f0821007e04d9573040a0b6c08686a709921a0c9c9876b003e0d9c26484ed0d760e0a04dc20309920b6c34191510d4e08141b383f902a613b408e89352c0a026a08ec2050a1e0434096811d0821054e274854f0d76054c0f094ae82a70d9c26482db0d06454411586a723220c8411e93632cbe054c01b432189921a0c115836709aa0c821c1c33905720e0a198cba12cb1054e353815305be0d54198401380263e92125cee11da217e4125432b81ce1b4a086c2db02190bde3038b650c15093615e8852821b) (ReplayFast.packedGroup 6 0x83c0868003001e0e841be86a5000e021c04080850d02167411682db02162f6c86c8fa104de3fca085c59d2b864e243408003001e0e841be86a5000e01fc043808505b642a47178a530a1625640f390d881df021c04294370c22275200ac0150006003c1d080c180fa0df200ac0c1041e005441888110006003c1d0837d010e021451a859b072a355c2fd40c18006003c1d0956f06f9003e0078003009a03bc06080030216472c51f410b800603bc08589570d1a03040078ba50d59042e00180c103ea002c077800f025a28fa077c0ef001e000c8f19323040a042c003800b00b22d5c8bf91832b42083c47881528217003c8f182052646021c04080852cba3dec4678fa081df03bc4cd800e81df003c08786f70d0225440778081010a08148f181fb029e059408587991ef505960608003001e0b145ab8c472ae9053e99191e300060814340800700b2167c5ab88f109ae5684107819d02a5043e001800f0aa203bc06080d912ae1a3408780070bce2d5c107412d87164e5410740ef801e266c060800f00061544077916f12ad043e356800281df1bdc001807f0d02209c4a88d0d040a4c8c1978033020a03bc0034105810e02040428fa113c63dea060c00f01820412086c6111389041641880190efe266c001855112ae377c49740c18032266c10280c0805314cc01440c1818203be2cf82ef0d021bdc9cc80830102021405580ef28c6041417b85371eb104160778601264503be17780ab0b3e0dfc302820f11e24c440a991e3086e4b52060c6f7018205940018007010e021486c40c1a8c6256200ac003000e1ac2007c965001e1864474400f92ca08140824003802a03044368019122a000c00780ef0e9e1e049b894ed128103be00a80c110da006448a8081000604840418184802b043c0018015039e221a00ac1c90007000c00a88a30c3222e200ac00f0a26043c00c80030182005448a94e9115100560878015018203bc0868045039e25a2086d49313ee04344b740ef802a000c07788c2821f145c00740ef917e06b442c40498c2a272a00ac049018200544b280ef020b18544bb4049820a073c00a800301de0122082c015001e0d9c07781b71386185450a4051803208a2024c8cb0c2a22e200ac01506ce003c001804911aa28b42a281cf14410126308860f040a271200ac0c1130218444b2400f8182261c00188db03922272001c003001e242c1028a390c2a2742007c12d00070304899818b0f6a043c00c80150092000c3738015034201440d6800e8007000c00c87b50316043c08289530452221c0a785130089053e04180871d7250f4a984105802a062c3da8003021e02b4082890f0c322752087c9f7021b0754440410586ee020c04392b324e2581a056c8e30c322532028c8f30c3226d2024c8df0c32247a007c85f0c3221da001c67f05b6003c00a81ff015a180c0018355067a0dc2007c0870102043c00183690209000e0418087021a01440ca814f0cfe0b6c34d93a70f6a00540ff80ad04ba01fc01b80490b1e1bfc19e800f0006020c7599069047641b20a7c05102da0b7a028c7b500a20cf40418087010241ac7c2816b029d014600a81ff015a097416d869b0cfe01fc0418081274e180cac6803700a20cf47ad835506e102b600a87b500320cf416d836906be2b4c0438081010a42fc7b88a1d030e430c0428fcb01023dc40299243015a08a4289888703370494022418b802a23a430c8964821b0cf48354105831e28b2056c5832181005662880ad0cfe062c00a869526be52745778257020a0d4c51240158316043462880ad0cfe0204042819b03c200540fb8a251ef20d4c106846315de341c34d9570841b02b4040800506e60214249840f1eee067c19b85830a9e01144438125045107de1aa819483c302b4628818b03360414232846301ae2812082c07f1a0e095c39c8a25093e04120cdc08301020214405885504ae3d620c5c0ad010204340028087010a3dd447a835504ae3e3c0cd81f703c208340c58f9e841b021c04086c91f4612647ce85831386184451041f7815a020404388f5010a3dd41aa8f8f02d6314403f857f1f3e0b0c0f08f7d074625bc2ab89728337507c0c5c18b10ee184444b418b810e02040ac84f91e9d0436056810d031623d2087c33d1f09043662880ad06e604349af810f079e11941e69449081e062c0cd90e10a9e51aa0c5c18b1009043e03f82571aa62a84512410d80fe118c6838257144a04160b582c2815b0434056810e816b4c8412b82e306ba0e640bf40ad8d2a1b1c04f837304c202b405a807f0106021c042810505f623b4a4e906304da419c4ae839900d641c2087c10d06e6020c04386ef1f8e54bc0f08205021e27144e18965137a4acc2ab87ef109a183ca0189cb129a0b6c990410f8c22185451a8a1512ee4c8416d810e83c3275430a8205147d06be0e08180821b1bbc086410f8106255c4f0954313f904360c783730cfe1b12060c10d0a2e043408780c10c1e2952060c0c11216043430b810f80ba28e2060c0c111b6043437c8081010a0db458189ed04ae06bc5088685021e381c49c817711a2049c70541af93a2236c04180870102282475c87f10ea242bc49c88710b3e185451c40c1835e04340f08a552b0619ac06086f900fe0b044bd8257126d07860f0860f1471078602e810c835f)) (q (ReplayFast.packedGroup 6 0x45c921808d0cf9028e246855308fa12240838052811b382471682631c69021e13088cf04c259743e44053825613f48748053005600740808115022e044c83a84ff1cbe098433e875d219a098c7ca80f72b42028c05e913b02f644ac91d914f0e864934390405389fa43a4043808d09fa43a472f826109e613fc05690cd04c63e540448053128d02b627f84f324ae13f472f875d0236567473a90e102aa0d347f68d8520ea14640d8939b1c9a1aec7f394d10279023627e8e5f04c2143c288808d04c2043a046d0cd0eba0ac2043c4fd1cbe098427984ff010e43343ae811b2b3a577c061834d08860bfa043c0211cbe09841318f952b420e5c59d403d80fe015c008808d091a124427e911509fa43bc0568fef007a057c15790ab010e393483c40ad84c2596c7cd826321a600e4904408d89221234046823d2229023627e807f89121234248808d20aa4134a51848d09220234826848920aa015c21e84f108fa0f1c8cc807f1c4e40d400885530b4a0c7caeb80ad06ae2332056ce2701fa39d4812858f20120b8c8a68a5d02721dc47dc408d80ae02b4130847d0aa63734244864d011a407a042c12d010902b602b848d015a02cc326901c8167098408640ad80ae39c41e389fa81570f1c4f18b7080af0044244848d0906124402b904f20b2411c0558fb3078e023c71184fb09e24e84ac689348157120c2489059091a411c244904f1c4602ac9d08904815700f408f84830922416424690470912413c1e3905700de02e413085530cea02ac10e80ad07fe347c483841d0a2a14640ec804902f6002c00387b900b20d4c585939f25d2156407940ad8b76174c8078c7323f60412055ce4d2009015e27e8261091a120c24880b30172443c8aa90391cc2015cadf9077274213cc27f959d022a055c06a80ab015a144c38f8fe902fa057c87a8712815b443cadf811524ae22240d840ab8c0207ca02bce61061a4e84ace4011891a120c248801100ae416427e915480af004402b848d0922098427e80ab2cba3e6a055c491091a13f488a80ad1fde4a1c0c6823d21dd015e008848d092241342449055087a13c41e3847d23320ffc81a8057047a409202bc2612cba3d5404782632036015c1b5859d1479015e02b80ad1f710046244848d0906154c05d80ef02160984008901f119e02aa008c47d04c200446e6808d811a59747a7408d887a38841308263202a079c046875d018a016c09640c5a0a60a6c81f8085018a235a096c3bf23322642008c2610022043608688cf2025043613082632cba3d32008c43d078e1d148cc85d30ffa0f1c3a282610022522c467810d018a40641318f52821b3d2c1319010821703bc05d8489091a0434095810b09fa4372085c261119e042a095c4fd2219042e08584fd0f91042e04780f7017a13f4085410d81de02ec244848d021a13f4130875d2742098487490cd021f098cb2e8f9482170e8c085912a821b13f41d080770912123408690e9074644aa086c3a100ee12340858e352b3a38d418681150362046c28c85171b09042e1d1810a80ef0c4492b92bd00ed042e130810b2cba3e32085c26104c6233c86240ef81761224246848308fa154c07784fd221e40e473090eb09e613fc9d0867d022a495c1d1912c81df0e84817904f208e03bc2e485cf20ae40842788415018a41047118261119e127457589c914ba4eba082c895119e405a062c721085e0312077d0571c4640841308d1f07fe410420e851909f613c439081b10e2e002c40685f10b62233c59d805315d502ee1d08489091a120c05980bb08fa1934077902f209e411c0858d1f07fe08dc820841d0a32403c01f81b1020a01d417c931c82170f1c04789eb0c5605ba082c1e3202e180444140ef8c9a1234241823d09fa443a062c80f0b7618ac00385ee815b309463940aba042407c80e843d16e1021e18a95be810b1bb47f94083a24217048884081892e248a03fc489091a41541ff904c80932bb40958aed0c320814546404380ba0da40b881ff09a6167cae18039018900562ac861f200d003eabf8b488007000c00a883105ae010c024804300ba254c00781d510d101264ab86151299010e00a883122de000a00ac019010a005402488df0086017430b892e8087237c00780030d5201fc108861700861f9c497401580921fa43bf8083010e021400a82eb05ce047c33283190102186429789bc8103020c04380ee802b021402483d305ca1dfc00a807f03d6016c17582e71bbe047c165810d02160fb405680810156153c1b48e810332169c1aa82f68103000c00583ef07da1a0c00a8087010204147d08f8b063e428c0ce83170cb90436001877f05ce198c6ef88070c2e16d400588e2821723fc30c89c481df14bc47b40858092003c001820507420382024c049136a021c04187e91d72020400c877f0e9a247c4de90af05d621f445c40498c2a0124042808701061fa475c877f0e9a020430c88f70032237c85782eb10fa228a042c0850032081449740858092021c04187e91d721d3400a800f07420204857820513fa01cc465404993c2186410288f2802b0054024860f002b000c00783a106fa0214041801514b607d441882db0fd228d4340800700fe021c02e8a212566073c50188d502e221ac499960d20de0c4c55840858006001c042881310661ac2042c01501de) (q (ReplayFast.packedGroup 6 0x64047811b05ae20c43bf812902fe02d4a2c881e816b183c05a417f82ea04a405a808f0032183c40f8bc314e504a605a808f02ea3a5432a8129031a073c02240b5811e001c0ba801903b202d45c5817f18e902d60ec801902ea02d45a18bc314e102d6094817503b22dd405a408f953205d40c3812900321ee40478229008a2dd45ce408f830e05d43dc808f044a1a7c374862d0dbe1f34328408f8d3e023c340859d037e18f41248643253e42041e3825d04161a8a0dfc08f00fa046a0bfc6550252074c5ba816b839e063205ac65500322c32047c97100324bec31989bf138e2024ac2408986d2022468382bb040605ac667808f016905ae04482031a0e0aec045816a81130da4044809f014202d40b5c16d02d605fa0bac175037e046a0baca990032076c03e94e529fe2f0c0ba875e83b700640948373103a1aa41cd80d50201076632a80b2833b006458d4129852222f408dc65506f903fe2a6917a818b377c5a9408580b21aaa020c03914f500ce00c805d040a021403d92b910ca53b401985190ae603fc08d8129018a06740204129825207544dd412999661844668411b810a081403d8865181d03fe042805d29da4ae4102807b10ca03fc0628985156903fe55e86111591021609480ff023600cc28c8571010904a628c80d7010a046e01986ef0daa13d440c40ff80661bbc02e88f8810b00cc44f81ef0dde017426082012b8d020e0ec88a6806700cc377889880671bbc32c803308920bc203bd0ff2062020c07f405b9fa63f3c7eb81291fa900ce019820b0dde196421e81fb0ca61264102805d0d023324acc80bf00b601dc3b080852712076cacd4085887a144c987407789321d74042405b919e2dc2020c33f103d00ce28c86ef0ac600cc2dc85a1262219dc37794ed0ac60104359850d2b7e0ad402e85130ca619641a28205003212646648d852cba191c87981ff00b601dc08d81f51696067459c41f58ede330a08dc05d040a0754062821314de32cc2bc800480ef06340ea804480b703443b78bb1106900ce3778659088607ec02e804100b65a342cf83ab0d661a044c8803307b2361408d916280b701041a2805a80831bbc020824480b71bbc32c844329da194c24c820500ba1a04664864712c2016c2db8695283e01ec3b6807722c507ce2c9862883d7212c13c41bb810206ec49041e38dd2194c370830f0dbd07862cf969504ae1d8450389a683b327345b741bd84d600e20dbc3690b4d06365ef899d040a3422062c865181e219434a96871c1a06dc4d08019103e049414a818d018906de00c81b70452075403641b790ca1a54b438e0d031a0b3436382e70f0a1f8c47281d526d64fcc6bc83d700fd06b62be888f2cd90676166812526fa3e44a834199ad0e1ba406d838f0ca60a4c370419583760d820c6c6e90d3e13449ad8a9f26b20d4ca3e817704160a0a03dc6e900f606342a3834b2c3d06360c3865500ba01f41be851314823834288818d017e008c4d78a0b14ae28a44e984c1089e12ac8ae418d8caa01ec4df807d0dd20cccafb8513031a0b1c32c80fb032706c44b0418d94821ba4250857b01b606f448386de80f71a540c386550d4201ea0c5c05d047e2c1c0c94187ac32518c31686e92c5d06161028c11013318646ba4003800602620bec0030ffd0526001814882e7000c133416f800654d20b2c0032ca1005e001801682bf000ca934153800640020a7c003254104e600193a8825b000c901412b80061cba08bc0030e55044e0019234821f000c396410d800648a2085ce850091041e00c8b68820b143c00c8b690016006430b810703ea20c40829429024a222c4ca8c3717d9041e2d880691a9604941234105964a183c30b942917e604941b384031a8d0406009852281f3328c18e40f38dce1a5433f8308810f21940438c1881df101c9cb40c18182072c0e48d1081832b040e78afe810f0bcc36380ef0182021a077c58b0cfe234c32683670509030636392b90079021e01e860f10ca031203fc03d010e01fc06088651806370a060c03d010e01fc03480c115e5035637482d91cd60b1c31d40c18d2a4e2c29080c50c1e344c6db809183aa2c0203fc07f1aa221946a786111a6901fe4b5809100fe219a048c0c10122146470840c59b7634540ea8b0481834d5c4304091817625ac3748a170122030c1cc817281771ba41594087810e478c0439323010e193432b40b98032555a046cc070c2e367a043c087011a02ce03e80a2811b0234051c1bf06f9023654c92fa810f021c046836723b609440b182db072a1ba4b0d8a190c725734048408d91da0df2043c06911da030203fd3af2621015e129898280a7081407c403d80a6374401e8d1900323214a77899b199500f6584803d1612015c0e48b9a80af014c02b8a0f00fe1f9c6e2407f80ae185c60e83730805015e0298dd100322c246428bc31b41014e58486992716145c68c803d83aa36f200ec12505d10046008805700fe00f43268489091a11f4130805309fa233c00e965d01190076246847d0912014c27e8087003a0c3405185fd2b390076246847d0912014c27e808704c2233c05185fd09fe007492b8157018613cc056867d01661af417680b903624be428b9598817356fc1a340b3818619240568fed075e06c428c95e6815b1ae436083af25790076130801d022a) (ReplayFast.packedGroup 6 0xe600c8c9480434dc458c401185f200841be8011006a085c73982f90f7200e45d381c9162500e62d2958080230be41be87b90042006401c82a31686323c9bb86f5002100e6ab591190f4500ae3ce87f9025604e4031830080430be4010868d0056012cab5861b0f4620cc93985e728ce013a015c01906ee0be43dc8b3f009e179c3c788430c42187c0d480ed248a319c49580a480431ee4015802100322d0c01a85bf064900d61bb8c9903e24992015c7b90d1a1ab4418877f0056073c0628019168500ae34686ad10621dfc6ef8050804353bc008c1cf00a1002600c8c3c800f03b40d4810c8007041400382410005001e001802b1c62001c2248441088e390471f8e3d01e22a6c91887d508e612c2003cffd0d0219fc34180d10976013c72283f51c7a09ec1e8862b000d000e0048011000600ac35f86b92d2249fcb3f8497006a194a004c66f00121b041ad40098072000c0048539002200fc25d86ff2a3e21540108857248500fe00480030a720044015851510aa07e4405403980561b0401f803904ed00fe00180090a721134008841d0aa619fc34186850a2a2154363808f00fe00fc60881910a5100fe34180110a2a002422680030aa6058429c841d10aa1b1c03f867f011e01243408685013246ec2948125151e324a004c0090073022c008800300561ae432c8653097a0a6c040400980061b04337803f0cd619a401c85dd0c1604140048358807300e402f801101a212f401f866b0cd21ae433681ad0c8a082401682070a0900e602f801101a212ec25e8003092e154c01586bf0d72194c14f8035030202b401c405f8022034425d84bd0006125c35f822700be0604001866f0d82573202fc0110cde1b04ae980d4806b1b7415081ae802300d400186830cfe00fc6fd804f00be37e420f80111bfd017e341868107e900d601a803f89ea000a01ac04f0006154c340867f0d060fd40508035085a108c1e88e610b16508c56b4035809e1a0434183f5000619fc06980118b16148a001c0110d061a041fa80d1002200d403280030d061a0433f804f07a2023c2178423007e00ac35c80e700be194c732861b09fa38940ae80710e2e1dec97e8f2304e62c6202fc02b1c75000e33f86830a4601bc0018491091239740558e54800701bc27e8e1d02ba12e425f802b1c66013c02f86bf0d0219fc33680751cba396c01180031c920a8406d81b90a7a38a44668e550a4e01242f48b0080eb00ac35c8b3280df01bc027403580220194733804f0d021a0c21780d880230194068802b0d7212f421e84430ca6004471c8e591cce1c8438b877b10a200ac71c80bd25fa393a008c02b0d72194c221843d097a10744288145017a00447198e35007e0ed424684050f761c6407380748023017c0748011091a041c72d8e51211206d413f8034820f12340838e492112475c3904107891a03a40da827f02e50046074805f1ca639947258721036a09fc9268cbd0022044a082c02b0d72194a05ed67d017903661fa8e5880cb019406884a700561a0433f868310a2100424a843d009e036425f83f51bf237d414e8105257a59f44b380ac820b002c16b87c10865036621e8ffc80cb38040158df301a21ae433f868309fa37ec032848d01b2148c20e84bd0886194c7018df90046422405e87bb1bee09fc0da80ed0255036634086830976013c1fa80a11c05034e7298e57084e37e2068c02b2d21029630c810c80df01bc0d580a1814216346fd40a1884210a46fc40398cde1b04ae68e42806b1eec095402b858a00e434086690cfe00ac15e8035046e1ff4088403580720af433586810d061a14118823f006a543cac09519009e19342d4402b8056055401c86bf0cd619bc35c867f0d0608aca62967703825604291864d0b2900ae01c86bf0d821ae43418685045610644f5801b0056008cb42956702820eb201cc23f046219fc01c89e900920af4050823d0d7e1a0436086b90d061a146fa8001193a17049988e3f02b60d9201cc2310cfe0b14340866b0cde1b043418685011e028401c800b000e19340d886071c8e00040de85bf14b21ee40b48b1280731a0c163867f057a1afc34086c10d721a1470d80a10046002c00381b105ea32749988365031200e44318122814308f472240698aae0412027c0d3009e1744068404f81a200cc06c8107014a01a402780d301a200cc39d80d90c36183c655832519e101a6034804f1ad2028415240a5a9da0342027c0d100661bbc06980690032174417982bd0e7653b4101862f0c62034433f915b06ce095c6838a1b135603dc0528259009e25fa082c4c52695034e06880330ed1028601980d080d303440198068813f027c0508bd505b60ec49908d5302da034a068c10501a2302a082c105040a0362082c87b01a306fc06c806902fe03442a8812904be1da2068c17f037e036408281d901a2036430a8b6b1a6e073c67241d982fe06fc02680d8820b05fc0df810505ae20bc8b980d90ed218545f88d37009a2f540e6807306ea34ec60d8d3483a70dcc4e38c36820b0364068c10501a106fe2d881bf05f209920dfc1bf003216c412d817f040a2cc20dfc17f003216c412d94ef05b9061e1b386f505b6073412b8bd513d2516ca4d83750d1e258ca6f86cc82ff23ec1028aad17e904a606c811b819e576c3dc40b5811e36bc43294b6811f)))) (q (q (ReplayFast.packedGroup 6 0x2342a88655012e029666e8b190aea36c204bc551012e24ea051c0032425025e34485510caa0284418877f015620e4401882f22e61fa4051803528ea32fc4ef83bd012e029402240aba73a2d145a040a3800619542a880a110621aa400e8cbf0dee0ef44a88188811b3eac0018551011a01d405180ab2a9a0c6a055c04f2ae6154403a808d006a028c32a80a110621dfc0559373172d02ae166868d0caa1544050882f0f120c1c41c880322e620c43f480a526e62e8a052c5572c0e4c0441b8e1306f60de460084ad02ca045c3e592150e264acc29585f5098e1152051c6550aa202845f483bd006a154466694830aae0d8c33282cb102d02362a880750caa02348ce8be8811b55cc2a38087023e02341b7893e8143472c4804097800630fa046c4cb0a8e30ec627408780ea013c043808d0caa154404b8551239620c43bf80a116ea377c6668cb5197e12ac2eb883700690286a778b52812f53bc66e408d80ea19542a8808d19ba1a3435788310fba36440278b19069e007c6d8408d800601d404385510d121bdc4a880350d5e20bc8b98081161651d400f8044810f000cac1800306da01d42a88655009e2c0c48e8035010e1a240468b8b29b22dfa046cb0300ea15445ba94ef197d021e5d68db10346364203ad5730aa22c6c16286f72ae619542a88c95009e02345ab8c8f23be20c441787dd22e601d40438229165600d42eb8c7518ce024e1eb939d09c10236ab98551297d021e001836d0dee284401a85511606319c9208c748103000c1b786f705822cac9e9803480eb000c1b786f7148e4f4c63a80352482319a01ec035006300f4b46832f000601d434f86bb0b3e570cb46803114a6046485c4075a62200f41f5859f00ea181c0f3968d128a5a342cf95c30d7a1aec98886f703d605dc4ad95cd1856293a03ac03d0d76167cae193112d1a02040fd832f0dee01d40f54081a62200f41f586bd0b3e570c013876103ce17da037c509028500f60fd8003027600f435e86bb0b3e570c988896d09be07b43b0854106aa071c1ab84f7297100f62cf86bb007a4c44ae1803103d500f698891a3027601bc37b8075004e00f203acc2b24f101be37493112346167c30383490c0900f635d859f0a82046427b8506806b00d40198075007a344c01e80751582006403a803d189200d4037804f0a2605340c64075a7ea00d2037c519006900f6037803d006a00640198c7c80e3095c6ee8a1b081e0a8409b406f807a02e2032c0030df900f6037861700e2160401e803500ca144c049406580ca0202038c07100ea00d428e808d006901c60388065007a024c6624081810200d203ac61700df00f401a806f00e201d400f8093010e53b4662408783aa025a03ac07500e3145c01a403d800600d401e86e7010e025c03780a100e2305407f81d51b6d028613080710915025e04b8a850c322b8a04bc06f006a025c2a78804812f00d4037955b012e024c0328aae812f00d401e8087040a2c02049c2cd06ee024c0ea8af1245e1e2c3d08847241646941d2940304fa15640a9894b020650d2049c37713ea011457f9531024a1df43bf81df22e61e84a379403074a0a2c0d48491012303b40b7408d806636da03aca8503aa304a038c03300690196a768035800601bc01a803d00e205d42a7836920e500d6001806f00e201d4032837d006a0984020808d2bb636dc037807100ea01941be803504c2010404680911a2500d6046807100ea01941be8093012e028468989f9198e0ddc01a81cd1b7e086c0be91e481430814049409781260234038807500ca0df4363820500de0dcc0728c7c81270234038807500ca0df4037804118290236001806500e216c403780cf0dfa122a032c08d0c2602343078064811b000c04b806f2c1a01bc049809700e2010404680a10c2e006463e8bc31601028603780412ab23052049c06f012e0da4049806f0fce122a04bc019040a025ca7981d300dd025e0378373138e30dc6e0408b8dee077203ac07500de0dbc038808b26de27fc04980ce8117022c12780750915022e0388d490aa201d45ab8dc1296201d6037820505dd01c66bf8075012d01be045806f009201c40198b0080e3185c037808b00e20adc024409987b6013a045c099011602840518b751b3e18546b540a38006028c30b80710a9601bc54b8a84814701c402e806f160102060198cc680df026404081c900e201bc02e8d128103000c03880990102152c037861703922a5c5f040a18032022c05c8c7c8103026400c806f0102072462440818132020403780a10392345a050c0990032088c0388581052e514a04cc08b172a18545bd408b80ba01c2040c51700e301c40408b9303aa29b2040c06f018101fe076810c80e301bc0608b5c80df266c038806f00fe19543dc803d198e2e5434482cd22962c0203fc07127ea370c9fa8c0280e301c49fa8075840a1212038c06f040a53bc5e7406f80324fd464187b918fa00641028bbb0c32318a032c61117f208146bd405f899a2dfa028c6a9004a03e2025c0030032023c374804b15320e5450c82db2c361a8438588a500a20cb49ff80b10eba037a028c0030a8e456c6dc404b80421ee40478cb501622dca010c02105f21ee400c8c4d059a2d84346914b158900fe00c8c4c8043004417c80a280230be43dc8011175a45bc418877f0042) (q (ReplayFast.packedGroup 6 0xae437b803911b2208425b836d0dee4d5464d403993360002008c1710069002e0328005800a53bc00440058072002c0218011007201641e980050f0a1e1c3f1883b0e050016008803900b20f4c047800b0012006400282e70cca176201cc03f00a60b5c418877f001200e400c82eb03fe0742029c03f002207ec16b88310efe00242cf968d04160b9c1658084807f00fc021cbcd0c3232ba01fc0430022023c0298bd90c263384045803e80a700e40048011008649cc418877f0fba0b9c33284dd07a6014a021c00916ea2c9c30c8b4c80730174008c7bd00220024092894280232d14004c019002a00e458d8015007200640088c4d0086266c0048451064d004600c80150072010c04783a1002230f4633806f009e546c586406f85ae20c43ee80430032005401c809315a100e6102801918d61c04000801900ba08a402181fb1466167c105968d00724c4419783eb07a62b1c8e58075106200d43ee882909c2137451e811f0cca05dcafd806f028a03d41ba934e807300640478015007208142b58bc6808700c40478019008601cc102808b18d501ce00c83f1067208a400a80390142319c417917301022442021c019011e00540468039239620bc8b9809f297e005400c8c4d126201cc61b8035008630f204fc019002a2c6a046c20503fe0814046405f8c5a1a840f1404d90660dcc00a8557253a499c00f8dad089e35ba01fc08d06f9005600a805f007e004c3dc403f802a007c02f401580be00fc00c804d002a183c0578615013e35ca057c08f0645013600a808f0c2a00c4057804d18dd02be3078015009a207c04fc6f500be0d9c16d8bd506ea0e4c1c88c8b12c6537a026c2d7106218543688bc314d1005616b88310c1e01343bf808f00be02bc30a80151a0a311467d8d0128b203ac5ac401580160b5c41880af0c2a023c307877f00be00544eb8c6f1b3651641738b870cbe027c5ea8bef1a0d005602680af01821a2400582d7106202bc30a860f00be1dfc59e945905ce4fa45c188b716fa0b4416783df07aa2f540e681d706ea2e043828c8b002a0a040e280168183017c1b982d70c2a183c13082db018208a440f89290239030616d805f06e60b5c41886150efe2f0c17394290cca047c7408035102e155c57240af8d520134307805f031a02bc30a800b011e26dc6bb8d7317aa0dd40e7943f16f2035401a4079806a24cc09f8e8080bf013402f85b107d201e40ea894280bf00c400c87b905ae20c43bf85b116ce0bac30a89430242017a046d68d0081010e64a822906ee510a020c043008101be4ad85f7011a05dc361806e81470f5c027409583ee09da03bc0a3009202545d580770396375a03bc019192601dc04ac0951a52030405588fc818323f40628dd70032324c0248035012a34a46f6801f1b5e030425388d8812b033c47e80db012a03442a58dae81a304c40628ded01a6095c0708bab01be00d406881cd108e52642cb8187154e336a070c03101b5031602480c51756038407240c5818a123a070ca0d103630c2051c0a301be34a41b188fd091e1bdc1608257233d037e07083a1066a028e47e80a31a52019406d40a38a92028a052c6f7014901de58b8bab01be152c03b80e5839234a206fc0df01c3151404a88fc81bf2c5c01a8daf175604845cf82ea81b30b6c06a9321013e00d40b08d0701b2476206dcdd703aa2c5a06cc7a10f3e1fa48b98b5a81ab05c42a4825700e6222415f860d12cd028e1b780a281a70dd41bb8bd519b503461b3877f080651646d740a586ce0292067c019192503160448c288183049460f400380060c0a05ec003120902e6001893c8163000c8c840ad8006317a055c0032b05029600193d2812f000ca0d409580062a5a046c00314a50216001850280ef000cb1e405b8006178201ec0032c1900c600195da804f000c8ad4021800619f2007c0211565001632f86890d1a0b9c620400180121aa413a8009040a0024002837d0d52003c8c4807b2d1a4c44025859f09ae07ec0cb95f7041655fc00c805d009e06c400084e500c608fc0c59339261200f401880c3018e55f43e281f3129e117c2ea805b00ee009c11494ef1769009e2ab8a76801f5a34025807b00ba3614664839f004e4a7c324864d0316064a002c3f1001201ec354957f00320014046808500da072c0074085a9de2c82002c07b23c61e641d0805d04522d7c0468b1119aa362461181210d1a377c04a8787000a20ec2758084811b0b1437b83a9273501d6a2284a9089a1f6c94f917318b1012e00181fb0416167c1bf94630d450026001811b001100fe00187b90dfa033a004c075001200fc6508021003e21fa01fc03f00ea002437481a1009500fe04685cb012e01d400c8377014a02ac16680a1077a4d4c417883b02b21e2401f40ab98f208a2052c003012e01d4aed8020812f23ac046c07501c2002201fc3bd059a1a3418387a5191a0ddc8f2934f2ad6124414081a901da2ffc0894009811e01d4043803900ea021c0b38075010e002403a8087033a01d4043803f000601d4010804f010e023c050882f22e620c43ee837d28de500c30d81d50aa6095409a803515a212a437e8ad6810f023c04380a110621dfc0468ddf1565023604780a1105e1e24418877f011a06343758cbe811b023c050801d1061021e04780a480eb013cab98075010e) (ReplayFast.packedGroup 6 0x2402681ff0082023a012c0410079002e2c3898e80130814000860f00120224039400980ca08140008093001200441b4802480130da40058009004b095c007835c8017058401282050002002c02c80930aae003c0e684c30e722f54050844d0c3600eca3292b2804b081401f401b8032006a00ac513002a0fcc011c08f01a2009200ac443002a010c0008023002a012c05b40438b62503c986896d06fe024a00fc1b109d602ba00ac003002a144c00f803f819e000200fc003040a010c30c8050802b144c038801f002a0fbc03b8058802b007c2898071002a0164102861900a5007e2898071003e005410280152afe00fc30c809e807f0054abf80550396012200fc51307de023c00f8513007e0344037403f8a260fbc03b401f88860e842898071002a55fc0568513002a081403a801f1772186401f407586ee0be41d086c70a2602840389183088600546648d85073e07ec11780830932193426080fb03620912038c4bb0a3a017400ac0a1002a0002035c41d07c1013e219804e806b14f401a406988ba00d2033c5490069017e2688034807300cc058402f816a36c2016c003251500a606180b88037006c01c861900e9006e03a800b8c2a0814000400380161ba400194b280171a7c00186e90cb208fc37480030cb20b1c00d800b05c60b840348a6703fe00a48e7802d015e019c0cc8081010900b600c8b4700f642d2014c6e90006541200dc6e900061964aae8a67071225e4a5a82c91d1606ea005c02d0006299c014828f00f21ba4b4386590016006c01780850b5e1adc01080bd0486112c27183fc80170b1c4f5800b07320652016c00314ce00a41478c912aba01a40ff86e90cb20b1c040800b018a06ec1b0402980061ba432c802d2aba0b1c2bd800b8dd21b7c05486e2800701e403486e90006002c01486a100fa058c1ca82db00be530c3a381ff114a2a7c052402980061a7caae80790775002e05d8087000601e4034869f03c620b4282823311e2473c0804003905a0ccc03486e9003201c428280c10116098410280970052032cacc80dd01ee03ec001800b00f21ba434a86b7283e13d403580d501a614d4052406ba83e13d402786c714fe0aac27c806b061602ac14491ff017d01ae0d3806a8007025c37480692b3203dc28f83670ca603ec10280790db2003c1aa83510d6e03cc06980d503420254001809a81ab527ca0c40d3809e05ec06983f50ede000c8c740d389d2139c3b740cb8dd22494326898d001e1b92060cc4710ce03f44d8408b8116007a052c1790df60464052407180e2021e00c820506ce271a042c0010c2e0132040c0690066021404081cf010d01c69ab801b005a006410a803300e100a6014951e817f408c80e901f090e1e42055cee91dc6108477240a5a362008204dc0192661022e01992fa80f31ba431986530136022c489807901de27ac11b84128137022c01980191011022e4df93570182022a03cc9bf019a01a405f84c10c6650ca038c0730c260132034c51700ba000445e8092801f01a404d800e80d301a442b800880d3006405280ab06ea0024034968d03c101a604d95d701420d9c00089c70b3218540378059008601e434780ad01aa00d403485570596036403840c587321a7c0cc40ab857a02ac01883670dea0d0c8cf8b230cb102ae15e805d018a267a04dc36d013602ac9aa82c10dee2364b0b919f097212fc14d80ca81a30db4201809a819f1854021409b814a026a062c2570015026e04d86f70385026e04d80a5818a095c039409b85821bdc0c1809b018a01cc9aa82f501c6240c7c986090b56029425b845e81374d5416086f701350316102860f00010306308807380e602de102801e80e701dc03940b38c2e000203bc6150003000403b40b180020612057c001021501260008048815b000470a40a7800204ba050c00113d1027e0008b34812700040f2408f800223f2046c0011545022e00089d2810f000446e4085800228a2040c001131101e60008d7480eb0004636407380023662037c0011a0501660008d8680ab00045c2405380023082028c00118690136000890c808700046ce403f80022f5a01cc001178900160008005003f0004a3440158bca013a005c001091d00260008005840a123a000c0010a1e0012000c0010012002c0288004800300540048005000202cc16b88310efe00e401f85b926220c6433c80b7006a1b0c2af801f05ce280433295a8807f000416b88310efe00142db803f05ce0b2c9c9403f800a16dc00095f703f6082c00f968d12be02b201cc00105ae20c43bf80050032047c175801f25ee1ebc988401f802a28ca000c009000a052c000401580120014354800f840a0092005c015001e002c54c8000802b0014264800f0012263c002800b00020da42a786a727fe02c42d5897d026613b402a819e801f002c354957f000a007c97d400b8a220012004c0051336144400040058012081400240098012005401c800b15ea00fc0078bf714e100fe0048039002a021c00a800b011e2c644468005186e2c540fe80651615002e0048bc3007e002c01c8015031a07245c5403f8072002400c8015008600fc9ce8b45008a06340e78b8a808700240478015014d00fe0028373003200e440e8015001200fc61b8086807f0014101803906fa472c00c948905b6013403c4039800a))) (q (ReplayFast.packedGroup 5 0x500ca378377028e12441458091074900e60098038806b00845c64023814646da003c0070c36007c00d8073000a23aa003c0190046001c019c005009a185402e4023800e006400bc06d004a07541144007802e008c0318033000d008e1668035002f00cc00b82cd0c3600b4009806f01320b9403980232a0d00ce30b8017800a005c019861900ad005e01f80170f02377a00bc68f0c42187c01980630b8608645f3920b0b8e16fc1bb82cd0f4621241d2940303520a9c0af8149232a1eb430c826905ce1e0c3be87bf0e0e04240968e1f104607540a7816f009e1314263806b008e005a01fc2cd006b2f9c8d240338c3600cc0028073008100ce00380610551001e1bb861f0c421a3c003920b006648bc3d04033874a069403f400783e21e3442787a30d9e001c1d24027846600d2011c043024a00fa00fc0350046185430b8bcb006a008c3078615197200d4039863100120af401180190b621b1c1b3801f004e271c101867b0cea19e44ad805b00a60f1c619402780660d9c12b80271a0e0d740c78c1680cf019c03a40018442000203cc2b70001007e00f823880ef007c1c64075900a0002039c73b000101c600f8d2680df007c0c64069803e340202ec01f1889016600f8cfe80af007c67e4055803e346a029c01f073d014600f8ac4809b007c626404b803e3492024c01f1941010e00f8bb28083007c5f2403f803e29f201ec01f1a5500ee0108b8a807300845354037836e015a01ad401000100ce3778000805b1464000400f802600040198dd9008a026400c822929da33541668b11008a08a40079506804b145c00040218002008428b804480470cf4000402182d6007e9fa8000803753b400040118aa6155c0338010802b0264a83400f833608a2005c5b3242d00261798000800b00cc000c005040a0004049800f00120d9c12b800b01860932005c7390c5e3b5c17a82c31a0e095c6ee82e306ce0d7426180c3013a3f84034895a800b002c0024011802200d2002c01b00260b94002808f0b3e00e42dc83d3011a485a009c0130a26008a009c0250a1e144400984c92bee00549c485b9262213b401686790ce21aec36180cd018e035c2809599003e262cadf905a803f477449040158a22144c012850f0092007c010801505e20f72010d57f23c6029a00fc01f002613fc0ab81150cb9007e1f995f70a1e144428980130992032400f84ff02a2265c01b81e90041007e06188931b0a478c00f402d8d76000c0168cc90402191c38640258a22144c275805d2afe4e2498880a700062f8a009c5131336004c288957f0a1e029a009c5130026023a005c0090006002c01280b30062) (q (ReplayFast.packedGroup 4 0xc9430782a90352124414080ed00c20034087400f802e001c6f38cdf001e2c72009c01315ed008e0098cc08043004c606401d802636aa00ac0131b65002e009801d07ea005c09e80150042049c04c800b1fc9005600e8007073a00740088001003600544588003002e049430a8b4d00562e1a00ac013002900760098017007600745bf8a7100460b3400d8b52803b001c00e8ae716260004235401d8392004200ac60f00690046008801d002a00043078068803b18540084015800e185402c4011800e012c00080710c22015a003c013000e00c40018017002201bc30b801515fa00e403c8a8300ce54a40224015802601bc001803306450046003802d0062005c0078007005a00c404c85990d2600144a18017059a32b433384c500ce22c2007c125059a0052003c02d001e005c0188003000a2c6402880070649003e0098031000a005c007806f006600ba007c003000a004401e802503aa003a008c017003a001400b80310066009402a80070d26211c365855700be004403b4031803600140208049156600c40e48b528063012401881d51999010600d80030c2a007c65d4033800e0c1200bc017006500ae1bb91bf0efa1dfc8b987890f4251bca01920b074a001c2488281036603b40158766807f46fc3bf87a10efa1e248b9920b03be) (ReplayFast.packedGroup 2 0xb400c8005000e000497d800b06e6271c0038003003601cc10180090c6e01940148053004e292c01b4007800e0034009800d0006001c00a801d0022005c00d8023060a186c039861700410036001801b002e0044003800f001a28ac5898cd7024a075414a803e801b003c00f800f002e0044003932d21ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35692 : (runProg 6 (evenMask 217) (s35692,get4 s35692 0) p35692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h82 h84 h93 h102 h107 h108 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7181,(R u1 Z3 1)⟩,⟨(R u84 (R u82 Z901 82) 84),Z4631,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1765,(R Z5264 u102 102),Z1765,Z1765⟩,⟨Z2761,Z6018,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4019 u76 76),Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4773 u76 76) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z5393,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6735,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4232,(R (R Z7739 u28 28) u116 116),Z387⟩,⟨(R Z1362 u28 28),(R Z4877 u76 76),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2226 107),(R Z5604 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,Z6851,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4455,Z657,Z657⟩,⟨(R Z1579 u29 29),(R Z5007 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,(R Z5732 u102 102),Z2454,Z2454⟩,⟨Z3566,(R Z6993 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3825,Z7243,(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z4659,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,Z5296,Z1821,Z1821⟩,⟨Z2843,Z6210,Z2843,Z2843⟩⟩,⟨⟨Z290,(R Z4046 u76 76),Z7604,Z290⟩,⟨(R u71 Z1175 71),(R Z4795 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z5437,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),Z6756,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z452,Z4274,(R (R Z7766 u28 28) u116 116),Z452⟩,⟨Z1385,(R Z4900 u76 76),Z1385,Z1385⟩,⟨(R u108 Z2285 108),Z5636,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3378,(R Z6872 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z705,Z4490,Z705,Z705⟩,⟨Z1606,Z5038,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z5767,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7025 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7267,(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z4692,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u108 Z1853 108),Z5326,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2865,(R Z6550 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),Z4084,(R Z7647 u28 28),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R Z4830 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2078 u102 102),Z5468,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3206 126),Z6806,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z491,Z4319,(R Z7801 u116 116),Z491⟩,⟨Z1433,Z4945,Z1433,Z1433⟩,⟨(R Z2346 u125 125),(R Z5662 u102 102),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R Z4525 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5203,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5824,Z2623,Z2623⟩,⟨Z3658,Z7062,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3984 u76 76),Z7326,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4734 u76 76),Z1076,Z1076⟩,⟨(R Z1920 u102 102),(R Z5363 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2945 57),Z6634,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4192,Z7698,(R u16 (R u7 Z336 7) 16)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4849 u76 76) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5505,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3259 u125 125),(R Z6827 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4424,(R Z7842 u116 116),Z599⟩,⟨(R (R u93 Z1499 93) u125 125),Z4985,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2426 u43 43),Z5697,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3501,Z6926,Z3501,Z3501⟩⟩,⟨⟨Z811,Z4567,Z811,Z811⟩,⟨Z1733,Z5239,Z1733,Z1733⟩,⟨Z2665,Z5849,Z2665,Z2665⟩,⟨Z3712,(R Z7143 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,Z7187,(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4643,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1789 u43 43),Z5270,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6074,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4024 u76 76),Z7582,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4778 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5398,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6740,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4246,(R Z7743 u28 28),(R u1 Z402 1)⟩,⟨(R Z1366 u28 28),(R Z4882 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2234 107),Z5611,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨Z684,Z4464,Z684,Z684⟩,⟨(R u93 Z1583 93),Z5013,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2482,(R Z5737 u102 102),Z2482,Z2482⟩,⟨Z3572,(R Z6998 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7249 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z4668,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨Z2851,Z6262,Z2851,Z2851⟩⟩,⟨⟨(R Z297 u102 102),Z4059,(R Z7616 u116 116),(R Z297 u102 102)⟩,⟨(R Z1203 u20 20),(R Z4801 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,Z5448,Z2035,Z2035⟩,⟨Z3071,Z6761,Z3071,Z3071⟩⟩,⟨⟨Z462,Z4286,(R Z7774 u116 116),Z462⟩,⟨Z1389,Z4924,Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z5641,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z6881 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4496,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1637,Z5043,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z5773,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7041,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7275,(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),Z4703,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1862 108),Z5344,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2912 120),Z6570,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4096,Z7661,(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R Z4834 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5483,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3231,Z6810,Z3231,Z3231⟩⟩,⟨⟨Z514,(R Z4325 u102 102),(R Z7817 u116 116),Z514⟩,⟨(R u93 Z1475 93),Z4951,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2384 126),Z5670,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3449,(R Z6907 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z770 16),(R Z4535 u102 102),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u65 Z1700 65),Z5210,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z5830,Z2651,Z2651⟩,⟨Z3668,Z7104,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3991 u76 76),(R Z7355 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1092 54),(R (R Z4740 u76 76) u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1925,(R Z5368 u102 102),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4203,Z7712,(R u7 Z340 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4854 u76 76) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),Z5590,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6837 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4431,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4990,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2430,Z5704,Z2430,Z2430⟩,⟨Z3517,Z6964,Z3517,Z3517⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4576,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1740,Z5243,Z1740,Z1740⟩,⟨Z2680,Z5858,Z2680,Z2680⟩,⟨Z3735,Z7153,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,Z7230,(R u1 Z15 1)⟩,⟨(R u82 Z909 82),Z4649,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1794,Z5275,Z1794,Z1794⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6134,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z247,(R Z4031 u76 76),(R Z7591 u28 28),Z247⟩,⟨(R u71 Z1161 71),(R Z4786 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5404,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6745,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4254,(R Z7751 u28 28),(R u65 Z422 65)⟩,⟨Z1373,(R Z4888 u76 76),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5625,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3352,Z6862,Z3352,Z3352⟩⟩,⟨⟨Z695,Z4474,Z695,Z695⟩,⟨(R u93 Z1590 93),Z5020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2491 108),(R Z5742 u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3606,Z7010,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R Z7254 u28 28),(R u65 Z31 65)⟩,⟨(R u84 (R u82 Z997 82) 84),Z4677,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1837,Z5308,Z1837,Z1837⟩,⟨(R u120 Z2855 120),(R Z6494 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4072,(R Z7621 u116 116),(R u7 Z305 7)⟩,⟨Z1210,(R Z4806 u76 76),Z1210,Z1210⟩,⟨(R Z2053 u56 56),(R Z5456 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6768,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z483,Z4292,Z7781,Z483⟩,⟨Z1393,Z4931,Z1393,Z1393⟩,⟨Z2322,Z5652,Z2322,Z2322⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z4510,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1658 u80 80),Z5053,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2560,Z5778,Z2560,Z2560⟩,⟨Z3642,Z7047,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),Z7280,(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),Z4708,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1885,Z5348,Z1885,Z1885⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6594 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4104,(R Z7671 u116 116),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z4839 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5490,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6816 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),Z4342,Z7822,(R u107 Z532 107)⟩,⟨(R u93 Z1484 93),Z4959,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2396 u102 102),Z5685,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3458,Z6912,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z775 16),(R Z4547 u102 102),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1706,Z5215,Z1706,Z1706⟩,⟨Z2657,Z5837,Z2657,Z2657⟩,⟨Z3689,Z7122,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4002 u76 76),Z7364,(R Z162 u20 20)⟩,⟨(R u82 Z1113 82),(R Z4745 u76 76),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u54 Z1934 54),Z5374,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2955 121),Z6719,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4212 u102 102),Z7718,(R u7 Z344 7)⟩,⟨Z1326,(R Z4860 u76 76),Z1326,Z1326⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5594,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6842 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4442,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1545 126),Z4996,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u107 Z2438 107),(R Z5712 u102 102),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R Z6972 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z853 65),Z4586,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,Z5253,Z1754,Z1754⟩,⟨(R (R Z2692 u20 20) u56 56),Z5958,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3741,Z7158,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R Z7236 u116 116),(R u65 Z19 65)⟩,⟨Z932,Z4654,Z932,Z932⟩,⟨(R u107 Z1808 107),Z5288,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6166,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z269,(R Z4036 u76 76),(R Z7596 u28 28),Z269⟩,⟨(R u71 Z1169 71),(R Z4791 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z5414,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6752,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4266,(R Z7756 u28 28),(R u65 Z430 65)⟩,⟨Z1377,(R Z4893 u76 76),Z1377,Z1377⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5631,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3359,(R Z6867 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z701 u80 80),Z4483,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u93 Z1595 93),Z5034,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2509 57),(R Z5748 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7020 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3863,Z7259,Z35⟩,⟨(R u84 Z1002 84),Z4687,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1846 108),Z5317,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2859 120),Z6522,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4079 u102 102),Z7636,(R u7 Z315 7)⟩,⟨(R u84 Z1219 84),(R Z4812 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u120 Z2064 120),(R Z5460 u102 102),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3200 126),Z6773,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4307,(R Z7796 u116 116),(R Z487 u76 76)⟩,⟨(R u84 Z1425 84),Z4939,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,(R Z5657 u102 102),Z2336,Z2336⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4521 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5198,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z5818,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3649,Z7052,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3975 u76 76),Z7286,(R u65 Z70 65)⟩,⟨Z1062,Z4718,Z1062,Z1062⟩,⟨Z1909,Z5356,Z1909,Z1909⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6618,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R Z7676 u116 116),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),(R Z4844 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z5495,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,Z6821,Z3255,Z3255⟩⟩,⟨⟨(R u16 Z547 16),Z4348,(R Z7832 u116 116),(R u16 Z547 16)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z4980 u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2409,Z5692,Z2409,Z2409⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z779 16),Z4558,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1724,Z5221,Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z5842,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,(R Z7132 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4008 u76 76) u102 102),Z7382,(R u84 Z183 84)⟩,⟨Z1129,(R Z4768 u76 76),Z1129,Z1129⟩,⟨(R u54 Z1943 54),Z5380,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2962 121),Z6725,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4224,(R Z7734 u28 28),(R u71 Z366 71)⟩,⟨Z1341,(R Z4864 u76 76),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5600 u102 102),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6847 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,Z4450,Z647,Z647⟩,⟨Z1571,(R Z5002 u102 102),Z1571,Z1571⟩,⟨Z2443,(R Z5725 u102 102),Z2443,Z2443⟩,⟨Z3548,Z6979,Z3548,Z3548⟩⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z4625,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R Z1761 u102 102),(R Z5260 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,Z5998,Z2735,Z2735⟩,⟨Z3756,(R Z7165 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7182,(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4635,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1771,(R Z5266 u102 102),Z1771,Z1771⟩,⟨Z2764,(R Z6022 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4020 u76 76),(R Z7578 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4774 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z5395,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6737,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4235,(R Z7740 u28 28),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z4878 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2228 107),(R Z5606 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,Z6853,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z663 16),Z4456,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u93 Z1580 93),(R Z5008 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2463 16),(R Z5733 u102 102),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3568,(R Z6994 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7246 u116 116),(R u65 Z24 65)⟩,⟨Z943,Z4660,Z943,Z943⟩,⟨Z1822,Z5297,Z1822,Z1822⟩,⟨(R Z2848 u56 56),Z6214,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,Z4055,(R Z7610 u116 116),Z294⟩,⟨Z1182,(R Z4797 u76 76),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z5439,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6757,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z453,Z4276,(R Z7767 u28 28),Z453⟩,⟨Z1386,(R Z4903 u76 76),Z1386,Z1386⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5637,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3380,Z6873,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4492,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u16 Z1614 16),Z5040,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2542 121),Z5768,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7026,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z7270 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),Z4695,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1855 108),Z5340,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2866,(R Z6558 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z320 71),Z4091,(R Z7649 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),(R Z4831 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2083,Z5472,Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z6807,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z492 u76 76),Z4320,(R Z7806 u116 116),(R Z492 u76 76)⟩,⟨(R u84 Z1435 84),Z4946,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),Z5666,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩,⟨⟨(R Z754 u80 80),(R Z4527 u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),Z5204,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z5826,Z2626,Z2626⟩,⟨Z3663,Z7096,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3986 u76 76),Z7337,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z4735 u76 76),Z1079,Z1079⟩,⟨(R Z1921 u102 102),(R Z5365 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2946 57),Z6642,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4195,Z7699,(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4851 u76 76) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2164 108),Z5508,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3260 u125 125),Z6831,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4426 u102 102),(R Z7846 u116 116),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4986,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2427 u43 43),Z5698,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,(R Z6930 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1734,Z5240,Z1734,Z1734⟩,⟨Z2668,Z5853,Z2668,Z2668⟩,⟨Z3713,Z7145,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3795,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4644,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1790 u43 43),Z5271,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6122,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4026 u76 76),(R Z7588 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4780 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5399,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R (R Z7746 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1369,(R Z4883 u76 76),Z1369,Z1369⟩,⟨(R u107 Z2235 107),Z5612,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩,⟨⟨Z685,Z4466,Z685,Z685⟩,⟨Z1586,Z5015,Z1586,Z1586⟩,⟨(R u108 Z2485 108),(R Z5738 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,(R (R Z6999 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,(R Z7250 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z4673,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1830,Z5302,Z1830,Z1830⟩,⟨(R u120 Z2852 120),(R Z6410 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4060,Z7617,(R Z298 u102 102)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4802 u76 76) u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2041,Z5450,Z2041,Z2041⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6762 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z472,Z4289,Z7776,Z472⟩,⟨Z1390,(R Z4926 u102 102),Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z5642,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z6883 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4498,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1639,Z5045,Z1639,Z1639⟩,⟨(R u121 Z2550 121),Z5774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3633,Z7042,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R Z7276 u116 116),(R u65 Z63 65)⟩,⟨Z1046,Z4704,Z1046,Z1046⟩,⟨(R Z1867 u116 116),Z5345,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2913 120),Z6574,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4099,(R Z7665 u116 116),(R u71 Z325 71)⟩,⟨Z1235,(R Z4836 u76 76),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5487,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6811,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4326 u102 102),Z7818,(R Z515 u43 43)⟩,⟨(R u93 Z1476 93),Z4953,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2386 126),Z5671,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6909,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z771 16),(R Z4539 u102 102),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u65 Z1701 65),(R Z5211 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z5831,Z2652,Z2652⟩,⟨Z3670,(R Z7108 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u76 76),(R Z7356 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),(R Z4741 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u54 Z1927 54),(R Z5369 u102 102),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2951 121),Z6714,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4204,Z7713,(R u7 Z341 7)⟩,⟨(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R Z4855 u76 76) u102 102),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z5591,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3293 126),(R Z6839 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4432,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1539 126),(R Z4991 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,(R Z5709 u102 102),Z2431,Z2431⟩,⟨Z3519,Z6965,Z3519,Z3519⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4582,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1741,(R Z5247 u102 102),Z1741,Z1741⟩,⟨(R (R Z2688 u20 20) u56 56),Z5859,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3737,Z7155,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,Z7231,(R u1 Z16 1)⟩,⟨(R u82 Z910 82),Z4650,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1797,Z5285,Z1797,Z1797⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6142,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z261,(R Z4032 u76 76),(R Z7592 u28 28),Z261⟩,⟨(R u71 Z1163 71),(R Z4787 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z5406,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z6746 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4262,(R (R Z7752 u28 28) u116 116),(R u65 Z424 65)⟩,⟨Z1374,(R Z4889 u76 76),Z1374,Z1374⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5626,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3353,Z6863,Z3353,Z3353⟩⟩,⟨⟨Z696,Z4475,Z696,Z696⟩,⟨(R u93 Z1591 93),Z5029,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2497 108),(R Z5743 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3608,(R Z7014 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R (R Z7255 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4678,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R Z1843 u44 44),Z5309,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2856 120),Z6502,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4074,Z7622,(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R Z4807 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2054 u56 56),(R Z5457 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u108 Z3107 108),(R Z6769 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z484,Z4294,Z7782,Z484⟩,⟨Z1421,Z4933,Z1421,Z1421⟩,⟨Z2323,(R Z5653 u102 102),Z2323,Z2323⟩,⟨Z3422,Z6889,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4514 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5195,Z1659,Z1659⟩,⟨(R u54 Z2572 54),Z5782,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3911,(R Z7281 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1054 93),Z4714,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1893,Z5351,Z1893,Z1893⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6602,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4106,Z7672,(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),(R Z4841 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5492,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3244,Z6817,Z3244,Z3244⟩⟩,⟨⟨(R u107 Z535 107),Z4343,(R Z7825 u116 116),(R u107 Z535 107)⟩,⟨(R u93 Z1485 93),Z4960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2401,Z5686,Z2401,Z2401⟩,⟨Z3469,(R Z6915 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z776 16),(R Z4548 u102 102),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1712,Z5216,Z1712,Z1712⟩,⟨Z2658,Z5838,Z2658,Z2658⟩,⟨Z3690,(R Z7128 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z163,(R Z4004 u76 76),Z7367,Z163⟩,⟨(R u82 Z1114 82),(R Z4747 u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u54 Z1936 54),Z5375,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2956 121),Z6720,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4215,Z7720,(R u71 Z361 71)⟩,⟨(R u82 Z1328 82),(R Z4861 u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5596,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3303 126),(R Z6843 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z637 93),Z4443,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 Z1546 126),Z4997,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2439 107),(R Z5713 u102 102),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3545,Z6975,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),Z4587,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5254,Z1758,Z1758⟩,⟨Z2719,Z5986,Z2719,Z2719⟩,⟨Z3750,Z7160,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,Z7237,(R u65 Z20 65)⟩,⟨Z935,Z4655,Z935,Z935⟩,⟨Z1814,Z5290,Z1814,Z1814⟩,⟨Z2825,(R Z6194 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z271,(R Z4042 u76 76),Z7598,Z271⟩,⟨(R u71 Z1171 71),(R Z4792 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5417,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),Z6753,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4267,(R (R Z7757 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1378,(R Z4896 u76 76),Z1378,Z1378⟩,⟨(R u108 Z2279 108),Z5632,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3373,Z6868,Z3373,Z3373⟩⟩,⟨⟨(R Z702 u80 80),Z4485,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1597,Z5035,Z1597,Z1597⟩,⟨(R u57 Z2518 57),(R Z5749 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3612,Z7021,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,Z7262,(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z4688,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,Z5320,Z1848,Z1848⟩,⟨(R u120 Z2860 120),(R Z6526 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4080 u102 102),Z7637,(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),(R Z4826 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u120 Z2073 120),(R Z5463 u102 102),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3202 126),Z6774,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4308,Z7797,(R Z488 u76 76)⟩,⟨Z1427,Z4940,Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z5658 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4522 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1674 1),Z5200,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z5819,Z2613,Z2613⟩,⟨Z3651,Z7056,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3976 u76 76),(R Z7290 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u93 Z1064 93),Z4719,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1911,Z5357,Z1911,Z1911⟩,⟨(R u57 Z2939 57),(R Z6622 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4115,(R Z7688 u28 28),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4845 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2136,Z5497,Z2136,Z2136⟩,⟨Z3256,Z6822,Z3256,Z3256⟩⟩,⟨⟨Z548,Z4362,Z7834,Z548⟩,⟨(R (R u93 Z1496 93) u125 125),Z4981,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2411,Z5693,Z2411,Z2411⟩,⟨Z3475,(R Z6922 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u16 Z780 16),Z4559,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1726,Z5235,Z1726,Z1726⟩,⟨(R Z2662 u116 116),Z5845,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,(R (R Z7135 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4010 u76 76),Z7385,(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),(R Z4769 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1946 u46 46),Z5381,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2963 121),Z6728,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4226,(R Z7735 u28 28),(R u71 Z367 71)⟩,⟨Z1355,(R Z4866 u76 76),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5601 u102 102),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨Z652,Z4451,Z652,Z652⟩,⟨Z1572,(R Z5004 u102 102),Z1572,Z1572⟩,⟨(R u107 Z2444 107),(R Z5726 u102 102),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3550,(R Z6980 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z4626,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1762,(R Z5261 u102 102),Z1762,Z1762⟩,⟨(R Z2745 u61 61),Z6002,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3757,(R Z7170 u116 116),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7183,(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z4636,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R Z1787 u43 43),(R Z5267 u102 102),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6030,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4022 u76 76),Z7580,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4776 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z5396,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R Z7741 u28 28),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z4879 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2230 107),(R Z5607 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3333,(R Z6854 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4462,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1581 93),(R Z5010 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5734 u102 102),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z6995 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,Z7247,(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z4666,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1824,Z5298,Z1824,Z1824⟩,⟨(R Z2849 u56 56),(R Z6226 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),Z4056,Z7612,(R Z295 u102 102)⟩,⟨Z1184,(R Z4798 u76 76),Z1184,Z1184⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z6758,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z456,Z4282,(R (R Z7768 u28 28) u116 116),Z456⟩,⟨Z1387,Z4921,Z1387,Z1387⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨Z3382,Z6875,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4494,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5041,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z5770,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,(R Z7036 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7272,(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4696,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1857,(R Z5341 u102 102),Z1857,Z1857⟩,⟨Z2868,(R (R Z6562 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z321 71),Z4092,Z7653,(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4832 u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2089 57),Z5481,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6808 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z493,Z4322,(R Z7810 u116 116),Z493⟩,⟨(R u84 Z1438 84),Z4948,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2377 126),Z5667,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,(R Z6899 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z768 16),(R Z4531 u102 102),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u65 Z1695 65),Z5206,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z5827,Z2629,Z2629⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3988 u76 76),(R Z7341 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1080 54),(R Z4736 u76 76),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1922 u102 102),(R Z5366 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2947 57),(R Z6646 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4196,Z7706,(R u7 Z338 7)⟩,⟨Z1288,(R (R Z4852 u76 76) u102 102),Z1288,Z1288⟩,⟨(R u108 Z2166 108),(R Z5587 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3261 u125 125),Z6832,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z621,(R Z4427 u102 102),(R Z7848 u116 116),Z621⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4987,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u107 Z2428 107),Z5701,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,Z6959,Z3505,Z3505⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4571,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1736,Z5241,Z1736,Z1736⟩,⟨Z2669,Z5855,Z2669,Z2669⟩,⟨Z3715,(R Z7150 u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,Z7221,(R u1 Z13 1)⟩,⟨(R u82 Z907 82),Z4646,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R Z1791 u43 43),Z5272,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2771 u125 125),Z6126,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4028 u76 76),(R Z7589 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4782 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5402,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6742,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,(R Z7748 u28 28),(R u65 Z418 65)⟩,⟨Z1370,(R Z4885 u76 76),Z1370,Z1370⟩,⟨(R u107 Z2241 107),Z5613,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3341,Z6860,Z3341,Z3341⟩⟩,⟨⟨Z686,(R Z4470 u102 102),Z686,Z686⟩,⟨Z1588,Z5017,Z1588,Z1588⟩,⟨(R u108 Z2486 108),(R Z5739 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3575,Z7002,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z7251 u28 28),(R u65 Z29 65)⟩,⟨Z961,Z4675,Z961,Z961⟩,⟨Z1831,Z5303,Z1831,Z1831⟩,⟨(R u120 Z2853 120),Z6466,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4064,Z7618,(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R Z4803 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2048,Z5453,Z2048,Z2048⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6766,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4290,Z7777,Z473⟩,⟨Z1391,Z4927,Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),Z5648,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4506,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,Z5046,Z1654,Z1654⟩,⟨(R u121 Z2551 121),Z5775,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3635,(R Z7043 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3885,Z7277,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1047 u29 29),Z4706,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1871,Z5346,Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z6578,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4100,Z7667,(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z4837 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z5488,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6812,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4327 u102 102),Z7820,(R Z518 u43 43)⟩,⟨(R u93 Z1478 93),(R Z4955 u102 102),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u126 Z2390 126),Z5681,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z6910,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z773 16),(R Z4540 u102 102),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u65 Z1703 65),Z5212,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z5833,Z2655,Z2655⟩,⟨Z3672,Z7112,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3999 u76 76),(R Z7357 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4743 u76 76),Z1105,Z1105⟩,⟨Z1928,(R Z5371 u102 102),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6715,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4206,(R Z7716 u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1315,(R (R Z4857 u76 76) u102 102),Z1315,Z1315⟩,⟨Z2187,Z5592,Z2187,Z2187⟩,⟨(R u126 Z3294 126),(R Z6840 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4438,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),Z4992,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2433 107),(R Z5710 u102 102),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3521,(R Z6969 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z849 65),Z4583,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5248,Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u56 56),Z5862,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3738,(R Z7156 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,Z7232,(R u1 Z17 1)⟩,⟨(R u82 Z915 82),Z4651,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u107 Z1799 107),Z5286,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6158,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z267,(R Z4034 u76 76),(R Z7594 u28 28),Z267⟩,⟨(R u71 Z1165 71),(R (R Z4788 u76 76) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z5407,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3045 121),Z6748,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4263,(R Z7753 u28 28),(R u65 Z427 65)⟩,⟨Z1375,(R Z4890 u76 76),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5628,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3355,Z6864,Z3355,Z3355⟩⟩,⟨⟨(R Z699 u80 80),Z4476,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u93 Z1592 93),Z5030,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2504 u80 80),(R Z5745 u102 102),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3609,Z7016,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z7256 u28 28),(R u65 Z33 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z4679,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R Z1844 u44 44),Z5312,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2857 120),Z6506,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4075,(R Z7625 u116 116),(R u7 Z308 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4809 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2055 u56 56),(R Z5458 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u108 Z3116 108),Z6770,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z485,Z4295,Z7784,Z485⟩,⟨(R u84 Z1422 84),Z4935,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2325,(R Z5655 u102 102),Z2325,Z2325⟩,⟨Z3424,Z6890,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),(R Z4515 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5196,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u18 18) u58 58),Z5784,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3645,Z7050,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,Z7282,(R u65 Z68 65)⟩,⟨Z1056,Z4715,Z1056,Z1056⟩,⟨Z1894,(R Z5352 u102 102),Z1894,Z1894⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6606,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4107,Z7673,(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4842 u76 76),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5493,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3246,Z6818,Z3246,Z3246⟩⟩,⟨⟨(R u107 Z538 107),Z4346,Z7826,(R u107 Z538 107)⟩,⟨(R u93 Z1487 93),Z4962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2403,Z5687,Z2403,Z2403⟩,⟨Z3470,Z6916,Z3470,Z3470⟩⟩,⟨⟨(R u16 Z777 16),(R Z4551 u102 102),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1720,Z5218,Z1720,Z1720⟩,⟨Z2659,Z5839,Z2659,Z2659⟩,⟨Z3691,(R Z7130 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4006 u76 76) u102 102),Z7377,(R Z164 u20 20)⟩,⟨Z1116,(R Z4749 u76 76),Z1116,Z1116⟩,⟨Z1937,Z5376,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6722,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R Z7721 u116 116),(R u71 Z363 71)⟩,⟨(R u82 Z1331 82),(R Z4862 u76 76),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5597,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6845 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4446,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1553,Z4998,Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R Z5715 u102 102),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),Z4621,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u102 102),Z5256,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u54 Z2722 54),(R Z5990 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3753,(R Z7161 u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7241,(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z4656,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5291,Z1818,Z1818⟩,⟨Z2836,Z6202,Z2836,Z2836⟩⟩,⟨⟨Z285,(R Z4043 u76 76),Z7599,Z285⟩,⟨(R u71 Z1172 71),(R Z4793 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R Z5432 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),(R Z6754 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z436,Z4268,(R (R Z7761 u28 28) u116 116),Z436⟩,⟨Z1379,(R Z4897 u76 76),Z1379,Z1379⟩,⟨(R u108 Z2280 108),Z5633,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨Z703,Z4486,Z703,Z703⟩,⟨Z1598,Z5036,Z1598,Z1598⟩,⟨(R u121 Z2535 121),(R Z5752 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7022,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7265,(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z4690,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u108 Z1849 108),Z5321,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2862,(R Z6538 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R Z7645 u28 28),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4827 u76 76) u102 102),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u120 Z2075 120),Z5466,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3203 126),Z6776,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4310,Z7798,(R Z489 u76 76)⟩,⟨(R u84 Z1429 84),(R Z4941 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2344 u125 125),(R Z5659 u102 102),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4523 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1675 1),Z5201,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2619,Z5822,Z2619,Z2619⟩,⟨Z3653,Z7060,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u76 76),(R Z7292 u116 116),Z88⟩,⟨(R u93 Z1067 93),Z4730,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1914,Z5358,Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z6626,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4116,(R Z7690 u28 28),Z334⟩,⟨(R u121 Z1276 121),(R Z4847 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5498,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3257,Z6823,Z3257,Z3257⟩⟩,⟨⟨(R u16 Z551 16),Z4364,(R Z7835 u116 116),(R u16 Z551 16)⟩,⟨(R (R u93 Z1497 93) u125 125),Z4983,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2423 u43 43),Z5694,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,Z6924,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z782 16),Z4562,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1729,(R Z5236 u102 102),Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z5846,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z7138,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4012 u76 76),(R Z7397 u116 116),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R Z4771 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z5391,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z6731,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4228,(R Z7736 u28 28),(R u71 Z370 71)⟩,⟨Z1358,(R Z4867 u76 76),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5602 u102 102),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3319,Z6849,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z653 16),Z4452,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1574 u29 29),(R Z5005 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 Z2446 107),(R Z5728 u102 102),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3563,Z6986,Z3563,Z3563⟩⟩,⟨⟨(R u82 Z897 82),Z4627,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1763 u102 102),(R Z5262 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2757,Z6006,Z2757,Z2757⟩,⟨Z3758,(R Z7178 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z7185,(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4642,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1788,Z5269,Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),Z6054,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4023 u76 76),Z7581,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4777 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z5397,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R Z7742 u28 28),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z4881 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2233 107),Z5610,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3334,Z6856,Z3334,Z3334⟩⟩,⟨⟨Z683,Z4463,Z683,Z683⟩,⟨(R u93 Z1582 93),(R Z5011 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2481 108),(R Z5736 u102 102),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3570,(R Z6996 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3835,(R Z7248 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z4667,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,Z5299,Z1825,Z1825⟩,⟨(R Z2850 u56 56),Z6230,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),Z4058,Z7613,(R Z296 u102 102)⟩,⟨Z1196,(R Z4800 u76 76),Z1196,Z1196⟩,⟨Z2030,(R Z5443 u102 102),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6759,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z459,Z4283,Z7769,Z459⟩,⟨Z1388,Z4922,Z1388,Z1388⟩,⟨Z2310,Z5639,Z2310,Z2310⟩,⟨Z3384,(R Z6876 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4495,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1634,Z5042,Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z5772,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3882,Z7273,(R Z61 u18 18)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R u108 Z1859 108),Z5342,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2877,(R Z6566 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z322 71),Z4095,Z7654,(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4833 u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u57 Z2100 57),Z5482,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,Z6809,Z3211,Z3211⟩⟩,⟨⟨Z499,Z4324,(R Z7815 u116 116),Z499⟩,⟨(R Z1443 u76 76),Z4950,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u126 Z2380 126),Z5668,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6900,Z3447,Z3447⟩⟩,⟨⟨(R u16 Z769 16),(R Z4532 u102 102),(R u16 Z769 16),(R u16 Z769 16)⟩,⟨(R u65 Z1698 65),Z5207,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5828,Z2632,Z2632⟩,⟨Z3666,Z7101,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3990 u76 76),Z7347,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1086 54),(R Z4739 u76 76),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1923,(R Z5367 u102 102),Z1923,Z1923⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6702 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4202,(R Z7710 u116 116),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R Z4853 u76 76) u102 102),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),Z5588,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3291 126),Z6833,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z623 u29 29),Z4430,(R Z7852 u116 116),(R Z623 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4989,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2429,Z5703,Z2429,Z2429⟩,⟨Z3506,(R Z6961 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4575,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1738,Z5242,Z1738,Z1738⟩,⟨Z2674,Z5856,Z2674,Z2674⟩,⟨Z3733,Z7152,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,Z7222,(R u1 Z14 1)⟩,⟨(R u82 Z908 82),Z4648,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u107 Z1793 107),Z5273,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6130 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4030 u76 76),(R Z7590 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4784 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z5403,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z6743,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4251,(R Z7749 u28 28),(R u65 Z421 65)⟩,⟨Z1372,(R Z4887 u76 76),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5616,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3351,(R Z6861 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z687,(R Z4472 u102 102),Z687,Z687⟩,⟨Z1589,Z5019,Z1589,Z1589⟩,⟨Z2488,(R Z5741 u102 102),Z2488,Z2488⟩,⟨Z3579,Z7003,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R Z7252 u28 28),(R u65 Z30 65)⟩,⟨Z969,Z4676,Z969,Z969⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨(R u120 Z2854 120),Z6470,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4070,Z7620,(R u7 Z304 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4805 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2052,(R Z5454 u102 102),Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6767,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z476,Z4291,(R Z7780 u116 116),Z476⟩,⟨Z1392,Z4930,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z5649,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z4508,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u80 80),Z5052,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2556,Z5777,Z2556,Z2556⟩,⟨Z3641,Z7046,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,Z7278,(R u65 Z65 65)⟩,⟨(R Z1049 u29 29),Z4707,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1879,Z5347,Z1879,Z1879⟩,⟨(R u120 Z2924 120),Z6590,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4103,Z7668,(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R (R Z4838 u76 76) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),Z5489,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6815,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4330,(R Z7821 u116 116),(R Z519 u43 43)⟩,⟨(R u93 Z1481 93),Z4956,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2393 126),Z5683,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,Z6911,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z774 16),(R Z4546 u102 102),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u65 Z1704 65),Z5214,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z5834,Z2656,Z2656⟩,⟨Z3675,(R Z7118 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4000 u76 76),(R (R Z7360 u28 28) u116 116),Z141⟩,⟨(R u82 Z1108 82),(R Z4744 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1931,(R Z5372 u102 102),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6718,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4210 u102 102),Z7717,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u82 Z1322 82),(R (R Z4858 u76 76) u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5593,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z632,Z4439,Z632,Z632⟩,⟨(R u126 Z1542 126),Z4995,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2434 107),(R Z5711 u102 102),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3522,Z6970,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z851 65),Z4584,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z5252,Z1752,Z1752⟩,⟨(R (R Z2691 u20 20) u56 56),Z5868,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3739,Z7157,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,Z7233,(R u1 Z18 1)⟩,⟨Z917,Z4652,Z917,Z917⟩,⟨(R u107 Z1805 107),Z5287,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6162 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z268,(R Z4035 u76 76),(R (R Z7595 u28 28) u116 116),Z268⟩,⟨(R u71 Z1167 71),(R Z4789 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5411,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),Z6751,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4264,(R Z7754 u28 28),(R u65 Z428 65)⟩,⟨Z1376,(R Z4892 u76 76),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5630,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3357,Z6866,Z3357,Z3357⟩⟩,⟨⟨(R Z700 u80 80),Z4482,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u93 Z1594 93),Z5031,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2507,(R Z5746 u102 102),Z2507,Z2507⟩,⟨Z3610,Z7017,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,Z7258,(R u65 Z34 65)⟩,⟨(R u84 Z1001 84),Z4686,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1845,(R Z5316 u102 102),Z1845,Z1845⟩,⟨(R u120 Z2858 120),Z6510,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4077 u102 102),(R Z7632 u116 116),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),(R Z4811 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2062 120),(R Z5459 u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3119 u116 116),Z6772,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z486,Z4306,(R Z7785 u116 116),Z486⟩,⟨Z1424,Z4937,Z1424,Z1424⟩,⟨Z2330,(R Z5656 u102 102),Z2330,Z2330⟩,⟨Z3425,(R Z6891 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z4516 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5197 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u82 Z2596 82),Z5817,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3647,(R Z7051 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z3974 u76 76),(R Z7285 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1058 93),Z4716,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1897,Z5353,Z1897,Z1897⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6610,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4108,Z7675,(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),(R Z4843 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z5494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,(R Z6819 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z540 u76 76),Z4347,(R Z7830 u116 116),(R Z540 u76 76)⟩,⟨(R u93 Z1490 93),Z4979,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2404,Z5688,Z2404,Z2404⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z778 16),(R Z4552 u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1723,Z5220,Z1723,Z1723⟩,⟨(R Z2660 u116 116),Z5841,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3692,(R Z7131 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4007 u76 76) u102 102),Z7378,(R Z166 u20 20)⟩,⟨(R Z1126 u118 118),(R Z4750 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1940 54),Z5378,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2961 121),Z6724,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4223,(R Z7732 u116 116),(R u71 Z364 71)⟩,⟨Z1337,(R Z4863 u76 76),Z1337,Z1337⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5598 u102 102),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4447,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,Z5000,Z1560,Z1560⟩,⟨Z2441,(R Z5716 u102 102),Z2441,Z2441⟩,⟨Z3547,Z6977,Z3547,Z3547⟩⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z4623,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R Z1760 u102 102),(R Z5258 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u54 Z2729 54),Z5994,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3754,Z7162,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,Z7242,(R u65 Z22 65)⟩,⟨(R Z940 u20 20),Z4658,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨Z2842,Z6206,Z2842,Z2842⟩⟩,⟨⟨Z287,(R Z4044 u76 76),(R Z7603 u116 116),Z287⟩,⟨(R u71 Z1174 71),(R Z4794 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5433,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6755,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z440,(R Z4271 u102 102),(R Z7762 u28 28),Z440⟩,⟨Z1384,(R Z4899 u76 76),Z1384,Z1384⟩,⟨(R u108 Z2282 108),Z5634,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3376,Z6871,Z3376,Z3376⟩⟩,⟨⟨(R Z704 u80 80),Z4487,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1604,Z5037,Z1604,Z1604⟩,⟨(R u121 Z2538 121),Z5762,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,Z7024,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,Z7266,(R u1 Z39 1)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z4691,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1851,Z5322,Z1851,Z1851⟩,⟨Z2864,(R Z6542 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),Z4083,(R Z7646 u28 28),(R u71 Z318 71)⟩,⟨Z1222,(R Z4828 u76 76),Z1222,Z1222⟩,⟨(R u120 Z2076 120),Z5467,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3205 126),(R Z6777 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4318,Z7800,(R Z490 u76 76)⟩,⟨(R u84 Z1431 84),Z4944,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u125 125),(R Z5661 u102 102),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R Z4524 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z5823,Z2620,Z2620⟩,⟨Z3656,Z7061,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3983 u76 76),(R Z7322 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z4732,Z1072,Z1072⟩,⟨(R Z1919 u102 102),Z5362,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z6630,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z4848 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5502,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3258 u125 125),Z6826,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u16 Z557 16),Z4422,Z7841,(R u16 Z557 16)⟩,⟨(R (R u93 Z1498 93) u125 125),Z4984,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2425,Z5696,Z2425,Z2425⟩,⟨Z3500,Z6925,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z783 16),Z4565,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1732,Z5237,Z1732,Z1732⟩,⟨(R Z2664 u116 116),Z5848,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z7139,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z194,(R Z4018 u76 76),(R Z7568 u28 28),Z194⟩,⟨(R u7 Z1137 7),(R Z4772 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z5392,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6732,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4231,(R Z7738 u28 28),(R Z386 u80 80)⟩,⟨Z1361,(R Z4876 u76 76),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5603 u102 102),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3322,Z6850,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z654 16),Z4454,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1577 u29 29),(R Z5006 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2451,(R Z5730 u102 102),Z2451,Z2451⟩,⟨Z3564,(R Z6992 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u82 Z899 82),Z4628,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R Z1764 u102 102),(R Z5263 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2758,Z6010,Z2758,Z2758⟩,⟨Z3759,Z7179,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35692 ok35692)
