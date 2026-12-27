import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s42798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 936849888971980842) (lf 57349)) (node (lf 11611185285) (lf 8264952078723155656732) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 7449960551) (lf 1130512369127571492) (lf 7449960551) (lf 7449960551))) (node (node (lf 10470137988) (lf 981883680853491719) (lf 114362765934666) (lf 10470137988)) (node (lf 130303739125901) (lf 8855464061865049227292) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 8486466154184659615816) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238889312262) (lf 1080987063388209163) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101716973625493) (lf 8855419034664868462636) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868569) (lf 1026938369899003990) (lf 16711868569) (lf 16711868569)) (node (lf 3211543) (lf 7010456379322219577356) (lf 3211543) (lf 3211543))) (node (node (lf 1269911) (lf 8412580072309605793816) (lf 1269911) (lf 1269911)) (node (lf 4362592311) (lf 8855419039062914973748) (lf 4362592311) (lf 4362592311)) (node (lf 7181459523) (lf 1130493675819008012) (lf 7181459523) (lf 7181459523)) (node (lf 3490115) (lf 999900282413105174) (lf 3490115) (lf 3490115)))) (node (node (node (lf 106663500726404) (lf 810731499300257799) (lf 114361021104176) (lf 106663500726404)) (node (lf 10847144912193109417990) (lf 9150404801462079504412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129735) (lf 9150485886046581620800) (lf 126458200129735) (lf 126458200129735)) (node (lf 202317723713584) (lf 1130511270018580522) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 3288604689) (lf 1026920777309929483) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 8486313016404165951532) (lf 4228243499) (lf 4228243499)) (node (lf 62127843385361) (lf 1026930673317609544) (lf 62127843385361) (lf 62127843385361)) (node (lf 140754267504828) (lf 7453160220494521352200) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1261025489527668744) (lf 702645109854011416) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905947) (lf 9150612001129799385178) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 909828289194442764) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976674545680) (lf 1008889885857775640) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 106115691421857) (lf 9150666023434607001652) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497435301) (lf 1130534358286712852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375437) (lf 909828290133966874) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 1008892084880637959) (lf 13289062470) (lf 10000375941)) (node (lf 12416589961) (lf 8486403079600620503068) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 8265123235300205346880) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1080969471201902603) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 7896071249239915102252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728659) (lf 1008926169741606988) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 7453250292487068925960) (lf 3195139) (lf 3195139))) (node (node (lf 10404368996933625331722) (lf 8264916047727113371672) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953526455) (lf 8412580087702768582708) (lf 12953526455) (lf 12953526455)) (node (lf 6510338139) (lf 9150666047623862812768) (lf 6510338139) (lf 6510338139)) (node (lf 3375405) (lf 7010456383720266088468) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 8412724187497681911832) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8486403093894271664182) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1130491477735243802) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375461) (lf 12349341728) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 963864884028997643) (lf 8191264200311683235902) (lf 9740205138888510980100)) (node (lf 1409195) (lf 963856089278496796) (lf 1409195) (lf 1409195)) (node (lf 1663170) (lf 8855473088855513284672) (lf 1663170) (lf 1663170)) (node (lf 8121147495) (lf 1130525565549002822) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339658901) (lf 136347495530503) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 963864884029259820) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 1080990361923141708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 9150395792063801491480) (lf 88521223397525) (lf 88521223397525)) (node (lf 3422904347) (lf 1008905279020564532) (lf 3422904347) (lf 3422904347)) (node (lf 6510223393) (lf 1130493675550572552) (lf 6510223393) (lf 6510223393)) (node (lf 3424567) (lf 7674737328758622568468) (lf 3424567) (lf 3424567))) (node (node (lf 29140078338083) (lf 7379472334386467536924) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 963870382929657910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 1130496975696117792) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 7231979454286396899370) (lf 548869)) (node (lf 15369281669) (lf 8855247889082935050268) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 9150620988537844842550) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960495) (lf 1130496976098770982) (lf 7449960495) (lf 7449960495))) (node (node (lf 139275) (lf 1026919677798285319) (lf 130856782774366) (lf 139275)) (node (lf 130303739076749) (lf 9150620974244193681436) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 8265123239698251857992) (lf 7449731147) (lf 7449731147)) (node (lf 3080313) (lf 6493920521460625080328) (lf 3080313) (lf 3080313))) (node (node (lf 14429659287) (lf 1080989262411497483) (lf 14429659287) (lf 14429659287)) (node (lf 828761849185206420) (lf 1008900881645305900) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2040009) (lf 8855473100950141190230) (lf 2040009) (lf 2040009)) (node (lf 3408153) (lf 828752500785184780) (lf 3408153) (lf 3408153))) (node (node (lf 1826967) (lf 9150449835259330035736) (lf 1826967) (lf 1826967)) (node (lf 4228309039) (lf 1008905279691817012) (lf 4228309039) (lf 4228309039)) (node (lf 15504007363) (lf 138001058463756) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7453367393773962166294) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 83567984181259) (lf 909831590682116158) (lf 2483101701)) (node (lf 15503646887) (lf 8043645193033766928412) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 1026926274868248640) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 1130525563669954602) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 1116992771199516679) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 7379517379178834346028) (lf 7449600047) (lf 7449600047)) (node (lf 15034097864) (lf 8855473093253559795784) (lf 15034097864) (lf 15034097864)) (node (lf 210014640521278) (lf 5903651732698609958920) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10268893321) (lf 8412417942723020161048) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 1080983764853407834) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260709) (lf 7231979437793722482700) (lf 3260709) (lf 3260709))) (node (node (lf 87046201075363972785569808) (lf 1080947480969445400) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744801) (lf 8043645207327418089526) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062975421309026468) (lf 1130494776001740822) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342673) (lf 107762474844186) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 85769020735495) (lf 999913478834339920) (lf 13221666949)) (node (lf 101166211170440) (lf 963856087936237596) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027399305) (lf 8855419045659984740416) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1008916274136809479) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 8486367059599694495788) (lf 16174817457) (lf 16174817457)) (node (lf 14698569923) (lf 1080983764853276748) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 909828288926007304) (lf 3285391) (lf 3285391))) (node (node (lf 119857237680274) (lf 9150359763266782461976) (lf 119857237680274) (lf 119857237680274)) (node (lf 16711622839) (lf 9150449850652492824628) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 1080989262411546724) (lf 6376087631) (lf 6376087631)) (node (lf 3178801) (lf 7010483405318030360596) (lf 3178801) (lf 3178801))) (node (node (lf 6644097059) (lf 9150593950447406153752) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 963870381587398710) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 1130500273828397082) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506533) (lf 104464342564896) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109961364447364) (lf 1026915279751708679) (lf 122058542137406) (lf 109961364447364)) (node (lf 26941055131685) (lf 8412697168098940895260) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 974935) (lf 1130525565817438282) (lf 974935) (lf 974935))) (node (node (lf 10537312389) (lf 1080981565829988359) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 1035922479140929580) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 1117024657037197388) (lf 14430134423) (lf 14430134423)) (node (lf 3260685) (lf 111059801817096) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 7896026202248525037592) (lf 103914386186389) (lf 103914386186389)) (node (lf 172626681348122) (lf 1080962874132234292) (lf 172626681348122) (lf 172626681348122)) (node (lf 123710025113761) (lf 138001058430984) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 122055723565076) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 8264916049926136627228) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 8412697182392592056374) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 1130512368859136032) (lf 15906676909) (lf 15906676909)) (node (lf 3441009) (lf 104464611000356) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 108863060230186) (lf 548883)) (node (lf 125906229436549) (lf 819740899189112860) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 900825483691229248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108085478) (lf 1130512369261789222) (lf 16108085478) (lf 16108085478))) (node (node (lf 9961593105863934033926) (lf 98963160465419) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709976289488486540) (lf 6715425585324827770924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 8855419050058031251528) (lf 1712209) (lf 1712209)) (node (lf 140754200477880) (lf 7674512142180183867400) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1253401) (lf 136347495776267) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867253129368) (lf 9150666042126304673878) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244315) (lf 7010528436916257636364) (lf 3244315) (lf 3244315))) (node (node (lf 18143888220177) (lf 8265042148516679974936) (lf 18143888220177) (lf 18143888220177)) (node (lf 35738356162593) (lf 1026919678201331764) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 1130488178797658132) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 1116976278524854279) (lf 891820490707484740) (lf 4630618117)) (node (lf 12416508069) (lf 864776897476165660) (lf 12416508069) (lf 12416508069)) (node (lf 12101424440460528091144) (lf 1116998268757835840) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1153054011731837136) (lf 1130507971886301232) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812127763) (lf 981890277923356679) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8264961094718503436332) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 9150666034429723279432) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 8191047997842755108872) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393365) (lf 9150287705672744402968) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 819754095341912116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745549) (lf 1026943867457142880) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 111060070252556) (lf 3260711) (lf 3260711))) (node (node (lf 12953329817) (lf 8412679151501408124952) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695649) (lf 864791191127326774) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7453250305681208459296) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 1116978477548142599) (lf 1071978769453793374) (lf 319495)) (node (lf 3154485291) (lf 1035913683047907356) (lf 3154485291) (lf 3154485291)) (node (lf 58829040083011) (lf 1008911876761583680) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 123151745384455) (lf 29139004497941) (lf 29139004497941)) (node (lf 434227) (lf 900814488574951468) (lf 434227) (lf 434227)) (node (lf 14161584277) (lf 123152416637004) (lf 14161584277) (lf 14161584277)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023))) (node (node (lf 2214830107) (lf 810731500911099928) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 8265042163909842763828) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 1117019159479009382) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 855785094202769428) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 9150611964845915668504) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 1035927976699068470) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1130512368456482842) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424615) (lf 8781650066171335786528) (lf 3424615) (lf 3424615)))) (node (node (node (lf 614411) (lf 819754091852234759) (lf 111063828348996) (lf 614411)) (node (lf 1351106279510458404) (lf 9150566931048665137180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 1026930672914759752) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 16846028880) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1008926169741606919) (lf 1237015) (lf 1237015)) (node (lf 169328347742228) (lf 8412679162496524402732) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430036119) (lf 8855419057754612645974) (lf 14430036119) (lf 14430036119)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 819738702179123224) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058221) (lf 8412679166894570913844) (lf 12685058221) (lf 12685058221)) (node (lf 141302345375905) (lf 1130514566271811592) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 7674566193072293806102) (lf 3522875) (lf 3522875))) (node (node (lf 10773348923200854310916) (lf 8855211860285916020764) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495683) (lf 9150566945342316298294) (lf 13490495683) (lf 13490495683)) (node (lf 7584211051) (lf 16845635616) (lf 7584211051) (lf 7584211051)) (node (lf 3359091) (lf 999900283486847014) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 891813893100847152) (lf 1597573)) (node (lf 56628540203047) (lf 8412535038512355262492) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 8412616123096857378880) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958118) (lf 1130534359494672422) (lf 1958118) (lf 1958118))) (node (node (lf 5435957261) (lf 100060658843659) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 7896017206044386557996) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 1008916274808094792) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056381) (lf 6493929528659879837704) (lf 2056381) (lf 2056381))) (node (node (lf 18143619751945) (lf 6641530511643681980440) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091763) (lf 9150620983040286703660) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087579) (lf 8855446081551400173658) (lf 6376087579) (lf 6376087579)) (node (lf 3440925) (lf 828759097855049740) (lf 3440925) (lf 3440925))) (node (node (lf 35736342700049) (lf 8855337958876459368472) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 8855473082258443518004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 1130496974890811412) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 7674566195271317061658) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 864776894657298443) (lf 13154844740) (lf 9463472261)) (node (lf 12416508041) (lf 7896107269240841109532) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 8486466149786613104704) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011597390000) (lf 16845766704) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10403094675) (lf 1035933474257108999) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 8855256905078282829868) (lf 62126769446929) (lf 62126769446929)) (node (lf 12470404365078690807826) (lf 1035945568885194828) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248821441) (lf 87970057289736) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 864790089602433076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 8855473106447699329120) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 7305586274501646270484) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454617) (lf 8265123213309972791320) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 7896107283534492270646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012120989734) (lf 1130517865746268182) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211615) (lf 882806692772347936) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40133852209157) (lf 819749693805658123) (lf 8191237178713918963774) (lf 40133852209157)) (node (lf 7181000739) (lf 8043744272225569259548) (lf 7181000739) (lf 7181000739)) (node (lf 99739700883462732043010058) (lf 1026926275271098432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 10182836931262867980292) (lf 126450682920971) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 417811) (lf 8412616112101741101100) (lf 417811) (lf 417811)) (node (lf 52232641470487) (lf 125351439925324) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 8191210127429340741640) (lf 3178761) (lf 3178761))) (node (node (lf 2214830101) (lf 8412526029114077249560) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 8855337974269622157364) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1130484879457419272) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 12349243412) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 1080947480969691160) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8043744286519220420662) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 16845586458) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 828759099465662500) (lf 3391851) (lf 3391851)))) (node (node (node (lf 81000833945388945089052676) (lf 900818886352863243) (lf 7674755370644922777670) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 8855446047466539712540) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167947789) (lf 1117002666804346952) (lf 5167947789) (lf 5167947789)) (node (lf 16577781975) (lf 16846274670) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832446984211) (lf 1026943867054456839) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995733) (lf 9150548925446248644652) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761481) (lf 1008923971389489238) (lf 1761481) (lf 1761481)) (node (lf 3195157) (lf 7231799293808627335180) (lf 3195157) (lf 3195157))) (node (node (lf 1319067) (lf 864774696439644184) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 9150548929844295155764) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130534357481406472) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 855785094336987158) (lf 3440961) (lf 3440961))) (node (node (lf 99517413499043) (lf 7379508363183486566428) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495621) (lf 8855446061760190873654) (lf 13490495621) (lf 13490495621)) (node (lf 62129856897103) (lf 1130500274499485732) (lf 62129856897103) (lf 62129856897103)) (node (lf 3252619) (lf 130853024677926) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90117) (lf 3473785) (lf 999900283755282474) (lf 90117)) (node (lf 15369347237) (lf 8412526031313100505116) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 9150611981338590085174) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11543879812) (lf 981883680853491723) (lf 130855440597066) (lf 11543879812)) (node (lf 97318390243469) (lf 9150611967044938924060) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 963880278534307912) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 5534689829625983565832) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256777044238822162438) (lf 1117015860944044039) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 9150566939844758159404) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843401) (lf 8855464093750886432854) (lf 1843401) (lf 1843401)) (node (lf 3227927) (lf 7674539165976971395084) (lf 3227927) (lf 3227927))) (node (node (lf 1564827) (lf 8486367048604578218008) (lf 1564827) (lf 1564827)) (node (lf 4228309039) (lf 9150566944242804670516) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 12349259798) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 810731499300257803) (lf 130853695766576) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 7379562406379015110684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200121538) (lf 963875879145537600) (lf 126458200121538) (lf 126458200121538)) (node (lf 1657386792661942320) (lf 1130512369530224682) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5436088337) (lf 1035927976698888203) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 810742498040643628) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 8855464086054305038408) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449862207) (lf 7674521149379438624776) (lf 7449862207) (lf 7449862207))) (node (node (lf 84122774184073) (lf 7895909108658213191704) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 7379517383576880857140) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 1035947768177016922) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 936849886958714892) (lf 3178789) (lf 3178789))) (node (node (lf 10625756950164750401552) (lf 1026904284635693080) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 106115691389105) (lf 7379562420672666271798) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741859012) (lf 1130488178931875862) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391821) (lf 12349292570) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 1008892084880637963) (lf 1071965575314260038) (lf 11074117765)) (node (lf 828759099600830600) (lf 900805694495195164) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 8412697187890150195264) (lf 14027399365) (lf 14027399365)) (node (lf 679987) (lf 138002669437008) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1116998268757737483) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 8043645201829859950636) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1026940568519524428) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 8191120055436793167880) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 8412490000317058220056) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719513) (lf 8486367063997741006900) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338135) (lf 1035953265735155812) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 7674539170375017906196) (lf 3391789) (lf 3391789))) (node (node (lf 3422855203) (lf 8486511163792654336024) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 900819988146356278) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1130493676758532122) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391845) (lf 1071957877122252832) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277830) (lf 981879282806915079) (lf 111063425695806) (lf 9740205143287027277830)) (node (lf 11544125602) (lf 8855401011470265925660) (lf 11544125602) (lf 11544125602)) (node (lf 1786059) (lf 9150620994035402981440) (lf 1786059) (lf 1786059)) (node (lf 8121147479) (lf 16845946950) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 136347495530507) (lf 10537345173) (lf 10537345173)) (node (lf 12282388627) (lf 981879282807177260) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 1117019159478976588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178765) (lf 8191246156226359771144) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 7084369463003828371480) (lf 88521223397517) (lf 88521223397517)) (node (lf 172627486720042) (lf 1026919677798481972) (lf 172627486720042) (lf 172627486720042)) (node (lf 15101321425) (lf 1130494775062216712) (lf 15101321425) (lf 15101321425)) (node (lf 3473719) (lf 108861583835156) (lf 3473719) (lf 3473719))) (node (node (lf 55528357404707) (lf 774704902915325980) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 8855401025763917086774) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 1130500274231050272) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 12349374500) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 8191210146121038413866) (lf 286727)) (node (lf 99517413499013) (lf 9150395794262824747036) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 1080963973644107830) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 1130500274633703462) (lf 7449927759) (lf 7449927759))) (node (node (lf 139271) (lf 1026919677798285323) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 1080949679992946716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 8412697192288196706376) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 828743704423596040) (lf 17249018103) (lf 17249018103))) (node (node (lf 118209782145171) (lf 1117018059967332363) (lf 118209782145171) (lf 118209782145171)) (node (lf 846776247694688404) (lf 8855446056262632734764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1646745) (lf 9150621006130030886998) (lf 1646745) (lf 1646745)) (node (lf 3490073) (lf 90169349013516) (lf 3490073) (lf 3490073))) (node (node (lf 1827007) (lf 900803493458673688) (lf 1827007) (lf 1827007)) (node (lf 12953575607) (lf 8855446060660679245876) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 1008889885857349643) (lf 936853188446388286) (lf 4630585349)) (node (lf 127005875298467) (lf 8265006121918684200988) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 1035933474257207360) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507191877809) (lf 16845717546) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1116992771199516683) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 819749695282135084) (lf 1450033) (lf 1450033)) (node (lf 16107839688) (lf 9150620998433449492552) (lf 16107839688) (lf 16107839688)) (node (lf 210014103650366) (lf 7010456377123196321800) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88520954912905) (lf 8486204919017992585240) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331803290) (lf 1117012562409242714) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162407) (lf 7453340366678639755276) (lf 3162407) (lf 3162407))) (node (node (lf 10805813401) (lf 1116976278525280280) (lf 10805813401) (lf 10805813401)) (node (lf 106115557171377) (lf 8265006136212335362102) (lf 106115557171377) (lf 106115557171377)) (node (lf 129757741613220) (lf 1130496975025029142) (lf 129757741613220) (lf 129757741613220)) (node (lf 3162451) (lf 7674755346455666966554) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221798021) (lf 85769020735499) (lf 13960151120) (lf 13221798021)) (node (lf 101166882275464) (lf 981870486714155036) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 9150566950839874437184) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 1130511271360757822) (lf 2023635) (lf 2023635))) (node (node (lf 15944596496403) (lf 1008916274136809483) (lf 15944596496403) (lf 15944596496403)) (node (lf 131954281685164) (lf 864785693569187884) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698569875) (lf 1117012562409111628) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 936849886690279432) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 900818886621462580) (lf 12953526453) (lf 12953526453)) (node (lf 6376054863) (lf 1117018059967381604) (lf 6376054863) (lf 6376054863)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 8486529178191163850776) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 981884780365316150) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846534) (lf 138001058578458) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539301) (lf 107762877497376) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106507) (lf 1026915279751708683) (lf 130854635290686) (lf 106507)) (node (lf 26941055131661) (lf 8486484144393913319452) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448843) (lf 963880277192048712) (lf 5436448843) (lf 5436448843)) (node (lf 974903) (lf 16845979722) (lf 974903) (lf 974903))) (node (node (lf 12147990677) (lf 1080981565829988363) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856932) (lf 94565114150956) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038151) (lf 8265123247394833252438) (lf 14967038151) (lf 14967038151)) (node (lf 3293453) (lf 114358336749576) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186381) (lf 8264961083723387158552) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559221) (lf 1116991671688069172) (lf 12953559221) (lf 12953559221)) (node (lf 17248821457) (lf 1130507969201946632) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 130851816718356) (lf 3391803) (lf 3391803))) (node (node (lf 55528357404677) (lf 8412490002516081475612) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530236715013) (lf 8486484158687564480566) (lf 55530236715013) (lf 55530236715013)) (node (lf 131957302001836) (lf 1130514567882424352) (lf 131957302001836) (lf 131957302001836)) (node (lf 3457393) (lf 114360215797796) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 7674755355251759988778) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 7896026204447548293148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 7896107289032050409536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16108085478) (lf 1130514568285077542) (lf 16108085478) (lf 16108085478))) (node (node (lf 1140957193) (lf 1080962874132037643) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 7084360466799689891884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 9150566955237920948296) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056411) (lf 8191020976244990836744) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768341) (lf 1117024657037197319) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 8412724223781565628506) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 7305676342096147333132) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 8412616101106624823320) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028272) (lf 8855464075059188760628) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848542276) (lf 1130491477332590612) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424585) (lf 114359276273686) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 1116976278524854283) (lf 909834889216999492) (lf 2483200005)) (node (lf 11208532105) (lf 8855301932278463594524) (lf 11208532105) (lf 11208532105)) (node (lf 1477220814650114056) (lf 8043744292016778559552) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1153054011731837104) (lf 1130512369932877872) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570224147) (lf 981890277923356683) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 8412535047308448284716) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 981902372551442508) (lf 6107619411) (lf 6107619411)) (node (lf 17249018049) (lf 84671522357256) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780617) (lf 6641602569237720039448) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651925142) (lf 8855256909476329340980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 745501) (lf 8855464099248444571744) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 130851279847436) (lf 3309863) (lf 3309863))) (node (node (lf 15101075617) (lf 8486466127796380549144) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 8855301946572114755638) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012121219142) (lf 1130511268676403222) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 93469226123296) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 1116978477548142603) (lf 15973417070) (lf 581639)) (node (lf 58827026571307) (lf 85769021128732) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 8855446067257749012544) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 1130525565012131902) (lf 2056371) (lf 2056371))) (node (node (lf 29138736029701) (lf 123151745384459) (lf 29138736029701) (lf 29138736029701)) (node (lf 3557187603) (lf 7896107278036934131756) (lf 3557187603) (lf 3557187603)) (node (lf 1613973) (lf 1080987063388209228) (lf 1613973) (lf 1613973)) (node (lf 3514795) (lf 7231979435594699227144) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8412616116499787612212) (lf 16711622837) (lf 16711622837)) (node (lf 15101321431) (lf 9150666050922397696102) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 891813891221798932) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 1035911484293300248) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 100062672289846) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 1130514567479771162) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457383) (lf 130852622024736) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155085) (lf 819754091852234763) (lf 114362363281476) (lf 1155085)) (node (lf 1351106279510458380) (lf 8412724189696705167388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5167996941) (lf 1035937872303718472) (lf 5167996941) (lf 5167996941)) (node (lf 16712130791) (lf 1130534362313244752) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238247673875) (lf 1008926169741606923) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973740197) (lf 8486466138791496826924) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 81373255860236) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 8855256894083166552088) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 8486466143189543338036) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564843680) (lf 1130517864806744072) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 87970996813846) (lf 3350935) (lf 3350935))) (node (node (lf 11611185315) (lf 9150359765465805717532) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 8412724203990356328502) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929871) (lf 1130534359092019232) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391859) (lf 12349390886) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 12349472816) (lf 1335443)) (node (lf 10846928735012479320070) (lf 8486322014807327686684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117661167575234) (lf 8486403099391829803072) (lf 117661167575234) (lf 117661167575234)) (node (lf 1974385) (lf 1130500274902138922) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 963870381587218443) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8043591158634331406380) (lf 4228259887) (lf 4228259887)) (node (lf 44535388905489) (lf 8855446071655795523656) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105581) (lf 828744803935240200) (lf 2105581) (lf 2105581))) (node (node (lf 1261025489527685140) (lf 6715317487938654404632) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107957911) (lf 1080958476085968940) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586635) (lf 9150593986731289870426) (lf 6107586635) (lf 6107586635)) (node (lf 3178785) (lf 96766418878476) (lf 3178785) (lf 3178785))) (node (node (lf 53328528744465) (lf 9150485864056349065240) (lf 53328528744465) (lf 53328528744465)) (node (lf 175926222913568) (lf 9150620987438333214772) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 1130500273425743892) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195211) (lf 87971265249306) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 85767007469575) (lf 1071964475802632260) (lf 10000343173)) (node (lf 12416589989) (lf 8043681221830785957916) (lf 12416589989) (lf 12416589989)) (node (lf 13490512069) (lf 963875880487796800) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 1130534360165761072) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 9150404810258172526636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761491) (lf 117654858416204) (lf 1761491) (lf 1761491)) (node (lf 1157561459784024256) (lf 7231862342004387381256) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1946378259) (lf 774702703892070424) (lf 1946378259) (lf 1946378259)) (node (lf 106115288719541) (lf 7896071253637961613364) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567305452923486236) (lf 9150621011627589025888) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244331) (lf 7453160227091591118868) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453062808) (lf 981868288764755992) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 8043681236124437119030) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108203214782563297027211302) (lf 1130525562327777302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277151) (lf 891813892027105312) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852274697) (lf 864785690750451723) (lf 107764890763326) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 8265105201110486532124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 8855464081656258527296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1126035161941164210) (lf 1130534361507938372) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516339626131) (lf 7114162183) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 8486403088396713525292) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 1080989262411497548) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 104462731952136) (lf 3211529) (lf 3211529))) (node (node (lf 2214830093) (lf 8486313005409049673752) (lf 2214830093) (lf 2214830093)) (node (lf 9150449853405433594008) (lf 9150485879449511854132) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6510338129) (lf 1130485978969063432) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 7453340371076686266388) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 1116976278525526040) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 8265105215404137693238) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 1130534358689366042) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3441003) (lf 96768029491236) (lf 3441003) (lf 3441003)))) (node (node (node (lf 81000834017446539126980612) (lf 98961147199495) (lf 114362497499206) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 12248998395249496195084) (lf 8043744296414825070664) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781943) (lf 5460866824533992112136) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 1026943867054456843) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 99517816152213) (lf 8265123224305089069100) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040023) (lf 8855446079352376918102) (lf 2040023) (lf 2040023)) (node (lf 3227925) (lf 7453160222693544607756) (lf 3227925) (lf 3227925))) (node (node (lf 1319063) (lf 7896071238244798824472) (lf 1319063) (lf 1319063)) (node (lf 4362592311) (lf 8265123228703135580212) (lf 4362592311) (lf 4362592311)) (node (lf 6778806339) (lf 1130485979237498892) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 882806692101259286) (lf 3473729) (lf 3473729))) (node (node (lf 125905692565667) (lf 810733699934355484) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 9150593966940080570422) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856897071) (lf 138001058660388) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375481) (lf 828759099868315690) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 12349423658) (lf 155653)) (node (lf 12148056197) (lf 8486313007608072929308) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 1035927976967716918) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076833839) (lf 1130525563267301412) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11544002701) (lf 1008905279020367879) (lf 122059750096976) (lf 11544002701)) (node (lf 130304007577741) (lf 1035913683316555804) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 8855401035659521736776) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 5682263782215928414216) (lf 25233924214) (lf 25233924214))) (node (node (lf 100615582834835) (lf 1117015860944044043) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163571364) (lf 8412724198492798189612) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 2040033) (lf 9150611998930776129622) (lf 2040033) (lf 2040033)) (node (lf 3277079) (lf 7010483400919983849484) (lf 3277079) (lf 3277079))) (node (node (lf 1826971) (lf 864774698452910104) (lf 1826971) (lf 1826971)) (node (lf 516151) (lf 8412724202890844700724) (lf 516151) (lf 516151)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 1071957876451164182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 864774695634010123) (lf 882809992917844030) (lf 872488965)) (node (lf 12282290339) (lf 864776895462899740) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 981890277923455040) (lf 1646665) (lf 1646665)) (node (lf 202317723467824) (lf 1130514568553513002) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5436219409) (lf 100062672109575) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353737) (lf 9150611991234194735176) (lf 132506252353737) (lf 132506252353737)) (node (lf 210014640652382) (lf 8191029983444245594120) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 101715094462613) (lf 8043483061248158040088) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 819754093328646196) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 8855473103149164445786) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 12349177868) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516209168) (lf 1035911484024651800) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691389089) (lf 864791189114060854) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757741858980) (lf 1130491477466808342) (lf 129757741858980) (lf 129757741858980)) (node (lf 3178833) (lf 7453340374375221149722) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 1026906483658555403) (lf 936859785516154954) (lf 13221601413)) (node (lf 101166882275492) (lf 8855337961075482624028) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455598217) (lf 8486484164185122619456) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 138003608961118) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 963880277192015879) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8265006130714777223212) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1035947767908483148) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 855785093397463048) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 8486276976612030644248) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 864790091615698996) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338127) (lf 8855473108646722584676) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 84672327663636) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 1008889886529028120) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8855337975369133785142) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1130494776270176282) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 7453340377673756033056) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13490004101) (lf 1008900880973791239) (lf 8191291221909447508030) (lf 13490004101)) (node (lf 1400994) (lf 9150548916650155622428) (lf 1400994) (lf 1400994)) (node (lf 14631395522) (lf 1080969471202246720) (lf 14631395522) (lf 14631395522)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147957909) (lf 1008923970718318603) (lf 12147957909) (lf 12147957909)) (node (lf 819754100241744018) (lf 1008900880974053420) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104422856248573974) (lf 131948912394316) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195149) (lf 108860778528776) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638235) (lf 7379517368183718068248) (lf 103914654638235) (lf 103914654638235)) (node (lf 172627486720026) (lf 1035926877187440692) (lf 172627486720026) (lf 172627486720026)) (node (lf 17248821471) (lf 1130496974085505032) (lf 17248821471) (lf 17248821471)) (node (lf 3506487) (lf 111060607123476) (lf 3506487) (lf 3506487))) (node (node (lf 55528894275619) (lf 7895981168451274506268) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715075) (lf 9150548930943806783542) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177957) (lf 138001058627616) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 1071957877390688292) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 104465013653546) (lf 286731)) (node (lf 125906229502117) (lf 7084369465202851627036) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1116992771199942710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 138001058676774) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 1035926877187244043) (lf 385035) (lf 385035)) (node (lf 8707709976289488486564) (lf 1116978477548781596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 8486484168583169130568) (lf 7449731143) (lf 7449731143)) (node (lf 16712130745) (lf 7305577260705321746440) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429905047) (lf 1117019159478976523) (lf 14429905047) (lf 14429905047)) (node (lf 846777897163456660) (lf 9150593961442522431532) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 2039961) (lf 1080981565830152278) (lf 2039961) (lf 2039961)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 999903581619568790) (lf 7896107267041817853976) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12886466742) (lf 9150593965840568942644) (lf 12886466742) (lf 12886466742)) (node (lf 1035953273856082082) (lf 1130525561656688652) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 107762206408726) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 83569997447179) (lf 12752191550) (lf 1409392645)) (node (lf 126456052375714) (lf 8412580074508629049372) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535120437257) (lf 105560230428736) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057660081) (lf 1130534359763107882) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422724115) (lf 105558217064459) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622125) (lf 7896026213243641315372) (lf 35737416622125) (lf 35737416622125)) (node (lf 16107962577) (lf 1080973869248757832) (lf 16107962577) (lf 16107962577)) (node (lf 1720439936224313406) (lf 7305604282303086018568) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094446217) (lf 702645111867277336) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 8412535051706494795828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 9150666044325327929434) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 104463000387596) (lf 3211559) (lf 3211559))) (node (node (lf 12953329821) (lf 8043744270026546003992) (lf 12953329821) (lf 12953329821)) (node (lf 106115557105825) (lf 8412580088802280210486) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 1130500273559961622) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 114359544709146) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 1080949679992307719) (lf 1071971072872398928) (lf 73735)) (node (lf 101166882259080) (lf 1008892084881031196) (lf 101166882259080) (lf 101166882259080)) (node (lf 1663051) (lf 8412724209487914467392) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 1130512370872401982) (lf 2023603) (lf 2023603))) (node (node (lf 29138736029715) (lf 117653516156939) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466419) (lf 8855301941074556616748) (lf 1466419) (lf 1466419)) (node (lf 1728709) (lf 1026943867054456908) (lf 1728709) (lf 1728709)) (node (lf 3318163) (lf 999900281473581064) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 7084360455804573614104) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288703129) (lf 7896107282434980642868) (lf 106115288703129) (lf 106115288703129)) (node (lf 12913153249393756520526) (lf 9150666049822886068324) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244337) (lf 87970862596116) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 1026904285038542872) (lf 11476967587) (lf 11476967587)) (node (lf 97322144410151951708749891) (lf 1008906378532192310) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359079) (lf 108862389141536) (lf 3359079) (lf 3359079)))) (node (node (node (lf 221195) (lf 1116987273641295879) (lf 7674737355146901635140) (lf 221195)) (node (lf 24741897609229) (lf 981870487788011548) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 981894675969966152) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 1130534361910591562) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925125) (lf 1117010363385823239) (lf 12147925125) (lf 12147925125)) (node (lf 169328347856916) (lf 1116987273641558060) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038103) (lf 8412697199984778100822) (lf 14967038103) (lf 14967038103)) (node (lf 3162383) (lf 122054918258696) (lf 3162383) (lf 3162383))) (node (node (lf 88521223348365) (lf 8412535036313332006936) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559213) (lf 8043744285419708792884) (lf 12953559213) (lf 12953559213)) (node (lf 15101206689) (lf 1130511267736879112) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 6272586621870053474326) (lf 3440955) (lf 3440955))) (node (node (lf 55528894275589) (lf 8486276978811053899804) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953832472922519257092) (lf 981884781439172662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 1130517866417356832) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 130852890460196) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 114360618450986) (lf 1204357)) (node (lf 1368103) (lf 8043600157037493141532) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8043681241621995257920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1966319) (lf 1130525563401519142) (lf 1966319) (lf 1966319))) (node (node (lf 2214731789) (lf 1116991671687872523) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 7379508371979579588652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 8412724213885960978504) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105595) (lf 81372987424776) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 1117024657037197323) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 1035922479409578028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087635) (lf 8486511200076538052698) (lf 6376087635) (lf 6376087635)) (node (lf 3293467) (lf 8191120057635816423436) (lf 3293467) (lf 3293467))) (node (node (lf 53328528777241) (lf 8486403077401597247512) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926223028256) (lf 9150611980239078457396) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848542244) (lf 1130493676355878932) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 130851950936086) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 774704900767711243) (lf 936856486981271620) (lf 4630683653)) (node (lf 12416589991) (lf 9150449837458353291292) (lf 12416589991) (lf 12416589991)) (node (lf 1477224663142154248) (lf 8265105220901695832128) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1085498367919390896) (lf 1130514568956166192) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5570256915) (lf 1008911876090232843) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 8486322023603420708908) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 1008923970718318668) (lf 5839151171) (lf 5839151171)) (node (lf 17248952545) (lf 828750301493461000) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458905) (lf 6715389545532692463640) (lf 12416458905) (lf 12416458905)) (node (lf 9076626847213796245654) (lf 9150404814656219037748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794701) (lf 9150612004428334268512) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 6493929535256949604372) (lf 3326247) (lf 3326247))) (node (node (lf 106113677893785) (lf 963853890255241240) (lf 106113677893785) (lf 106113677893785)) (node (lf 7121298999747529801888) (lf 9150449851752004452406) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13208400242012121219110) (lf 1130512368188047382) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178845) (lf 96767761055776) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1122313) (lf 810742494416699399) (lf 7305793463174249873470) (lf 1122313)) (node (lf 7181017131) (lf 1080949679992700956) (lf 7181017131) (lf 7181017131)) (node (lf 58829979639883) (lf 9150593972437638709312) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 16845881406) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 125351037075463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 450611) (lf 8043681230626878980140) (lf 450611) (lf 450611)) (node (lf 14094467220) (lf 1117015860944044108) (lf 14094467220) (lf 14094467220)) (node (lf 3547567) (lf 7305766411889671651336) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 8043591147639215128600) (lf 1946378261) (lf 1946378261)) (node (lf 12953526425) (lf 8486403092794760036404) (lf 12953526425) (lf 12953526425)) (node (lf 14967070935) (lf 1117024657037197418) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 936849887495585812) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 8855473066865280729112) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 1080963973643862070) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1130517866014703642) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539303) (lf 828755800930730020) (lf 3539303) (lf 3539303)))) (node (node (node (lf 42334217805837) (lf 864790088797028363) (lf 122058944790596) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 8486511165991677591580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436448837) (lf 109958276939848) (lf 5436448837) (lf 5436448837)) (node (lf 16712130775) (lf 16846143582) (lf 16712130775) (lf 16712130775))) (node (node (lf 47830433718291) (lf 1026940568519524363) (lf 47830433718291) (lf 47830433718291)) (node (lf 101716973740181) (lf 963864885371519020) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 8412724221582542372950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 6272568601973985820684) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 9150404799263056248856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 963869283418030132) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1130525561388253192) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 828755799991205910) (lf 3375425) (lf 3375425))) (node (node (lf 12148056227) (lf 6715425576528734748700) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 8486511180285328752694) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929839) (lf 1130494776941264932) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424627) (lf 104464745218086) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597587) (lf 702645106632753159) (lf 1071957878195994672) (lf 1597587)) (node (lf 10847144907794593103878) (lf 819740901202378780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457260597442) (lf 900825485704495168) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129856716849) (lf 138001058709546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 981884780365135883) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8264952087519248678956) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 9150593976835685220424) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105533) (lf 7010438362724686807048) (lf 2105533) (lf 2105533))) (node (node (lf 1261021641035644936) (lf 7084252369413516525592) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 1116987273641803820) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586587) (lf 1026940568922259546) (lf 6107586587) (lf 6107586587)) (node (lf 3211553) (lf 882806691430170636) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 963853888912982040) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421881) (lf 1080962874132480052) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497681061) (lf 1130507970007253012) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244363) (lf 828755800259641370) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 85767007469579) (lf 936857586492899398) (lf 11074084997)) (node (lf 11879620745) (lf 8265042150715703230492) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 8855401031261475225664) (lf 14027399367) (lf 14027399367)) (node (lf 974899) (lf 138001461477438) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 105560230330375) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 7379562415175108132908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794259) (lf 1080981565829988428) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 6494019600652427411464) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 7895981166252251250712) (lf 6107144219) (lf 6107144219)) (node (lf 12416639157) (lf 8043645206227906461748) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 1080987063388291168) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7674521155976508391444) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 8855419023669752184856) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 8265042165009354391606) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526599) (lf 16845553686) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9739988966106397196292) (lf 94563100622859) (lf 7674737351848366751806) (lf 9739988966106397196292)) (node (lf 11544125602) (lf 8412679153700431380508) (lf 11544125602) (lf 11544125602)) (node (lf 99740291233317385788735498) (lf 9150611986836148224064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 1130514570432561222) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 7114162187) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 900814490588217388) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1117018059967332428) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 107761266884616) (lf 3227913) (lf 3227913))) (node (node (lf 1946329101) (lf 810731502924365848) (lf 1946329101) (lf 1946329101)) (node (lf 4228276267) (lf 963869282075770932) (lf 4228276267) (lf 4228276267)) (node (lf 6510338081) (lf 1130488177992351752) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 104463537258516) (lf 3359031) (lf 3359031))) (node (node (lf 8338730055520019054755) (lf 9150666008041444212760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 8412679167994082541622) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 1130493677161185312) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457387) (lf 855785095276511268) (lf 3457387) (lf 3457387)))) (node (node (node (lf 95118293049477) (lf 98961147199499) (lf 122059079008326) (lf 95118293049477)) (node (lf 103915460059301) (lf 8486529180390187106332) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 5682227753418909384712) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777027746147745798) (lf 1035951066443415563) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 8412697176895033917484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761433) (lf 9150593984532266614870) (lf 1761433) (lf 1761433)) (node (lf 3277077) (lf 7674521151578461880332) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 8043645190834743672856) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 8412697181293080428596) (lf 532543) (lf 532543)) (node (lf 6778806307) (lf 1130488178260787212) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 891813891356016662) (lf 3522881) (lf 3522881))) (node (node (lf 125906229436579) (lf 7896017197248293535772) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 8486529194683838267446) (lf 15369543813) (lf 15369543813)) (node (lf 7584211023) (lf 1130507971080994852) (lf 7584211023) (lf 7584211023)) (node (lf 3408249) (lf 96768432144426) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 1071957877793341482) (lf 286725)) (node (lf 15369412773) (lf 810733701947621404) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 8855473083357955145782) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960527) (lf 1130534359360454692) (lf 7449960527) (lf 7449960527))) (node (node (lf 94568470126724) (lf 1008905279020367883) (lf 130855843250256) (lf 94568470126724)) (node (lf 103915460010125) (lf 8855473069064303984668) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 9150548940839411433544) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 5903624711100845686792) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282175639) (lf 125351439925259) (lf 12282175639) (lf 12282175639)) (node (lf 846777897163571348) (lf 8486511174787770613804) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1843353) (lf 1035945569153761366) (lf 1843353) (lf 1843353)) (node (lf 3293463) (lf 7674566187574735667212) (lf 3293463) (lf 3293463))) (node (node (lf 1564823) (lf 8855301930079440338968) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 8486511179185817124916) (lf 516143) (lf 516143)) (node (lf 15369789603) (lf 1130500272888872972) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 104463671476246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 83567984181255) (lf 891817192172601406) (lf 1409359877)) (node (lf 15503515811) (lf 7896071240443822080028) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 1008911876090331200) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192107217) (lf 1130517867088445482) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 100062672109579) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 7084369473998944649260) (lf 7449468967) (lf 7449468967)) (node (lf 131956429430984) (lf 1035937872572366920) (lf 131956429430984) (lf 131956429430984)) (node (lf 210014640652350) (lf 82472499068936) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10805780631) (lf 8264843990133075312664) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967331868874) (lf 9150621008329054142554) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 1071957875780075532) (lf 3227941) (lf 3227941))) (node (node (lf 10625756967207516176400) (lf 83569997873176) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 141300197744817) (lf 7896071254737473241142) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909249589412) (lf 1130493676490096662) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244369) (lf 7674701303260138422298) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 1035913683047514123) (lf 13557497930) (lf 11074183301)) (node (lf 96768164659336) (lf 9150485866255372320796) (lf 96768164659336) (lf 96768164659336)) (node (lf 13490495625) (lf 981890278997311552) (lf 13490495625) (lf 13490495625)) (node (lf 2056439) (lf 2056376) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 963880277192015883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 119853881704524) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 891813890416492552) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 774702705905336344) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 8855301945472603127860) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 9150621013826612281444) (lf 6376087639) (lf 6376087639)) (node (lf 3522861) (lf 828750302298767380) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 8855446045267516456984) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 9150485880549023481910) (lf 5570601027) (lf 5570601027)) (node (lf 131407143297191) (lf 1130496975293464602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457381) (lf 8191210140623480274976) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490135177) (lf 1008900880973791243) (lf 114361960628286) (lf 13490135177)) (node (lf 1417261) (lf 8265123215508996046876) (lf 1417261) (lf 1417261)) (node (lf 14631395522) (lf 1116998268758081600) (lf 14631395522) (lf 14631395522)) (node (lf 974951) (lf 1130517869235929162) (lf 974951) (lf 974951))) (node (node (lf 99516339626117) (lf 117654858416139) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 1026915279751970860) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 136347495776332) (lf 14430134471) (lf 14430134471)) (node (lf 3244301) (lf 8191264170624869285896) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 819738700165857304) (lf 86322065875085) (lf 86322065875085)) (node (lf 172627486654490) (lf 98963160662068) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101321377) (lf 1130500272620437512) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 114359142055956) (lf 3522871) (lf 3522871))) (node (node (lf 29140078338053) (lf 8043555121041219354652) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150531) (lf 8265123229802647207990) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177901) (lf 1130507970812559392) (lf 16175177901) (lf 16175177901)) (node (lf 3408241) (lf 7231979450987862016036) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 7674728333653995716650) (lf 286739)) (node (lf 125905692565637) (lf 7379517370382741323804) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 9150666024534118629430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 1130507971215212582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647175) (lf 98963160465415) (lf 647175) (lf 647175)) (node (lf 8707655931444491223180) (lf 9150666010240467468316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 981894677043822664) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 7453151213295266594824) (lf 17249018041) (lf 17249018041))) (node (node (lf 963870386017198226) (lf 131948912394247) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1499191) (lf 1026915280154820652) (lf 1499191) (lf 1499191)) (node (lf 16711950489) (lf 1117010363385987158) (lf 16711950489) (lf 16711950489)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 8043681219631762702360) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 8486529193584326639668) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130534357749841932) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 108861718052886) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 1080947480969019403) (lf 1071961177267748926) (lf 2483134469)) (node (lf 11879637157) (lf 8486367050803601473564) (lf 11879637157) (lf 11879637157)) (node (lf 1477224663142154308) (lf 1080969471202000960) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 141303419117745) (lf 138001058758704) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5570207763) (lf 963875879145439243) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 8043600165833586163756) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429430984) (lf 1117002666804592712) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249018097) (lf 7453178234893030866952) (lf 17249018097) (lf 17249018097))) (node (node (lf 10268876937) (lf 8855139800492854706200) (lf 10268876937) (lf 10268876937)) (node (lf 7010591510958326464662) (lf 8486322028001467220020) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794715) (lf 8486529217773582450784) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 7674737324360576057356) (lf 3227943) (lf 3227943))) (node (node (lf 15100813469) (lf 8265105198911463276568) (lf 15100813469) (lf 15100813469)) (node (lf 106115288670369) (lf 8486367065097252634678) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365607) (lf 138001058545686) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 130852219371546) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 1080949679992307723) (lf 14899675230) (lf 188423)) (node (lf 1400875) (lf 1026906483658948636) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 8486511185782886891584) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 1130514569895690302) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465171) (lf 119852807847947) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 9150449846254446313516) (lf 3691421747) (lf 3691421747)) (node (lf 1728661) (lf 1035951066443415628) (lf 1728661) (lf 1728661)) (node (lf 3449251) (lf 12349145096) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 7379508360984463310872) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 8043681235024925491252) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195735) (lf 1080990361923174502) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260721) (lf 6493992585651732906004) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 8855464059666025971736) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 1026920777310109750) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1130511268944838682) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408231) (lf 114359947362336) (lf 3408231) (lf 3408231)))) (node (node (node (lf 352267) (lf 1116987273641295883) (lf 108864805060676) (lf 352267)) (node (lf 26941055082509) (lf 8855419025868775440412) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996997) (lf 1008916274136842312) (lf 5167996997) (lf 5167996997)) (node (lf 7986798647) (lf 1130525566220091472) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641530511650192507012) (lf 1117010363385823243) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387137825643986964) (lf 8043744281021662281772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577650887) (lf 981902373625217110) (lf 16577650887) (lf 16577650887)) (node (lf 3211535) (lf 130851011411976) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 8486322012608304431128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 8265105214304626065460) (lf 12953559197) (lf 12953559197)) (node (lf 17248821409) (lf 1130512367248523272) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 828750302432985110) (lf 3473723) (lf 3473723))) (node (node (lf 10773132750418740527108) (lf 774704904928591900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940559313576148996) (lf 8855419040162426601526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856929895) (lf 1130525562998865952) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539313) (lf 936849888703545382) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 130853293113386) (lf 1335429)) (node (lf 56628540137507) (lf 8264961085922410414108) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007083520195) (lf 8265042170506912530496) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085478) (lf 16845684774) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 810742496027377708) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 8486511190180933402696) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056429) (lf 5682272789415183171592) (lf 2056429) (lf 2056429))) (node (node (lf 18143619768329) (lf 6346382606463792283672) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 8855473077860397006892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087627) (lf 1008926170412744794) (lf 6376087627) (lf 6376087627)) (node (lf 3326235) (lf 93467883945996) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293661) (lf 900803495471939608) (lf 53330676293661) (lf 53330676293661)) (node (lf 1441187619047604256) (lf 1035926877456089140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 7010483408616565243930) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 810733698323546123) (lf 999906881764573252) (lf 4630814725)) (node (lf 11879637129) (lf 900805692481929244) (lf 11879637129) (lf 11879637129)) (node (lf 1477224663142137864) (lf 8412679173491640680512) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1153054011731607728) (lf 1130525564072607792) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10134659219) (lf 1026926274868150283) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 819749697295401004) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839151123) (lf 1026938369496236108) (lf 5839151123) (lf 5839151123)) (node (lf 17248952513) (lf 7674566185375712411656) (lf 17248952513) (lf 17248952513))) (node (node (lf 6789122479188201341064) (lf 7084324427007554584600) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 7379562419573154644020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794653) (lf 1035951066711900256) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 828744804740546580) (lf 3162411) (lf 3162411))) (node (node (lf 123708011454621) (lf 8855401009271242670104) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 900819986133090358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400238163494748198) (lf 1130514567211335702) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195229) (lf 855785095008075808) (lf 3195229) (lf 3195229)))) (node (node (node (lf 13745036271621) (lf 810742494416699403) (lf 7674728344649111994430) (lf 13745036271621)) (node (lf 7181033515) (lf 1116978477548535836) (lf 7181033515) (lf 7181033515)) (node (lf 58829979607107) (lf 8486529200181396406336) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 1130534361105285182) (lf 1859763) (lf 1859763))) (node (node (lf 10182728842672787832836) (lf 125351037075467) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 417827) (lf 8265042159511796252716) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 1035953265466703948) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7674701293364533772296) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 8264952076524132401176) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 900818888634728500) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373654) (lf 1130480481410842632) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424565) (lf 999900282278887444) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 1116992771199696950) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 1130525562596212762) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359083) (lf 93469494558756) (lf 3359083) (lf 3359083)))) (node (node (node (lf 80999653353768227677749252) (lf 900818886352863239) (lf 130855037943876) (lf 80999653353768227677749252)) (node (lf 1351106279510409228) (lf 1008892085552283676) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 1080973869248512072) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 1130534363252768862) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 1117012562409111563) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996995749) (lf 8855401020266358947884) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843415) (lf 8486511197877514797142) (lf 1843415) (lf 1843415)) (node (lf 3178773) (lf 828744804203675660) (lf 3178773) (lf 3178773))) (node (node (lf 846764701413179532) (lf 7379562404179991855128) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 864795044384964764) (lf 8855401024664405458996) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913040483) (lf 16845438984) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 828759098526138390) (lf 3408193) (lf 3408193))) (node (node (lf 15369281699) (lf 7084360458003596869660) (lf 15369281699) (lf 15369281699)) (node (lf 15369576645) (lf 1008906379203444790) (lf 15369576645) (lf 15369576645)) (node (lf 7584211047) (lf 1130496975964553252) (lf 7584211047) (lf 7584211047)) (node (lf 3539315) (lf 114360350015526) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597603) (lf 774702701744422923) (lf 104465416306736) (lf 1597603)) (node (lf 10847144912192639614982) (lf 8855256896282189807644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 8855337980866691924032) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 202317723713616) (lf 1130507971483648042) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957257) (lf 1008906378532012043) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 8412526040109193527340) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 8486529204579442917448) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941693) (lf 7305586267904576503816) (lf 1941693) (lf 1941693))) (node (node (lf 1261025489527685128) (lf 7379400274593406222360) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091735) (lf 9150666019036560490540) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107521051) (lf 8855464095949909688410) (lf 6107521051) (lf 6107521051)) (node (lf 3244321) (lf 891813890684928012) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 981868287690899480) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421873) (lf 1116991671688314932) (lf 106115691421873) (lf 106115691421873)) (node (lf 125909316706469) (lf 1130525562193559572) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 96767358402586) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 981870486713761803) (lf 999907981276201030) (lf 13221568645)) (node (lf 12416491657) (lf 8412616103305648078876) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 9150548936441364922432) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 138001998348358) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 105560230330379) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 864785691555921964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728707) (lf 1117010363385823308) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 7231889363602151653384) (lf 3187075) (lf 3187075))) (node (node (lf 6107127827) (lf 8043555118842196099096) (lf 6107127827) (lf 6107127827)) (node (lf 101717107974297) (lf 8265006135112823734324) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690034775) (lf 1117015860944126048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 82473304375316) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 8412616117599299239990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407143526567) (lf 1130534358420930582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 963864884028997639) (lf 108864402407486) (lf 79791760533807327459983364)) (node (lf 11544125602) (lf 8486466129995403804700) (lf 11544125602) (lf 11544125602)) (node (lf 14631395522) (lf 1035933474525855808) (lf 14631395522) (lf 14631395522)) (node (lf 991351) (lf 1130517868967493702) (lf 991351) (lf 991351))) (node (node (lf 12147925139) (lf 131948912148491) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 9150485875051465343020) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 126450951569484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 7453376393276635529224) (lf 3260681) (lf 3260681))) (node (node (lf 10477894764999764770828) (lf 8855247886883911794712) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4228210715) (lf 981883680853688372) (lf 4228210715) (lf 4228210715)) (node (lf 53332689952801) (lf 1130491476527284232) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 7453376399873705295892) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 8486466144289054965814) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 1130494776672829472) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539307) (lf 936849888569327652) (lf 3539307) (lf 3539307)))) (node (node (node (lf 94568470126724) (lf 963869282075574279) (lf 130855172161606) (lf 94568470126724)) (node (lf 95119232770189) (lf 1026906484061798428) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 8412679177889687191624) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 5903588682303826657288) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044238889312274) (lf 123152416636939) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 103916265447573) (lf 981879283881033772) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950551) (lf 8486529212276024311894) (lf 16711950551) (lf 16711950551)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 1826977) (lf 8265006119719660945432) (lf 1826977) (lf 1826977)) (node (lf 35738356211759) (lf 981883681927544884) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 936849887629803542) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 8043591149838238384156) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 1026920777712959542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 1130511269615927332) (lf 7584210991) (lf 7584210991)) (node (lf 3424633) (lf 891813892698193962) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p42798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0a630cc650c0231828c4c6970d2a18ca8c3c70322ff1fe437850c39ad2013c14e809d1bca372c8bf811701621bcc86180fa8ea31bd415f86cd8d9a1d4239bc29d0d260aec89d87490016013c02986bf1b5636d439b90d304b617646db518580da01bc6e35181a30237ea8c1c16d225d46061348e1ca2fb202437f514b8d321a5c0e9828d1b42062c0c3818302fa38ac03782a3229637e46d38dc31bba3814050848f22fa455c08b8dfb047235828bec14b029a01fc0208d94a29736840e98e2b054601bc0be81870316452c6f18dad1c6e123c8bc917d1acd455e0279156a2fb08e47175179809e00a404d8117226f017404891370db1452e6d081d3229638ac0e082a300de05f40c1818703161a6434b828d0d26193c323826922f245f418e838d045a0e3c15d85cb0e92434c35f873704b617646db804f224545e6349808b014245e42318deaa2ff36bc722804f091e02428bec6931b5e013c8bc84631c8145e6151806f0d2612242ec8aff04b61ce436186ef012202846e085231bdd452e00b86990d2e074c14680829bff37fc6b084291c01448e151806f1c6a380c6f58e6904d20284247913a9b431a6434b8da12246452c8bc917b851a074e0e98264a2f3452c8ba8e48a2ef16b420a5175874645ce18e838ca2d3432415d514b9c3245cc71d91751b4245a413d8e2d053e01bc028818b1cee44b404886f10d8e1cbc89e830f229545d68b98e3b02fa37cc04d8d79030e45d48a5d14b071945d6329864704820cd28b9d1231c0e38640df8da104ce060c6ed806d22e645c4050817d1be545ce896818b1ced45c614c8051012244ec378838f0d8e0e34397830f0435448e8b48da104ce09fc1418e2d1c7601bc14b818b030e05f473b8dbf1be644b402780a101221bc4363872f2246386489d913d22df0e3c187838ca24745a46d0827f1c5a01bc1418e3b052e062c73b912d030e36fc027817d1be6028404886ed0d7e1d2413382bb071e448c1c6513fa27644b489f516d90121caa8b4cd8f1b42459c0be8df3012a01ac34c869722d238b4149818b030e060c73b8dbf1bb6053c8b7811722d945be027912d1cb6024414f822f1c3145b611e8d78a2d7202c38751699b1e36848b3817d1be6025403582670d2609e41328e07003e00bc0c18ddb029e01dc37186bf0e1a062c0c384671cee36fc73680b10a4605028b3c6990d2e45961489163852a45860e68264a2bf20243c4515d90161bba6d0cda11c91456e38d81a29cb702c40278e5a9b430984716817d1be6368471d83a3071a0c3c18f831d1b7e386402781c5053e08ec120821b1c0e35e439580290136045c8acc6bf0db201726d0c2611c5a36841348e0704d6363c0218df3047e35e48ac814b00fd456602680a1052e01bc0c58187030639dc6df8ddb225a045c8abc0b10122396e37686ef0de21afc36186c70e361c3c38181a3028214fc07e46c9814201440d0871b0e3e1c8435f86c70d921bb439586dd0e9e024410e806300ba0b042d68407092600ac7328e732166396a8aac21b22a71c148a8c7e10e61453e07d805d0dfe202436c51218e3a202c37c4da1a2421a4c32886470316061c0c1817d1cee36fc6d08e6d21a6399427a84dd15dd453640887f0a2970e8c72451498072020a8a3c6cd0e6545160db8572a287204c3ecc80d0fb1450639980910d9a1bd289fc17f1ced44f60e2821aa2770aec89cc0910e9244de40486eca26b0f442d14da19bb637cc6d086990d26148c4f3913382e644c60b88041010536860a5814d029e36846c7912f808201fa896c6930916121c895ce6521a639b2894c6950c8e1fae1a486908da31b443f551278c9e191c11485cca24b081c868509f8cbe427a891c31d1c9144860c581831cee14646ed47678c3218ca36ac6d50ecd43c6878876883ab07540eb865aa23f0854189511d880215d42ea511ba1f64466886880ea22f197c35450eda1da1da288ac2d122271a1c17691118ffa443e40687548d9f1ffc36787790725443636b87fb0d0d442e1558392a21319b420484dea20f0b6c183510581920bb2881c6af0d21440632f8686a1ff430401050fd8dae1dd287dc66b0d5143e60ce8394a1ef1b5c3ba8394a1eb1dd43aec8110eb91d5e3ab83950d9e1de2879c80f21e320443a950ef859e0bb2573c0f7062927ae582853515cd1fd629b89ea8e171fd432246d38da61c2a876c8110ff543ae367876106291eb640887aca1d320043ab50e7803600742c650e58ce2438e07b84e0a1c30ae40cc839aa1bf0fb4009878310121af286ec6a50c3e203c40887e4a1b719ac86cc3810625435e0e6827d04b9435617d80bb01dd434e1eb8466a1a30d2c867c36b0609433605b80eea1970af4864c72b10121d22863c36d0d4104ae0958068a18b1e3c861c7e10e0943060e781d10cb542fe09990bd889201a285dc1332173111c03445718ae21a8285bcd710a4635d285ac2070b55117e1e8845ea16710e41e7841ca16310fc20e50af888a01a2856c43f083507f610881fd004142ae1ba86a0a1530dbc35050a783a60972852c6850b2a428e3fe87c3901a1f0a850c6590c9606040c18332a13f1a1435387fb213b2044407509b8cc61a1a84cc6650d0d425e25f84c10041425615a8624a1270b541bd8362a123074c116508f892e422a846c499093e3352845c409085d) (q (ReplayFast.packedGroup 6 0x37340c08db104ce098470f825124121da4408875304d209ac6c592051b3a02a490191ff85a20baa06ac35d24121da4408875304ce0b548ff818304c2387c12880d51c1e484e71e8231046a37f41348e3081ab060c13382611c3e01bc0c08db11c7a03541348e31048235ac0c281791ca6379c8bc920f890e48368cc8e4ea3f7393c2448e5681ab38f41338dfd05d608fc11d8d6b1c6203546c5826b1c3e471e0e6826281ab027490381811b6248146ce80a9022a471c8fd80d4a3ff0b54187835d24121da4408875304ce3734130838d1b8e061c0be8da31b82372c363834b0746482c6e48d5d04d2045c175895c86bb0e141ae92090ed220443a98267241a0df48ff82611c3947fe327869723fe0d0419e8b4505d6077c2d29212a3ff193c34b8bb123fe0bac0ef920ea41b0d741bc86530c8e4832904c6530c8e48241bc835d06d20b54906c2d1242e06041be9219241a08c48ff8339176148663298647243247fc86883331661486634c8653168a2ec419e8304a42f099c8e5c2611b8d0d76133835d070a0df48e58dc31b96485632786970b4a484c5d88bff03d247fa909c341067a2d140f48c58a397372c11d8dc904d646b46be435d870a06041ae83790ca6191c1be91cb03be48341188339176247fc1ab8c0d05d6484632f9192a41b060434c86530c8e1a5490651cb83021a6432986470d2a472c906c333176205e41dc51cb8ca6472c19e90d11761472e0c0864f0d2e48345988bb106ae303432f91cb241f07a42d28bfea41b194c32786470d2e0ce41a0834904522d1463385a518be197c62c81e90aee4292904c36506ce0b6416a82d104a2480e9019209030635746e5920b848208fc6e482691b8548261338dcd1ad606046d892091b16469490281631b3a379c08981811b6248146ce804f01f61bfc38288090fc21bdc39880d5227a00cc70782331bf94826136826b1bfa08f47185203a406373490481791bcd48260c08db10136045c903804d04ce017436c86db1012202c39586f9227a383c06a8d8b04da09ac6fe822f1c61035634992051b3a03540a58149002a01fa902c6932409481e3498025004e362c6ce92058172059c0a45203809a01bc0c18187031605f46d18dd71b82026c08b80fb0e0a1f8437980912403121c8cc8dd2a3ff0d041a58b30a3fb0b541c28364901f20444079116a3f71be440586daa21b0b441b2910d0ed147e66e385d91ba547de85b8d5ca3eb2c0c2a38af8a36746cc15586990d2a47d48f3838ca3eb46cc8f286530c8e47ce0c38334a3e3193c32385d10c3147be14b82991c11479615586bf0d321a548f291e782fa0efa8f2c38d045218628d9c261055646cc35f817d030e060c0c586190c2a461430d91e50472171c36191ef1b56356c6dd8297009a479c89c51ef8d8647aa8f6c48b227147ae0278e2b052e44e48f4ce7523cf122c24391991cb94796349864f0c8e36a47048ddf1c2a174402782970142434c89c84871c254756245848723a946ce36391e723c605f410a82610c9e191c8f28097014a028430c8d7f1bda46cc2e84d959b2a044c6d351e7a3c605f413086c323cb0a6410a80510c9e191c0c586190c2a186c0c185d1230a10048f2913923be121c71451e58532014430c86150b5a186c865919aa3c70aac35f51cf85a2473a8edc25b0122457439c4d81a3b636046c251e1822e01728efc6931c4a434c71151dd8ff21cba8edc26f04d637da8ecc71f23af1fe436e4d6f8d2635c48698d6ea38f01448e351d59c26434c70851d3809e02448c381028d7f1afc8e8d1991cd5473e17590f106c947364088768a38b1a4c8b8519584c238928b8c265003e119a361c0a1013a357a35fce39232a1afc05086c3074a37c2361c6bf238a45c40e28da10bb201440388e39053a1a5c34a838d061e44f439686c30e72096c15982b70c66319235fcda122e2471424480710d7e38e2630cc5f0bee3182363c355068e0e3235fc051053a024437686f10d7e1b1c3a4872f233644f4187838d071e17dc16051cb85d6464e8888684a2e3464c7158267238a368424480711c7209940be81bd22e202846f8514b8e72452c15e5195811e061c0be91949b0309a46c0412b807604aa8e4cc0b0bee30128e3c02700b947160478e16a387384c2d88e5ca383202c3725139a2720af28dfc5b11cc546f63498dc51ba616c48698dd08daf1b5c40786a8a37742743e0514d8c8a45343e051b9808601fa8dbc06f00a207148cd825b236b1cb44058738a36700e421f8068a2ff45fc39751b1836e0efa8d7c051233546b60218082a357053c8d4c09100f2469e37688090dc5469601c807ea34712242468e5ca3431bc404847918e661ef43c8519f80a2014c708519d837a09928cdc1c5043946663498462a32b1a6434a86530c8e0cd41df838ca2470f2426e8414a18717641e4852308b9023e6d09195218605f472382a300de459c1308231063a08e41c6838f0316061c0479199224635fc6bd8d8122f2355a8cccde31bf2359c8bc8daca24701bc13580970e6d023e349808f0912123c2469123232f434c7305195a186459c8c9c2611c55464638180faa31f017400280fa8ea31d44048514b90161d2a861d14b0462452c0e98da10d321a540c58187030605f41df838d061e08cc6d790c31c5d46368c38090a1874614861518b8ff2) (ReplayFast.packedGroup 6 0xa492791e11bcd493e12980291bfe1e2440486d903a604040bc804d249e37848f0c09b23c149561548e2ca49f37fc3c687f90de205e4026805500de0a8492a809101361b0c925c2351bc547ae2ec92211be5094e6ff878d0ff21bc40bc8183009a094c1188df71bfa377403782a1249d094e6ff878d0ff21bc40e9817903063874129806f24aa37f2129c1830202074c70e8dff0f1e1f84382878d0ff21bc4187813901aa05e40c281cb045a08bc8cc8e4100e2176492986150b8e186c92a8de7249638c404d825323d5495602682a11bca493e04d80909c030e441604dff8202493c92a8dff0462391a6ffc04d00aa1a4c70190d308ce38041e083d109ba37fc2064df783a638741188df6a4ab04040268183061e493c8bb81d324aa38aa8bbc6931c9e434c2338e4d003e0f0426e917704594956037810102f20a848bc8df0a49f074c080813901aa05e40c18071249e176470f8de1055238741189251a2f237da927c30f0202013492792510b5a448c92985c71c0208c471f52539c0e08c47245251845a18640e58e06a49f01c40e9810102f2060c928861900e2074c02685ad2246171c7268de9249e388a928ce571be638b4927c2a122f14676214840e820306046de408d82f206140c18181009a02340808da51b6236ec04d82a5249e494c92880910de21fe4397913d043646746d552538302060c0808db1054a05e46d2809b011a194c3238215067204e406a804d0d321a541dd8dad0722225c929410182f2015492a8101245f026c3618de2820302340bc81850302013408082a5001e48a408b8d931bde48146bf806b24b61ccc3de922ea4b744f410d914fa33a3782007c04d231e1ef4399821b001e001c8a75255811a05e40c2804d02020a9492d92551bde045c8c787bd0e6644f410d925da33a38a28c7c04d0dc21c1c8c7525b82020a940468179009a026c0498d7f240a09ec6c98de1022a02a489e915301f5495608082a5011a013492a87e10de61cc410d8221001a16b4048861924af123c8965255811a495492b925aa2ff45fc110525b82f237c292ac7210e0a040404681810306194c3238215067205e4349837d0d462ea492682c90c2a37ca080c08d030605e40c2804d0d26481c6f38e530136045c02e86d90dba20243fc86ff0e3e03ec08080a70a86495292ccdeb21a637a292bc7210e0a0134349811701f60404053853f24ab05240a581a2a49b0134349811701f60684053924c811b02340c18181070a36c2929c18102f236940c18db1072206146dd924f2276099c13082551b5545668ac86eca4a301bc0358dab04f635ea927c693090e122c6db90d31b6902360bc8183009a1a4c18892071bce026c08b805d0db21b6c404880b0dda1bfc372924b011a0a6414f8e311c3e098413d826504ce362c00d8077249b052c0a4524b830605e46f3811701360614729804d0d26492c6ce80a901fa137472690d31c9e01c42438090a497060c0bc8de701360614729804d240a362c035920f0121492671883111b59491e8c58710a2bb004c048915d0d811cfe3de873ea2c337e48b08e1a863f0c7c87b5245a48a376a13cc1cd04f149161af8e2c8f0f1fe43c3427b84f609828d3d1a70121490e3778090a483026c0bc8ddea47f02ac0548dc5030236a291ece1b06be38c291dd225073536260a5814f244e362213cc27904c548a608a9228a47347640d052378136024c6f18ddd244e35fa91ac0b101f548ce0bc8176a4630df41c9522f8dea024424391991bd548b6409876b901a1daa915c04d0136068407d918b0e3d1cf63f0873ca45304646d246eb8f7a1baa913c283237148963ff8778a4471ef436552218c56185287bc3a307191da687b87688fff20043ff52178dea0242905cdcd030236c28f2c11305d9152616882ec81ab035490b91e50a92482c72a521f88ce393a90ec2651c3d482e0c086990d2a4874905921aa43b1a6432986470d2e0ce419981d304620d04146837d159515268f28dcd242e035434c8695243a37142a483b707760d0490f521d9b9a1a6434a81d3243a48841be8acb06820eda910c6990d2e488290ecdcd0d321a5c90e9221851a08c46e5521f8d2605ec0bf81b31b46375c1888bed0a822fda2a4d1e5243e15240bd8dc0a43f373432986470672486a2a4cdc500a2485c6e491e51b9a0a6c06a86930ca6191c1c880a1117e311c90d913b067215240c48dd6a3cb485c06a86bf030637248f28dc500a20a6490f838d0c320c3c0be85ad0c2a3704110861b0142432a90fd21701aa060c6e491e50d7e0e3c6e2829900a21a4c0be818b1b8247c46eb80a121a6374c0388487227547968d986990d2e074c8f282310519485e06a92170306376290bcdd90ca6191c0c09217046a0ce472a921b058648761c28ab6a4370e141be8bb0a4330e4c87ed0fd0ed1485e0c086530c8e0ccc90b82c324322ada90bc6530c8e0ccc90b8bb124330e1471e521786fa38f290ac6150b99482e0bc83baa2234444175435d836e0eea06ac35d030603546e552098cd2150c35452038c321afa06ac35d04ce098406a92090ed220443a986930d8e05f40c38183031637046d18dc7230a375c128920b1aba045c4b889bb067a15244ae917923fd0d7606a835d24121da44088775240638c490b823b1bfa0e4c90a521786ba38f2901c0d506ba))) (q (ReplayFast.packedGroup 6 0xaec1608091043a099c30d85f900fe18546c74d918102361a10fc09b022e06840a581a71b121a5410f830f071a1a640c786e9077e062c046804d1b2202c40a780fd0a8636347028d97808602026c8cdc31bae150c07e80a7015236440238301026203ba6c4c6e9022e026c046804d07061b6436e88090ff21bfc38f874d034e06846c48dc905320aec1338269239536260a5818b016205340a780fd0a8638dc6c68d9f05320aec133912e8dd3087c187818b022e026c046804d21ee372c722806d01621ba46fd8029037e0e0c36c86dd10121fe435e86ff0e3e004c07e81a70782135c26e855f1c7e390c21e841a8dd302346e5806d022e026c02682791b12387472d829f0122121c8cc8e40870701346ff400f8202045c04d808d009a0e0c3749179001e373471880b1246a48ac37f814b029e20248f08d8b0db2017c91380291bf9003e1c186e9022e026c152800e8dd30e0c0468101022e026c6e28e0f01621ba49158d971b050e0e0468101022e026c8c68dc51c1e1ba46c183831b2f052c0a68d97225e48a4925c35f1c1148a6133804d04f609fc7058df5053600a415d805d23ab475c3a643838dd2360c0468dc50202045c04d81a10e420e0c1af87e11c121d3c130827b04ce0aec70546e9811a37140368101022e026c0a781a10e420d7c3f08e090dd20984133802500ed46360c7808d022e026c02686990d2a0c446e68e3d243a01b4058918d029605cc8ea81a107761c7c390827b0ff21f8470f86c50dba1c0c379829f01fa024426b922900be004c21284050782106c7265229805208ec6fe518d862248a2080c38f02020c3c1c6918d0622475491452418876106a914d1e1011a3734058818f01e2063408b809b009a1a4c920805f0db2202437f80fd09ae155c2ac9228a483008c01280811b1548a60468dcd0136013402f86dd0ff21c7c91781a2a43b06f40e2921ca3c3063c078808d031a109491491e11ca148a6215922909d639328f0c08d1b9a02c40c780f1031a045c04d804d23c203f437f88090e3648bc0d1923f8ab212a2917c14d029e36741298d8aa3c31a4c26b85630aad4756046830f071a0c446e680b1031e03c40c6811701360134349814b23c2068c38f87f90dba1c0c8ea80fd09ae155c91485631ca148a6212842b085a39347259207879e106a8f0c18f011a0c3c1c683111b9a02c4078818d022e013434985590aae135c07e86ff10121b648ea842509d6393421584a91ca1475608b809b009a018a8c7c1a309ae15642ab518d871e0404187838d06f6383a3c4c13102e1094e02080808203045c04d808d009a094c10f8dc500da48d437f870510121f8436c86f3020202443c48df51bff00a402e47898136013402e8023004a360c913807f1c1609fc8f74411804a4632080ce5d0201087e08b809b011a45e42088dc9043e370c13c87891b8d087e08b809b011a01340df800f231e0a9c3de8ddb0e66087a208d1790822045c04d804d246a1bfc40486d91bfe361c012805ca2f3045c04d8299001d37fe0268117246a1c143f087310dfe202436c809b1bfe003c02e82a7000e00a48bc821f843e46462d68618a31b053c03b51799c5a09e47034dff822e026c3c4c29f001d094e1298699031e02340b98411809a045c20892350dfe202436c87050fc21cc408b809b009a003c02e8299053e0a9c003802922c2087c13d85ad0c3238b2208c117013602340078299053e372413d8dc684a702340a58117009a1a4c6e2806d016248d438187f90e22050412984631c25094e29181019c2a062c1be8e0e811b1a4c0c1818502f2023408082530822383c70a8ddf23c23824130826504ce006c00f814908ce052c709807106fa045c8ea9241034248ac390923f0fc2365c374920500ee360a208c69303a610448ac8dff0f11456603780711b274664712478983a6094c0808179030601343c48e1f1bc2026c08b838701221bc46c987f9000a46426c9c10102f2074c6f08117013645623c4c10102f2060c0c0804d0d261e248bc9229022e37946f38e591b260a8401280b901220524376814b10121b8c03b826b249545e63c482530202060c0269179000a481c07d82a123191e260bc805501361b0c3c48de2a2f305e402a9179245e060c8bc91eb249b013489b51eb85420a5c718517982720354026878922b2095c0485159809a456272ccd7f240a364a3c4c13901aa05e404d809f1bda46648f58dea8823074c129810102f206140c1804d1ca637bc714809b00de0a8420880910dda1bc440487f90e361c0c92683911c8a08d471b4411830a493c8cc8e6884a704040468179030a060c0268693061e094c70a8e531bde074c04d81171c52391403782a10462381401481c122f2017436c88090f121af49278e6921a6119c730801f07820f4411680131cb216b407c84290821493e24284891cc239dc372c5c70c31094e080808d02f2060c026869304a649047078ddf022e39748ea91e11c12098413282670036007c0a484670296384c038924f10161b9403b8d8304f6382c1c8829b2275493e377871d01220dfc0d051e1811a475472e810102f2377c08b81831c1e4904026806f054244da8eac025004e360c9028d969cbb1a4c8ea42538d26094c6ffc487091e122c89686190b8e118c72e4253820205e40c1804d1bfe1e2440486d904a6) (q (ReplayFast.packedGroup 6 0x2340e99185009a398c003848523a117e68f5829b1c3d0886002802383a638aa003c1d31c560a5c04886ed10121d2470082c11caa0e3c8b98e46800b385c37580070c3216b42fc817b0046023402680050442375c6f7806d013638147188e37072236240de81c51b3d38c630a86190d26193c323862b0ba239bc869847d1cd1381604886f10ff21cbc080919b24b9367e1328e2884431bac00386190b5a17e40bd808d009a1a4c1108dc1013648046c68265003e06f4233810100e2374a6c6d1851b8e071408042218dd6001c30c85ad0c2a17e40bd804d0d2601b411087f31b1a0404243848b24b1363604e809f1bc618ac6f647f3837a07143f9422180da001437580070c3216b430a804d0d26193c323809b0ba210048698d8d037a071413291df090e024437887f90e5e0e141104d8d8c36040410e8481090e1cac73388090c561d247008e34800b1bac00386190b5a17e40bd818700460014026920b1bce4874729806d0136483c08046eb800e18542fc81870dd60a9414c829f1c3e1ba471846eb800e18542fc81871c1e0a8414d8e091c161ba61628260800f17e40c3800700af015c15382a91c1d015e70c82a51cad001e73c86eb0bf2061c011808d000e38547298dd700ae396a208d1971cd1015e0468dd700da01343498265003e06f40e684671c0a39a40148489020202442d685b10dda398440486e8800f1bac2fc81870822015c6c680071b3e061c351921c9b3f123c026806d01221bb44048749030e04043518e1f1c62098413385f7057936362fc8187011a1a8c6e640578d2a1a642fc818702f610441dd848f011a01bc02b8dc51b9a37046e481c507223632208c48f0dd602340268693082203546e28d9f230a371c8fc80910bb2434c23386f1237a37441e083d10ff2373c3c6919c9b3f0234026826504f6007c0de8d7d00d6009404881010dda16b42d888091ba21ba636c86e8882317e40bd818708221a8c6f34411891e1bac026806d0122015c37688090dc617e40c386a300da387c130827b04ce10446c54d7f8b9a108202bc48f0dd6013403680910dde202c3cd870f0bf205ec0c3869308c601b4247873106be393c29185d900ad1cc61af8de68dd717e40bd8187011a026c04e80931b82379c6bf8de28bf300146de4101a282087202bc45d002205440a04023800a06246de400f86be36aa002c6530c8e03c4002800f0dd617e41bc83391b3e015c3988093020205fc0118d7f9afe09ec72ec35f1bc10406188837901e202340c6810101620c44152804d06be3644110821b0b5a06f430c82651c671a8c7164d918d261ccc3de87070206150c2a3806303662f9a398c3111b3e02c403682a506f203c4046804d0e6206340808d91037e086c39987bd0dea1c1c048854b02051cc60bf8df0875f1a4c244848d24b104061bc808d031a391471b83af0202018a02bc005001e1bac2fc831101e2194c32383790672367c152804d055602743988057004638cc73b40238622367c1bc86990d2a05fc1dd806300462ec2719c06d054a38cc72dc35f1c5138ce349826504c2007c1338467227612247344057809a0a94188809d0e62367c036808d00ae1a8c89f92451bff099c13047318c3218542d6861b0e6208826cfc08d1bb136461af91611b220ebc031813d0a8228340d78baa9b23387413c8dfa8bf317e472a4d8d854e013404e80910dda1bc440487f90e921cbc160821d0c3617bc2d68c609b130a6430c86150b5a186c10e8731a1920b022fcc0050dfe087c375800f011a05f46e085f90e620a6414f82a71bc637846f98261058e1852398c04d1bca0e8c6f1809d0e6237cc30c86150b5a186c160874d0ff21cbc10e919b229d1fce1328de08e6317b435f46eb800a02341be86ff0dd637340be8dc08dff05fc0c58de68dd700141be821f071e17e472a46e9883a109403046dd81d61352364c80d0fe619122fcc00f000a05f41c6830f00ae0a6414f82a71bc637846f98261058a185202bc04d016217e46f58523090e01b402a925b0e661ef437a86cb0e0e1c54048923502060504361809f00ae135c26e814b1bda37a491b843d037e106c1e080128bf31a4c86984671bd2007c26e826502063784382829f22a244f210fce5302fa37ba080c06d054a01341af813d1c520994130827b037a099c6c6821b0126009403b86eb0e65008e18882a502fe02c4036804d0d2604046f480231bda158c2ab84d702061c143f0873124b5008e0bf804d013e11fc011410182fe01b4026869321a613ac6f5855708aa158c6f6809f0047024437887f90e5e496a007c0051bbe05f4707837d000a377c0bf8e151cba03c40be8e0f0ca6191c19c808d1b8a01b40268693001e386430a861b004638241328261003e099c2338e130a46018c1638e0b013a0a6c3a840638d260e145d44023800a377c0be8e0f011a0d7c6e2400f800a377c0bf8e1502fa001e3518e0e800b003c0808e170316045c04d804d0dd2362410f871f0e421fe43f086dd0e061cbc379874f00ba045c026800501fa135c08b809b009a018c212800722c238dc14f919b09ba16b42108e32800f009400380030046026c02682991b3e0b04048821d0296186c2fc86150d91087e3748117013601340d0814b043e1bfc38288090fc21b643a486f30e6201740118003000e00946c88d9f8532) (ReplayFast.packedGroup 6 0x62c00281d31c3e1e346f04da39c4636761af8e4c9b171fe4362478fa3be12247164739811a00140e99185009a024437887f90e061bb4404871b000e387c6f08dab1c5a368c91392508e0b023c003808d000a074c8c2804d01e21bfc382818d0e72368415180910dda1bc440487f90e361c0c09e878f1b76362c6f7478f827a00140e9808f01e20234382818d0e72368415180070dfe461434985231b3a434c6f5878f1b6d3676047808d000a074c8c28de91b6a1e3e08b91568e73001c002808d031a45d404786e51c7d1c16002808f03a603c40c3835f02751bfe34986ff24ae39849278e6e8dff1854372862b1cc2120472f44158d2644aa209c08f000a1b94731413b8d26393472990d30a46393a078d1df0a4638a2047c08d000a074c8c2804d011e104c0788ddb1b8e3974151809081e303c409d43af8bb2393a10fc0b11b5503c60788dbd011e100400281d30d26191c328818f02fa05fc10f8e1f1cae1ce46d884f509ba393c2ec852319dd04ee09d80f11b7a104c047808d000a074c8c2804d082a0ebc048870508021a4c323865109ea06346ce8da0875f03c46de8007011a00140e991850dde202c387814101620ebc6d84415827603c46de8413011e023400281d3230a013409f841501221bfc382c18b1c3e0a8c72b46ff800a074c046804d0d2606346d082a31bc236ac71484dd0a46396c712870508ce1f841e083d10f1e10342148e20882b36f434986ed0de220243fc871b0e06105429e818b0dfe367e6cf8117231e396a20ac6f10ff21c0c37688090e3603c40038005011a01340c691751bca10546c5c117034245bc91a441581e21a4c6dd85231b6e119c20a83d11b6503c66de8413011e023400281d3230a013407881871b3e387c72b82a301221bbc405879b0e72430c7274739811a00140e99185082601346de808f1cae387c15180910d26119c20a83d11c9504ee6de808f0802023400281d3230a013434986470ca204f409d8739031e05ec0be817f043e36c427a8e1f1cae13741518cef0bb2381239cc7390316023c39c8da1030e100400281d30d26191c32884f51b1636761518dab1c5213743048cee9b171ce40c38007000a45d4209808d03a6461402680910de21fe43818de51b5e396c26e8e448e73052c6de8413011e001c046800503a646140268e1f1cae379c151814d029e02446ce8d8b0dde489c897880b1bfa099c36087391c01399e04886ed10121b640304e5d811e02343498e3908ce10541e88dce9cb7013408b80fc9b7b023400281d3230a104c026808f0e6e024437887f90e061bb4404871b233238e472d8e2d227e37846d18dbd000a074c0a5814d04a6366272dc08f23320d7c71cc00503a60234718c0d523f2376a6fbc5d908b937ce04181729b7b43243c6c08d000a074c6e3804d0f19368e00281d31bc202346e3804d1b0a053c3518e290f1b06246d58117246a0dec0d047378542495220ac6ed10121b64026802b08520182209c08f080210468cc8dd6811f001c34986150c56023c242847f08c6399a047c0070c2a18ac30c85ad000a02340e99185009a1a4c0478e2b1ce20a8421580910de21fe43c68463081e0f24735408f800e0014046808f1b9a45d46e5408f800e185431586190b5a3954738817d030e062c2158df11b7a023c73a421f8dfe087a047c0b1011d0ebe8ba8dae811f013408b808e800f001c71c408f89ba03f48628412800f023400281d3230a0134349808f0c3216b42e383af0536001c0bd817f23d2024437887f90f1a104473a8dbd2246137473584150782119a208c08d000a074c6e8835f1c45001e0038df0875f001c6f8817d1ca9023e003808d000a074c8c2804d011e17e47188411000a074c04785f9000e02346f983af0e6e39746e043af89120eba39bc08d000a074c0bd87371b560d7c6d14737811a00140e99185011e17e4026809108221bb440487490db205ec0038df30d321a5c39b8e1d1bee08c4014828d057601746c081152306366239bc08d000a074c8c2835f01aa095439b4df3811a00140e99185009a37cc716817f1cee44b404886ed10121d24929826905751046026808d000a001c04781d30bf20df472d43af8d260ebc2478410a27f05fc864c6a31c511046246817f082139be8698e689cb7074c8c28e318dfe379c6e68e571c3e394c0bd920f1b62024405886ef10161c3c3cd8e050bb2148c0a0845b8a72116a702d20f01221bc43fc878d0d26393c8bb90d3061e393426e91d29c0300140e98e1f011a4614026869300520704009825b0782176490f4007800a001c30a808f1c020e4472a4e01800e001430a808f0d2a1a640c783bb1c0238140e985f9011a396c922808d000a074c8c2804d1c61396e046800503a646140268e571c6317f489d4e059caa0ad430a800503a60234702921b248a08a46304e05800a074c12a8e2a9c031a5434c818f000a001c30a808f0776074c04686931c0238146248c6504aa38b46e38e1f0d4604fc09e83851c5206246d58117245538160e983912426387a700c00503a6001c30a808f0bf21a5434c818f077602340268e01230a1d446328607248a395a700c3911cae3804244920c9c03023400281d3230a013489c40078d2a1a5c00386329baf468c73284851cd9367e72981891b611bae3768090800f001430c85c70c36)))) (q (q (ReplayFast.packedGroup 6 0x146b882411c81003e0788057001e1a64329864f0c8e087c19c808d02fe04fc13c827b04ca05cc00f8415075e01b400286931ac6356c6bc8d5f1ac2355c0288311091200bc0a78095143a46ac2298a14882b04fc132801f04c2099c13d82790c8e03c4007806d0c9e362c2e68441083904fe1af8e2a811b194c323821f067203c4007864f027e093c13d8265003e02346d983af8b9a42c2046c4010c9e191c2e6808c843f03c40078189043e36cc21f83af002e099409f43af8c9e191c03481091afd04fe1af813e843f06240bd80f1001e100434c86951b6610541d7827b02e609041dc879b043d105632986471b0503c630a80f106be1ba471240f18c2a1ba4078421f80c604f46de40f1843e18642d692210e6203c41af84148bab0b14042441582fe01b47138de11c1236ac23e80a300a20c4420940f18ca6191c10f83392442003c200818d01e210546cf8062882b18540d682c7010903c6382835f0d26389c7048d8501e211b41888bca843f18543748189244205ec0078401043e0ebe1af86950ae61a4c7138de101e238a42af838517cd087e32986470662090420a400f801e04ee0028d8e801f191c8f8864f0baa194c0078e131cda470c1d791f11cda06243518e68801f47c402b86470c9e17546eb919f00da1a643298bd90672087c0bf8e79001e093c13c827b04c209940b98267037a1cdc6bd8e111b52377c09d8df5079202c40a7802f012a004c37380769af70c446da8da51af616c404a81008e6f385c8df869317d604f450d400f8e6e003c925421f8ca6191c5ec833923e20d7c6dd821f04c12f6632391f10d32194c34a817b031236cc120833107721e3c03143af867236dc1888c0506be0df42f88e25175e0ebc603400f8622003a39bc35f0e6d1056002835f1ac9023634a86970c621c1404684150622385a20acbd90c024722046ce1906221a4c739808d082a11b45e54d8b800a35e42448d6300a2368a5ecc69317d630142298bd0843f087c6c98d8a843f191c32785d51c2e194432384f50d26147c5f58bd9237e087c7324dbd86fa28326d9c0051af236c63518d749b170b0c03146e79b161b9a382c6930e0a36e46bd846d070a2f2a6d1c0051ac635cc6b08d57054a00bc23680991b3b469c03d4d938a461c141888e149b1f363c6b547378d26193c3238e230baa1cdc28f8bea9b1f090471e4d8384820cc23f7c0051abe028c6b947318e620a8414f8e0e8e631cc470f479b861e001403191f7048239043c7c5231c891bf63f086fc8e731ce46df478d894a18e22fcd1eb0bf2386a39cc5d91b551cde71685b11c111cc61528e088e1f457c36c46ff8fde1dfc3be839a80c70df403146ef8722018a22dc6931a5218046924413a2fe0242208c29f22790ebe16382608443202c3cd413b9c1209ec6c1408f8122461c07e408d9c5a09ec6c7401185360a9470540099b42395a003c69308cd00160468007013a027c0028dc91baa46649108e38800b00240be8007013e0014110835f1ca2393421e856d09510016004817f02fa05ec00281d30022023c6dd835f0275087e73b84dd1b7d04ee3288647080213d43498e531b62395c26e9199075e33ba047c00902fe05f400281d3011e0d7c72985232419023e71485231b250046004817d000e027c04e800503a61854008808f0c5648f2047c35f1ca1004670d862b1c4d0026003809d013600146f1800922ea3792004c007013600140e987311bc1001e002808d0d26023c0038dd121a61b9471c4007811e001c046800503a64614026813b001205ec0be817f0e6e1bfc04886ef10161c3c3cd8da30dca00440a08739043d00463498da321a636ec6f4835f1c9e176422d40098276023c046800503a6461402686930022062c0c48737082600246d990d308221ce4387880b0dde36f40484739828202c46f74411800a023c0c58737011a074c8c2804d0f1e1e340484009882600440c5869302961ce4004841121a636f2004c14b0e72104c002808f0022062c39b8189027602340e99185009a1a4c04886ed0dde202440586d90f3637a46ce90d31bde0d7c6f38e4f23c2045c6fb800900bd37be1af8db08e73104c002808f0022062c39b818903a61e3c39c4413800a00443728db2802300140e980110826023c39b8da10546001c8ba8e1c8023104c0028007011e1bfc09d808d03a6461402680911bde45d40c38da1011a00140e99185009a0244377880b0f3604ec3498dfd1c02434c7028011016237dc6db4e059c0237f46f2869321a6023400281d3230a013404886f10ff21c0c377880b0f361bb440486d9027636bc72d811709ae38146fb8e409c0b01341e080090836109402f4e01811e38fa6fec00503a638726f7c6ef10161e6c38791850d2637bc0a080111b760d7c7268e5721a637dc7274def829636ec1af922f1bcd37a61af8e569b77387c09fce331c5104ee047800503a604fc0be817f0276367e1af80f08e0b36ec2918db6882b39dc2918414827f023c00286930e0a062c39b813f1b3e36cc86986e51b7b0d7c8fd4db38316023c00281d31b45367e0e98e230dca1e3a39bc73705420a8c72686e51cad1cde0e98e1f1c461b9439b413f811a00140e99185009a024438285330f1a1bc43fc87030dda202438d818b0a7a1a4c09f835f1b3e379a3c6c6f10ff21c0c37688090e36) (q (ReplayFast.packedGroup 6 0x14a2295c6930a5514b6349852c8a4f1a4c2934011889a004237cc0051add1bd61eb841a8de700fc85d46f1800a35d2377c0051ae51bb60028d708dd300146b646e5800a359a363c0051ac917e60028d628bab00146b04553800a356a22dc0051aad115e0028d5c88ab00146b54445800a35da20ac16d01010ef640586f901ad0ed691c805c863f1fb43a2427b86da0a3210fc0390101035639e871280470ef434e83b48023003c0c1800f00220e34349864f0c8e008c06a82c90c2a34a42e681ab1b41035601180d5001e004410f4023801e004487b8dcb001e00441c6864f0c8e09ec1648615004509ee007821f831643dc3c74011801e194c323801123e506ae2fb8d2282771dcc3cf40238b9a36842f8845a8023003c0be80710316004409d8241061e008c06a8011001e0e8c0c5817d05560de400286931abe47dc6b28c4706c20e4c3bb880d0eaa1b1c19e89bb23ca2dfa011c011001e062c0be8071004604ee13c827b04c2099c12080051aba357c8fb8d611aae02c4017814f012a01dc0a086e301f720243864023801e05f412080051ac6359414f85d9004635e2008c00f063e00141208d5a801f00440078e4081e344f412a9168801f03c40bc800e81e3004471e800f035600441d780710272194c32381810666035434a8699076e018c22a80f103a608cc2fc80fb0bf238bc6f2804f01420e448c0913a81f701c40c08da51b5a154c1c8844481e3003c09c86530c8e0604008833301aa1a540d58699076e087a008c00f02f20042048c06b012e09bc01780768023003c0d58091000a35c411c8e13047e380c0df8e4f002206046db804f0622086c39588090e9238d409c80d51bd602841c882bb04aa099c8ca409181f608e411f81791caa1a5434c83bb030206f43298647067203ec038813901aa0044031845508ae114c2a980f11bc6377c6ee83110fe6496c39987bd0dea1b2c04880971cb202a420a40f1802206040de80f1240a17540508391012244ec3768267101209848d2871b02961b92078c13b01e21ba41c88d8122751ba66c38df91c3609b40178d9c8dcf004c91187328dcb06840898d9504d236622eac1bd1c16366c6fc9249037e455421f4553830236946d68da701420e4489d826704d209846d540fb80e204e406a8181000a1a6432986470d2a35ac6b38d5b02f20a6c02783bb0d86357c07d839104c2074c133833922761154377444583a6014c45e8db50dca1ce207dc071030200146b386c31ab6357c0278391088a35640548113030a35d424380910dda1bc440487f90e361c0c0d380fb01fa0c3c29f8062888b00146b28d670d321a4c34b92051aae0a441358ac3030a145c6ba443f8152044c07d41ab800a06ac11a82371ad1105601980128357003c0bc81aa875f00146b441ab800a06ac6c7421f843e018a0d5c00f0356090434c86950772003c0c086530c8e0ce47208063030204e406a821f88a636bc10e83111c1908761be8ba4837b013c0288da8835706040028d631ae2356c1528311004635e40c28db0804701c40288005244235cc3f7847d01221bc43fc872f2322088c0de81c504ca3592007c005001e008c6ae82391b95008e007800503560d7c011800e835735ac11c8e3c827f0414063413b814202546c3400f801e3762084c01700d1028e01f90ae801f3954007817f014639e43518e7480af09bc04b913a801f028c007801100da1a6432986470d2a0eec02b8e131c6a39b46f580510722028409d8e6903120ce490d835f0c0e17c47128dff0ea1015e00780570312194c32383390d2a1a641dd810880af003c05180571c761a8c71b413b8d4639b2084c51f00c5015e00780a31b6637c402b8e190d46385202bc6950d320eec349839100ae147c62385f12312312202bc0a100a200440368e7724ae148c04880570dde1bc418787f90e5e08fc10d81bf1c0d03fe028821c81e31a6434b916304c1028e34b800f027e099407881bd002e004432986470d2a05ec30c8615067216b4051817f02f600146b18d751ab601441be821d01620c446c840f1827e09940de800f01fe03c470940ff8d2a003c34b813f04c209940de801f04ce193c32386190c2a04240c480ff027618e42e8843f215a154c254413b800a358c6af86c300a20e446c440ff8b5a06f400f80170022001432786470d2a1a5c6b38e0b1b5a492402880b1044618e42e88733087e42b43de806909ae1c1c08880fe82131a5434c83bb003e005c008806d0c9e191c34b818d035604ec31c85d1087e42b40848068827700146ba8487027506ae00f80050c9e191c34a86971ace38dc29186390ba2018c08690ac827700146b18d5f0d8601441c8913a81e3014471a8deb072202846c440a3a17e18e2046c6f30121015e34c86530c8e1a5419883b700c5003e002800f1b9a374c6ae8dc500e2014415280571c62376c13c827b04c209942448dc31afa099c00b802f011a367404c80951baa42fc6e0408d800a3574238846d1b9e375422282c50955015e6e282a500a2374c03892210c3237542d6847d011a09ec1328d7d037a015a046cdd32442375423e86190b5a47c46e280051aba194c3278651027602640518d7d1b8200e4046817b01e104ee15280511b19003e007813a81e306ac0b68069047a031c20b81dd004102362ea861480af0264080400f801e) (ReplayFast.packedGroup 6 0x46479e47658e921d926abc5e9041a355c1824f038b06174277ec29902013be687a83949de306fc3d3c2a701fd1e7625187b50f4d00e601c80688f0f11f4234845907da1e1c3ce47bb8156054c0a041038162040a31bc3df0cb518d631a869b0c6d1c96058814d02261eea307c7250c1d39e61fe80470b5135966b286889cef0f7c2304e758e621d4a739c13906c939c63fe87c30b2539be33086829cdb12ec33e865a9cd71ae48634e698c820bba732c5790b250cfe19f8db69cc7130c2938d9b09e936861f4859286bb1a7c34d835c8c27184c6d04e6186ae388a72fc69f226539762c185a29cb717c46ccc5791b32176a72cc2df01be0c2a72bc5790f821cc42ed4e538bde15fc2ed43f387e60fec0104e5187020e52727c045010d39361db82ab0c41392e81d8ed10852410a720c77f0fd138ee3398e229c7315e42ca8d919b221f2a71bc1ff051538ce0ff830c9c634014792826b203538be3d684e09c5b09bc7874e2b8932187a713ce271dfa11a477c4e2788da11c47c54e258ce61a42711c6b30d2138860dc83be9c3f42743534e1d8bca1a8270dc7fd221e152270cc5951c2f1ccc3ac4e15859e034417647258e4a485a709c385213d38463fe8e0fa21e47fa706c5790b29382e12a85dc9c1319c45734e078da2187a702c25506d217746fbc73d0edd37d66fa8df69bff19946ff4df59bea3d240a98f049c071dac3af4e01a1d620526fbcdf71f2d37fe18a86870daa201a6fec157029a3c0a6fcc70b1029369e1b68da69bef3d040ab8f009beb05340a78ef083b307640ed865a9be301440df86bc9bdf01c424386ea9bd30a948d04de78cce1a9a6f2c52908bd0d861b086c89bc73c940168f58807b00f40344de18bee32c2407c80f0ff5377e2bc90a49bbb166c6edd0a30d0913ce26284f307b6196a6ecc5790b31375e3108dd58da2200a6e8cd652131373e2bb857f17fd373629184589b97171c1164dc9813e0e0a047c04f011d371602580209b8704cc0344dc18b1236fe33d865a9b7b0a5c0e0826904b536ee30e82c09b6f0b6c1b983069b6b1a7c0b88db38ace14a26d8d0e90ef136be1c2911a9b5b15dc2ca4dab8b6a36a639787c09b4f0b0c1df4da581c20c1a6d1c1ff0609367e072834d060d367635986a09ad7130c294490d8be21a9a423cd6b108e14144864d9b87ae10726ccc5930efe1f6a6cac6af0d41364e2f286388f4335643d0847a9b231d541754d578cae16a246cc7fd2201211e42388d891fb12f426a488d86fa0d9a423d1010ffa355c47e876b0a7222344234d8f869a0c326c6c67d09e9362e35b82c90c65362616480229b0f0dac103830c9b071ad43504d81859e0e0418a4d7f86d61a826bec2db061135ee1b583069af31db48748548917714f429448a38be2177a446c06d00de0da48fe836705a2228c1bc837d111a22ec19d83730d7235de0db83b88f431cc43d04d758d3e1a743184d738d6e0b241df4d7181d213526b7c5870b0a00826b6c4bd0a4d35ae6ab88fc9ad301c403785de9acf06bc2b94d65a44a0e526b1c0eb0615358615a82729abf0c7c3b74d5d8e8e09d26adc2d106d13566038806f1015355e29a88d897b31ffc3ed481185860eda406c7ff0d0d202e2bc85e090130f3c9204801808a0202387c70f00c11fe68be86e28fef130c29347b384d207043d945c3808a020a2dec5bd0b86196a3f9c58d0cb51fc616180828fdf0f6c1ec865a87670dcc18243ad87660eb435047ed850a020a3f1c2db060918be22080688c5b18bc31686a08fc315dc2cc428380860a0c041473b8382096c39d81f08fbb0f0c20647d7a3b2068a3e9c2d106c51f4623b80788f9b054c06b428985d6443c3bb8392850f0a2414386a08f8f007c1ff47c581ae03f48be86f68f7f1bac8ad47bd8036084a3ddc0fd248e05023dbd0c104251ed68eb8060851f0f1c2c9428b851e1a7c14547b3852e452c12d47a58f4a128a3d8c01b017e0c1c10947aba3ae01721eac77107290f4e1ea83d30cb51ea63ae87528e771c9c39d47918a62050220ac04108290cde8ee821a865f0cbc3268336881f1e4420740f180a203c202bc06b00ad1e8e0358d9c82030144080479f80a23622209c05108251e6e332910c8f3300ec85e4797853e46da3cac00523ed1e4e00290b680c30134030405d809a017202fc04d00bd086e028821a80f701ac03d425b80de096a0a0c06d0281103e029840e80ef01ac03b440d80a61032111c0510445040e027810281fb013c07e445980e2116203cc06b00f11176038845c8e172004385478f90021f423c2c8010f611e0640087928ec320043b0477f90021f123bec80d0f451d0e40687428d8b1fe436247278ff21c9a37dc7f90df512e640484b88dd7202437546bd90121af23b9c8090f311dc63bf877c8eb71dfc3b847558efe1d6a3a3c77f0e8d0f363df83cc8e931efc3d947458f7e1e5a39ec7ed0fb91ce63f687d28e6f1fb43ca47338fda1f1a382c8110e091cc640887d68e5f20443e6472b8ee61ea2392c7bd0fc51c863f087ba8e271f8439046cb90161b2a360c80b0d811c3640587848e0f202c39246458fee1912382c7f10c8914ee3da853a8d971edc29d44b98f5612e21e6c7810799004e36580128d8b1b1400946c18d82004a35ec6bd00250ed604d804d0769104602884108e07011c86a45298d26))) (q (ReplayFast.packedGroup 6 0x157484e90faa5a34b4429a8537149d4b5e96992d5984e14e451552d38a6a14dc51252d1999a14e453952cf8fb61e3c2da52cda59a2d8429c8a00a59b14d429b89faa5972d8c29c8a02a59312f4963c04b258b011c26a51358bca44d2961c357059209128a1c601252a450c6f352c1a1d24a62367c6cf0d090a261c082889bb7376c73252bfa52a450c95b52bd836a05da95dca77257314bc53651fba3f6119295bc6010cce1a9286ac2cf21a94ad62a186a4a56310249588686a5671cbc3fd52b190061ce42d952af8aee1984852466f859e19bc38252ad8afe180491152ab85920eda954ce1705e14a9e7a09260a54b19ec19a52898cf64a22951c1e92223444484c52a18d5e1faa94fc1970326255a3f5c6770fd54a760f48aaca53707a494cc2cf05d518de1ee8636a52f077c86452958afe18042ed5293831e48aa948c2cf25014a3e2479138a51b0b14146528b85560a32944c2290ba14a1e162927aa50b18045a1524b8702492a941c3df0b194a060ef82eaa4ff0b1431c527d87ae11828fdc3df23f50f561ea881aa4f7080c14651fb87a247ea888c2cf222149e60cb8193138149de1618245048e0d54034521f86da487a93ac13d147d48de91b8686a3d347a45165273832e24b2938c54319d949be0c9926aa417482c3b6526d86820cba935c3811ba149a616782eea4cf1ac4350526585560e6a91dd23b0d0d498e1628294a4c319ac1c086a6a4bf173c1148b30a4bb08a42e7525b8afe198486a5259a1e21f4a92bc37d220243b43e9513587be44d20edc1db039a16928dec661237a394a92ad24524a7482c40a5251a1e61a9a927c5f7213d492e3ab90eea493197c8de52478fce187a8f5c2c323d5491633385f70d49490633985ca995317c43008ca8a47b03dc7c24d398be2180469c52398be218045cc52378ba61ff291ac4c70cb548be300909ea4571ad42b952299ab643c48ff5223881216ca2f1c57f0c02178a910c5f12231487e1618294a43b329c656521ba13a480290bc5f1213d43ae8759098a427228c2f8920f8e7a205c353520d841e16a2905c7ff220148062fb8de6a3f7080c2d451f986fa473a8fbc2030b5547c632f90a4a3d7080c14a51e9832a26028e2c19d123110f621e85cea34717c47095189870a47f48c0d22d0d4d1e7604f879c9b5f19ac6d747b1816e1ec28a7c667229d1e1e1e287869b7702946dd4de980a237a23e6c491231101ee05587cc805f00bc03d47d180a2460204cc0990fa11e3635a878c88fb11f48d14da586e636928bfc02d22fd367e1b58d9e9ba70e0487d4d878696361a21fc04f087d371e03680711ba601bc8e28dc6867f038419f51d18a5e14d446748798502474241ac06b00de212c41a8879108947468e88082a3c3010c10951df88c611848ebc4bd07a213528e8c01704bd472e036806f1ab547262758808a3870aac1dd51bf83d209d26aec0c905e121e66ac81e91aba1f7a3d0d1cb10f2470c44991bf00e201ac43e8499239221d415a88570bd2222c44883e90f4147268df82ab10fa14e441b91c9110e0d741bc806d00de474444a91010ffa1dac1b351d1a392141444351cb8a06221c8e4c53510f9470e44885e5111635643ed877f0af221f42c983e910f214d42818886a37f01ac03791bf1126179c2f288571122222c6ac87df0e8e09ca8dfc07100de224445187d90fce1f7c3a387db0efe2244035806f04e6215c2f4888b10fa15e42c984750c4946f65ec8686a36f18946ea8688a35f36b42ca857919bd46262159188994f17dc2f88ca6a35706fc152821aa34f12f429451a58b16008288cc65f223140669039018a3470f1423484589aaf0dc46ab519f86ea448e35a9122a33b072c116519b8bee1a9c40a87610f1e0c4c32085b49b5715dc6d685f71b55465e383872c9ce319842bb8e710d091e9e2d887a6a32b148c75051938a52119a88cd1190d49451e8a380fea323028404747d78136009c3eb43bd877a1c028c7c5190281463615a839aa31341bc216907aa30f08ec2d2518581361f5a3d5c7ab0e3d15ae2b586a0a2ff055c8bf518180de0714360517f812a01e23e6c02d0f9945e606b86fb0e2145de1f188fca2eb195426a51738976135275ec2991d7945be6ea861e9d7b0a7c75e47d7822e1f5c02e407b84de01ea8b4c5e51cb9458627b84a8a2b706fc10d515582c602028a8c2552125453e2fb85b2a29717dc1c08de6a18f431c21751419d163d4c2158f54a27f196432684f4a27b0714080512d83d20bc470b859aa2570a7c8d7480f901e4402891c5e70d41446e8c990eea22f0044376510d9f7a10ac7dd50f78fae0e0a875c7fd221e43ba86ac6830e0a1fea864c5830b49431e3a28804a18b1164110872c8ba7443c17845cf8ba619242e750c3804a44da7bdcf7b022e3ee285fc1151f1d42f673886889dfb197c3524ea9837e3bf2743c37d222d39fe88782ea9cfb15dc2c94e1b9c361a2273dce7d1d0e39ec0a78e849cfb39f473f81531d5139f60ab814d1cf942ee0f4859aa16f1d5c2a450b18bca168a857c6d922be1032856c677068a388a851c42b207d3e5e2f486a085130b3c1444f6f9b2236b27a3c6670bee437274dc1131d353cde7a3811702323cda7a3cf47022a3dba748cea302263a427c5cecd1f0204547ab4f49870243ec7a0c3931e7b1dc440d4f05822e) (q (ReplayFast.packedGroup 6 0x526e12a8b9ea933169432b85850b0e0c2ca4bc0db0041525616e82df004152361b983f52919524e17082e30041524630c8634a91f1ad43b3548d81d651faa45c385176952262a18cf2a3e747cc1985487801e52160be9483830605c2a40c37d0d5248b41b3547f9cb20c2c16e8020a50b4a145a2547d81d60c320edc1db04c951ee0a1816ea8f319f426382e30cb54426259854722111aae3558de71a4e150469d40e181c20c32a3bc659066151d61be918106cd51ce1be86a6a8e31264845546f86fa0d8a4d6c9ad1372151c4d7546d828a14b2a35c10d1b1902f63b08814817702ec05e865aa843197ca105469826a05daa33c17f02e151968ff837d24b1518e7089100a8c30df4900545f899614a2a2ec37d213d516e5b4849716b151662648460a5cb07a4972545790261f0c73254558cf21732a29cc13174603dc4bb54519762261407b8c3aa89f31d42988c8ea89b15e46d04e7f83d239faa25c54726cd51265c094478a622da2a22c53116fd510e2e18176937f26fc29889aaa883199c685543f889a1782a1ecb1903d22e6aa1dcd2b0a62339aa1cc531160550de2e184d4a86b089419a5433879e107aa18c5790bb550be125803d048950b62298cbea1c7151c871542b869635caa14c6b90bd635fa8e1d21726aa0de48e15427a8120c12a12c3810725438e25990e2a44717bc9115423963e07a45d052478f86491aa10c6690cd62f92a0fc34f0771507679e86a6a8370e041ea9260a52714f494946d78a7a1b5aa0cc53516c5505e29a8cdca7d714bc9f554158a6a2f2aa09c655097e4d42a08c6790cb646962c491a4a763162c9d8540fa6320082a06c29b014a44ea955c6b72555502e92992089c5f38bc3fd52fba5f613526c8cd911bb11dfe3bf90e905e20bac064864127d34fa426a540983ea081401054078cf608a42c484170ba150161aa8d72a80713146e054018a6233729ffc7730dc54ff6052861d053a44e286ac66521a9387e70f87e4a54f0e042f892a68e430234390854ca7f714c465a53f98a122d429fbc54719694fd61c08be6a58307a496053d383d24f4a9f9c13902e14fc63a287c8a7df0d5c71d53ed81d60c1a9f5c53515c54fa61f18598a7cf15042a18cf0a7cb374c8799298935b15042a189aca41f483c9f1c5790bb94f8688286c89c7307a471c46ff8dfe18929efc2b5212a4f769e68392a7b743e49eccdb105d91c268878708a7af14d463853d583d236b29e9c2cf1edd4f463f78422a79f17ac35053998cc64e629e6c6d10ef54f2e0ce893ea79303040874da586a236929e3c2070b4d4d562f89358a4934d5492453c581ce084418553c3888e09229e0c3571ae54efe2a19244a1cb01140ba453f896614fc87253bd86b21a429ddc5f124c14ee63338c80a76f0ad431053b587f6169a3c4c1350f114ece39787e49bab4d5c6ea8e6ea68f04e49a353b1844e17429d7c1df275b160c2d353ab8bca43229d4c5e50b554e9e2f29296a74b020c0ba53a38be2187a6dfc5831b7d4e8610485aaa73f19ac353539d8afe18042ee519b8cd6466a9cdc2cf0cca0c4a9ccc57f0bde4ac29cbc41b0b9d4e562c381f70b514e4e24e849f16954e462e18174a71f15fc2f785dca71b19943318b26a6374c6c26a538b8c2a172a9c4c53516cd4e1e29a8b6896db150c2a08b6ca70b2e2c5a885f11c0e44029c1d3110a6a14bc5af53818a6a30c29bfc6650cc62e9a9bec49f21294dee29a852f133d4de629a899ca6ef14d42978bcaa6eb0ad41c953738412169a9b8c5311a314dbe06b912103454db629a8ce8a6d714d4673536987a211829b3c5f11df944d689a8460a6cb08c434853638a6a32ca9b0c53519914af607192bca6bf19ec11485830b994416258864322094d762f28d949e833d043534e0790061264703535b8a8e3bf29accdd722014d5e2fb861ea6ab44043fd909d0a2e4ada9a9c22b26a3106c2e8516fa2de44029a7c5470d49441688284d4a69b2bec9a5c53115c94d265f3853117994d1e0c78170a68b39c458a53438812453a86ec49f0cce17dc2a190dca68307a499fc65f1cfd4cf607b83571f01484690882f09cff440485287fd0c8239fa99dd33b0a6a14bc663533b9a2e14c466852b9a67614dc95c533b9a2e14cc53b5339940e4cde29c8b66a66b2adc70a8946a6672ffc70a89cca6574cac53b53318bda18ca994d32d26514cbe29a8c74a65b14dc995c53514a54ca6668853914ed4c9e29b8a8ca4e3150493853258a6a14bc66153238a6e2b5a925c0d10326492a990cb830a622daa98fd31f0a6214bc66a531f9a3614d4665531d84d24a6298dc0e30a214c6633d858b0cb54c5e690852f1a694c562a3854119f94c4e9898d1b0a6629ea989c52f0a6e29c2988cb61261f14c45bd530d96fa14bc5c2530ba61628042998b7aa61714bc29b89fea6132fcc2978be8a60f4c14613853118814c16297853518494c0e66685311a254c06514852f14554bfe2a38cf4a5fb0f8c26a52fb87c6376a97cc04907fd49269249294a5ef315497ac53714694bce2c381f70b494bc629a8a74a5df2a0c29c8cdca5db067449852eb8afe4ac2974c6790cb54aa69548dd8a5cf032426a52e59c320bc2971cb8d25c314dc50552df93ee14dc59f52dba5b64b7652b853514f54b6e29c853719a93aa60508ea8a5b30e0484c926b0ff6) (ReplayFast.packedGroup 6 0x10c47ff80552122092aaa9c6670aee554c1b58a0105a20e14aafd1ff0ea642743ae87050d5a136418a4e0faab229d40ef85f7220229ec1ab86b31c1e29cc6d691bb0f961f0c1bc87550fce188415583b706d655768ff8a009c1f077c1038a01215a383c50b88132ab70e149005559a7de5552aabc36d0586554caaad10114f5554e1ab86b323cf479c1db51bba40246ec6d65551a7de0d5c85690910489553e1a181b50045553619d9106aa970cec3f1513b814a120489d551d8af21ccc39e951d0b2955261b682c70d6e0eeaaa3d1cd06c9551602594bc8f5319ac3d455438b624102700c66b1c0243ea733c04d1ccd103624283c908190ea6055814087430ea41d086a09e6b046408b8f34aa8354bc3bb553f8cc64452a9ec0c911f954ee1fb85e91cb954e63348e01241154de79e94aeaa6b0dec8ec4e7385aa39caa99c2190b6954c624681bf081d54be3b591d8aa5b0b3ca6f51d985a20d920d0c55b0c3d017e04d81a123b2017aa95c13923f954a62149072aa4f044c1ca5525822a044c75c55238cae192419a552185a21c12a8fd10f05a2441438255078ffa0f8ca8350d985aa4362a8ed3e303be093c146551b81020a52a8cc3f72161545e15583b6a2eb17a48ba85a8aa2b1794a89c3f71cb954460ec82648dcf06fc37391aaa3d70db48f54dab8cce36aa6ddc29d1b75543e08980fc81c30dcc070542b86d650aa9e2c3732789451635c9144a9cf17a48fb402f812e00ba8abc5e929cd03c612b80f0a1ef01b48ab47a7813643da207c5b1081e1e9aa86c2c503fe0932a85c0d10a91542601d8068aa0f1f0c2cd4da386e2368aa82c5a325e60fcaa80c3710d4153fe0ef859aa9e317942d24397856a0e5aa72c2d129bf034488954bf943a52b629c8bd2a7b34f64a57537385c60b842c1940707e64dcca4954a38a8243ea0a1c5e502860dcc10385a50cae358aa48c37d1e81523e199823106715226082833483b70b441be8756828717940a1837503b64a1aa3dc67b04524d42a39c58507ea168a0b2c36f036e35ca0a1c5e525e60594a34947b22d20fd4a3986b50c72020c269856d02de050c0105473a8f645a41fa94690bca4bcca72947b291e44d42f6916909a613342f2816529da0fd4a3492f32912160c9d28183001e0084061865b0cba51cc98f548f82ca537aa3dc165291e51ea74cc11902263a62a47c5e5291d522634e94a2a8f70594a4454698bca0ff49d046298c32362a0b2c5e528d2432411d822f047a077c8b485c307ea160c16482ab09a6059428384f726a219eca7f4165a8d245a426984cd0c521794864823b045e08f40fb85c307fa0fd42c1947b26a21444326949102ca049c0638020a92305bc0c08136a8f70b24a34916909a61794864823b045e08f40fb81df0b860ff41fa8583055613f433c945529ca17442f684f128f605f4a7e931f2232427ca2e8385295951ee0b794bf03060cba314c5e528d2432411e823b075e08bc8b483f50b061a843149396a8d30984a34947b0b0e07dc11282e103b951ee2f294692922134c2f29469292253c42e183fd07ea00840d7947aa92316ac2d1822f04765242a78d50109a653c2a81c2350671540630c84a91ae953f6197822f0b4a53e632b8649066553c61fe94f8a8d31794a34820903ee53f4a34823d047653c410481df05920aac26980830a0e53fe0d794bea9e351a40fb82090bca53c4a7ec5a30caa161426a94fb81ba0082a78d4690412134c041861929e153e60419233274951a616485e50b5616941fe8587045a53e42839468a9f30d6ca7bc069049151a62f285a50b0e08b42d585c328d21a74a71546981c651a40bb86f3049153d68b586daa97f05bc0c094bea883197ca2054f38b8a196aa64c36f036e05daa5fc16f1d1604e4a5f91010ffa201ca648771246153c62548d7529df48cc0ba54ed8d6e528aa75c527030a14b2a74c67b0ba152361fe948ca9cf161c0fd85a4a923195c32491f2a91312a4a484d1ba62a522468d54e5a9560082a71c4a929c3186431854df895218d2a6ec4ef0fdd0846132829281b7084406d54db8c0215fc70554d985b63702928c37d24a247fa79bc255111909c612a82708a9f153c6b54e9b9fc63c9413690049d173cdc75a8e9b1d1550e6a1c8aec9ceb39d42ee51b388a6450a890d12101ad116e37291b308b5535e231800ea9ab09a41c954d387ea12fc26a54d184d21f4a91acabf0a6a2b127fdc67924693f5634e81769c5b3fec7168fd4a99f409481b86a32075533634e8632a9970df41b254c98ed6443c8fe91ff1641531e12a85e0a98b173ca2a86f4a8bf051ca2f5397a8aa4e5aa61c0c92421530612a8362a36709848d9826b0d8d02660188098a97f276c4b0894904aa48a2a16ccf3285a343aa5ec3d1004152ee232858507a216a207ec0a901f952e61638294a96f526c55254b5803e060c003c007001d072e26a864b0cb2425c0e591f28eaf1d5c17554b38ed61b242908364a88319a4a2040db86e6036aa58c14302e205ec0634d818cd63602a57c37d072952b65d48541175544368868eb4a957132c0a394a988c214b2a53c4610a4d1ea694c87a91b0152960a28528a94712a431c546584aa5192a39c6870ff64274a39930681b707f4a4a80daa94319eca49865aa9170df4a4540db81b60c1aa4fc3cf2929527619a80c10cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x158c27b8e930a0613349038a391d1a137474181811d0a469c6f28f69147511ce24890b90a0e01cca6484f702b60f8c2ac8473030214142b1879112463a0c74984dd14ca197c34388030e6e10da491c1811d1e248c79cc1171e7d3a3e0c08425240e565c79f4791830210949038e8d1e7200948c2447389ee109490380952172056c1c78559034a1c748e087911d1a009403c8563234e117c2398f5e8f230e3c04a815b0ab242e47a281a50e3a08843c88563234e3a4c22f848b1d1e0f24291847308b11e467b2838f012a056c2ac8f45034a1c748e0916b004a01e42b191a708be1e440c384731e751e4605887909ecb014c1c7809502b6156427b8f45034a1c6c03994c900d6158c8d3845f1eba3d9452c8405070e1baa7b4c5231d1d3d967b485231ec9565e7b484dd1ec50aee1358297057509760ec825c8c5b475415d43ab875618b425544398872481aacac44d0a4d564e08b8f0508563ce2ac6c0152b193cd616a83649d330b341b24e899e6a3a647445591831e3a2aac7c04b00420fd4ab5432186520c840114eff80de01b477f41a78152069aac6c01d07fd44861ff801f003a56320d3c11302ae00b489081a6ab1b0b941e9558b942a14c450850b98a0e00fc85c55898bd2168aac3ca75125606745175585947a150451d558382f605c2866c03b21995606087801500d155fe1eb842292f7150c4bd819d032e248a4bdc97b032a289aabece4d0a5a4da42d3557b8bca362aabcc04f00a20c5aabbc28b2aeb00e4121427b8bce09ea8c5d18b0d8a12d407e4125824a55ce05b810eaae30394186556f83be47faab6c1b506de5012ab5c04b042555a634d8e5caacf03dc1c29538aacb0e0484f52c386d650ac1a592c2aac70cf416d867b2ac308a48f9555f8b1210642e8554b8bca0fdc2d5521581d636da73bc6610c021a92726c6551cee14b26fccdf90d511ee63498d948a9b15340a0916b0f7139062fb8e1293d317dc6d691bb0f860de43f38e4c8c4712641f4859d8c3e39042c94443870a2fca04cca2b01321a7c2ce921513d229ec311844314f1188e1ab92c32781110e5268a770d361a7c53a8443055617dc8568a170c460e146f346239026205c3ec86d11ca611ac311444386ae0edc1df83792402205c2218a731c46093432486f30b4d27a690a8a75013227a453c8a772a962932aaed09f25224d62aa5d1010ffa200c3ec86d12503394c235935693d3179c2f289e914e629dc300954b11b1485604c869f14564fbc53d92810bce17944f48a73242a555e9618d72a50328ac04c859d2501554e948890caa971f64a8bc25527c54a0653c93ef14f6197c9408a7322021ff440187d90da229dc526940d8be2376ca1884690c3d4a0653c8a77149a39fc2f88a3d094e126430a90869cff160c1fb85a68b3b28ac0ef859d14e639fc53a93ef14f6197c852857914ed48561a0834b142e4a8c5004e7f8d3e1a6c3338577242a29e42f382c913d229dc3008e7f255e0edc53d8379281a4a845008e23142e19d4167955f14b539fe333834b06ae280473f8a7aa42b15dc33385f71b5a46ec3e18379214a1f9c53d862106ae545a2cec2070bca167453b8a0114f2485453a82d10afe199c1038a0125021d643a9873d213a1c14729924509621454226853d0a4e299a90ac2071402077c9f78a7b242a444450b5215845219ec90a540d8d3e50ac961c17d25554a461bc9516a277093c3e950c78bda427a80cc48128193c7e0d88f0d8716008a707c739102d210686386828b770dacaa544438bee15dc33387390b6a085412240999456110c3fe88030ff61f0c88787390da2427404c93ef06ae1acc53a8667108229cc2bb8f0d0b7629e42fb92011b5a18841bc82ab076e0db480c45bba7de29d4359835705924b0c31c86331c46085470785ed0cea16ec51e840914b53c3622187fd221e210453993ef14ea1f0c0ef8dac90830d5c8568e23142e193432491250b4a4a4450042af8932293204cc09914e628ac53d84430ffa443c157909f2aa61d9cab042af813229cc51584430ffa443c1c28a17055e28048ff81df0ece29e4aae8a2b013229cc22187fd221e0e1450b82af140247fc0ef876714f20b4453d8e1b070e1fec84e88030da2210c4208efd1e1a187c89d93589e1b1dac30f935909020adc134924306d245ac055918e855f0dac103954a813328ac53d865f08861fec84e88030da21ff43e1884310823c7c53c955713d239fc500834b06d6558c30f8efd0d4e1884240837905560abc15b8023248647047098a172a9655340ef91830b2a36b46ee857d14ea040404c82291e19558e78f956194f255762f88a76aaaf28ac78f8a790886200c1b682c32aae29daaacc2290489555e2f8951caaab0e2489d4f1f85921adc53d865f08861fec84e86330bda1a9c1bc955513d239fc500834b1e3d555616486b706da0edc1a08e13142d554e0ef82072ab9110eaab89e9088655541ab8e230c9a192486885a5140229cc0f48fe2a1671d548ff501993d207a4137826914020dac868830d077e0b748c1825d1e1d3c7e1b583b69c1f0d5c224824c8ecf0b2435b93ab0ecd110eaab95591c1e29e4aaa82c90d6e29d40ef89e906ae4a8471186390c66285c3248675092217b452d955314e6081c2d18a0107c6110c2e190b3059e28f417584090eb2406478f873704d6) (q (ReplayFast.packedGroup 6 0x9a478b55d3951e03445d055d18d361a7c1db4f559efe3d5408a8ecaab9f4f9c68c55cd8a5e14cc04c55cb939214d44d555c986de05da199c64b0cb20cca2dcc4090b714b3e94a857f259d3ffe12a84091ffd35de35c836f1aed571656b852f15a956ee035829704d644e297dc5e7095516762bb859ca27b0a7c89e5179897a197c97d511582720d7c296844d228539ce2f7861e8f8b17a42d440a9ab7619e4339865d0c9a45e416a838501521f1406480eb222a2dba3e2c65d0c96135421d9101213e1fec2f6875d223e173a054c385015244043fe910f0ed647fc5b7837301d60c1c2888e730f1102a60a581df1ac62dbc1c282d50a2237fc88a8111006602a43e24d6386e6358a8bcd5bb029619e416a83852b865724ae591011bfe203c3fe80f90a8e443c3b595c516f654fc8ec91ff028200cc8bc55cb870a26b440755c98c9656ec88087fd0ed656faae3c0a1227103563c991fd04b603540a055c58c9a3692ae1c38505aa570607b8dfeab7f47f41c281391176203aadec2550f2553fe1f194feab7719ec33c8bdb0c9656ec1f195beab7719ecadd8bf30cba56f2adfc4d5019203aca9f8b2aab7b376c5fb55bbab6a19ec33995bb028619e488088030da22ac45fc8bbd0a222f342538499209642541aa8baaab7719ec32e86490c960fdc26a85a7019203ac0ef9237165556e610580ed061556de68d86a4ab6b17a410190c8ab37120437545c9814217227fec3852b353f6e1b783ba8c5f00ec3174fd79fae3ff41368fda9faf09bc1358fd68c5718ac16555b38106006423055b186d65532ad5c2972b5556b621595ac8b930a748d045c18b82172432d54f38b7e53ca3cec02b0f3956be21387dca2a72024ace841a8447088c8a981029b8b0f4c6e255ad813e0182ad5c269057944f6037913c9af335e48ec55a98a66330a355c6a70cbe1aaa755c4bb1d553cee2f382c51e75569e73792b32b3d56961be8c5cab470df41c28bac8c870df432144e789de139c32d4aa786fa0e14553519da33a0932ad0c3851755567e2bb85b6927f24fc2978940ab3b0f6426a47b381421eca394c6fd0e51566e1be8962ab332cac55881e917e5565e5e485391425564e0c9941aab2315245a853b98cd24ee2aa0ce8b28ef262c29a8990a83b2edc29c8a0ea80b10ac2138edca7d312ec97453d98452092a9d8c20721914dbe84c90ed21254c0610393aaa3d717a48f552e78b0613dca3d4387870e374a7a7c26d04d63d3a945c2c50c65486611a828aa41b193432b85caa40f3edc08b8f78a39304547a8519585a24f623b3c5e50ecd45ae266865aa2bf111c2d5481186da20428a6c01f003a0b9285cc4b10c7e4fa27b4c229058a0914123834700720426145810904c93d960ff80e09b2b179c6ca4f5f8cc6376a7a2d3010a6e14cc6204f3f8bd20ff49064f3b86e207fc1464ee786fa5074a5740cf85a6033c176440f8cd203dc1c08393081e1de276fc37d1d935504a5741c7837e071c1754ec38c820baa760d14d0b253ac614c80fe894711fc2514783a2be1e0a757c5770cdd3ab60dc94049d5713d427c841c9d4b0b4412a83689d470d5c4084ea186f6424c1c9824f25153a7e2bc86850ffa1fec74bcddb1d270f8ca8f4e8f89aa032470d4e8d830a149a3e3c0170f8d0e0e04e83829d13268429c89269d07010401080dd010d37be2f4820d21910bbe97382ee9bcb080c6c4c5e90b49279e24c8624903b17943184067848a091c033835a8fc7140c1ff462d8c5a0e0a3ddc6930d411ed6054936e8f57001c1e8800e8f270e1416a83628f2314e4017474f867a1f8a38ec64b28ed1c6e33c93b12abe0082321c385175d1496049806088e7424c1bd9218889f0d04aac440f8ec21e1418a83ab8c86138a1c3cf3d1ca10c8e246840e805b134c01642518e261d3a0d4c01b01dd069e29889e6814f14c44de407b8162050203bc36f02e500b623980952172056c2ac838f034e1e4403b856303120e3c2ac8ea3005a02540d2871d22d6470403c846d1d42117c28985250f763a5a03bc4cd0a0611cc03d80952172056c2ac838f034e1e440c784f700d61ae42b9920700ee3a942a98e9f1d16014c24581a50e3a1c6c8b586eb014e3a5c0c18e9d05360eac74440a79d4a04e41d48de5232901de28184f7240e133423980952172056c0168559071e1e44283806b0302379405381a50e3a1c6c8b591c1075201e403b82510646014c37581a91d92148c76643239dc6148c76f4251889e3b9c2458ede8353099c3c9825103523b0c2918ec08353097c00d81d90646043a053c095217206043c8815b071e15647588ead1d5e014c0d2871b1bde06040c383871d5501ee04a90b902b601cca648473005a15641c781a70f22063c28384f70d7206a438f86fb01ae01ec05385030f5615cc90387b5021e061c25583411b111ed61c7809503521c6c40e806b1d4a3a5c74f848b0dd60e1c0c18e9c8f5706240c28e968f2315641c7809508e600b40ad81190f5606a2239d0b90a0e13dc0ad84730a061e443da80250d72063c2b991c91d060624ac94e858a26117a741c38f0769248e7b3842b1ec51ed685c8e948f231ae40c7857300e653241c7891f14721e440c48e832b2203dc1a08a0e8f2302542ac80250f6911ce04a90b902b601cca6484730f2200941c785590f6b06943da871e8f23) (ReplayFast.packedGroup 6 0x9429253198cf2557a1d4c14d07513c7e1a18f1e9fdf179c7f75287889257c277fc06b1dfd49ce1b99498a44b130ca75519d85c6527287fc5e70421120e24193fca1c7198c958508f8cd2438a3d8c0150f613fbe1b694b89e7b17a49434e2f85c24c626ebc3cf2b392e7e63d854319112e768ce824a972f011c87f43a7808a0f441ff439f873e0e9c3504b918c92195c32795fa971303a406e91a496ff2dfc0ca819d14612dfe939898496eb52bc912910096cf0ac42fd862096af17b49af4b45a4fa35b2598c4910c492a8e9f8908e940f0e34816495d8bce42aa448c37b0825223e3b08312901b03dcaef47ff81ee15f2307c673219208c4781457d870a0b54a9c456986ea365202bc05727122e221a2c3451aed015e02b963a88270b5470443998cd20df49188f3d0d510d767178682856f375c34241ef81924fca02bc0570a7a446440781ef056d0b5e1a08d76856f2d9c1ae85030af907be1ae8b9d0bee17fc2fe861d172e0df45a282ab06f2015c1ae8b9d112207bc55182b7070a2cc420983410452008c2b48fee83df1ae41bc836d077606dc99c405786ba2e7444780570d621ae45cf8b4516ce07bc15a82b1057214c45bf91a7220204e43fe837d0ed6427c1b283670bfa0b5c8ed41ef83de015c3588b9f0cbe1ae45a2860f073220343bc460f83de2d9c02b86b1173e197c35c8b4506ba2e742ac888f11225914298839312ba1de43ba81990ffe427484d86a70d5217f42ff87208afb2e74afa8b5683df015c35c837d16890166213963c80af14145cf865f0c1e2574b1c835d173a223c44881ef22021ff440187fb0f861df439b86d10f5a189430f85fd0bfe281c5c88b670a0613dc5ab8b7507d236846ee84370c7e15ec2be805900b6591c270854716fe015c6b6844d08f549b6114926c940f14145cf860f12ba0d745ce96391baa2e5c88088030da2187c2f6935f166213dcae18b7483df0d745ce8505173e58e432f868710061b44b2596390c1e257428281ef16ce14e450383750f7651120f7cb9f0cbe1a1c40186d12c9a0d745ce8b9f0cbe1a1c40186d10bd22e4430f85fd0c4a0ae4158826716ce1cdc3fe87c3111e22442818b5707d236842cd84370afa01640f786eb0e4559361ae8b9d2c97425455153658ce6160c864936526a159262fb86671c3d58e61ae8b9d0a0658e2b23c0f522b958e65ab849916cd0d761ae895d0c1f59145b3435d8c1e0d745a253378bce39aa1aec35d2c75183e3078b972c762d9cb238b570d02440499c87fd02861f0c5c8925f8aee3682307c5ad2c760df430d888f1122197c407909f0d0e123c40387711aca48c40cc829d0c1d0d7699c910110061cdc1ae86812c8e2d5cb1c836f028645145c8849116ce0fa421b80051b050d76b238b572c7217945c88b6722021ff499b87c30ed6281c6d0864109ee497c5ba854716fe469c09c836529960de45a282c906b9591e5b385350a062e22b22c5350a0e2e22b21c1f72bdd59060c9909b244a52bab1cc5630d6a58e43188505173e58fe29e85ed223158f62bb85b2ac7314f427b96392c7714145cf563996ce17945c8925f0a062d5a92fcb750cd20fa48809119217a1fec2f6863f0aee141c3d684e1172e257426f80f70802497a93dc5e906da0b0c93d56378cc239c41f18e6f203b1ff4a8f87fa9edf07a47b74f27a00e3c9c135901cac6b58d46a986011aa958d62f885f71aa1481e9038ec4ac673f0c7c281171da1430e035804d0126430a3c8c72d23821e4404856318afe18042da45558aaa5292b17c58b04c958b6132828aac574eac30c562986da555ab13c577248a383c8a752478be2491c7324d7f8d7235fa70fce1f0c3d58962fb859ca3b701bc8ed52e98b064ba2b11d14d0fdd588607b83168e1303dc3845323a6462782b0fc50515ad486e90d87c0ac3b14f48d3561ba29204da87ad0f5062557961bc95e4ac330b543644e6983d239a2761c1e90f86443c7618594823f013c026811eac2f0df4b09d101101e201c2ae9612ac2b0df4b08880eac271dc4a5747259c02204c40d910f0ed61dc43928548ac2314f42ae8d6b02723b7a392d4af0e4a532ab07c44d1ad950fe320943eac1b0df490443b5822e0ed2873cf170b1a439c00b80eea5171abc945541f8d660daca0f4e8d9d1a05227c4ce271f11582e039826b1c5958263f7841aab5b17c49f1440d885210326e6c4871b9942bead6847f215d1c3e0b9804102e11036387840cac0f013414c9136ac0b09549c756038bba37dc1b1540f85b65364a07560186da57fe2f387ba841b35bc10687c4abfb0dc4106947e8e13034408d870921dd57ee3f7841eabf30df45d355f7975614d45d255f5893246da37fc4990dfd57ce2a894a4abe304bca844e5f8bce397a070c35101c157be6b785a6abdb127430f4e698f86443c7348594a4c7179c1009262aa0b12ec25f947aa74354149798d6f07e64e82879d29921e64982af5c6b70bce0b1c31c55e986e251faaf3c5a70b56195c34f830a9b1f0dac6c753b58b064ed2aa6c36b0b76011caa655e5849e0d8aaf1c1931ac957861ba81708b2f385c2cb55df8d12046c3698804abbb162420c85caabb740b4aecd00506be3e8a9eed3dd0c41575e1b881ff0e9d575624c8cc09faf299c29c8cc0872f0ad41cb93cd0c413c5e00e801901dd3c2e7eb8f1b1e16))) (q (ReplayFast.packedGroup 6 0x322a02fc02500bd5a3e3ec87cea16742cc3e550b78326034485b568d84aa580ab45c4ab1acd03ee16a963b06f637fc1ca80b102a2050407d853aa2270dec33282d122261e6c3678dd1019204e415a818f2bc22b62b44d2a1155141c61a5836b058607fc8385687869635da945c5e725155a162988c8aa0e338cc126812b077d31b629c853318d93ea683a90710a463ea273cc3fd1cf21352b41c0871c9e010426a56818cf21442384cabd12721c240c989e098e714d463953cda31a4f349db567f86aa008aa4bc0e7292d381e7038682a44715fc911567d87860fb2a98c3c32a6159ee35b8d92a3631ae41b791b0acf359ac185566d81d659b2b3bc07504ed59d609c963aace717bc9db56718562565ab37c51308cd59b66b1966b8cb21352b34c5e92155599e0ff8d629b3311ac6cc54d586f65354849566583262032b2cc3750519565e33085ef056d54a62f48ea0a4cf0dd42f49266a1cb1ad4872550781d60dcca80c4d50cb20c1a6d4c5770812164c6d4914ea1cb179ca804d9f809243926c7d2fd0b3506c61aa836b036235ca1a6c3551c66363c102834d0a1a141c96d8d8f040a0d54719834d09fa0dac8838d9f0cc61994acb4d9f9b1e08141aa8e33069a141c0ef8d9f25a21a0ca838efaa80b1f34775952920f541aeb1a906a8f9b1f34a028ee4869b0dac072834d274a06d40bb961b8302586a6cfc2dd1b3d48ee0cc923b013a0482b2bc2d505a22caaa6cc44d257d031606293a4a0f303dc3d445f38be6124c30f506d8bde418eb2b861e8bb341ac83185d920193c1e12a8d30829f3c1c0a9814f1e953c1e779814d1e0d2dee533854714b52db65b6965916f53ed609495809e1309a47844f9f944604f460a4f2f9e5e41e4238906c9f2329c42a38a649e373ed478d814f1f3d3e262f3878c9df7425c26a44cb8d26196c264c4cb099200821eec3dd29b1389e7138f891df611dc7c856638d0a1ff43ec82b704d21772729c7c30fb239942378e52acc314d429c8098acbf34cc2a18d0284b7071414f825aa39347247624e3386e238cab2ecd391a79430e08a90c294f329e452a853719a5596e26580c6a26f0274026829d091a44dab2cc54716dd595e23485daacab38443414bd99cde2f649c7565391a21c82b28c32904591c26569893915522a5438489e0ac9f414caa18ff29e9f3d3c779564d80de01ac78952d38bd24b4c8ab83f29b6f0cf46db564b86960592b22c659097e1304a048d6287ab0f54900563d8c9a195c2e656399e2e477a72dc3751cb658f4b1c84d4ac7b0dd452b837114160db451a872514ca03242a487530a6229c41be91cd213a476409c91a70a7a47de33486a89cb70dd452b963d06e2282c1b68a350e4a299472d8a2106f614c453884bd05a2141c26989311c121d7c3b591d90272477c2964e5b86ea295c72d84bf07a253acb0a4e5b86ea295cb0a8375151a0dd4b1e8503099a0f8c52b837114161c94532836d0cd247dc54495b50fc62a0c96494eb1ed2113472d8a8eac73295c25e96158a6229c28fbc57f05a228d41be86012286580c3538453102629c43b584bd222a567209fc2e3027d43d687a839490030b141ba869f040620048fb47258e4a13dcb22476986f61da4b1d52f786f643e2392c72525ee386ab08c5372c214bd629992f4a6170764145472589ee1c941ba837126154bde27b872506e20dd497b930aaa8f02848ed52f789fa4bdcaa3872506ea584629785351495567e29a8a50aa8f14dc97bc4f70e4a0dd497b89b90a66249a97bc3750e4a13dc0688a6725eb14c452652ed84060b149d48801a2ae2004b1652d3a5a6168a970c10b018d4b5696a8a290a62289296ac5330a723092969cd6f041e16aa929c1f3040200826b5c37d070a2832392c4f706da0dd427d837124a619f43928d6b2c2e4b4c6b5c36d06e20dd427d92530cfa1c946b592e125a935ae1b6837106ea13ec929867d0e4a35ac59552e1a5da0b441be92e10a9246543a981512a8d4b860ac81551dbd1c963928b8d14f631545fd924b09fa2722392d2e125ea144c26b85372c221c92976cd6b142d494e92996448e4b282c3928a20a4a74bb492992d386da0dd496952eda4a6197c1b6837506e228acacf8b3ea4a7130c929852925c714f4ad75253827258e429e92e30cbe0db41ba837125da14dc92992f72b3f0b4427e94df12fd494e1b6837124a6567a976d2ed140228ac97bce87245a5672976c535144a58549f884fd12314b8e1ba813909f60db41b884fd25ee4b8c1be91d91dbe1db4874854902b24bb453d55a78cc2569ab22c4fb2c7b0dd496d55d3aba6277253cc5350a7229e2b1dc37b1e6958e62618527030258c693e84f4ac030df487c55f5832e52ba7b9d09d1bcd3d367a695251ee5577633395d58c023b9a905d20b2b3935ae3358385101e1a1c29e87fd1ad61daca95472586f60b543928dd296ff2dfc6288a7703262712adcc14d295d56be1be880eab3f3a1c59f559d86fa4762aafc64d0ca61964a8844df8966151c26f54b9870a4822a4ec38521f53a5e2bc8e96a933127caea54459a260fa466053fd8cce58c29f8c19d16e94ad633492b48577025c15d4ea386da3a8a9c4c6612b3d4ce635b9600a2cf11fcad7462f8cf25772097c12f0c5d43361b895b888b7459c22d4f6586a23d92091c123219909ee163827a8a4b) (q (ReplayFast.packedGroup 6 0x5b7ca0e8c8f1ba1322609c813d234e32226e8d101101e1ff43fd88070ed61e6c3b88f352b0a04f460a95f51911323ea0e96df22021ff43fd876b0f363cd47cf91010ffa1dac79a87fb0f3649acb438193027a141c4c74bbba26201da4c6ce11038a263488087fb213a5ab41c28bbb2172528c647879b15ab0e1488087fd0ed62d3ca3192a30fa6077cac88ad4991f0e1488087fb213a528c16a875d0cbe0c4c10a909f0ffa1e6c2f687c30cbe323c2bc86012c32374464650b985aa44043fd875d0cbe0e141898215213e17b43fe87c3193215e43009619192e37449468b509ba303ac85c81df2c7a358a5ddc3851ba1263670881c517764fcc88087fb0eba1ff433285070ab2052c407909f091e13dc16a831521ee592cb488997131a253c2bc84d921a95a4616a876b0cca570c0798c83169a15e48ec94b30a9943de4c995c318fd2eee70881c521ee0de440784f71772151c3b28bbaab23093c13d53f386f243de1648fda9c235b7c708969121ee305c8808daf0ff615043cd8c14973f2e7c2a0854718f943de16a814b21322dd487b8dff0ffa063c08993f1221e1dacac894cb06e603ac9f956919c225b7c283969112ee570c27b8c12ad23052cb43c55905aa42646d7956521ee37fc3fe848f2b8603cc3b594cb09ee31ac298854ca51b443c3b5929b23fe1e4c56b81df049e179c1ba928ca1ef0b5484c8daf2aca2dd46ff87fd100e123c3b587710f26532c918829721ed3846b6f81c5177e2e8c7088bbd27e2502c4b284fd177138461c696df0a0e5a1c1ad8e3d233e13dc7085687974603ac27b964509aa56bcb6e853d26d235b2adfc255241d444e07b82d5070a444c7044e99978e308429b8c9d148a064cb6b41c5838a2f1c74c8c932b7e5a823cdc385213a47343cd90faaa7303dca9c55bf85aa0e1428384f71336321c70480f722271d7c700876b0f3714f43cd8f349d330b541c2852f193a13dc2838c871336384e07b85471c0129161c38769147714f43cdc139234d1d9625e95f2853f324c14f852f0a0e327214fcc21178e266c14f8c8709ee32740ce8541070d0a7e1c2908f0eca104a0e2c29f14761e6c70983852202203c3fe853d0ed63cd409c91a7148a0e14407853d22021ff43b58f350272469c88782d5038a14cc0aa82ed169d384e5918a0f1c365b0c068850712c91e6e5df8b53070a1e6c40781392c3a49d26e8cc95281631fc25d91010ffa14bc3b595bf19150a7e0a58a3b053e374474c8385101e071429e8b590f3604e48d396b4838b0e1416a86652202384c40787fd0ff617fc29e876b213a1d743c991fd062a0c4c09c80b1038a469cb434e99978a3a641bc8b2326822aa41618fdb2d593a6684f85f1178537461b78bbf16a60e143cd8e1b101e04e4064853d02e2469c0db9690853f052c51d96df222644043fe87fb221e1dac84e875d1d32199416a8f3506c60c541898139053e02c40e28e13101e14f424791a72d0e2d6460f8dd10d9e479487bc0a121ed5a1e4078f350cca243428c8b4f2682035278ec18f2bc13a6688087fd0ed62c8cb7093411c3647640c78aa9019204e4af04a3b9e3a3a641c28a3a98db202c22694ea94771994341880f0ffa14f43b58f35027214648d38c6d14752916522813d19213c76a0e8e999d325a1c33280eb06e61a0c3fe876b23fa04e40ba81712dd23c72b43ce9901d60dccb6f86650d061ff43b58f35027205c40c7926b101e14f48d3851918293a665e28e992dde0de4b4396acaddf203c29e96ad2ddb12ac8a24e99adbe440440387710ffa1dac5d180eb06e65b84918818f056a05c455481391d32599ab75c2c32aea487a7edc6b9036e3f6ab74c34b1c65388635c8e20a7371e5c9cd56e78be250c289ec38505aa197cab2909924d61ff43fd88071b5e1dac3ae8771091e1e4c1899231014244f2b72c813121949d693a8c8aadc70ad4a1256e1978e35945d156df86fa0e145d1518580524612b6ecbc717462eec5dc85472b5d58e6b1c8460ad1b0decb4656db8a7231e2b6cc53918d55b5e283899aadab14dc5a84a3798da28dab1bc5772c6d5b4e48f853913155b4629b8990ad9722448498ad304aa320a708cb2315525b2c0f48e10a08b411452256cf8cca2d3ca96898ead9b03dc7c1434d81ca0d32b65cbc721362ee2b64c4bb2821542e4b2950b16455b1e0c9918c946f28ec2988a36aaef0e4c3e982ab049e55dab62c4b30a321382b61ca0f0a6e2ef2b60c25510155afe28296bdad7a14e429b8c6ead7b28f429a8a3684170dc426a9679098212fc10581f900415aee179820503ea425c77d80c71b89411629c8c76a06731e429c8a469e47288c790c53918213c760db81b5082a14442e1917288db3c8c790846d08d23c72790d03308ee3c82791cf23208a11c481a56b983063f6ab4ad695239d5ade63c853119255ad6648853118ed5ace1f196b1a20a4352b42d68518e15abe29a8c10ad5b2ef429a8bb6ad571414b4e56a9982214d460b4ef986f6067477c8412ad4f524c19a56a5a6324c6ab51cc770a6a326a639cc73192d5a8663c853519395a7e5a8853516955a769eb8c94ad2b5a545ad5113994a328c60c8bbf22262d4ab4dc2492d3300fc0345697ab0613d428855838302560a6dbc0eb1b6d45368a69608aa0b1954a82569583d22b7ab49c6f3007205dab48cc950a5e) (ReplayFast.packedGroup 6 0x7a48ff43b3831613d2073c37307660c340739494a92f0dcca4b9495060d5d76bae978eaf27064c4b55791ab7a30b2bc7ca110a6a285abc6cc290a7228b2bc5c20722495e263009564af0f0dc42f38f3b03fe0b148488295048e09141a88038a5e314e497857858cc619945ef578199be5e045e857838a6214d468a578195d25cfc6155725ae4a24aabbfca1b0a722f429d7c4cd275e4442bbec35521955dee3cd87faaef34d9cb0788a2aa6b1a044c6414da4d60534a9a5777ad364eb2053c0a713515dd66178531189133266648a550a6229ba664c5390a663322588c53924de26a2426cc2f0a7228ca40ccab91766534459944518b06081c40c90c9079b0ff41fa869f28fe5254ac8822703bb09840ee43899a923004588973f18b50786bb9865f291a16b416790eb22225dd4343803303be213c54589f1109a295449787fb100a13dc9d681e1019a1d7453183e31c1203dc1c4831701fe1cb43608581080612d422883ccaeeb199429c952d13515dce5ea8539143d52365b4853914114496a4688189b0f20646c391252ee30fd416e9590aedf14d45ea561b840e55c2865c36f01c606d40bb961b02e1067e84c88070ee21fec3ae866506f64dbc93590d90726095c895819f21955db6bb4835b2c5a089c122576b8072091abb4c35b2ecf00e4126576593f614c44ff57638a7214cc5e5575d8a6e5d72bb0d11125995d7e9b496f4aebb14e45e64bad95662ffc32f86870ffa201c3b587712e7603ac1b98baca68f2f3c2988be8975b2eb4ad18395268e3cdabadd13d2eb32b1cade8c58aeaf2eb45f993f112d95d56563825518b15d4e29c8c28aea3286429b8bf2ac7312f4b1c852cae8f5d1c494574f8a622df2ba6cbf32e9714d45e757498cca54b4ba3c53913455d16698853714fd5d0e50c8539179d5d0669e8c5317f25cfc5854073827201cc03b46318ea61d7486d44398c6608bc31884390b9d50961c09565284a203ab9fc25526dd50963049099100e1dc4ab2848f24d6571ca1250eda1da56f20d8c1b107195cf60508720ae772eb459694d115655ce68d285ccae6f08cc11f8334ae6b2cfc29a8b38ae67134c06e95eeae631a04288422b8b0651cc2d1935104565c2a8b5c59f22d53cf64008f3c8087010c0238176ae5f160c78183cf26a144c62c19479097638bcb8593ad226208a498c570b87ea5c2ab96cb870a6a2d92b95c535171520661038818ae5332e429a850319ed5c9e65c853914bd5c9629c89a4ae4714dc4e157218ffa5c7e3fd857f2a3d4e8606e93a0ae3b141c98d571b8d7242a2264c4c90a4d5c661bc8d76ae2f081c3a7571586825c4e16191b0ae2317a4735570f841207dc010570d8c2a4d7ab74d2952b2b14f4aca48198b4e579c2c285872b211d263a488190d5104d609a85a6a6a7160c33d85a5275a1a5c1fe83f526a65ba2898c5a30d2e44c2b85c58307fa5ba2b84c3731b054b9e2f2947325cd5c1e299853919895c165a5853913f15bc6b78800eab3f074c123434386fa2cfa083c3430716041aac3d5870326065c4e14a75ab3e29d26cbcd9705215c0e35b837907464cc484f570187fa35bab3dc2c92cf55bfe502853916c95bee51785391855534688088070ee21ff43b5837d28c653449184cd794fa14e466b4a75adf629d2b7ec53519715bee29c8cceab3f14dcacf52bd86de4af2b7cc4bb09e94bfe97f8d12adef05ec1974555835a0dbc0a28bba8987130c2aa56f5897a53aab79c693097a196ab78d11708b55bbe01d84d4add3425ca504b7b81a22dea09ac2330895049e09a81270669533634f94cc85271c94149559181da5642b04c5ed045219ec893963d2c12173a7c4c2c51f11583e29e960eadc3111c77d56dd9f3e313293ac4bd24e95b5e29b8a38ad870e2c1984107820e0cbab43c347045219ecb4356b58e9a0af2b4ad41917095a461f88020ad0f0b6c0838334acff02e40a4565b8a8e3a1ab25c53313793a66a038e98abeb0cec90a55ed8cb2524c6b8c3f91ae14e1e9c38b8aab23037c01055858c2a173aa97ca690a62293aa44c2e3291136c68ff8db12461504609c952ea7e70dbc0db83410d720e2c1dc532f828e596a964c53519b54a3622384d4a4eb1a4c96487b6a4b3037477d5131972e135287bc535134542e629a8cb69f3f14d46144f35921a316274cc2db2b6236bc710c0b7066937462a191189b5f50242dd4b318cbe46c46bb82ab06f21a0c40788030a7a1b445989144898b1314a084c9398ea14e45214c8fa65e3262644ceef00723cca636c5f12bd92b561aa8e20931f0de47ed47b593c214e456841c582261ed2098c1c5131a2f1c14f8131194a291c2998c9326722b7c25e8caf04aa1e4c3b7873d18d904c64c696a1053e0dbc0e286b7131a2f1c1c28ca5036e592c5ad81311926141c65782c91fb6263c56f929b04aa49624c7c5e72156060c38780690316118c3ca413182ca592c5ad81b706de2f1c1c2898f15be5a5494d81390ea6153c0b8875d190e104c098899a931f1a4c8cf429f931a5a844c6829f148e14cc74c8c92853f26343b2829e931b07144c68c8f1ba244043fe87fb0ed63e7c1c28daf1e6a14f43cd813d24ea2b541a6898f2b8631ec27b853719113e7e88087fb1b5e3e7c3cd95849f3f141c48f95c309ee28e2708c46129d506e60dc967e9ba32634a0e4c8f931a)))) (q (q (ReplayFast.packedGroup 6 0x1a040548f350d4902a61c4865f0d061ff43b587c30b5a1a0497e837301d65914ac184d50a225e5c1f88d631caa50246c780a9265e4a4498252fd8b5a1a96bae913d25ad0e2627c8681097619e41c4837301d61a94a4b8dd70c5e58fcb4b4efd8a7a4462352c38901d612ec26a83e306e6560c33c86890ffa1fec3e1876b213a395432b91df0d4a4c1c293853d09d6172c2f68efc8d4b19e42d692910b26399431d933b0a4e14f427585cb0bda1a92948d13d2ead395607584d51ac608fc6c784452d750e261c492d703760e348168fc116235cc47fe4389871a12ec33c85ad2fbe1a243fe87c30ed65d4497e96f327d23d141be8e5484af095cb438b1084af2c441a68b1104ae4a4428397ad06a20e2434187fd100e1f0c3b58771280656a407094ff2a0d500e29b85330a72546a948c4fd1623558c5884d3d98b6273caf18a8096234a4458882570cbe1a0434187fd0ff61dac69e940301d627c4bb9964b0a665efaa3ec15106d1500e1a598031af534f669e853713e25e7c288529196220d2c12b865f09ee1a0c3fe876b1a7a14d429b89f12a0e2cc41f181df1bba336a4f8ca8b143e56f44f84b1184ae197c34287fd0f8616b49488389162203acb2284d507c63994b628c0a9623197c34287fd0ed656a45888bb312e64ae61be95e296232c44426529184ae197c34086850ffa1dac27b86bb1a7a14bc29b92912b521a4c95c4d3d961634f4ade8bf8937b26f429789c6a52334a46248bef2e7e2c0279ad7990a213a66b3697971ac52cc61b9947c84af558c12b433585b619ec19e8229066a042ca01940884af16b412b8b31069a5d6c283865f0d061fec84e97ef17ee2ec4b068be09663095c2d68b311d31363e0ef83011b1d33be8ae84b709c52cc632f86830ffa1dac3fd8f3506d60d2c35c8b31252252fc1c291fd0f36203c28c89bb2b8633bac03cd012b862732948d21725224d5279ac65f0d06201c3b8975b1e6a601632f96c58d061fec3d687fd0ed644f48fe879b18765144b628c46b007194ca145731832635aa74cc2571d325cc2bfcca312feb14dc62857efa27a3144a5c8c3aaeb744043fe87d9242e17c4ad19517154d095e27b82569e6b5fd455b47aba2021fec84e865f227a3cd212bc4fd097619e412b97ef06e603aca83949708324e440c0818509e9095e74c868102620d2c35d838d0976095c07584d50f564ae61b993ce84af1a243fe87d90ed61f0c1c684bb0cf216b4bef975125fa4fa4b79800f25723d14226857904ae5fe42f052fd8aea16242c585932b224bf2ba8d75b2ea16006102804906195ffe29a8c4caffb14dc4f74259acea4e4212bc6650d06201c3b887fb0eba200c36892b926de0dec86c85f300de095c12c839305720402458c665186625f445882d52c3212dcbe757fbab22502418657f984aa277c29b8ab0ad7703ac6b183d328125aec997813926120b54bfc57df85ea5f7c26a57f986d258ecbaa57f78d764f3abfacbb12fe70ad491857f186fa485aaa9c38508254cae2f887e71026554c31043ab81ee0eac7044f35ab463cd274cce991b6e0dcc075964509f25e7c28184d50a160f8c1f883f90d1251fc3fe87fb03be50243e1875d0b3652ac98493252fb233d274cd32b1d32140cbf74e99869619ec1148e98a84f0d2c1b58659098212fca1357efaeba199434287fb0f36468c95c56e3afde14e450e89ef2dc628c2bf7cc2d15d65b8c5e957edaa5e3994bf5d7e914da14c452957e98a6614e466357e7a31a2adabf2c3e32eba4b443328ddb26514cae28585032ac64caabf1d73f2c760dec935815113ca104c48b57e18d761eea995d75d25ae559499557df87c61a243fe87c32eba4b4496b8e6526574cb4995926f13895f7610182c30499529e2b194a6818b1a5c32d80bb01895f6e07195e0ad2302f4486419f9a9234cc0cf8c5aaccf599cb368e5905ba0fe4b4857d99382224462657d797ea14d45e85303a64a4c0abd7cb712f5e33b2beac8d511f343dc4e048d58cca1a1c3fd88f90a6a32dc66c8b6311ae2354bea48f98cca1a1c3fd8b8511f223ec6988cf52fab0b3c88890eb00665f4e06697ceafa317c495a57b9af722972be7c75d01ee382418b81bf054a03fc39686c10b0212d438255658be25592be6cbef0a622f52be5c69b0d3a0a32be4c53513515dbebb78bf8af8f43ac88880c903be135432a85a6af8b302c12a8ab8a78f25cc888895e87e7195c16e82df07e64f1abe1c0f71b015f060c3817b07715efeae1879b19e15ef629c89a8ac971e6cb2557bb86960dac0ff82c31b46557c14655a9943e2a2c4f89151146554bea9785392b514ed610493b4af7314e465b57b78a5e2932bdaccdb0a722a02ba7d74f16c55ece1b682c315a95ec629b8a62af5f23f406490eaaf5b198c3328be2af570fdca73551b97f203ec62952ff81d6082c1fc83f103fe51fa3d1c2990f45365e1b682c50bce365ca8d8264a4e349c497f57a9a3fe1d5440386870cca19845fe406780ce4244146526386ea01f4931517ba2f6091abd3c29103e60992a8dc01703e6546a6cbc36d0bce365c13d57a580ae2cec54c9151164d5e8e2bf8e04af430ddc70e57858cc25e12bcfc34b2f315e762248634aec35d84bae579b85922e72bccc0eb06e6541c183979787f20fc4a4a5795ac2e2caaa4bc0e7040a07d4a4b578f80ae) (q (ReplayFast.packedGroup 6 0x4dfca288985176222fc45e8dff062e033400982a5228d17f605485fd00ad22961f2857b0b2517f61ba80c90d12201c3b887fd0ed61f0c74d897117c2302c45388a517a6438406686631c0e36842fe85ff0af6457274dce9b031e49aa74dd67502e129ce02b86890ffa443c3e190eb05da2ffc3208da117a5283662c8d0117fe5f0c4e64a01819202a402b86890ff61d749a0933f05d228045658947156e2bd41bd8e0894031a04054835b0a221564026837512c606bc7e049638296063c0bb81710072060476791851f05171e5168929033a29ca026c0a9009a1a041ad850303763f0434487fd221e171c1fb93ad03be4b3494c975c8b8f2dfc2e38835a5a22c4441a8963141a06545d54835906a14dcbc94835942e067448d45c7a5be078694f91c514010136340851101520134340835b106a391c0f0827d8d6a5e820f0c0a9009a078441a827d0b061a041ad868910061b442e39773283a34f483a8e9b141941d629c80d112cd3a6e4ef8a111b1f126484a4d3da4223d640ef84d30b4d171e34487fb0eba1ff48878665059e4a6487593af03be032426a8e4f2d363c9410a90a702ba0c5c74d891701ee279213ed38d0d06201c3b885c70d020d6c69e8f5904fa27dc29c8b3884fb201c3b8827d0a7205645b4918d152d34f6340835b09a64eb481c8209010e3c9423c85ca906b078402685ad1a7a1a243fe87c3106a5074ba19341289a2aaa41acb11222243ac33286890ff65d2441a4d3d81524e3434187fd0f86078469e941d1af72cb4a268b249a7b02a402681e1271a1a0c3fe87c31a7a363c5a94d3dae0a41d4a2680c913f62ce44a8966516b920d6019875d059e55e44948a5d106a5f4a588c6890ffa443c3e185792d6639922e3cb2116662a444a596c713e909f64fb956514110786054804d0d020d6c02b81e10d12171c3fe93ab28d2443c0ef808704fa4a647928a1d00ea2f4a2e3c6890ffa443c2e341e1809a324c05480570d121ff488785c7100e1dc4b7181e08b8f09f49a0933314fd09f699a89ee809b1a04288826701521a041ad8b110c36179c16286b50c7218cc723901b0ad615b42b1976d04fa3f04827803d285e40140508ecf0b8e01bc14b804d23da4102588cd7b2b6a41f4588907d2b6a1a0414f90d12b46485c69e4b11815216b48388b11300e2ffa7afc0d114c222445184b118d121fec3d68b1111fa0f8c32f86890ff61d743fe87c30b360ba47af96c512e141f605495b50d020a7c83e80569af7032470d80a9019241c4ada86890ffa1f0c3408d7b053d41c670d80569af735ec83850d18af21a243fe87c3221e513473283e311fa441486a9763142141f69c686830ffa1f0c9659075a89a39944fd83e311fa3cd2838cb2d172655945a04b119622034429989ba9ebf197ca6f8a61143a5f0c5184f358a662d7a71bd0392082109c8254d7ba89a172e5b48b392aca2c921a6c34b2c360d320d8d573021e0b7c6bd40e1869638cc07682c30b96074c0d840a9815203846b1c35106e207fcab84b11925a2874530908f14d9289629c8a1c931b41d483e84291dd922c682f8edb0852416a3d5c9a70a7224b22e5c1ff00d2090a268d33b1cca4c0a228d7e914a5067e23096f481c302a4070819f04af5eec34d9070833f02a41b881ff01c2067c2f382c504a745ec11ac0390529067e05481ff033e59b4aeb95b50d0203844c685ad046a368caaf81b10556094c32f86831caa201c3b88b11109a4d54b624235815207fc0cf966d2bae16b411a825389ee1a9211ac0a903fe067cb3695d70b5a1a942ac86810152575c32f8685100e1dc43fe87d90f861fecada81ff06e2067c228830b219a59b4070898d0b5a133c72a8257046a49f4b7a97ed2a5e0fac1f48f351c1a35642bc82530a6644f451242538ed603ec45842358b9e074c11a82531c6d095e03484450b7a12aca02419f81c202a4ada87c7033e099479d419f8152095c34080a92b6a03841f195d7131a0dc40ff85ad09a203ac6b1864d0cae557c34487fd0f86172c2f687ab09ee067c8ef8d6d09d64e2a2e5c6570c9a17342e58235293e01f471b47ab8d121ff43e187ab1ebe3994ad1909e9ebf601460547ab8cbe381c79a8e650f562f3a79ac65f2d8a2f4a268c3e30cbe1a143fe87c32ebe5fb2228c65905ea13520cfc3e30d02263413385ad29de4cec03e8e6507fe4c24992862f0cca067c66685ed1c0d095e2698e32836307fcbb38e3681c302a40ff80e106964344161979f049a557c10f8e3681c302a40ff80e12cda575c2d685030d4903861fc83f107c602a4ada837103fe599ca3f84d10cbe1a143fe87c31c225fb2054c4512ac6095c05480e106a20dac0d892aa81c302a428380e09b4b196426084bf28120c22070c0a906a20e340708f352eb9038627e865f0d021a0c3fe87c30a1603941a88da501c25914b8e949703be0f8c6eb859b241a568c8634f35a5ae0e0481640a984ae4b0c0544bad985a14e451840a981521a0427b865f0a06263434187fd0f861dac6c7837301d6591426a83e3272204e479a8bad1bb6164c5d8864129953cd632f86830ffa1dac8fe4d8f8b5a363c72ad7431e6a14e472a8ba49e6b284c50e8a1107d23d7a72ac53912ce59045e44b1187362c441c94d8f8cbe1a0c3fe876b227a5e341c4853907d2376c5184389af222afa054c3890b5a) (ReplayFast.packedGroup 6 0x1645e84a73980a302c5f089638aee4d0a2e3c5c724f247a462648b7aa6a003445b8a0112c5283662b8c5b009a30da500d7850d06200c39c97b92f6a013466b496394fe27349378c58916f07fc1b89535001a5e1434188030e721ff43e188b71cca51341f196790192258c6118c2f009a30aa4b1c6830ffa1f0ca268963197a2954b3289a892c71a0c3fe87c31cca513440186d10e72016465c89a5101a064c52840598bde016473948b7aa6a5e1434187fd0f8622dc62f88d5a4be30b245bc7fd0f8622dc4e988bda4be269a45bc7fb0eba22443fe87c31a0e497c65d44df8cd2137a1a6c36b0699229e3598ea290ff0074a55486b8d321a5c1084707809e591a37bc0b323151b9e02886e68d7b025cadd466d813a581a316c601259d172e21590ae881b00ac20640e78cca54b206dc2ab2c15034e04e862c809b19b4911401381b6039a006c00d01521a243fe910f009a004c07a80d307ee55bc9d640d381520134006801301ea172c06945fd8f864d042bc8e65155a0f8c17445cb8a065d3428186890ffa1f0c2bc8e6507c61a243fe87fb02020ba6331951e82032f2429a8bda81a702a4026800d002603d4340835b0a0610945d8897117fe2f845fb819d267e14bc0ef80d3020103d6340835b0a06109402b938d16422c9c4a58b2b033a14bc59484bd01a613541f183f71bb62cb2069cfc10d122014369814b019205b40b095df02423c947d180f50a4a53d40a04013801a02a428186890ffa1dac06995b52a2a0fdcbe380132f49034e332800d01521a041ad86890ffa1dac3e187fb100601342d680d30bfa172c8759111162244f417445cb81521a041ad804d0d12200c3fe87c30ed6003406985cb0bfb015c2fe97a5071a40b47fe95a301ee39947c183e32ae6043c26084d48bfb0dd406c8f830bfa256407b8b708bfb0b142f38e0d2a3a077c2f6979d0499034e069800d0152140c2d685cb16225f522e5d11103be43ac064800d01521a041ad810100990a9634487fb0eba4d041528aca8203140c99d88fd07e20fe422394ab0042089c12440d9aae6560a069c0a9001a140c06980d881ff4544499401380ae1a041ad938311fa55cc2e58f830a6a004a06cc0a9001a140c2d688d512b1034e02b86890ffa1f0c340835b1cca0f8c9c188fd2ae6172c7c1853516de004e07b8956801b0134054868106b60034288814300261a04723919f028602a406980d901fe1a040a180a92e7503fe340829f01fe386a06ccbff26822ada069cb21071a0df481640138b5a1a243fd8665002643ac88880d316220ba4080853101b1040646b8cb70386268a06cc0a9009a2c4488881df21d60b3c332868106b600342888e47233e1a243fe876b0ff616b406c915110d6070c4a140d98d0202a41ad86890ff61d74bd7969b042a436a069c6890ff61d745008a0c80270034026868101520d6c2888e470d121ff43b587c300ae54d40098b39233e454454b4013a89a14c43b28b7c801b02a4026800d020217f4ada80130d12200c36880d315522f1435e8ba281a7013400680a90d020d6c2c181011a7a0324a6985fd0a2203645d98ba5093214c4069904b17521334a5340d98152013400681010bfa56d4009868910061b4406c8bd515561af62f893b681b3013400680a90d020d6c2c181011a7a03242888689100e1dc43fe910f01a603648ff45fd8d020d6cada97c72222134c0ef90c90d3e5a4c1bfc2cb0499040600695b501521a2440186d102022c845998b23164a363c54841018152004c006868106b6172cada86890ff61d743fe876b0a62034c1fa84cd0202253cb658b3682031a04054835b0a2201340808b47167a1264a53904a820302a426986810a2256d434488070ee21fec3ae88030da2036408088911266363c9e3410196ee363c54c40d98ab2077c864869f2d26258c932824c81a756d49d6903908f246b4792400d8d0204c400980d301b203fc0068c0117ba198c5e785f11c0d003605480130d0204c406980d901fe1a243fd85ad0cca4444080800d05d322dc4c081c3186d00362d6800d0ffa1dac8a841c380661d7416795792fa500364a1800d15e1040688886650d0204c407f868904ce04044c0800d186d040688881df0cca1a0434488070ee21fec3ae87fd0ed60d6c86c837b042a55da006c0330ff61d7416795790ffa1f6406680f72f9e0c5c0068d691de2465c0f840ff8d121ff488787c30ff615e47328e0d289a2c441f182e9220a1c143318bc881b3386c06940ad81921fec3d687fd0fb21f0c0a585791cca38346ac88a507c600dc26a84b10e0a070c05680d90dee1af4027805309c621fa069c0a90026034c5a391a31641034e340813101a602a434487fb0eba2cb44ac889116e1034e34487fd0f86004ca2680a90b96004e05486890ffa443c026868106b6015c00985832b6a144469e80c923fe077c06990c90b4e514434f939103023e0a069c559100e1dc43fe876b03be432434f8e9b12c65f9c60540138d0204c405480570d12201c3b887fb0eba200c36887fd221e16b4539801318b234044838bff139a352433182cf222203dc87080d31c120c5c1bf81c701fe040439684930e0e42540f8401381520134340813114e6015c34487fb0eba1ff43e185ad26824cfc0f681e505d2229400985fd054b251c55b889115e9004e34487fb0eba))) (q (ReplayFast.packedGroup 6 0x44941f180cf1ce2336468094711a91033e683889113a5016600697850d06200c39c868100b221341ad814d117a14e45d2800d109a01640a697850d06200c39c868106b622f43fe910f2a1600344268059029a5e1434188030e721a041ad88bd14ee1a041ad80cf12da24d49a0894a819f5e1434187fd0a72201c3b888050da6200c39c910f0326578c1cd82ab05362c9406780d129be0bc491d8121023619040ef80550486085449685b70812101c44d91d2925b2ad49a08bfc917b5e144ef89f51426286c50e8a0f143e4d04204857f143216dc2d985e52a8651cc20f414d909a22f429c814d1672039c4bc470996762d0c0268b46829b1a04288814d001a5e143418059109a22f44968ba90e1214ccb67869304fa200c3688a09132a59cc4cc4a09900e1dc43fe910f1c2a064c8c68b5892a7257c026895293db256c58889ca925b015c07387aa917b213400697850d061fec49689ed0afe22f45118929144d22f63408511001a5e1434187fb109a24b402c87fd0ed622f48a88708940b1ff488787fb220a19ba4f6c847140a297c495892fa222070c87548bd945a0034bc286830ff61a04426835b125a016440187fd117a1ad472397a0917b1b4488789ed0afe22f44978a631412332407b84090cde58e4882818128663df24f6d07d13d928b600697850d061fec426892d0eba28b2496c92d148521360068d3d109a28cc53b8539174929debc28683100e1dc44018739295a14e45db896717922f4429b8193009a15fc5e6839b2ee6438c35a82ab0bca4cc2519c84d001a284c50d8a1d141e15fc4b7484d8d02144453b8d3d00b20034bc286831ebe28cc7908207001a5e1442685e529e24bcc5c885392f02098c55f8c2304aa1024808484d8d06200c39c8539109a30ac0268c229ebf29dc02c800d2f0a1a0c3fe876b21a2288c8a889e094ef1a042888a770ab23e8c7af8c1c94ef290c5298fa30a6a29da868cfa3001a5e145d48a2f144e42be2bf8928975301647d1800d175141f65438d8f14a13e8e00697850d061fec3d6875d1de23e8c61d898528a241d620483ab09ca138c31f86a325613e8e00697850d061fec49685591ebf0034bc28683100e1dc43fe876b01f714e429980fa9de3341c4e9889118bd24b63d6875d146224b45428a6108123a8e1c083aa9cab5edc5254dff821e006c12f4d3d829a3954a9a4a1f943e284c0268a1a91ab497c5e9414d80b200340a6953517522354ba997850d061ff43e1944d12f21a0c3fe87c31cca0f8ca2685790ed6586425884d501920b5455f8c2304aa51f44064ba9af0a29ce3418a338ffa1fec3ae876b2fc524a630092b091ab5e1434187fd11aa54d434187fb0eba1ff43e18a3324be24a2519c57f149225be30090e291ab1f0c5208a7d289a294245ec6d10e7217bc02693b713c9053600697850d061ff43e1814d183a317c46a8c58829b5e14341814d0ffa1f0c93789d3132e22f44e64801819220320a6c7fd0f86290c5428a7f24be294a02cc00d0d0201642f382c5029a200410182952f0e5da20a6ca33001a5e1434187fd0f861a04098814d14e62ea46bd8d3d12da58dc4b74d3daf0a53925d4c9f5143658dc50c4a7380ae2874a728970829b1a0402c813114660d6c00697850d061fec3ae8a73145a05340ef8ddf2f522dc45a08981912225620a6c6830ffa1dac5d490eb01ce2c440a6898097531a0c29c82c510061ce45d4857f1a7a085412180390516093c9b78b389a7b16dc2048b5c975f179c14a8d8300720eba5d4cb4324de256a516cba9162224a64948a5d112228b25d4c9fd13ee224448c4b21940a2c4453e4a738d061fec3ae87fd221e1f0c02b8a7321d62ea47af88bc946701643408a018a2225ce2f383711b060e34106d199001d0166340820d06b60164101800d2f0a1a0c4018739140228ccbbf8b2f1666287ca72897294671a0c3fd875d0ffa443c5908baf14663854bde4a3394c628cc448892e975f2d1c504926f12bd2c8610186830ff6200c39c8b2f108e2c8488890eb2e4e070cb924b2f8afe2f642f79597049e16d4155828b042a55d2590cb4312b649bc5024a01af0a1a0c401873900ae28045e18a1d180a302c4b88be10812537c320914e940343ac0648b21175245d41f18a01165e27640738a8a965f200c39b9471192528064d380e714a5083602c8203041a22de1fa83fd09a657f2106c3711cb20834076967880b30034bc2868310061ce43fe910f2a6a22dc02c8b29140229ce53f89cd1c2a015a02cc681001a22dc1ad95352f0a1a0c40187390ffa1f6488787c31a7a29cc4528e0d1cca35641f5805917662ccc50f8be3180e25cc06784092bc61b9c9c44059af0a1a0c3fe87c31cca0fac3ec8d591c1a22944038771100a1b4c40186d10e7217cc02c8b2f12de286c5d78bdf03ca064c87095e301a20e6c08d829b0e0d34f634188030e721ff488787c31a7a383473281df1bfe3a8c77884092712410410a841f003253da778c59116ed3a8e2c88b989bff1a0c3fe87c3289a399440186d10e7201645888b649a7b015c8758b210b2240e4a198ba9180310248204ba9950a03444e94591a2220f8c2c896b09643298406889b4916f54d400697850d06200c39c88b716422ca66008bfd17fe01345ee4b21aa6a5e1434188030da21ce43fe87c314e62a66732944d17aa) (q (ReplayFast.packedGroup 6 0x1b220f3c68106b65e1434188030da21ce43fe87c303ce0eacb9083e3286639945ee84091c7e467c28843ab8f8635ea0f3d78515322ca207fc1c30d0202b402c800d2f0a1a0c40186d10e6e2ec45f080ff03ce2adc191814318150c8e2fb93b683cf079c0a183e3181651c45e940ffaf0a03fc34141c3815a016400697850d061ff43e181c3180a5e1434188030da21a040a18c0717a20c5e2f88e2a83cf17a410187c522ea4e542c280e929f5070e6028bfd289a2f4207cc059001a5e1434188030e721cdc3fe87d90f861a04b2280eb2f1613541f180f91b9e03fc7328bdd1652422c5008ab3179e11aca6340ff8ffa1f0c46a8bfe81f32ff47328c04815b016400697850d061fec3ae8681015a03fc1ad80f9166e307460d9453059e44442bf831703be28140a6c2152d3503e600680f9015a5e14341814d0ff61d743fe876b2e7e5b2c49c414daf0a1a0c3fd875d0ffa1dacb65899681ff5e2ca9a40ad81f2016400697850d061fec34080ad038603fc37e814d0646050c2bf868310061ce420485b7042e01449588603009a1fec3d6875d0e6e1c244c388c1159a19bc1d5911103ce281425b84b50d8a0f8c6f4908b093630ba191c1c30afe5e1495892850afe5e1434187fb0cde12cc25886811622310caf98510829b15fc3fe87d90ed62b0459d88bd2222281461b81df07fa308c2988c3310fe35bca789605187903fe34187fd0f865914075978b09aa0f8c7328c57215e30da056c0590d0202b40a1814d064615fc07c800d12de5e1434188030da21ff43b580ff0bde381c9db8ae081ff454457b40ad8d0221341ad814d064615fc07c805902960034bc28683100e1dc43fd875d10061ce439b87fd221e23a420490e30b6e180c3028051042a085c0568981253243bc50281df07c610cc28880550ab2090c155839b02321e9a056c6830ff61eb43fe87d90ed61f0c7328d59114a2c4405680ff07d6203407b819919dd23a63fe876b0dbe22f658897a4909b0534191857f01f2016400697850d061ff43b587c32c8a03acbc584d507c639944b786dfa2a22bc2191c14d01f2016400697850d061a0419184e30286211c34188030da21fec36f884d125e27544a2909509322692426c8030da22e64550909509322d9236fc8030da22bcc6849095093232e2271c6830ff61d743fe876b0bf60e0c5888435912203fa1c1c847139624bc5c743238ff61d743fe87c32c8a03acbc584d507c63994090414d81f2016400697850d061fec3ae87fd0ed61a0412c835b00ae43ac15280c9019e05340a187fb0eba27344488d00829b0b3c40186d10646534c20f8383081214440a680f7128e269c6c789d8829b3df40a681890d3a5a2a1c1caf51a1a363c65d43238ff61d7440186d1139a34045878d4901ee4edc36f831684b35914075837304b2135207cc059001a5e1434187fb0eba200c39c868106ea03e41c18c1d1836304ca2989770afe10d41ad8b37059e19bc18b84b5042e21342f382c50286138c60c83232a392136a9a8c1f04062cba21ac1ff224a54d21c1c0f900b20034bc2868306ea201c3b887fd0ed654d4101952881f3016400697850d061ff43e1868101f2070c1c18435028621342bf8929186e5134611484daf0a1a0c3fd86fd908e1bf45a144358d020034bc2868300b203e40e1838306b61fec3d688030e721c24167884d24b612c421a804d081212cc4c38c4901ee139429e94a4886b10d461e484d801a5e1434188030e72016407c81c30d020e0c38487fb108e1bf64c1892f18710e0e40187390ffa1f0c07581ff1402082c89283e31cca28320e1d7850d061fec3d6875d130a514461d907518bd03e602c8375001a5e1434187fb0f5a1d7440186d10e721ff43e1868101f20e0c1ad81c3058a050c37e857f117a25bc42644e38f5a1d7434080f709c60eac25980631b06144245ec7fd221e4a640ef8baf0a2121365b8944d16b91bf6340814313da1a040a197850d061fec3ae88910bf72dcc5888cfe83871a0400697850d061ff43e188030e721b443fd875d0f5a016407c838306b6099c88781c30bf6254c16792992af2077c597882f284917ee0e18681001a5e1434187fd0f86200c39c86d10ff61d743d6805901f20e0c1ad97850d061fec3ae88910bf51b7e7c195432ae6375c20f45fb84ce10d447488eb284910d62bf868310061b4439c85ef1ce62cbc2d98e0703be080c2138ddd196d070e00680f9038655944ea41c3886a003442386812f0a1a0c3fe87c310061ce436887fb0eba1eb402c80f907060d6c0e18b990bf62d920e1c7fd221e1fec94c81c321dd17eebc286830ffa1f0ca2683750ff61d7440186d1093218941558121040617a408d4435801a03e4ab28d088707591407581ff1402135489283e31cca04841c1804d08123a8c4e743839a0632dc2f78e2a8243272c4488cfe81f301641ba800d2f0a1a0c3fe910f0d0203e42f382c514020d6c02b929903be046e1468295212255d207cc05906ea052c00697850d061fec3ae88030da21cdc3fe876b221e1f0c340811b06b6015c94c90ef019200cc06781210812053407b80f901ae269c4ec86fd09321b7c3128383086905363fd87ad0ffa443c27184b1220a50cc7be810f017e52c2090c2671a1a32ec715925f0bf61cec849411b8ff61d744018737001a591407581ff09aa) (ReplayFast.packedGroup 6 0x138e35f800e8197032c00684e30cca1a0c40387710ffa1dac29f84f70c0a45444a14605ae7e0dec87c8b048a7f199434187fd0ed62c4427b92d922a22a72271c6650d061ff43b597590cca1a0c3fe87c31cca0f8c25d876b221e135406490ef2b7a2a4a26dc4f725a1078627b92cc819700340f084db09c6032c4d184f70a6a2702065c00d03c2136c271853f09ee032cab28d328a7f1c94340853f03cd16962d28cdb0bf7127c66645a58a6a1264699453f83be44445b1853509ee2e12271c6650d061ff488787c31cca164427b9535289a25440658b6089b713e40064435aa120fce2148ece870713dc96b41e1801a199434187fd0f860e0c0ef8e0d03c230a21c1c00d0d0213e439286650d06079ca9a838316722c44614438390061b443fe87c3289a0c5c62d41e7858a179cbb4829483c319946ef84f72ffd070e16285e70235066e2f485a50cae016208ec707023903d6ada820329ce455c11693c2819f081c2f483f300b102b62f290b480b34f14939400d815a016400697850d06201c3b880cf07ee140ca7380f512e22ec45fb8ab7033a14bc8c68bed181614dc47e85e52742287207ac0590a0602b4bae800d015a033c02c85032f1603d4bc297d70d061ff41fb971e819f02b406780590a062fdc0c8c53517a5033e06780ad00b2140cbae40ffaec6562a067c0cf015a016400697850d061ff43e1850307d60f8c07cce652e99033e06780ad00b2140c07c89f50a6e2caa07cc1bb0d020d6c41a8fc0819f016428180ad2e9a02b400697d72c6e02b407a8058815b016400697850d061fec3ae87fd0ed61a0405680cf07ee5e2ca73835b2f8e015cbd2843500ae253454980f704aa3e0c6ff9004819f02b400697850d061ff43e180f9019e03fc0cd819107d5066e06780ff01f20484b6e419187c63994b6e412196225cd207fc0cf01f202b402c800d2f0a1a0c3fd875d0ffa443c62c8c5f187603fc56581e107d65e3a07fd4510d020dd40c880d906b63e0a067c0f9015a016400697850d061ff43b587c30d02033c07f812104b20d6c27181c307c6066c087887f09a1070e2bf87fb0eba1ff43b58a050869048636f8e65117a0f8c1f540ff819e03e40568059001a5e14340837501b206441ad812101fe066e34187fd0f860f8c73287fb070615fcb4a866f08763e0c26d904081ff04842128683100a1b4c40187390ffa1f643e1819b0afe03fc0e18a0503ce25649868b8511fa067440041e79c1a39946ac8037270623f406481e708d7255c152c53512a1066e34187fb07062c44b9641218d061ff43e1812107c6399465b853519e9048634185fb0afe28145b7853516b9033e07c80ad001a5e1434188070ee21fec3ae87fd0ed6443c0cd80cf024207841f58057054a4a64a6a8b0e87d7591436e41e187c639c466c85352fb1066e07c80ad00b20034bc286830ffa443c340837501b204840c8835b00ae3e0c07b89d3139a1644738419186ea4bfa090c9b519f2032e0ce926a815b016400680cb0a0614fc96b97850d06200c39c812107ee140c05681c307d615fc0dd83f7100a1b4c40186d10ffa1f643408a0503220d6c0f08fc0832303dc2bf83f7084a081caf3954b019255cc53c880d023a3e342f7861f20da06743ce40ad83761a04ac38fc106b6081caf380c90159032e02c800d2f0a032c29f86050dfa5e3434188030e72070c07f8425100a1b4c3fd87ad0ffa1f643e18e0d1cca356401b83e30a06066c235868310061ce40e180ff100a1b4c0c880c911fa3d120cdc19b12391bf651385391845181602c800d02425e1434187fb0eba140c44883eb87d6180e4938535124117f62fe85390a66267a2fec9250a622482090c5030242296c29a8a488a7f016429f8a310a065fd229fc0f909372dfc935446b8a6e25fa0c8c0f7101a04740c88e66833703dc515853f145223f4064880d023a066c73343eb8a7214dc4d041e781ee203408e81991ccd070e2bf8603081616ca090c5390a6e32d207fc57f0c0a54ca07cc50300b1032e02c800d2f0a1a0c3fd875d1de203e40658a732df503e6bc286830ff603e41c18b21162214dc2818b8681f3297c5b980e71365032e00697850d061ff43e187fb0eba3bc4423805906e207fcb9380f9145e260c45c8c571c1a399401b80ff0192032c18582cd2f9d03fe40681950a06313a07cc00d2f0a1a0c3fe87c30ff61d74778972703fe0dc402c81211cca0f8cb3c80c90a0602b6ac3880d2e4624aa02cc059001a5e1434188030da21ce434080ad01f22e8c5e08bc32a6a5e2c1ad80ff155259cc0a18bc481ff1a041018143165e2f1207cc0ad00b20034bc2868310061ce434080f906b6070c07f81e707d62e9c026840908d62eca1f5c00d2f0a1a0c401873900b202b434080f906b6070c07f81e707d61b4424d840908d602b40e180ff001a5e1434188030e721a04368805901f20d6c0f383eb0936013440c449b955a59cc0a18be288d71794a39841f20810fae2bf97850d02080c0a18b2f12de2f8a0f3d7850d06079c1f5857f2f0a1a0c401873908d610242db80510e6e1ff488787fb21c6180c30281c7043647742fe88a109360f8c8458433013e468224dd01d0d0511ae5ee934115590fae2bf88030e721ff43e18b2710e621c45968a910812438c70688a503c607ac2db860504361cb436084b705b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151cae7484da146412240cc819069a2064426834b10e21ae46aa836b09ee361c6a58e47116e16ecad8954d03be133c06f940f13d2354245bcd0f13b630340d896cc911314cc6954871a64e34fa426c505265120d645b8d569033319c28297f8901b19cc1a9869090031a4c7cb47f59ade524c73647a787fa03a447e479da5661a12394ca370cbe1ca438492ad0f1332cc2998a488ee75e0c662852f199d1ca6298853914b24ab45354709ae0e29422facf230bea14e451392ad145d1c1e12c86fd9caa1b7629b853319811816337804d196917d66118c11255a30aa0d3c5f50a72069a2fac9e30a662b8a2c8c65f0be2598a29fc4bd0937083c1e8852c88b314ec3b9845881a7179c0694389a52a565495b437b8cc64baa069c2c504525dac14a4013ab3a56e42a4400d81a600340098bd30026003429a8bf683fb077c13a400d81a600320f3c1df267d0036009800d03ce5d740cd80e310fe534c107813903fa0dec5d5920b16550dee29a8ba524162c920f3c013001a5d7427e80e30202198c0cd88fd07c6376cba640cb819245da009c00d0a0e199434287fb00261e6c99d4013801a13f40094067a5a6050a009c00d0a0e0034065806703ce004c03380cb01521812009c6650d0a1ff43b5801306e659d43c441e78196019c00680e503ce0dec6b1973f0fea2c121bdc6650d0a1ff42bc8ddb07c60e2426a41e78cca032c03381e7093600347b2806683cf376c0f38dde84b314e4298853514cd03ee12c976480cf034c07d80670196003496686650d0a1ff43b580e329a64e0cb3a820e81f7032c033800d0222199434287fd100e1dc43b5837b0a6e03ea1bdc58f2222199434287fd221e43bc01982cf0ff61d743b5973f06f658ec9b78315016207040f8872901ad0eae6b794f08707093c5ec42598a723cd2033c00d0a0e003412c9695001a019c12c91110cca1a143fe910f21de00cc06488030da21cdc08893030a1623f4a9a83e3075634cc66688fb1c5612648db8383085d0eae33286850ffa443c87780c911fa0f8c888803310061b4439b853519b6235c24f91b7085e187c1c1d137086d096633286850ffa443c6ed8591259a038c12c4067801a141c03341fbadaa27e2033c1fb0cca1a143fe97e525a24b342bc806683f7032c006850703f60e0c1d5849bae7e27aa1d5c6650d0a1ff434085791bb60f8cb8e8389896258621c1c61b04ce0e0c0ef8388870719941c143898bce0dd43328685100e1dc43fe876b1d410e0e8888ddf11162224a1242598cca2c446ed9177270507ee285800c824307e4af440cb8196034e283800c81974b5c0068507001a142c09086650d06038c0698c170d02309ca6988030da21ff43b58531188221fc47e820f07fa04e401082d506d2093c12a8ac506ea17a406581fb051a314c15589e681a7038c08894d32d5e4c1c43f80d303fb07f489240d3a9a623f41f1820f0272199434187fd0ed6443c40186812e6a14d494c80d31d4a2afa107c4bd2951034e368873704ce032c617849f086e187c31285f501a5048633286830ffa1f0c006850b0242305c626944d184d04867cf86651bbe376c09081e783be0f8cb3641e1adb228e20c8c69321c9046e1c68e3c8027541c1fa801281eb03a406e8d6e8197050caa592d307ee455c107925880cf443c16793e0801b00340658067032213dc5fb406781ea032cbae800d09ee019a07cc2550c024f8a033c0cb00ce0fac1f1978b0d121ff43e180f880cf03d408d806701960034afb84f90d12200c368979503c2079ca688ab083cf4fc44b2937d12690786be2925683374ddc9a4411b801a13dc340800d0336003425d806703c21a243fe87c301965d5c706811b2b324fc44a5411b8d121ff43e18e6507c63a3a033c06701eb13dc0064067801a1c9406580670d12200c368868106b6079c10185e92b6a03d408d82ab2ede565c3128bc117ea125c5e841e7801a032cba684bb0d121ff488787c31cca0f8c26a84f9019254d42a483aa80cf13dc392868100ce1a243fe87c309f2079c0ef8e0d2ead078600680cb09ee57da0e1c5f126aa485c9b390190c3d032e00684f70196078424d81e10cca1a0c3fe876b070609641c181e10196199434188070ee21ff43b5910f001a015c0e192988707078433286830ffa1dac1c180eb2c7649ac09c8f1c8707003439281e10196199434187fd221e015c87780c90cca1a0c3fe876b1d350786065800d09ee314429a8c2c838713dca6a8b0925ee251a065c0cb0152070c006838309ee1812065c1c3001a1a041ad80cb0cca1a0c3fe910f09f213dc25392cd2d7a06ec53c904b21de3f0424f849902b22932065c1c3019600341c493ab03be44440f0438983860e0c006868106b613dc0dd8fc12f12561a1c1c1c3070600320e1c0cb2f160e240e1800d0a7e1b7236fd1e51b011b7627b956525b25d021c4c0cb2f160e22337c49f1ce50e2600684f70d02070c29f835b0cca1a0c3fe876b001a13e425d838d071219e4723902d04ba2a9c12a9004871319941c4853518a634e47038c168a7f1a041ad800d019617a472381c3215613dc35d41c3801a032c340819b89f2050a033c2032b6a066c392835b058a179c03381c2819714fc0654605af1229d229fc53f2f1244f229fc665001a14fc27b96dc8a7f1a0c3fe87c3001a39941f183eb0705) (q (ReplayFast.packedGroup 6 0x247c71b83d707b6004432d84e715721082562c1171ff92b060878ab389f64b6a301c063060a19348818397825e0522031c92f00c5052600692da80c7180c0fa82051252007484b8207025e06ec55980631d16021c0a488fd297a53aa031c12f0c06081c0fa82051566018c32383970d164f3a55cc6732d01018e269860305f604bc10381f5040a2acc48f8929071a018c22a87ef1521018e6b585330a6e018c31b96f527ea3d121cbc1bb022e0e5a559c929003a0e3408784fb0d7608349e743979ffa00344ed8949126227744e489890be2065c1cb4603925e180a48fc38d03765b7c903891e8c07093409782ca82933ff41c681bb029237d43014a99845a53da548c4a71c6d292669f85431a1d2836b1a905093d711b41b5ca570a66332a1a5c9310a7226aa097c12f0a06038219aca0d08da03dc65f412f869604bc070836b060e1964bcb84d4825f0dac1a58335025e0e2c955412f81d604ba4b6d6f7004504be070850906960cd44b6812f040e0e2c0ef89eb065e0854117802314ee29e49688dab0ee527ae0bd898100450cd61b5834b2aae0cd24a5c2d507bf095430096028767061c1d9433594920cd44a580e10a1219fc06f836b025e07d41a597fb05f627acb7983df2de929de0bc817f234d252e1a58e3b129602a453b492d925a277253bca910046060c0c58a76952305e40bf8a77a34e4c4a52dcce30a722a224a5c0e12f3e252a524d79f01c1252e09781f5040a0d2c1b5894b1251045e7678fc1022e3e0a4a5c12f01c213e4284942705f608f4913894b082e55fc1ed867f0022196a4a5c3f1047a2922097d2c30696433c3268a5b06d60c3432b82dd0b76252c0978245271608b252dc0e12f3e296a539c52f1a4d296e1a590cf0c9a388c4c0c2ab0699252e1a58981069616ec4a590cf05ba0b7c070836b2ff65e5c20b8a49895a112a4f5ca7925b6066c7208772869b4ca453c935525b50cd627c80e186960cd41a680e08b97109c83b40e1807a038219ac0e106d657c418640e181c20cd41a581ff1661038619a836b06964fb43268335069603841b580eb2a0e29249c881810b130614b7c445ba3923de219ac33509ee038219ac34b075e0cd2008c00f0dda116c1178010866b16242e582db01c219f43f783350839274e3088a5a8b97162419a92c3094e1624ad88a670b76575c8dc80df0c2e038426b8daf078227a4799907f210e172c77743358b760cd40704257978a095c5db45898b1213ec070458993d60dac1a5858903ea081449483cf2586081c25389d28b1316241a5894a94cf134ca0249eb86961624961894b040e129c4f5494ba19e092440cc2dd045916261a580e106d6206420c858927d20b7c16e97fa9033252c1a580e106d616249f482df05ba5fec00c8819045e1c6a40cc36b06964b0c253830d09a64eb440c4a5b93d2414a4a5d2c3069603841b58a5b061a07d44a5836b061a081418394950c5f18543174a5b94b60d2c17d824c94b7037c076834b01c20dac18296c903ea252a524d801293d172e01285ca94673f6c372861523c528be2758b44928b2514740405d85360172516c5231dd128ae7e7842b1f9928a67a681191e71275651489d5085210b482e4a29a0ae3b4c21590549403280475344c59ff613140104a27a9ba5012511c18b2df125c67e58edd022e3e321a7c18b2d1506c64f4963281c303840d8834f12e2541a0d8c0e106d60d2c0d881b71aee03aca414a1f996231e424e8c9c81c30d2c0704a1baa4a3a9a4ccc999131612744c84a019f2610b47c649d59daa109c76b40e1869a0dac49780e0934327544e38499134125c61b58e230c9a134c1834257893a2ef2070c36b04ae03844b890cf061a194c6bf8a012ee226042f5488991122a32500c0e112e2433c3298d7f06d6195c35c825714020b242d385ea942704547be4a0d9c4e295c5768ccb04aa04f47b6497192e203840d9942a941311b46734a05997e151c665496d845225b24b8c25701c2081c4b84a0183660efa4f6c5831b7e1a5c2d148199c6e04c2160c46d17ad03861a6851101c238ec16040e1869a1444340838f01c220624f5c927026127a6654921c9253525449449d5892e127c4d449d3926a04c24dec8b72932127c9fb4987aa6a266a4c1cc810a8e32324c0c2c904990b06856979a80bb027416091d500b9247eb68891e92e31114a14496f8c2a4e5a4b6c2db0cf65b0a4b2ce571c19254e01380251de5252e116824a928b3afc1368eba926b412c767842d207124be01e806901da0c32496d421123b17c470f43e188c60f823c8c1bf0f223ac20d8c34d0a21038628280e10a0a4fbc308834d215a247465381b12dae31f20d8c34f03623e14497941f02fe24b2497c18b125b414421084dd2085247664d8999178a1ffc64240e1923a0382493cecf209610ac820491da7de18441a6834f27de0dac2108e230c9a0c14183803d09a6247245bd3e7116d038607097b119f503861a680e127de0d3c496941f02fe10840bc826102f6469c49385bb05b619dca47492d869a03849f7834f215a09840c1834d0362062c8d38421124f249c4de492b8932127c5e645898cae16242c58929ab220c1a493c92901ee3dd47be8409124d24a66038fff1571249e12a8b16923b17c472548e98cd24ab246ac0f717f522f624b8ce89173129c82648b799f6) (ReplayFast.packedGroup 6 0xc2c326865710124e2a0ebc30703fe0dc4043967901da004417a835109ee55cc72c82ff06a604bca0284cf0dea0e34a4596f5001e16f42e09739048e19740eb85d91111075e155824f03ad0b7ea008d2083af280417c82df03ae50b407b8bb512ce28840c986fe860f0c1c0088087025e0d4c1a882ff066a0e34a4584f71012287a183c12f00220d4c1a882ff066a021c27b940522a6021c27b812f00220d4c1a882ff066a0e34a45912f060d0cd64c38cb1148e30845e38caf0be2564a184c227048d0c1ea028401060e2b0419a4307958226aa17fc12f00190bee546853919cd0be61f089dc85ef288429c8bd685bf075c1f09213181a03dc68741d793b6075c90789d083af276c2f889dc810f00441a98087025e0b020cbc1971261021e008835306a2021c11c81d705fe144425d931909aa00fc1ff42dd8c96504a0ebc01106a60d44043823f04723964a84830b0cb20b742889319004200fc26a408780220d4c09786bb06a20e34043837301d60fac288800d29161154350958d0f8e17aca77807d0c5e00820a4ca2914363a52043c12f00220d4c04340ada3be53aa043c5ad0d4a4b6a008c08700220dcc09785070a1a0522043c08703ae02b410394f10cae0c22056c0ad05be142400881d709f219fc17c83f10d325e5c6d283090cb607d42c642df80221a7c04380ad05f25a641b8837303ae04bc34c82df0f8e56346d28a0904be0bdcaa28dc529d60bec33a8505021e06ec745881885f70be4008869f010e02b416f96990f8e282434c958d05ee371417d8b2085bf081ca3482de860b0034a4542f9971e075e26981d685bf4bcc54c41d780220c0c056869901da075c281850509ee19fca7b80691412133c0ea41d780220dcc09781d70a1205220ebc12f001a0044043830306e606ec07680df27520be4056838d0d3253dc0348a09003e075c27d810f083e247c56288b083af075c1c6829f2916144427388b0815b02b42818304815b04bc008869d101a021c006948b071a0c1405684d32d3213dc1b8869d101a1a6434f812f05be081c17b8439053e13dc09784cd101253cc315892685bf13dc09791df0612196416f810f29d6116c18340ad860a04bc008869d101a021c006948b071a2e3c097869d101a02b414f84f706e200341b9869905f20c0c076957329ee01a403f90a7125a2dfc2678b451ae924b64a489d113560fa45884305965e0042043c0870a122c84281808685831844006838d1651021e58b8505010e0b0217dc4f70cfd021e58b80110d3e04bc571808727620a7a043c087162e141c01e8011010e0c0c6d291df29d6004458b8ae3010e0c0c0fa8207040a141c77d84f72b1a0044181820503ea3bec1f1820703be0dcc097810f05f503060c08189234d021e58b8ae3025e021c9b480c1007e141c03440c1801a522c1c684d309ee0c24283865905be53ac0878304810f004458b8ae3025e030449680ed01ca01a4043492dacd60c22043c4f7001a522c1b8838d06e603b407295732dea021c2488b7f1259021e006808713d5030658b84f7025e2b8c006948b071a1bd428380c113aa2e3e6d284d493ab03b403440c189ee2754248892d16fe06040878189018200748c94b7f8ada481a496c92d13b5284632f86832a5e5decba1496794222f5c4b395e3174908761c2821c968b53cca7b4b3184aa2c4a58bc12f00220dcc58b8a06965f04bc00683730d3a203496d4b29a91641aa593c1811d1a0614b184b21825e00441b98148962f0df496b42c18c2204bc006838d05812c468048fe704da3ca257bc9db13a256fc4a447d79db63f247c387d71eb92b8e358880c959734ec29a8ce295833cb4833847720b500460089507300203ac71993a502f2510a447c66b0d4e223c40a4a91870a57e2315c5cf0c56092a50fcedb20ce10ac82f4835ac6a184483b40118022141c41a4a09845a092249fd08d143d20d600888350a1a4b6a494d1d729d520d600880e52ae2081c0ef865f2a020f8c6ee92d090333ff41c681bb0aae26b449f8fc7201609545bf4603832a064c62a41979392065c4c440118022140c2848396881f34ec2a18d0a87c3303c07b8d10866b33a465f8bd715da30c415a840e802324bc008430d8a7224c2160d48b2c6a40ba008c2c11c66368c32c812f0022141441a84d3053e0c342b681790ace14a420a800d08c627aa186c12f12e6141471984f72ae620d41c6800d2916481c4ed89d113ba15e42f8862313550c1e00689be8583004409784f70a0a0b0418683072a02077c0fa8207040a196416f83e3297a043ca7582fb871a0beca45830588b626fa17dc65f1bba54ba160c0110a0a13dc097838d099e134cab982fb0ada05e42b391830ade0834294800d04c2522c1608e1d040e4eb416583051032090a160c00d053e275437a82c1137e0cd450442fb8022141427b812f001a0e34ab9948b240e0d2a031c42107c100460088e331b460b74ac880ed125e5434097838d05be20d4269806309f6043c48f82fb1c6e0f5cb7a85570c0626b47fe906520b210b476c46039c6603b441a84d300c613ec6d1812f03760b7c087811685f724bca8684a680c7368c16e81ff025e144414f8a9908322a42008c12f00c6003400883070c9a440c96d40118c06081404384a90c0607d41028929212e04bc006892f09a60bec00e812f1582))) (q (ReplayFast.packedGroup 6 0x7d477d83e325b60d2c28381df034e54bc1e687cb0e8e50bc155827111110ab6ad282f482bb04bc05480cf0022575c6be92d52c6a18448dc820503ea3bec0ae85030a16346c2ab81bb137e0ab47e8415d88be58d43088a372866420c7b58f3320fe50b4204815d151111ce34f8d6f0b5111565988d4a887312f405642af893e0aba1fdc19f0c6e5bd21f5c56d1b86299a1f0c36b0a7258521e6c5991bb215dc6a843979e0a3a421a9c50309550d4627b92da867b13543e383d30b190be616080a98152575c02c40f393422662054c0a900b25c5c34f90b50152081c02c833d09a635f2054c0a900b2033c07984f709fa12ec33e921505b604bc27c92d126524b5cb5e865f1bbe376c0ef83e91afa1d3c06f8699164e196c72685fd25723952079c65f06a204bc02c80cf242a0be407981df0a060e5c22683532dea54ba1a9c65f0d061ff43e18ddf06a503ce09780cf00b2197c1a882f90d06200c39c87fd0f864854079874f06960e5c22696f52a5e1ca41a943978cbe1a0c40187390ffa1f643e183972e8e5e3466b837d252a578c53f43978cbe0d4c2bc85f50bc24a541cb944d04aa2ba21cbcc81148259044ca43538f56324c1cb835318590e5e29c925f15090d4e65d964114a50be632f86830ff642743fe87d9242a1a0499492d706a60be4300877286a75bd42268511252a5ca4978960d199d0d4602c80cf01ca35f40ef92150a0e4b446ef932886971ad434f834a866b1a7c30c833486971294a704335845e18ca17fc2f701820cba17cc65f0d021a0c3fd909d25aa0df435542f78306062c29440f38152033c02c8335025e0bdc0ef921501e654ba17bc33503ea077c02c80cf242a04bc16d82ff0cba19f434187fd0ff61f0c3ec909d06960bdc17c835128c22a0495c89ce86a329f44e5964119fd0d2e072850711fa0f8c2cd97450696316c62b975517b10d2e74397f12cbd0cd602c80cf242a04bc19a86810696332496a81a7056a13dc1a6434b8d02197c341880319924b540d387390da20ad484a834d0a0628dc394849908a10cd602c874f0d32033c6be80e501da485416d812f2dea11340cf86370cba1a0c3fe88030ff61f6439c86d1213a0d2c19a8cd728c24a546a4434b8cfa197430892d70a0617d46309052866b067cb7a83d124fa0cd453c8503095638dc8224335833e007c13196f507a249f4897844d066a140c25594f7069638dc3da434ba76e425478589e9046e1f3219ad6e726510bfe25e96f3250653aa17ccc5b158e315cb028c5881e703cc17bc6831bbe1ff440387c30ee236b46a78b152fe6317a079c63b23e1033e19e8058810f14dc48b405980b203cc0439301019e5e1a02cc12f00220d4c04380f3040e0034a4594f10cae15d42f2930106a2016417b82f906960bfc5108c0d1812064caee42ff85fe0b541f08a8d07be2a2217fcabb07c227ca17cc00d29162b3c6318c6712962ed202cc20700b10bde0088353072d0ab60ce819314f503ce09780f300220d4c18240f3866a04bc043897300220d4c17f82f9066a04bc1c68087055a0bdc0798bd7157630341f58353072a1ddc298876b17e23cdc0759645027236d2079c335055a052c1e682f90ab203cc1f5c18f06e603aca2183ea81e70b5433583950ed20e1c77387790a32123c3b08413062a03cc2a642f786e61ad4b8487bb29ad0ab6008835305fe0bdc1e682f900220d4c17f83350ab20f84546885110a627cc1568a8287c3064c1ca87690ef204f43b0841309ee291467943cd85f20bfc19a855900220d441a98949106625d4418866b079a052c4ed8af72b7a095430486070ed611cc3bb82b30f7e0e521e6c01106a20d4c17f834a85f30cd4043812f12e604bc008835305fe2ed41a88989066a0be43b68761082613dc61f4335879a04bc0088353001a522c0438351066a34fc5fd89031a6a2724482866b05aa0ab45868f3b049e1e4c239920f0eda1dbc3ad876b0c12181c3b0873d10361ddc704880b21f60e5428b973c855b0b5433595bd04aa1db43b7875b08e6483c3b0873d10360acc15686071c12202c87d85170e410cd6097801106a60d440068334879b04bc0088353001a4e0462a437186fa568219ad381066a14d429789ab1996067452243358a6a2f5a185c0b10a990c1e29a8c2285fb4fd462041ff8c0607fc0ce8a7a85eb352c66e8d472366348216ec9231d290a7e6cd8d6d083a13cc21041ff9312180c51a40cf840e0dc42f480cf29ce455c1fd80810421021e097838d00220d4c006948b010e18448354087810e081c8648583275a56d41e64087810e0a7c0ff83712cce0b7214fc12f001a021c008835305ea08fc17e838d2916115414f42f9801a319c5da95bd159d0bd60438e9905bb04bc0088353001a021c160c50325b50a7e28197f6810f00441a9812f010e0b020ebc6152c79021e008835103ae5a6400881d7053e021c11c84f705ba135214fc01106a254240ebc0870022075c1b982f5053e07fc183830b0c9a195c27b955f05f2527c9c542f9803201f490c9350853f0bd404381d706e6052c008835106a604bc18384f7001a0e3414f948b08aa0be419a82050fc60f3c50f433588aa156472c810f0bd61a842b787d6860f03ac0eb42f98b8617ac2b8817685eb0fac0ebc4ab025e00441a9835105fe0cd4043830703fe0dc40eb84d309ee) (q (ReplayFast.packedGroup 6 0x3743fa4137826e0fea239ce6d0a2104de1b780e3036a05dc8a48136876f0c0c1578681014e095c1b783b7077e0de40da83fb064212f4261931a86434cec9178772855f0c8400884730ece1a2440186d1259a29e499496bd0be2197c30f80f329ca0aba239c4f70cbe1d9c2398335866a3322239c01106420c0c1ae88fd07f70ff4034824c86431d9c1c7850709fa197c34188030ff61ce4368909d14f24ca4b5e96610be2181465c92b5199d0c0e1a080a684af0d048d841378682090c190813681cf06b478640a781ce00341fd8681014e0c0c0cd8011014e1a04073800d06de0f341fd83030bd21154bb783eb07ee14fc34481390ffa1dac6ad824f051a0aac8db892b04ad0c0e1e6830287f7029c23983fb033511ce053868101ce0f3400681b70d720dbc27384e30a62155423944e78aaa5f32271d1c317a511ce8e18bec88ab2c9429a8b2a814f029c006927b049e199434287fd086b1dac3c940a7814e039c006843506de00443329383059e1a1488d87fd26760324887876b08a23a9409c9391275a441492d877288a34fac9a644358cca5dec34243ab953a14d454b40a78756029c2f48435001a52ec735800f0c2a10e616186be886b029c07383750bd20a7c00640a781ce00341b781b707f6029c21a800d06de06dc35c91c30a0e199434187fb0f5a1ff488790ef0192532427b81712292060421c8cc7134e423c65d44398a6205244dd44358d7200448e18056814f00441d586650d061ff4073800d0a0e0feca2481b706de443c87780a7019253240b89149030205221fdc0e70aaa00321d5c0e707560dbc00643eb8f8a03d48ba43cdaa96050a1d5c5e51b06193ca78437b8bd20a521aecf17033d0d2e3cd8bf881cf003407385e9243e087c16195b524f642441234303858656d42f4836d1cd60a7ca5d861109c5039e006876701ce29e4073800d071e0044181910110061b441a58a53013248842f881a086971fec84e87fd0fb2443c34092cd0dba5d741a693290a6e4a64bbc826915c90c0e006838f2cc10bd694092f081cf004417a830316d22f5452a80e70a0e26a2181c2f50cbe1a0c3fe876b0a7227c217ac50300220d2c27b91010cbe1ff440187fb0da2427418184bd2afa141c09c87d90ed6443c9d68e4f00220d741b593552ef20aac1278f0b05e90dae02b8a5317a638544d3435da75a393c1f1801106ba14e43da8c93141e27e49aa83ab2ef10d7670384990bda210431284010556173c8538f0b0a72277c8d189ee860744043fd909d06ba11443c483032896292a181c5330a0e0c0a1aed10110061b442988a370a720c5c536434b8a0600441a584f72202200c368836b06ba0f8c47e80c906f627a423a861e86f7197c0088e070be2015c8758a2486d713dc88087fb213a200c36887fd0fb2443c1b5837b13d22edc5a5862125321ed4134977886d70dac529437ba2021fec84e88030da21ff43ec910f06f62f445748b6526aa4c74bbc437b8bde4e3c1bd862116ba2b845e483ab84d244421b5c05717a6385428389a686bb440440186d10e6e1ff43ec865f06a714e41a98c93250229021a9ce07093217c42178a85081229821a5c65f09ee0cd651b833508a21c249cc8788866b14e42988e0714d617bc536430397962d7c073899e85f32a44b6f84090c85016602c8ae485eb47f455542c18d6a1eea156cc2526b6308a14fc6b90f75096e1e98120840b198c1ae41f58bca1e320aec411236a096a097ccdd1a42114c6a54121a1821fca076c0eb04160fe41f881210041016629b853513c5004602c95630021033e82084352071018eb4c82468023033c0318db7002103960c1817d02e5037e66e85351a6902a624c85fa80c7018c28482f900c7033c00880a90cee018a054c0a9019e004433e806380c61a4c16d83fa815302a403180e5087102a60318693025e033c00895d705b602a414f815d225e5bd422680df0a22134c1fd819f0cba007c13180ed03be07d41038215065a0cac119822f0c32081431a94052c6a25946574205adea11341024207897a0bfa0faccdd15062c4c6828d4708aa329403a84091e2503b603196f5019e03b4349801105b60fec32e844d2bae02a4097874f29ee0854196832b0c3207d41e68069040b15b41028539135613cc9034205951218b454641f589a644bcb1a8353106a41ac8438f3308ee13ca06fc0ed01be018c0678011040e5c5c0cf83f508e5057621c806380c602a427b8ab280c7033c0088063254219dc0ae82db23e607d411985050d221a5428493d1094e299c51b41f5819e0044031874f0d3a1faa031c0a9058204bc0548205040e057407280cf002226fc07681f5212e037ca04830305b60ab496d892f146e134c96a842100c647cc1f5837d116259444b840638c92018a102c0a9019e00443a7820505ea0d2c96d42f582ba0394288812f0152033c00895d702ba037c076820507560ab417a80e5137e1d3c8978069066a08941e6856d09cd0ab61568a3707d20daa279c37d1861139e85381a725aa0df458896511ef625121e6c6191ae90cd60ae84cf019e004416d95d723e619240ee80632b210bd6269815c840b033c008815d01da039405495d7263e140c89796350c2253dc7f68f33214e405c136943882bb033c00891070d3a1fac06780111afa441c34e815d066a02a4aeb8207040a) (ReplayFast.packedGroup 6 0x69e0c4926c8213047c0d385030211069e08f85bb015a069a084c34105860934161821f021109f6164844e823f141c08f4205802203ea08fc0a714220d4c0538389040a1384133836d071213dc28195350cbe1ae4342827d100a1b4c3fd909d10061b443fe87d9221e00441c7836b238635640e1818f023e209a13ec6850ff61eb43ae88030da21ff43e18539062e368470387ab143a298431f86411c1203dc13e44e1814e4d0427b865f0d0a1ff43fd87c3221e1eb42cc850309c254d22ccc93b155638544f144e18a723684703891713be279431f864101ee570413ec6a309c1081605383530712140c00884f704fa029ca9a820512a2570c59242058cbe1a143fe87c30a72381c6d0891913ea18fc32095c101ee08121c4c5990cbe1a0c3fe87c3221e16e473285d90a060e222ecc9a917aa385452a45b993b22a2c70a8c0a8b330044a46438987d254d20d3d1010ffa069c76180fa86a70b241a985e706da3fbc7c497b3007245ea1a9c2c907120b241a98ead037253341bc90c68ae3096472a439189fa0e422a6c0172c8513ce29792f48457544c11544e7809e1bda264c0110f6d13162239692894319e489843cd81d25cca1c8c50d2e390d3e34d834e871302140d382611e150d4e00880ad897a0d7405643378be2418a19ac5f71c550c2e247830a8643385c85d42058d46081217ac36f0f750ab61ba8800814f029c09b8e7f0cf6160c8648229275a1a5cb9794790605077634984bd29410726a5e84c8826f04dc1fb84c5039106ae1fa83fd292621fc6b796f2826f06ac0e481370d02050c35d81dd055a134c1f541dd826e06ac0ee832106fa4c1a0eec011039207740d58681014e04dc288887f0d02050c3d38d6f097a1a4c34487fb213a200c36887fd0fb2443c7368303059a23f406482ed270e5cd419a84e6855b17a41ba9669100252eca4341dd8d0206ac09b81c909fa197c34288030e72050c0ee933b079a5fc498341dd8392038ca698145041d06ae281833703ba13dc17a81370cbe1a1440187390ff642741a9865f0d0a1fec84e88030da207241ba85e9026e06ac9b393550be20aac146824f17b2260c71582ad0a9a32e20d5c6850ff61eb440186d103550d4e32f8353071214c46488d25255a33c21c4cd0d1a52596c63242f5839207741f583fd10fe35bc6c441dd83920cdc09b85590296004427b865f0d0a200c39c81dd05ea0f3432f86850ff61eb440186d10e721ff43ec81ab244217c430f8481071213cc18b898287134a042bf91bd0b660f241a6c51708b10bd632f86850ff6427440186d10ffa1f6425e88fd01920bd41a68335a0e20e2418b97f118350bd632f86850ff642743fe87d905ea0e2483842f59a1254fc5cc41aba89e166471585310355077609b8337039213dc32f868510061ce436887fb213a1cdc00883e309a6077419a83cd031e128409c82f50be2015c9058c6085eb427c310839105ea0ab2250c5c302dd07761fa83fd014e072443f8d6f0042524c11281dc879b0d4c2988c9119e234949568d2886a732f46728c77255a33821a6c4f307125184616433783921a041e643358cbe1a143fd909d10061cdc5ba977505ea13cc2fb82ac85eb14c460a8c3328e2311213ecb5d0a7227f20e4c1370d0209f434488030da2072419a83f705ea4ca453c92d7069a48842f882b50c3e156ca738ae485eb072413e86890ffa1f6440186d126520bd453c4335839204dc13e868910061b4439c8335066e5af453c93290c0a29d219bc6810d121fec84e88030da2135cb5e8a7925ae4ca41a68a750cde59c492285f3057249244699652866b072413e868910061b44b5e8a79062e4ca20e4c50306a6004405384f70cbe04dc13e86890ffa1f643fd909d10061b4439c830f066a07242fa83371cee583c94a43378ae229420e4cc2d11ba337c65d8c9319ca4d5c204924f0bee2d9c2508493229e16e46f481c9066d0d4e27b865f04fa1a243fe87d910061b4439c87370a7217641a984751baa187c2f88a848bb32a2c8228a63255a2a1a13ed2ed04f915c640387710ffa1dac887801316c91536b2d8cc484fb004409b854d0cbe1a0c40187392a9615c4a78827d0d061ff43b58707259a393409c959c84fb193c13e459999be331c8848cba8ae3197c2fa8bac8a9b029c09b94f12a9613dc96b93a907fa19f46b7810b0e0e4b8c73144f395d22d94a688c2a89cf2a5c5b4832316c9126e0da83be826f126c09b83f7098b169c07ac65501ea135224dc1371cfe126c1bc84c5026e00441fb84e7055e0c8224dc1372a96131405386811302126a273c50b026d1316281813689370d0412695d122bd0c0e1fe83f50fe904de09b82c30d020c0c0a1849b014e1314b8686890ffa1f6499d87730c0215fc705845089c703a4a7744c58f4e020c95e84c30a21126e18193f3014d0fee1c58d76876f06dc1b78bba86070c0c09b93ab05561a041a680a706060d0428382292eed0c0e1db813705561a041a681b306060e2c0534303814e13dc181865f0d720edc09b83fb07721a7c19a84bd09360604a7e43fb87721a7c2d543b7859204da157c35d11f904de05381370606556212bc4c50042196420c84f4826f029c157836f026e17a4146829503a60d041218f1f007104de1578681014e095c18183b70d361a5409b85a90caa161426a931b01d2)))) (q (q (ReplayFast.packedGroup 6 0xd044a2836f035a05c40bb90a1286d25261a085571f823b3c8278f59023226b24a2c0e7045e42b4497478d8c961e32073c38b01cd24fe30885571a362832073c3410046039c53b87069277105490f4931a05a406c7679041209e3c947c18f590536122c861492f84b24b6a0d3c38b034d1c7684f89488c7f006c00a8212834f24b435c8341125e008c164863f034e1b7625585728c7f0d0401182c90d720ee44088fc1126218fc01e82370e3a1b7231fc341205a18fc19782490302435caec49318842185c820848d20a518fe8539005054201bc767822f1fc600a404d8e67249a108408c863f1eb124be0d9892da15a1442495c5570c2227a45cf9050924708bc14848b7916e12644de40f587ee03d42d1414f829e3e640a78dfd1e85247e929828a922f17a4101927b03a65baa35fc6110d7d131e17184c691a31ac43f548bdae1a1ae43f5850707c20abcb1a853f0272234429c8a8d1512282c45e89f291a32dac6718aed19ce22f616897a291774d5c2ad92448fb733f43348d41171a2c3469f82d10fb6222469d47db8be215fcb028e050fb61cf409c870b102e12c492288bb2b6d19fe1c5867e9163222429a931f159632fc2aa88712dea150ca6c48898cf64dccab0487dad1e1772424c67b22d208a4b974841ae0203d241dc6770d221a6c72e90c90d2a160c1148f03233a0f3cb8748358cee19bc3cb8831842655ac96248278cee19bc10991e109c5206633d91f2901b206c90442779e2e375a039c7590ea60c7c8e6827700e64762199c10d02fe0ccc6c6480b9e2e107a400c2c929d919fe164867f0fe74aac3f1c61929991f5e31b84648f8b1a6c34f83be8f7b510435447b781d2367c26a47b5a6d634fa3d5d36d1a811e5e33b878d8cb247ca3c4d21b1cf91e1e1f48aa324bd1e0e29f931e8ee708a433d806507f247cc124865925891c2617180b70e111da6a2b890c820f08a4083474f8a86589a093c67b0cae469409380428e8f24fc6a088bd19611ca665f840919c51c2611492a48dff011c10946fda472015a37bc7832cf9131e26392e08dbb5a6c12496ef29ed1aae03e84e28d4b06cc786467f804605ec936466f85c208948f9465d851a074c121464da21e1dac1a5434d878a0d3231fc4d3019d07ce0f9820124b2494a31ac011038518ce35b895c8c5f1e1ca18405f9f823b3c08b805f1e49180e16184508937191c350445186de0d5424d434b8a9207bc8ec41c388a2099c0e1862b069614d4301462b8cbe3a7a301c62f17a5070e1c7845104ce440440186d10696180c3fd909d0a6a21ec43e81c300ad180e315845104ce180c5b48bd50c5f44043fd875d0ffa1dac32f83851d3e18d2301c535069718bc31591010ff61d7484e88030da21ff43b5845104ce0e3c301834b0c662f3446988d1038618fa319c62b0c5e1144301834b0c6644043fd875d0ffa1dac1338bf70c7f0e1431ad63727361f4a1a5d1010ff6334c1a593708c0718bc31591010ff6427440186d108a2099c1c78b8b110a221c0e18b8b165644043fd875d0ffa1dac32f838505aa180a319d10110061b443fe87d90cbe503222ac53516bd1146317845527064d0422844558c6611549a091010ff614d43cd8aaa8c6744043fd845526821e6c5584455a2021fec3cd84548c5f140c31782c30c56136c7ed818b2dd918be281862b0b1e17ac26d86b906de42a43dd96ed08c618b60c5800e8c57136c164836f0d6e18ac1dd8379213e17b46c581831cbd18ae0d684da8c0b15dc87146038f2639043cb831289b7004426d45f59b5a3dcc3e044db89e6136c12c81df0bea1ff43e185fb9c1a015a2fad099164917ce888975c8bb313542dcc0470f7a03ba2ccc7c72ad5136e29c84da89e7079c12c44db8cbe09640ef9101214a1ff42bc87c3221e015c50e859b24d20f8c1f480c9148623f428192ba84b3004412c80a7089e01646148b63149e1384880444f8022113c053825909b614e452e866309e61a122b8c1c5062913ce3fd909d0ffa1dac5018a5d2b3a596c74381392c3a29a2270c7fd100e443c3b587710025136e12c80a709b5113e02c80a704b25e321c4c2290b190966008805904b20e2488087fd100e4b3496b910f0ed61dc41be80132c2629321c4c25900b2440440387710ffa1dac88787fb0cbe138422780130a0e0e22270ca531d2e27ea227cb391c360344283897887134ae44a8425980220dac1c49341267e14e40f28259089e197c6ed444fa652212427b865f24ae0df45ba8a61101e427c367854b0546551a1c4c05906d614e4518865f04b2376a1b5c057259a03ec8bc850706b9096629c83e307d20dac12c953d1c350dae1b58503146d0dae27b88fd0a060324a9f8a3886a701d48df421f83da02840e240ad80224b3202cc0ad014e016496840cb8ffa200c3ec86d120c5016610f80ad071e44043fe88030ff61b4484e80592cc229e4065826706a614dc41e883b03864cb21a9c267015a29e488087fb213a200c368838f11a2234c0e19328819713cc3e183530a6e15c406589e286a71f0c5728cc1019739a406590ba80b3087c056838f2cc2016499c86fc80b344043fe87c3015a0164bae827d06a614dc4f193d514a10d4e57293d5199d01669518058843f004405692cc823f12646d081098cf608a42f6911d085d02b62838109023e16ec05380ad2a5d) (q (ReplayFast.packedGroup 6 0x47c2094c127190e320c0088b4d03be029c63f81e915a6197c88087fd1006376c6418c87014e31fc36881cd045219ec2e6865507c61f6464380a718fe15e46358259066e0dd4642971d01a5049e6418011169a16b49f78c13065631fc2bc8325190a17c409381df03da04a45dc82cf0cd60e049dd82ff241e204c895910f0fb21b2439690ef28620f2c05787d0825319cc3f583490452449c358805f049217340949522824f4fbc609867300222d348798bb90fd60d2411491270d3a1ac47f2805f0b9a522463e81272dad0c961958c7f27de00445a6928b15a607a4192432ba7de304c3398c8300222d342c195b526be17345698bb9042a0b3c1c090db05fe1d7c642910f2532077c0f493ab18fd0c965698c130633519464142ff8cd65a4418942a1964607a455440138ee21d543ad801285070df4610425fa13e0d0c1be8dd11675090e5158eb8846f150c1cc42358c92195ca8194f880bb37d473d8f1b12a60172112c2f12599084e14c915a840f32540ce8c1882d3073433d80e5839a163c3408229040e53a42e68225046a135407480e30486007ca038237035e135407180e90bda49f4114801101ca16f48cf821329ee0c6418d825f02d23bf40c6425f8d6a17b46c186271dfa359a072c699088a03940074243845253a4a508699088a001c22080e4846f08a4a0396a4846b17b400881cd0b1e194425e84bb2a0a140c285802928ba4c1a112c4cd039a081c11494e924fa51b41f18809217a13dc2bc933a840f19545c484d507c615d485e41d797121352072c03901c9073631a800c8397346c31a9270834f0734008821282eb0d546d340c183d203020adc38d001d048e0f487e081cf453420d40c180222cd205bc63708c1027e7a58eb7022a3dc2032c277083d017e02f8511254201940eb881880cb019404f95090072144433b80610d21027e03285110cee017c04f812300763c5cb53409f8a221e5c04ed69909a90196016805f0a2210849508065013a134c10384a702b5027604e83752b065214197409da54220d404e4065805a017c288879708424a8433b82ff00ca134c78b809f016e494c3818e20816f155c2538e37173e185c05b409f8cee19bc95086ff013b0b2c1214065805a144421092a10181017e02f92a10a21017e04e85110cee1a4434d869d01ce08a4253822500ca017c26984cf126a24ac210861104ca27a417b8ed1200e410c826902f207600ac04f806f054211fc733405f8452144433b8691094e1084493869d2b06017c25e954102fe5292032c4a7084201920adce371255017e253855700be3d547c588b7173d03060dd84a70aae017c0608b9f1d9a3d5c08c8fbe81cf08dc11982348183155c0dd910d228203045b689ad12f62dea060c84d1d990276114802d013a54242888677094e5a6447e84d50aae1964afd8e37173e413a04ec511013a19dc348869d104e0dfa04ec4a7013a3c5c97c89352d79027611484a7013a23f449a892a813b129ca198065924e5af2030c69d1faa05e40ba405f8aae129c07989ad209100b602c805f005a140c2128341071e0c3c1fb888929ce069c308826102b604dc7f99053200a10448ee916d0e9a1b64030823d203636ec224904a80c3092c767852505063c92016c34100be01640168767059200f4125402d80b20304b868137007a0d0402f80c100b224b448b970d026e3fcc104830f04963b3c13c9005082245b436c83fb010a3c94292802d0396202c067402d8b4200b41d68fc080bf0164112822900be08cc0308065026e42b41a0850307ee552c84b8efb2bde24fc05c957c80c308cc11b822900720d048f58137125a46c43b388bc80bf016402f80e706825f742128229044a163c1c7850307ee097c0d3815b026e3b3c8029039045e00ac80d809d00c21b6c370870d0d9a0fbc15d83c11d063c920d3c3410cfd056e856834111621f6a073c34100b242b411480c10a2204dc11786a481830d0449683fb06820164496891701820b2445e40c1925a0d04352405f80b2017c114822507ee039c060813681cf0fdc47e8503045242b41a080e7059224fa073c22506820934060c2091df5017e114822500b20d0449694d3083e245c02f8137041208bc84b8efb292645ac196832b0046159c8d896831261017e1a0892d07f60d0402c8229044a42b4060805f064a0cac126820922d63bea060c2c90c2258d4829405f868201644968917214e08a4a69841f0d7242b4011805f049a46e42b68d93124e574c3088adf194e3c9a02fc3411eb101660148503034d00a60d380290682016402f82c3059208dc060815b065d03060c0817b0246452403b40b79fe23f84828903f2a6240da02fc34100be0e2c4b6405f8682069c014805907160d0401195d1046605e449d90a70682576a02cc0652dc208943c6928c8053069c1a080290cf608a49ec866f058609243b98212805300a4073805f07160d04161832f030205ec06080b700b20dbc0748df280b342b498980ef008e016202fc38b06820cbc060817b129100a64a280e7045e0b2416181a7214e017c014815b8bd60e7a014c2c9058610941a081ad0c2e15542ab902d1f823b3c8028fe3209e414c150809b00de00a42478e6680bf0e2c161912f084a0d041c7894b12ca03047e0805f02b63c924b2c3412cfe576a4a5c34102f2576a4a2c0e70586) (ReplayFast.packedGroup 6 0x184482947bda7de0cdc453861108711e961be8e1e8f2f0b441be86670c0215fc6f3960310261dac364959d096244523c6c813031e19323b9c579241e18f4b0146adadd239da352d59b0f49082e075820a8cff0aac1278626881f473c8ec81df0ed60a343bb910a83eb1a9414f8c6306fa07d48ff91cf0ea61d548878139213a1ddc3c68d3b0cfe338a0fac6ad05560b9c14f8c6306fa1dcc3e9875b0ed61ddc3c68d3b081e1e5c58c943d056a351c6a981f502851e5e14f8c6306fa1dcc3e9876b0eee52bc0c7876d21d21524064837502e2338c29881451a4d1dce0ef86ad049e09a43b98b188d5b0a7c631837d07261dc4356477385ce0a7c631837d081e0dd43b987970ee21d6ca57818f06951e5e207829f18c60df440d86ad0556189cb1a86a7159613dca20440f85ce103a356c81b053e318c1be83930eee1dac8ec8139053e318c1be86ad19c51e3614f8c6310365834685837d21f213f44eb477399c60a7c631837d17361d4c84e91cd23b204e4356cacb0cff14c4693854f2c3a1ef2207c29f18c60df45cd8a89216e004c4eb881b09fa1ef4283840e8a37535c350429f8cfe146c2f4836d0d5a0a7c54446ad8cfe146c2f486ad0e1f03d40a146ad8d5a30241c2867f0a3617a4b1a861100125c6c565451b9a8e1c3c6a885790d5a302416a96350cd60e1435388130ed61f6436494310962113428d8d272a5614b2387c67f058e179c99c84630ee61c3c69d47739cd61d9e901800e8e1f19fc99c8a728cff296c33f86a48e070b54ade83850eda1b863b08e088cff2c643568c090dc2351c960876d15962c6433f8d508dc32b2c58c8d510a0e1b843b6867e8dc31ab460489d7059e06dc1b790e90ec24a6487781df0192140ca6484f702e200e4685818101ee38242a983792e363f6c3f68015008a21042d342ff8cd60bfa356cacb0a0e2b2c52d95f517361ab435c81b71aa21b8458c83411b4d1b8652d854921e219fa356cacb019256c427b86ad1a4e1b6e349802c8d5b14c4671429f8a6e14cc69d829f1a4d1a960088b9a8cff0b4412a8ea506c604e41bc81b706de3f6c0b9870f0fe119be33485f1269d024e3c0843680f3004402b4025804a024c6e693ff00f118de212842102223e3c0bd81252b023f347b181191dc9189e2f396588b9b180402b45cb967e2e2c15a8a9c8b7b2dac29a8b8c8353005c0d445a1a0fe172c843453b8a26155a292c021292650d228ec4f700591046a8c851084931044658851d183e0384124851d183e03845ac8411196244043fe910f2ade10440538cb08a3b0df428e84111962427c6568411196217b41c78ca926be003228ec4111962004412444b98cd60c4c05e90fa88830b3c1c093da88231414b5143d7833a0f2e18c832589f6049a18cd5372c19092632f86850ffa1fec6518b591d2e32b20f0cde11955049e0938324827b04a488841278632304c1248c7f03c20f2c51c957b0ece077c1eb8bb925321d4c84e91cd0bda049c9dc838523fa1ab409c813d0a7a469c63d43d783c20c6460982c9049231fc1e583d70ece082403f8ad306820fbe1308e3087af0f2c0f0824925da31fa1e5c319182607841248c7f02860cdc1248c7f03c20c646098143215a2ee4167812719022b4c641857f0c02095415bc3852c05078609383191826320464285f7056e07845698c830afe0b4412a9603070a42b45dc41e1856e07840938c81190a17dc18c8c13049231fc1e592670c2618441a28009070a2ee21e5c31918260adc359824918fe07841568c7b0a5e31f215bc1e1190a321c0938c8122021fec84e88030da217dc84f837927720c6460982b711760aac7ed8c7c8717095473a854886ff080c0534319824e4ee41248c7f05a20df418c92510d4e077c409881b0ed61dc4009946f246228e412782ab04d22b4c2f496588633049c640860119050926124837f03d20c621bfc12719024ee4124838b190a0dfc569438b86fa0b442bb920107aa5924409881b0ac21f0c887876b0d92004c2c985492b3a02bc1e384750a3a12e429d437f918a231c0938c81277209241968c872542179c9458bb90bda43cc93081df1026206c3b5877100263a841ba8a38865b0df45ba92572682427c40786cf01420a8c2fb928e84930b44093858f2772320446388c51826092464381310d0a518c9a087fd1006077c56983410ed61b441b6832b190a4aacaf2827a865749542fb861f213e40649ac424986560cb464283570492320a196c32d03d20dfa196c32b05a247fc3a9875d06590dfe569833786ae58a2196c12727720d5c16492a1255604cc5dc8379223e50ba195c2d1024e32041b68f6f15a509260938c810d664ee49958e5318d504ce9e081332f35049e1248615024d0c960088b4c84930cb41928c7f024e17b4641832b190e197c124909f0d0a077c3fe87d927c6093c13d837d18250cae1958c6a865b0c9463f81270bda2b4c0088b4d03d20cb45dc90f3182618d49f78c86865b2b4c0088b4d064a31fc0939341190e4a8430a432580220c94ada8ad2864b2d34192867b0b06099c424822928f631aca74972f00320f5c9d68c8303be12ac041946508da0d04609432b8a6a141463e43258b0637945dc81270cd6320c2f68ad305ff56f41c291808253077c053412780222d340938c870252092463f935f22222ee2124cc830af2))) (q (ReplayFast.packedGroup 6 0x9c45c580570bde15fc54e85fd16550aa65c3811d171a2dbc1f3834906b22cac07280f705524fe21f3cb8704e22e2c02b85ef0fa109c602b83e7170e04745c686730d5e2a7495093ef277a09c459545fdacae5a321f3c057023a2e3454e92a1106a2caa138cb3f01ca209c27d8b6e823b09c45c38661153a04745c586850ffa1f6445b411da59a047435b825f170a179417a931084bf032c31a411d953a1a041388b870cc21a143fe87c308e22e1408e8b5124be2d8208ec68108e22e145c392af03c639c401b86610d0a13e41f1850b01ca2dbc21288070ee220143698b3f110e2d849c183e711fa032412f92310c1618341598e67023911c62f2870e84e309c42388b850b6705a49664271971611c45c2827100ad11c62d984712e1916ce2388b8b153a2cac02b965709130e1431d4471a2d2015c3408b61259a0fdc0a1938481971a045c6848922021ff43e18471019512265b080570af2163c5c6865f23e21bf40ef83e904b22d441a0956d09f2391c02c40cb971a2dbc3318b6100ae2e2c2f880ca88e32d8427c8b51289a015a154c4090c6d09c65b085f102a715e43118b5102a62e34065866309f22dba065c5790d0a032c37e41538af2025e31193f8806b07a42bc82d104aa47fc9148d910eb21d4c01a831f0e7a47348df82710bba17843e9809702a611c41548489235115b6a6188fc8aa315b4257451b822a3b3a248c4fb00bd11ae73e87c30fce1f0484e85f724025894922914b2aaa188221bc0f70c6e108482043c98bee4d6215fc5090a064c7a09ac8d519f903060608aba81eb140c28585092b96142c15f81352f9203d21cec1df04b10afe28582bf2a96077ca8c801101ca484406488a6857f142c15f90f701e90afe07a850b057e00441afc16901ca14d4b1b89a4857f1a243fe87c304b2077c70682be8657077c74c40f58a16140c09a89c7065627042f280f51d110cae285850309f226bc33186830ffa1f0c4e28135138e38340ef832b118e270a195c50b073904d6281850b06be271427c89af21361fec84e87fd0fb2512c3b993670be226e4248853d1ada11348de94310bb6270c4e0857507ee49f4195813529d10e76008963701c90dde00880e486bf142c32f85350d061fec84e835f2fa2269a1afc4f90a162672195c5030a1625ac4e080a703be004488880e4857f14d44d342a5807204ac03b40e588d6141407240f98bee258c9d9861e81cb258407282bf12bd03964a8853512ae01744ac80e50a0a2582072c68101ca1a040e6832b12b6015c2bc80f912be47c40ef827c81f3073415289570d02015c07286b901f217c41b683412ab9039607289608657015c4b0832b129a1804a2e432b92c239bc40186d10ffa1f6402b85790cc242940ef838f1046208407c860104ce1774127827b0656257a07cc96112660d7c4a6863522021ff43e187d900ae15e470681df0b22257c13e80f912b50d7e1e48960857f0afc4a7850308d50afe34488030da2254418b805680bb017425e91350aa2149a0d7c0e100ad063633386010b650176282837702860f8405382030c5224b443e80a706ee050c2f291c70a3611140088507057e06bc8b483e31b0648ac32f849109a61a0c4018737146e10dc0ef91b90cbe1a0c3fe910f04f2186c1648d8b00ba06040a485fc80bb17b41c7835f00ba06341bc839d1c621c7202ec1df030e01721afc35f0291017602e89192532246a1afc18702323ecc7e4835f1f3524b61bb92e70c5321f42f2862890fb00441bb81430d6a146c22297a08a37141c1bb82bf035e1ad401e93a9014615ca03acf9123ea01d45024377857e1ad40d784a50ae50afe28185050d6a158c2f28639058a59ec008814303160ddc28d4279a2021ff488782f101f506be0d786b50bca15b431c82bf047608f41d78e1d04f23cf4164801106ed16ce2bf887d0b6520763338f408b5316142d442bf8ada1ad4b15881c84a3094415f491795d6180457448c782d20962462c37d159d03060608c02917b4804707804c916f581402b48b18bee188a448cb6903865caa37ecddb00ad070ea238b811122070c349850709ee0df40168b468387427c37e81c311222d5c84f489189ee2ddc59995c30a0e257a0e1cb9311622ccc0e18b4721321fec3ae850712be13dc4488b7691632e4c4588b470d121ff43e1876b288e2e045b488b70c8256bc51d94ca916f368428182489163511c5c086930a0e13dc02c47738be245ba304c2550ee5122e1be877287930e3c072c00d061e015c4a6865f22021ff440187fb0f861f6439c909d1162256470685791bb603944ad860127fa379c95b85b3252a46ac24583c90a2e11bc86240e580ae182449991010ffa1f0c4a6800d0fb21fec84e88b112b238342bc859112be077c33d80e504b122c6458895b26be17b4a2e48b180ae4adc94a853d089a145c6b689548c13099c88088070ee21fec84e865f00ae2534411882106fa2dd4a2e9231121a181c30495c6914f19542cf84d4909b19343fe479d8cc21e742da460f8876183a41ac57f0c020ada413c8911c06454240cc3811e810e462858390856f095416a82b686f71c941bd480ba0ee3ccc23890828fe34bec04147e18d5e3892318c2cf0c6243ba37bd167006211dc37b47db81762e5a31dc25506c717c41b196030eb618ec40d890c834317c40d093668fa3) (q (ReplayFast.packedGroup 6 0xb6c32b82cd09760c9c11d85e709fa06ec0a584f909f60ccc18d8dc302fe130c0bc861528d6095c23183cf1bae032420a80250dee58d2012ceef1f5e3ccc841880b004a4222199c23b0bce05fc0be8615205a414c351904e84770c9c329823b21560cbe27e81ba864f0d0417082e300420b6c27e81ad01de0cca11dc4f72926194c34d83b107420eb427e823b0e4a13e4193832f03a60a448aa95da864f0c9ca1743b189fa08ec34d872503760ec4369816d021a05f4aaf8923065d1b4e11d83339bae0cca1d8c2e109fa06ec34d872509761b4a11dc69b05c60b8439284bb0762008427e823b03761b4e108841502f2375c369423b863619f425d823b1bae05fc27a423b876213f40dd816d0d361c9411d97a68e134c7c37bc6890ffa443c17693828da7519ca35439f873e08d20ffc2c50d75065e0ff81968d570d0438446a5a3fe054a331c10b06050c86190929a8cc3180457a463781ee034a314c01116e509de13b841a8c4f04ac26a4623ab3e0a2a307c011112116ce00884e08b43188cbf5447780220d0a1f6c4bd11fa0e9c29643c385da015a1bbc6af0bce49fa1afc5350685025669c8d36806313dc1af8095095241dc01890870b4211dc2168eef048213c4275823f20463e5484482391fda013c2408ff904de1e8a1afc4d720ee12a484385b308ee41fc637855f09d64222015c9e90c2241fc843907708fe1f741e1878b0e1a0fb42d9802b19110d6e008835a810f236404387c306ee189c30785790b260f8c105835e8c4f021c46c87c30c470e74706437791b21f0c0438e0d03be15e42c983e322021fec0e683770cbe547c07285bb2c2e24da043c60f11b20ddc3408623128611c446c8377010e188e1bf90f68c1f440440187fb0da242740d097c886ef14d429b89212202200c36887fb213a068429a937b06ee26a4340847113450dde761917901d6039214dc349002213ec284805e81a7265c069850528ed09c62c1827081a70ddc14d824901a60174a3b40d3ada6266c10391010af207348f893411006077c49c83750bce0b14069951d0c02265214dc99b0536081c88085790cbe17c43fe88031bb61f64368906313150a6eb69899b0b1e44042f8935510061fec84f82ab0da242741bc81a113223f6c4bb93bb035509ee88085f126aa200c29b909f22320a6c29c86d104f6187a2e5c385273d0a0e2f286af22d2389430782828943067418c422b894208aa2d9c4270ded030e06182e4866705f4199454f86ea1aaa2a6c4bd125114ae00d854c89c322445d042578cf2095a062c69f0189033e21280ce845719ec11543d7ab5e0df412a8f370a7a530409c943f0a550a0e2f286af22d20fd49b241ab840e0f2c141834909f614343f5869b25e61a7485691290cee234427083d7040656d4a73821112560ff40d5808087af098c27d8677049216cc2a78ad7157a0f5c49c45b39932265c1eb8c1c8a9f17c412a900704561842141c5b3086e0a0a28ec12923fd0a0eb5b84e12db60b9c34985070a3a12f461082830b9603242a48d790ea604e484e85290a9e14f48fb81268b9712f452387a70d260924a6984f72926049c6df866903ea078477394611e82063c40982b50c9a396c56f45b3ad42156e270837f2e1a440440186d10ffa1f6412489e92232187c2ad8c971932581456b44e1a542050c02e96bc8797081c1e58bc7086f029c0ef946287972edc29a8505177909f61b78d9c84f7029424086a4840f172c1e5827b18320df41038ca50cbe1a14a3192570d9e13840ef824f055609a451f862715b1081e13d8c1907964a845df820709fe049c6388531191614348898992840f0f2c9508207177d09ee1e5827d066e09f41e586b7194a197c3429463086e1ff40ef876b227609ea13ec3cb15b25aac65281310cbe1a14a3187fd03be1f6413e8c9f29b632821e5d69d09ee5a1434985b3177e0f2c60c80e127ae325428380588b670c3ca9a96ab19490f2e2d98bbf0262188c103cc95040e18a40934207992a0e3c27e8993040e0f2a314cef90a1a264a311c5050261172e0088b528b673284b4e82490be251744688ca4886f0de41c28bbf068220421c1d15704ca3cf21a1c0cb171a054c08e837f04be2e12065c153012e2e2c19b811c812f015c0658b8d0be20e0c5c28579012e2d82065c383170a0d0c065815287070474ada8b870686054c08e927b215a093c5ec8b8c8687054c08e8343170a10dc5c695b524f60e0c5c34437823a0d0c5c28153058649ec10195508687054c31a8b8d16c215e42f8809682a7015c1548b8b0be20d0c5c2815316c10f9e08a8f9285530f9c1548b8508e24b32154c3e7171a0aa42d98b8687cf4b345b0811d0bce0dd43dc930e86870aa45c395b502390aa608e83e705522e3488088070ee22cfc1338885110e0d0c84f860b0c1a52bcae3923087cf0aa45c691010ff642741f342a985522e2c2848b51086e205c368833516c110de1548b8b07cf518459f42a9a542142427d8b5116de102459585ad086e14344ab42718ce65cbc2d3411d84e22e2c02b811d171a0aa41f38b2a855304745c68509023a2e34154850d0fd61a541a48490855304745c682a90b962cac2fec3491075172e02b8271171604745c683e785524fbc2e592a7167d0aa608e8b8d04e22e2c02b8b870bde0aa433a8e61167e0f9c1a487d087cf) (ReplayFast.packedGroup 6 0x9433c91a5018601a41d793e905ca073c0ec82930bd204c489084f7005638dc1618a2f0207003498f40c3800a00640b08031004a030c006838d0206522c71e4103803203a406e91a50cf203ac0b3800509764fa4067c2e5039e4c2a061c1830045009600c80e909fa13e4034802b0062009400c816109fa060427c80c3019d00ae27b80250055030e06180311269033e30881b101a5030e2698018806313dc27e800506b600640b384f905860094075816101ba1c94067891f05220a2c253801f0d2e08c411f93190186134c3088031144e27a2067c4fd000a0d6c00c816705860584392818307761a6c8b14025858a00642f381670e4a459200cc0cf00321adc1638024803312ec26a8103079e13e427b84fd0302053c09584f909ee040c27e84bb09aa006403483cf07ea033c1f184fb000a06040a5812103e6058c161828b212249da0f9c4a705ba0e3c121814901e63fac7758f9300660ed2095c4bb09aa040c1e783f507a213e406783e309f613dc27e800503020b0c0f9803d025507ce27e8181029f2ae42c4412b894e048416e812b0c6a249c11885a5029d07869648d32829f420483d8eeb20423e4c7fb8071090a009c08a866c8257129c3a38eeb1f260454ae54121840e0924a9a81e10e8e167414f410389f2033c25d84d509f613dc27e82c302060ffc0a18203094e06041bd80a700d2058c3a395cb013f0e5c04f4103819e0b0c25d84d500fa4b1c01f8622819f001427c872509f6003427e835b09ee0604919816300723a2cae54049832e136c2e3402b89f2129a012c1792d71001627c800500560124012867d0976033c04e825a819f00ac04e81030cfa009427d80490056033c0f984f7047e077c73687ef0aea4584a02820723e25a82067c00509fa00ac0ef804909f6009433e84bb016239b4860812104b615d494183db09ee13540678415025612a4236940518f247c410340cf820600ac02484bb0cfa009427e80b12182001412d8e6d250604841ed872509ae033c01c823302e6060c1984103800a13f40158049004a19f425d809d1cda096c00890e709a9033e7e08ecf2082411c0a79038816300f41d7409d9c8e08fc22240058056080425d8025000a370433e802b00920ffc26a8b97097600940028dc109ee02e406e809c800b00ac25d92c7000a02c400e80cf075e08c400293190161033e119871a8163193c33e800703165be419485d0800b0014349802b004a19f418784d70802106486980070316060c2788dc72e6e154c37c83af0de2115c18e848701625bc42fc911704fe05f475e86e50d86474a015c4fd09f200aa025c2652f9500ae025804909f61c94012802b09ee12ec06786971b8213541ff804529de24ba067c4bb0056135439282530e4a01240678039074e040c35083af222e0c74007410380960124022802509761a546e083fe819f12ec024867d052654443e3886a813b083c383404b80560124012867d0976012c25d809d0889012e19e8e6c80570124012867d0976135c02586970bce39b408181ff03aa088c2c6928307a613dc253802b019e08e4a02402b805627a4308908320ee11a48434223845207fe02585e703fe040cac241ff8092009402586971cda004487380e903fe01a412341ff8092009402586971cda19f42f381030022439c074828503fe13dc72684a702c21844a7b824109a650144f4803083ff184426b87d729ee090427b84d3094e501401589e9101504363f781d50b821632081c67d004a012c34b8e6d09ee1fbc517810304460432018cfd300623cca086c02101ba1c1a081c0e90e0d012e392804b002e07fa025c049004a19f425d804b1cda040c08681d507110436081810d0042037427b84fb125d04360868025009639b408182238b161072086c10d0cfa00945118338820700940258e6d021a19f41ed96f90206062c19c4103809600940868e6d09ee13ec081414f81361032081c7250d42074c0a797ca80970434392806909a60c3c26b85d50dd2154c01b804f0096007c1e08211240a371c22b810301621c0436081bf038217e40e986c680971a4c25d8223009619f475542238aa60ebc349867d061e135c2d6823509ea434c007831d030617e488b8457037e1b9414c8222846b1a4c025c4670c5901262f480490406012c08583030b55012e024804b04760c0c26381830e4a00942f480491cda5eac27e820304760ff4034823522f508ee01284bb00924ba4101813709f60fac1a8404b809213dc3928203009613ec2698f9706824ea435d404baf5600940248e6d0b0e17a439284bb0406012c1fe84d503ff0104108404b804a012473685850e4a17a43fa84f7021613f403484fb1f2e012c0a7c39f03fd012e2f482030cb901263278f3f09f213f40248069075d0126ada864f0bd20124007820329e2461c35f40498d2617a48fd402589f613f401284c309ee012406482db059a1c22012c2db004a13dc1578706809345cc012c4f7004a0b8417194bd0092009417082e300420f3c39284bb28d606142699466809348943834025804a0b8c1708725097613dc024804b07f2011487f84fb094e05dc8ef82591d1a1d1c0a792dc804b009412b80450475095e012872509c6009411d804b09ee13ec0bc82590f0508ee01284f7003212ec26a80e91c221c1a012c4f705c20b8c01083c10ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc40992a106fa583411a41ff80da01bc0f9c76b111905ae0a7818503fd053e098806d00d601bc113824b029e38a478a816b03e622d4111888d0d5e38743b788fb0e7a356447f41f3829e01bc125806d03e619a4a4082570692400a12bc06f04ad07ce0f984fb115d095e1c68897070a402a0f9c14f00de01b444694810ede1dac333873d0eee07cc423425380da01bc433885b033a520440f86690a0221820a7c131029e219c29a885c829f053c1298847026201b4035806f06ce1dbc18f873d04ae088c47f8d5904ea4e9c47d4257829e01b403783670ed61ddc12b423580da01bc1b3876b0eee1dbc18f806b1ac252bc1c9819d11d6140411a42578aba14d41ca88ac83e701c403781f30bc2177c2ba85ed248213ec28486f483e722fcb0088e70a0220b20a7c4fb03e6150c351814e84a713ec129814f00da01bc2a1866728ea22ba129c24b04a61a8c037900c84a7060c113424d83063c42125c13104c108d640f8825056a20ba113c13104c207fa111c06d00d601bc45a8867120222346af8d6083ff04c4ad98efe829f01b4038806f116a23fc4468df70bbd04c6098814f00d601c4798414f83fe053c09882231dfe01ac03781831e2201bc0358eff03023bd478a8d8521a608d4b2684dd03e5088e0a7917083ff04c41ba818502fe05ca0f9c37d115d053e3498569044d04c609881f31b8e15a2098c14f03e607fc256813100da01c4121837d04463eac7d3945905ed088e036807100de127411142438a6a22b20a7d1d1029d07ce0f986af044d08ee3ad880c846b06048698675227e1f5a113c22703ff01b4038806f116a23fc0ff8900844f14d4036807100de22b446f822391ba07fe45187df0eb622320f9c16302ce0dd40ec85692cd21a84140850903e60e9c26a88fd097e11920f9c4a700e201bc7d890130ac2234c4808499119507666e394b504ca45620eac859036719aca40410d821a14140d981218242214a0d9c911002222540d9890b1ab21f7c3ad91ca8367075408686b9055a06ca0eac86f122207541bc810d036e0dbc35c806b00de004444a81d90e8209cc15591b108a20d0441988ab059e13dc4778e090c9a1d7a0ecc06d239a3a920eac10d1fb60b0c437810d1fb60aac038806b00de0b2448a82730e821cc40e5c8a3122106ce47b81b18a62238a0b6d1cb025504360b6810d23a105b6086814f91e614c4469410d823600440a7810d0196227cb2b91cb09f614341c2876d11ca1b84415410d829e0434168853509f6143441488cd2ace2262086c6b3021905866fb88a2829f143427d86da827714dc29a883c826314d446f411b82362412095c0111129048629c88e2823714d4471410d8f42040e17a807a81470c1c61a402f814618d49a0910110061fec368909d005e57d412f81031ce20f8c1a09383117612f4448839100460392081c0a30c6a00bc9a095f504be44043fd909d10061b4429a8b6502d2033e44880c38342015a051c01101464d04b9a40a380225344b0b8342805f4d0405640238592008c35b8111018618e40178449285d00be08180230222028c8b4962904c2033c164838f0466112401c802e8047040cb1480cf0592093412593d9044e030c6c585c50b7e372c086802302fe05ec0d981112df229dc20886ff03963e2a086c3af0222061c0be8d731d160dbc78b84cf0fb5040e16487f302fa0b243f18d72805f406c79290051c620aec3a591c11fc6040c589802f01222a9456f80d107d23d64269903882073f8c01780910296113a067c2c90c3604449508e3b22060cdc33a979b04c2033c21080392b02040c08680f71eee3df47ba8ef700a6046c20586bc823709ac0298adb080a1af2086c111007209840868e3115e50436093811100721084130810d0cc2046c30c90428237217c30d840720363c9435e9004821b00e4718410380721084130810d020638c4556410d8072301455a8255007a38b2081c03904c238c46008aa8819f38ec950979b05921adc224863901871f140be95d080f714dc41b40498a920d0a012c025003213dc1974025800a00947e08019000a13dc27e8048806313e48b0402b88be1352012c4fd06b5006600c8725004a05c40d684bb004a135400c853f09ee13ec0028102804b134c39284f909fa006425d87b700d2009407580dd09f60014015838d0c6600c4255869b0bd20b0c061867900f65b2414382e503aa091a061c131280a13bcb11841c8057134c27b872509f213f400c84bb0f6e01a401280eb01ba13ec002802b0c6600c434d85e9094e04c416183bb02da501431184ef2c462e5a03dc005097619e406796c8806313e427b80250c66134c00c84a70e4a13f425d87b700d203ac06e84fb000a00c432b86491ade04c4a029623021a2e5c93b4031800a134c27d84f90b4604c427c84f7004a18cc2698019094e1c9427e84bb0f6e01a407580dd000a5014277962300422e5c0ea92768057134c27b872509f213f400c84bb0f6e01a407580c909f600141ad800d29164094762802b085a12a4815402b81a6308464e8bc708822d6a012c4fb003213f427c8005097613dc269802506b60034a45811a804b1a4c32382a5004a0ecca6b40258dd2115c349814b080213c427590d30df2154c3ca807b09521c5c377813b08f9006627d801901d6059c06e80e909fa13e400284bb0062) (q (ReplayFast.packedGroup 6 0xa04282862903ea09e467f86350d121ff4b7e8cf71d862bcc1a097b30cbe5c4c4d994e514bd09e60fa801104f22dca140d6fd19ed09ee1ab802284f31a243fe910f026f47fc0ef81368427199c2fb85770e661ce46d682130b69079e2fb8577061e1a243ce83c9255e427c40182130e721b448ee914f26ae11fc05281e684eb535494c426b87ea16a2062c6890ffa443c062826b014e077c6ae858329a651ea139c659059a0bba135c6890ffa443c05381df018a0bac16683f713da12fc260970e818b0044135953b018a140c1d540c58b0609aca8c8891111209b41a085832a2654ec053867b167214e44fb9373276a501c062970e84db0ad49aa805684d700441358849112109ae30d970c84bf5f446368b5c816302c46fd4003800609ea12dc0030659095e00190de84a7000c3df424b80063aa2121c0030b9108ee001924c846b000c39042278006139a111c0030dcd083e001915c83ff000c24141fd800646420f9c0031be1079e0018de8811f000c04741d980061b02046c0030119075600192428397000c37541b3800646820d8c0030d89069e00191388327000c3a8416d99ce0954576416b82ce09249a086b90682274c1148ff300a205b40f3816a82db000c56e85f12aba09ec1b789e082d75c4c12c416782d6231c88087fb213a1ff43ec801102ce015c5aa92b7252a14f422684f71ada049c2a38b4e82cf059c0b586b503d209640b6963715b505b64ae82c50d26118c3b3416b83be059e00888d90f86443c8ff85fa82c700142884161a0720fcc820415fa726516a0a7c23b0fa504c6712869b219104ae56193cb15f504860f48e192531046e0089382821b2e0458093411a3d040e53485391985036e2538f7e817713a49e440899c5a036c1368fd880b3004402c407b8d66369c359817d102101d62998a8c80e359541a1406f8cd64622036d5cb13560c343b289be806b000c01a406b800611aa032c78d1dcd011e02383010a06017478b8583046225ba023c0c903be0c0426984f7008e03bc05c8f17041e080c13c850300ca08fc02e8a37280a158c0d490972d062634308963500ea3cca001c00300d601b4037910103e61ff2035c0030d1201ec3fe876b00e202ec081810d00221dac99c80890fb21dac3a1800300d601bc31a8d59023646fc02b410d8ffa004409588f50a62235a081c0030d02472c2d940bb80221ff43b591cb00061a04270805d0ffa1dac8e583430d6e1e842978103110501c603d80bb0ffa01c40018635120e000c1bf810c80e31f64038806f1145043608688590ffa1dac0378792821b048400880030c6a1ff43a1806b00de222c0fe80a7000502ee00187fd0fb204346ac80bb268201e205dc7fd00f604343b5811b0ffa1f0c08680bb02571f646ac876b0255016600280588257472c02b40bb83b201b4038954d06760b6c2dd95b103f2077c6d68595108e15d433d865b017642847d040bb8cf602ec1ee80208237163c036806b00de472c42b954d067616ecad881a71e1e3e740b3912e821b00443fe810d0236015c090c7fd0ed6472a08dc7d9000601bc5ec8d6916ae211a086c76b002202268e5888a80f701ec3fe876b0022053a03dc68900070434001811b0261000e0018121026204ac29b886680070224286812b0262058400185371055000e09580110006057c03d834282bf04c40c9812b011201b403580d102be1c648748e150a6e2404950889e82c304ac098806b00de358418f877b0a6e5b1c415413ba1fa48c2098c0890a0a000c098412180060484095813b107e14bc421414fa39621d209dc533024214e446741318276210a095c50501110486044812b0262053c29b8120829f04ac098810d029e05840b5853702c505ae036806f111a23020b1c06d00de223445a819110e905868e5814f825604c4038806f0ede1cf46ac85e3108e058c0a7816082c737bc4848537032223ea0b0c003112601ec445805d0685053e044814f0a6e141447d414f80da01bc2f490c903be48a2098c00300da01c4037884b109e053c2f3876f0e7a35642f18845108e43246f781df245220da095c00300e201bc0958537109605840a7412b80e201bc09588a30fbe1d6c0988539029f000c086806d00de223441c413182620434456413180e201bc45187df0eb601b4446412b8112048628288fe823714e445640898242000e0448741239a043400188c300da01bc44640898006046c4378089021a230c035806f1ac2245402e890b237e04aa08dc003011205b408d88f700de1a4c3b7873d0296396c03891230396245208dc0030361022608d8003821a1414111800302620d2403680711f42060c1be9028800704c40a7838d00da01c4035837d1f4a3cac0b381631eb63f14001818520c1000e036806f111a1d6c40d853d0006227c297960d113a1fdc44d400380da01bc446876d0ec20df40a5866b05aa0224001855d0ae1053e03688b5112e0e148fe875b103614bc87d94b9116614f43fb88ae826301b40a7853d03fe04c444b91fd245a5272098c01103fe053c29e806d00de04c40d98872826304c40a7853d03fe07541c6816b030a01b4035806f29020df491486670cd63c040ef81e9108e21e486488a083ab01b403781d483ff053c29e813100da004411181ff10ae094c76f4223848622d20ffc13103fe4a8411141ff8262) (ReplayFast.packedGroup 6 0x63c887876b25362b5c1ba8300817b02d4b56838100d6000c1ca87770ef2443c3b0801101960b3c94c8d8121b6077c10a80bd09f609c410340bd80064a6c56b80190a1a18dc09340b5ad5a0ba4069819d070e150c06a812680d70024639403789b207f2004c037001200441508b22806f002409080f1000600dc14182490bee556c0378813102a206c008876b0ec21dc454a81fb295e080c750815106ea27e201bc38505aa002409086670006081c01b80d5024e00442868a9501a64a2c07b85ed062a02f46f340378aee0e140908667049217dcaad91bb23365924037881300a2085cb0c806b078e02d401b825681ab13ec00140098242000c00481ab0506081c28680d3064a15dc1c282cf0cce104c709875f0daa443c3b5961910364a6470a87d3096e379c0f282a30c0203520d5c009070a0924aad88150ec2000c27d8127082605ae28680d280130484004824902d6000c33392a10a1a0cdc94580d317465b7c2f68ee71bce42dc0c78813141e0dd4326416bad12000a004c1210006002455481ab157a05ac282932282d703c4001816b04f906ae1be81af035505ae2fb861b0b5a000c34986990c2657140328345157900262fb861b0b5a03c4001821302d60dd43508611001239241a480030f7a5b7a109c0030d625af400186b30d621a74b5480658bee199c03241af8aee17dc6f383d527ba59244098815102e028410985610f861e3c39a8e7d229e1cac23a84a2824306bc09081ab050b0b447b741af80220a1412485f70cce000c17784fb024e06bc9df8505068506be40987d92c0a06ba177c2b529210a8600188d12d3d0a16090800300224a8459182d100064a84008850d01a609ec5d182670506081c1508b2305d61d4c84e84fb0a0a049cb068bbc8243048414282070aee0044333800305de09242fb93d310ee0e1427d8de72376592416a806f024e204c0f581e30d9202d425a87c31cfa095e23a825685df0044001850d01a609ec9e98b368243004414282070aee04842e68285040e0e0433392611e8217d4409826908690a163338003050609242fb8285056a2062142c0030506092414286d51036556a142c00303f60a1417480d3064a0b3c18796df1c110ba62868002850b000c07886b31cc2126c1b7816a83f7000c00880f1166e1acc730838509f6126c093836f08260ca40fd41af835e3072078c13300225a7c07882e90d3e000c34b82ef040e4d74124869b1f2e0cbc29a833115ba2b5c27f85070356049c14280d286631a7c34b82ef040e000c9ae8249056a06ac9538505191d0cbe34f869b0d2e0bbc1038f9700064d741248c7515a20ad495381aa8653143c06942ef81e20ca4608832905de2b440f4946518e90cb6a308013103501961be806528c10ca617780f100060ca412492a10a6a143406984fb024e04cc56b8c17177a07a483c4329865214d417780032c3e0ad40f48db0865314d407880030a0a305a177c133191e04cc177832918de1a7c00186971b2a092427d81272fa2143440d80d30ee25802194c2ef0b1e04cc29a869f00061a5c6ca824905ce13ec093850d01a60a145de834900bd0a1607b828485df03c4174c1332d510a169dd80bd1b0104ce282800281e31a7c17480f10492000c9f78357194e1844730867500f603842f5858f050a1434093869f0d36034cbe0923c81e3038400193ef06ae09ec09980d2814b029407842e9a15a000a0b5d6bf0005059e0af834280070bbc00882e90006081c34487fd0f8605ac2fd80571cca00dc34487fd0f861fec84e88030da21f6427b8127065a059c124416b85de000c10381cd0d121fec84e88030da21ff43ec876b221e1f0c174933f03da13cc194801906ea049c0b3816b04920cb41868c1c865b39942f893a30cde18ba194c2ef0006081c32f93410d121ff43e187fb15ba0c9e732831d8af23a4a001c2ef05d2000c2c7813d0355000e02e8249002221dc02b831d000627e218ec01100ae0174124831d0d720dbc0db91c2863b00441bf8a9500ae01741248b3706370ad49aa42e985d2081c177855b05d2081c177800d01c20a14332868510061fec368909d2d7a050c124813d0187030c04b42e985de07340088c8f2d7a5a7c174824902d258dc63942e985de1a243fe87c31cca0f8c2bc80112d3e200c36887fb005e0c6c00282e9024d0c6e56b8c6d15a10c365ba818f06010c1e01c950902ed0c061be834a85ef19ac1c2864d2dc90bbeb5b96a10eca40ca171c0a1041d022671680891e123c62170c3e71dd503fe07d911101fd0b762098cf480ef060c03b42bb873a47fa152c63525a10a0e27d850905061abc02e85e529c50a7e88791ff25990a4e8ff8342850b0f2c591406790fe019a10fc279043e33fc140837f03e9087e10f81f50d121ff43e18d0719725134b948126843f143410f80110b1e0d2428485051c8e017a10fcbdf2dfa32e467b828518720e040088b730526204c40a881b221e1d843b8929921de14e46c08393043e0e52149c285187200445b98287100e141488081f4850f49846e9848f07020b3c3b887550daa0e4c1ca92990496436a13cc62904f233fc57981e9050a30e41438d0905170ad46d8428795e609e467f828518720a1c0088b7325422f7c94d8753239a4544683428784f233fc57981f500224d045b9427984f20a062828280850b))) (q (ReplayFast.packedGroup 6 0x1ac6898ceb11e207f45f382fd059e03dc70485090f5238043af87630daa1d8400181e503da152c887873710361de48779261072a0e4c0668243288a04640ff81b1080610c20fec1530252040c095806b03df0d24284829b075e153c034412b82520e3c57d812b038e0c6457741c789f601aa0a9c1290266163c086806b02a62abc57d82cf070254e40e341538266163c086806b0506040c1ba85e903de0b3c1c080190a12036400184a702a654e49b1415382060064035815319d6526407b8db91efe1a3c85541ef821a066a0e3c4fb15dd04ce4cf806b0a6a14144dc410d825201ac099810d2542347a086c133021a01ac141936102a7346457d83831a2504ce0d780032932186c21284a700d60d24825410d821a054c09941af8a1201aa0a9c2b504ce01ac1c783490596406a099c10d1a3e01ac2fe8d2506fa0b44694857f07bd04a6282806a821b4a8403540c383be19fa035c06b0266030c017855902521a243fe87c31cca1f64081814b2a2e5b04303846f078a1162061c10d020611c4099812904aa01ac0618c430022495c5be4133835e040c099837500d61a243fe876b221e030c0a991ff03be029c1868c4282a706bc008806b021a030c5be8b3d00ba585c0a941af802204a403586890ffa1f0c08680c3035e071c5af8b3d289a4fc400185030551071e094862b00d506be0d780c3038e141c98341c780d60044081813306ea04a434488070ee21ff43b5910f02962dd4918945d2c2e0c3414e80a10c0e220412941af8022040c099837500d61a243fe876b221e030c072830d12f904ce0618ac300d62dd434488070ee248c40508863021a186ca2e829d0252181c0d34129835e04a4035813300f106be0868471020504a60948d1d00d6043408181690d121ff43e181af198e348c92f8150835f06bc081801900d61a243fe87c3038e01ac086810302d2197c0618cc11a2a23c412d925f255e054c1958002838f1a243fd909d0a6a583465941af8186311a094c37f00d50436035810d06fe04a40d7801116f906be035865f02521a2440186d10ffa1f640d78011170250345af41af80f204a6081810d06ea01ac06186890ffa1dac8878129061a3122048c2b1057218740e581d50dc60884048845d08f504a6035865f0186040c08683750d12200c36887fd0fb21dac887830d1886311ca068c24821b01ac061810d035e04a40e38ac32fe22bfa0e3c06b01864d04621831b1a3904a6094806b0d121ff488791ff035d04a6094806a835f043403580c300222cf402b831b1535043608680111701043603582e7021a04a4a31806a8357440440387710ff6427492b8b751d0e48c4a2e82a30142123c8ed40cb86fa032c92b40c3818606bc98181ab0586030c0d7801116fa01ac081836f036e3f6c1bc884d220106ae06181af00222df4035810306de2bf40e38d13036e06aa0e3c0c3035e4c920d5c1ab1a3906be03581030c6a0d041fd8011035e0d0c0088454835f030c03586890ffa1f0c3fd865f26760c74268411baa9e0162061c0c300d6040c1bf801106de046c02e81b717022c0469481aba2021ff43b58e1b03de3a92061c06b22021fec84e88030da200440d580a703be518c06141ab80d6040c008836f0d7206dc8e1843700ad046e03580a703be518c08d40f187d20542035d31f01e206ac5f883850206071c00c8cf306ea00445c182d1263e01ac3af87610c9a1de40c781b7295e312a0d5c1c7057e000c0fe872f040e07d466581ab1a420fa40088b8305a208140ef81ae840f040c00c8cf311d234aa102c1c7057e332c0d58d2100060fa47b48d2d0932491c69541fd800600445c18ccb035634843e087530fca497c8ff81f503be3da469683171a5507ee3358385293a01ac8fe86a706160c520e3c1c702a24c7a0e3cccb035634841f4801117062c0c0f482d1035f364469541ab9a5606ac2f48103035e1c3c69641af835656d40fa810319964c7c00c850319e6000c02693b3066906ae0818b03035634b4695801117060b4431d848906f20df45f88c4b068235dc98f41ab80ba4c7a0b5c4990005049e40387710ffa1daca5792310f6651ba081c127020605ac283892482d714e408181270a0e267a081c12702060546281800282432fa41418bee820705441f08103040a034432f839d246d040e09384f702420544538801113fe040c06284f314d104860a8816b14b229c45358103061e102409385590cbe1a1c40187390ffa443c3e1801113fe048453485771b421814ad382a7038e086c365872c8243049c02e8a6f009a29b2081c01113fe0484081416b89ee049a0a8c505024d04ce57f93411a39049eb088fd6824304f450a410389b6040a078c50700d9034e676828319e1032e32f909f1c36518c36785ff006609a439d40bd8142069a05acd2f005e2c1a058d50f0ff245fa04dc09b047501ae334838515cd000e0998002801300440164003801231cc058806b01e2000c0ef90c9017902c603580030692143405a80b1053502f628687eb0d2a0a6a05ac5fd000501ae001806b27de5aa400196ad016a02f451e80110196492c0b540bd800613ecb568003016a004406582cf017a052c464806b01e2049c06a910f01a64a6494b820681ab0e043af87771026436c70483931ba6498415380a10a96094a069d6ad000602d400880cb017a) (q (ReplayFast.packedGroup 6 0xe3c37283af0baa17e40df80df07761b0c3cf91e281bf1a4c1d294d680ef1a541b78077047a08fc8f34077875e08343498267071e0e9403b83a30462061c13f86e5037a47bc8f186c303161bc430a861b08c6064c24386ec81af140c1618fdb036e035c1b7830701be467c99c8463030601ac0c5879481bf06dc1b782c31fb6035c1838a33069e39aa06bc6b90c05011616f92ef01be035c00c804481af3414097866901be31740088b9506fa0b440a086a91026206c3b5877106ca0e540c780d6828300445ca82d101be31741be814b0a26059c887876b05da0baca378365015600cc0e081410e221c9c0f882670089059e29e80df18ba0df40088b950eee0e540c78a3b1af2032428188fd234e35b41d38166825f341406f8c5d00222e5469a837d033e48242a18c0310260b3c1c3876b031e035c1b240df871e066c09780de8337155462e412f838e0e3c0d78c0300222e5416782670d7206dc1b785590296353499b9549058e066c1bc8463025e19ac3268e351bd61d7c0508313053209440d241af98ba5c540d78c5c838f352c1b781b700222e5417b971518050116a0b8b1318ba569469a8cdd0a6201ac25e850309ee34143348011172a06c406488fd2b1a1f1c0e381391d92473c09d818f04d2059ca4080450a7a07220e3c503097a36cc0b041b19af2152409c87530dae14a20d7ccdd0aaa04f20cfc37d1a6a3414904881b0ee2067c87c89d0833f34d41be8d052412206c3b888130ed60cfc5ca8395031e567406b93168337396caff413b827656720b3c17706ea57241b98b13172a317409c95a523f256743b58777072609a413795a504c209320b0c3ed02dd035e8878549019204e40b780d713a2067469a850307d9035e289910f0a920ea438880ab23fe00cc37d814b0222035a09ec53100d504de1c28c0c8147028c61185050a6a30d2051cc3f026e028c61b4137801a1a243fe910f00222cec062813681471a040518c3f18761a243fe87c31cca03c461141338ce25882095d29d17b904a652e95c31431048600880ff8682391c0164083806a0e2a023cb151636079c58740438086141c023803d0251010e094804303be0044bb04047808604a40ef80112ec204a404b81f70412020c02180110d0203fc27b8121008e3bea090c00304ee058207fc129012e0fd4021801103be067c07f40838086141c0068121094e04a40ef801106aa412c2f981668087025c1bf8011001a04ac02180570d12200c368812100224d549d192170556263c0b34043812e04f404b8129001a077c90880c929a6010c0cd887f2e1d010e1b781b70086020ca64412b8242004409481df0d02518c2704129814e025a090c00d012e040e2f2805d100102a696384c8812f00340548097020618d4880812100d61fec3d684f70a6232dc84789a2824318d49a341038c6a4c0c04bc09722021fec31a879b2e99025e04b80a9097a0384af980db897a09642cc85d88153025cbbe8102812f025c15280970c6a197c05486b70bce55b417a806b0d0e1fec3d680db17e62704847801919e902a604b863503c2000c04b863501521dcc66c87730a6a34c204bc103036e1ae41b68097019205dc161807d23623f6c1bc880f0a7a15cc3f897030955025e70d80968207025c31a825903be4444ba140978c6a03840818b930242506404b412181c2040c31a8b2d0cca000c5c986830ff61d7440186d10d7204841b781b716c6126431282ab15aa0eec0728379082613dc5b8412181c218d4965410381c218d40818b2d153e015c87691008207038435b863506da179c3dd974e81b70dbc35b85e70a5e1eec03540d38cee1a42035c06b0252034c983406b80d613ec081836f024204cc08881af00d604a406c812b01c2000c0d88be719d603dc06d849904f6346206dc133025201ac0d780e106ae09ec06d41b18252155c099812b035e0384001806b092e06c40e3854306ae09ec2539048838f06bc035812919da0a0c2538357209506c609581af0006125c099806b01c20fa40d893ef04f60a04b128cf0836304ac0d7800300d604a42ab81210a861e1c0d893ef17d506c6081836f024204cc088806b01b24cf2099c06b0a1a04ca095c06b0a0a04aa0a9ce37000504ae03584fb0a1a04845e58cc1133e1ffc659412180d642b406981c7186601ac1a48677220631240908c45035e000c28290dd18810486069806b024217f4621412181a601ac09088d118810486035858f00221564286812081a70044069806b0a0a4e0a086c5f100ad034e069850d00d5034e086812b01a604cc0a9819d00d60b3c335838103fa43d4a9c81df042a13ec676850904e10436095810d282a054a095c13302a6067409581e903fa4ddc2c782e700d6054c2ac81218fd60d2428486950921034e095813301a6054c0ce81e903b5034e0998153033a04ac133806b02420b3c1c08e512a721dd427d909d04f248040694121826604340a9819d025601ac0908beb0bee4f320a9c06b02a604340d8850517cd06c6095815300d604a468982831a320ad49538d1682a704a409581e902a60a2c68c4153825604cc0f482e700d6040c0a5829305a21d4c84e875d239a4a840fd8be6825704ac08180190252040c095815300d607bc0d841fd859e0e043ab41b183624d8c0d88133033a150c1c39414836304a40a98133071e) (ReplayFast.packedGroup 6 0x14dc28180708123021c2858042810f0b0c78f8005024101f64e080871399016634487fd221e201c3b887fb213a1dac014404b80965bfc29c946113ed012e5b294611671011e8ff80e4805f007c29a9617185100a608f91fe803f007c01484bd027900a6017858f0022011c12c8019039a016406b800f0052142c1c887c70095016634487fd0f8600bc023825906ea007c02c801700fa03a49318d7102ee000c0c7944d01220aacb1640918d12201c3b888030da20e6c4f38c6480b31a243fe910f0022007c02c84d50192024400185030a6a0122048c6890ffa443c3e18011003e3684a2686410785016602382590d121ff43e1801f0b1e0f8c7328e710b2615d402c85070a16038c1ff8dd70a6a4a2469b405987c600bc340805902c60fc434487fd0f86007c2c985751ce2399429a933b03ba34da02cc01f008e096429895f300d5011e00f81df00221a243fe87c30b360f8c1f484d50006140c06485d306bd007e017858f008e18d434487fd0f86443c04895f5001e007c06f804b03be166c8d785fb07c619ec139809680970b0c0078059036a012c0ba40df803e0244017854f212d007e0238635012200bc2c780df0c96007c00d8017001e01641a08525036a0604bed40df808e00bc048800f0c6a163c02c850b0f8e0e42048c25903be4cfc008836a808f00bc02384db04b21a240ef87fd267e1f0c2ca8575235e17ec2d0867b05b643340fc84ca808f024434480df002215643fe87d90f8600bc1ba814b008e39942f88773244250c4240834c81bf1fec84e87fd0fb200bc2c78681004a024406f85f1244250c429e844d1ada145c03540df81be30b207dc8fd00d5025e0eb865a8123025c01780fb06ea006404885e702d2046c6118c2b22021fec84e812d1b06309c2a18e77185904b63498c2d00d6151c73b411b801e18ca048c02f01f6006404b858f185e18d400780d701220de4161811a81f71a0407d84f30b6503ee12c81df0d121ff43e18e0d005e025c6169339002213cc07d4097871e44043fd909d0ffa1f0c2c78681005e009404b80df0af2399470683e303be0964105865f2c2e547c1a140df997658346684097871e440440387710ff642742c78681005e0094133809711b632ec74394af24625174052c54b0142050204bd1010ff642743fe876b221e1f0c0178e651c1a0f8c0ef825906ea082c04b85e70582467c0b4806b0ca2135492480c90a922d9204bc12f1121024665e940b19a5011e34487fd0ed6443c02b830d185900be02380910c6a00bc04b80a500220d040118947161255b4bfe40a580220d0434487fd221e059415d8056812f004401786890ffa3b0c02b402f812218d434487fd0f8638340ef85bb008e0d040118097005e0964ab680871281025e0238091059218d41a086890ffa1f0c70681df23620962023c6890ffa1f0c3fd86810022011c270865f064e025c58d8047814a024431a86890ffa443c8ff81ed012e15241a0876b0f861fec187858f0cbe04b40b380df008d059e32f86890ffa1f643fd85790be24884a9094310a7a145c258844d02bb149c03540df84523fcc0ae8d5b0fa602ae0558222814b024431a83410022025c0f38aa104523fcc02b86350d12200c36887fd0fb20c3c1c793a32b5a02949aa40978d121ff4761809701be004408640df8d121ff4761860e812f004434487fd1d861f64a8b80568123037c0178559012e4d04048412fab3a3a1c09c853d0a320422093c1390213469c03540df81be48d406f8abf012e037c0088a93039a1a243fe88030e6e1f0c566963701e2140c564865f0b26000c0848e0681bf025c06f8559024e0242096c57b051e5482093d33f0d12201c3b887fb213a1ff43b580df0ab2059c08fc14b06fa2dd470d925723b23a1c91880a10156463c38a873f0d9a36f4bf895aa81bf1a243fd909d0ffa443c04b8011023e197c1be9617121a0d0c43280df0525047eb0b8b0a812f004404b81670a6a05c204bc16911b2443c3e1811f033204bc1f1806b11fa03240758097024e15240c9409791b21f0c0b4811f03320f8c097806b11fa03ac09680f1012e2bac3cb8ae8823f23640178ec3023d04be0978531025a245ca2e41999cca4d120c9d617023904b608f934102d258dc5644127805e48d208fc011012f141c0b480e5012e2ce45a180f11ce1025e04b85030cbe000c1f486fc812f186c54b887b16ca0df473792af1ce22dd4096880f213e07ac0f18199094a123c300860d0006049c0ea83e505b20762048c1670022025c34487fd1122200c39b87c30296197c0f385030006024459c8b431c0e03c408f410989320422048c6890ffa1f0c45288070ee21fec84e877d06fa3a1c918945d2fe24dd42478855152e14c407880910b35059e0b380110d121ff43e1825903be05c4078859a82e3136c12c81df0d121ff488787c30b1e16546d6864105d62d9433d927501f5059e00886890ffa443c1ce829282830a740d340978b1e140c04b412f8a5e4d2a096cd652526203a06fc1e5035501de29f88fc8057013c45489030afa23b2007c36f0d2a1a4c03582c3001e06d41dd83bf0306062c2318171025a1e52007c0770d2e0dbc161828d03a60a5406f8245082a1a4c32883a50056003a06fc36f0586037c34a83bb08721854af587992909037e03b869706de0b0c14681d30d2a)))) (q (q (ReplayFast.packedGroup 6 0x3403641d7801a16f2060c00d0181075600687aa83a700349904197801a065a0e6c00d1189072600681f4838f0034a5b41c3801a29220e0c00d284506fe0068728837b00341f041b5801a1d1a0d7c00d1cb506ae0069634834b0034a4d41a1801a4c520cfc00d263d066e00692da833300344284193801a21b20bbc00d122505d60068d1082e300345f24169801a33f20b3c00d16f105960068c5482c700346344157801a2f5a0aac00d15d905060068b6a827f003465f413d801a339a09bc00d186104be0068ce8825b003466a4129801a2382090c00d14ad047e0068a8e822300344f9410d801a2a32082c00d169103fe0068b3481cb003463340e3801a355206fc00d1a7d036e0068d0e819f00345da40cb801a2c7a062c00d161902d60068ace815b003458e40ab801a2fea053c00d181d02660068a348123003457c4087801a2a92042c00d141501d60068a6480e700345104047801a011c03e80d70f69011e0068b1d0022015c023804503d201cc043807500d6140c8ff8759063e2a346738507010a59dc1a9806d055e0d7415580d10b323d3a03ac00d00e601d2043c00d10e101ce006807306f204dc1a08d770f6901ce0068073036e1ed2039c00d0f6a00341b7814b0022015c58e8047008a07a416885590d7219348ff91cf0ebe204c3a98073239a0aac8d88451068201b460681fb0a3243ea023c00d0022015c03e8047036e01746aa8087181a04dc335836f05a219343af87af10260c4c90090fb0b9608540fa853d0bda160c8a2843d0b9e5314a2a840108360f6468784df02b9021e006804700ba355403e81b706de004402b809106f219344099201010d024602382d700f9021eb8681f480fb003417d404b801a50ea023c00d0f69010e0068b1f0be22c72014c10d09c1007e006874711710036014825900860034025805d0022011c014801f00fa141c006407d81b654ba021c503001b007c006802925a100360258043001a229c858400d801a1a243fe910f03be1a041fb859f00fa0bac1668087013a11ca043c00d03be1a243fe910f00fa0bac02583470052011c8dc8f250086378c08882d305e21794a39830f03ee51a484b970f020a04fc7c1808702f23f02043c157077a10fa03ec0290159010e34487fd221e077c014801101920892006c0430019012e021800d0d121ff488780470052004412c81df010e01f493a867b23fe012a043c0870d121ff488784f7018a1474025c0870d121fec84e80290086004402581c2810f00a412c81df0d121ff4008829e808f00a400f825904064b44281802904b2080c00f952f008e00a412c820104060044283835d055e15341ff404780520964101804680e314a40354059a8be01aa017c4bd00d500a602c8087097a1a4c0178681005200648cf8091263500a603880870d121ff43ec876b0086004400f802900ae2a7c1eb8b40805301c40438689100e1dc43fd909d0ffa1dac8878e1b019201dc09c80290086007c62c8ea5158d01660178071003e010c008809918b6016444840998d12200c36880030086007c04c8c29062e316204cd7f10022007c06580568123051429f4071810e21fc01780110d020dfc053847103be07dcac7856d0d12200c36880030022224402b831700e1021e0178681010e050c03e408780d601f41bf86890ffa443c298851d00e3010c0088891167209b454b402f8a0601c4bd580430d121ff43b5910f010e00441ba802f061a0d0a043c043003e5b72038c0430d121fec84e87fd0ed601c400f80110a06021c626812f0239021e021802e80fb01ac02186890ff642743fe876b003e00442988c29025e2d8a038c0110086003434488030da21ff488784f9018a029c10481f703be0fdc34084710a063bec35280c905e214d444880572e5a5cd4b398a96808f007c9684043808e02440218071010e0d04008801f004655b403e4047803e011c048804300e21a243fd909d10061b443fe87d9068202641148ff3015614d466c801f012214d466d86890ff6427440186d1034102ae34487fd0ed6443c1878011003e0a4c08e80491a662c14698859105a200cc75294c10b0202aa04cc01f013234cc5828d312c0a02d204cc01f0a5e01ac04c8d431176352204cc4bd003e06843568d44812301c404386890ff6427440186d10ffa443c0088681014e11c40ef8293002214740674087808e01c434487fd010e00443b5910f003e14dc08e80490a3a0554ba28ea51609021e048806b010e0b2425e804700e2010c1a0838f2cc25a0c1f789e2812301c41c795cc810f021c03886890ff6427440186d1008e0044067811c810f011c34487fd00e21dac887801f0a3a0b442a49745010e14dc0aa8b051e0e0da2043c0710d121fec84e88030da20e3c00f809903422a02038c0430022141c27b80fe8087010c281804300221a0403880a707ee077c0fb820909f2197c34197610ffa200c3fd8efb08e2443c368909d01920bc4024889104be015a038c087012201c2043c091003e011c5f98cf52b86021c4e0409189f2010a043c35521964b42038c65f003e1a1c3fd909d01bd011e00f808700860dfc27c865f0122011c06b86870ff642743ae88f900e2037e06f94b92e95037e00f90b880e3007c22182dd17e5011e0488087008613e432f801f06fe004412c81df0d061ff488780470252) (q (ReplayFast.packedGroup 6 0xee0d5801e802f5c34308400589f207640d284f7000a01dc020803b002e098c1fe810b094e06d41a081ff200249f4236816c83b351a403b410b82160764074802c83b3042c0d2c07707fa45ca085c0770cfa001425d84f9034a13dc016814309aa129c0da810b1b861bbc18184c704ba477c0fa8066821701dc0d284f709f200b40a181b5094e13f425d84d500da042c03486ef0cc60e5a085c07709fa069427b802d0976135427c8143036a129c0368ded0606042c0ec809e834b069406e802c83ff40d476581992079069603b84f909fa00440778143019213dc012800509fa01b427c8077002219f425d81ff094e06d407181d50a6a03e40b280c500920974181875904aa403c18f84791ac101de00884fb09f201da054c025010e04140d285cd091501de002804500ee032427e806d015213dc0ff81610a6a0314896834283ff05040968137033a46520fdc1fb018902a627e806d008a19f400284bb09ee07fc27c83410046129c0da8e43206a02a40b0810d1fbd07fe269807683f30d04011407783f213ec25d84d507c613dc03b81fb808a04441a1407789f607e425d84d507c601dc022811183d20b4408841f989f613dc002814683ef03240758d7909c107d601281b5094e4054840845302d907ae0a0810d05d50776298812e80574afc01541d38682184406b801e836f15dc0aa92e50281061605d807081af07740e9850501ae06dc16481ea81af061406b802c805300a404341ef89c205ac0a041218282034409041eb8a061ae436e41e79dda28b475941e39f9e3f340c78eb8836f06dc0ee41e18682002401186111c910776282802c83b30fdcb4c41d381ae060c7ed41c3827201aa0dfc1430059024e0c7904a805300a404941bd805e0572001c433000506e621780028363100c00141af880a000a0cfc4270005066e2498002833310a4001418f8856000a0a8c42d0005016e02d8002828b0f940014123893e000a08fc409000501ae296806a823b051403540f98d2601aa06bc0d7076d02b61418142804700440114099850611c2026c1d303ae01340c784e0809b075c0a88099008a01340a0409982820d7c0e986930bd201742818e6b09c2000c08284f706fa059c283806d222603fc01288bd04560722049c1c7004a138417f80ff0132024c0e48105273a1cf440b8de706f20d0401681411aee14d408e4099804a026403b811c8133138404981052e1a0d0402286092e3200b2049c2ef06fa18f431d408585aa0e141b14075868255b4011806c80e7467c023404d89320fa401ad247004900b601a8539002205040cd80ad002201340de869301f200b40cd404d806a14e40088141037a066c0ab879b0ea638540494035802202140918073013206f434984bd009a38bc01a811f01f201d433481b1019223f41f1970b008a06463b480248133048c03981bd0d2603e40cd837d013200b6283802c824703e403a81bd0336141c889806c81e3017402281e901e204466c88024806b06f4349819b0236044402e8045002202140f48121033200940788035255103e627b819a809b066c27b81bd0d2603e40e4819b0246017408f85f70a06000c02681bf02aa04840c8914f0f9e1ce43c7910f102e1fa4900862106460de41558137002206e4016814100da38540ab4191839215fc012404d8336048c02e811f0a06000c0e4853900ea0cd43f4878f009a0092091c0f90392066c02281910a720444008808503d203c485981228323004407c8155039201141428140823f047c29c812e81f3066c2818003032206f4349819b01f20044b8881c9033e14e40978141065a04da0cfc1c90cce048408f80990bee12643d240f98006066c0de81c9008a15dc28384f7084203e429c88b1023d03e600181c9025e04fc6d480f907c61f34a8488fc8323066c0de818f8d26064406f811b0a720504056c13706fa02b20b4c321015505861f48002829f57c426a4147818a14d40aa413d9af20d0a08dc1af224504360a081e902a9039624b800281c7144c0cf40df8236365a033c14700d5011e00c811b00ce030c03e811b0032030c023811b0032030c1ba81d701ab14c403580d50a6a02aa06ac30502960b3c0068535148a063c32680d481870c140a0812d026e04fc0ab854327ca08dc061814e80cf019c0eb40778a6a0502033c5e7004a046c033866906ea036c0cf8693097a1e5c1be81c9036238bc06480770272099420740db826e01f629a816480cf0064025c13f008f14d40b4402580fa0094033804725da038a023c04b00fa00942f480470c36037c06d84f70e4a5f8206fc067021a011c072866901be0df4354881b002601e206fc4d7038601e402380e506fa019c08680ada16e024e283806c80cf012c25e807d004a011c03382ad2be61aea012c13d00fa14e40d7802501c6179c298806b0a6a0b0406f4025808e01f4012801100ae14d406f853100d6141c03684bd01b619a4072837d0362032447e850300ee0f8c00181390932476476f876d0232024a03ec07d01c6058402380e5015a0ad41c9877b0da204f429a80df13ce05420b0c04706fa039203ec07d009602b409e8471008a011c072853501be13dc06d866900f20df425e82d103d206c43ab91cf0192063c09c850302c100aeada81c8801b00340154045801a011209ac00d026905b6006816c80db) (ReplayFast.packedGroup 6 0xdf403e813f025204bc334806b012e0514018891d004900c61be819b0c3a00c43534097808a00841be819080fb0134010837504ce0014298806502ea05dc035806f06fa1dac326959d0272159c084406f8cd20df43bb8813295e1a9c05286a880cb02ac0224021805a0194281800900420194022813702c203bc053816280cb002406d4021801204dc03e8009026e011400881050a06058400481110169005e004806f0042005c173802d000a019404b8137018604b40ab809d0159025e0378065012e00b401083750012005c002853501aa0592032c02d004201bc00b82e7008e100403280c18c2a4972032c06f002e00b4004802106ea036c0e4806503a902b6004806f004a025c06d81b50cd20df448e81d4812f012c037c50700da0084004802d008a01bc09b80970a6203e204bc0090296046c0b18503015501be0168021002e052c0228005012e03e408d850300de04fc0ba80ab82c2029e0b58034812f005c02280050a62140c09f806f86fa01ba010c01705a201140568020810b519401240838cd21aa429e8547021100860048017008a00140e680b501220084062850700da140c037c06b0cd2014c0d781b100621aa4353853d0a8e0a74084813923f23b246bc81e503da028406e406b873204ec29e8547024d00c6409881b221e1dac3b891ff0a921f4ca5781e50066033414b82e280430b44173960d1026443c29a81ea802f005c008804d010d005e00881d70a0600140b3811f039201140eb850700da0024082837d000a059c20080250c121c0c2f6925d01fd0036004801106fa0412004c0d701c6002400b8011000a00bc018802d06de142c036800d004a00a4168806b019213541f183f7008a364406081e901221ffc062400d806200bc03780c909aa0fc41f1802d00220134223800d2a7601141688d71004a008c03380211b22077c161830880df005c0048011009a00b41b7802500d70b4400281d505da17c43a9806f213a01aa018c02d0062020a037c38500de172c09c8813021205fc3264083aefa029a018c00d2b6a005c01681d5036a00bc002931b07c600d40224009801a041c00480f9006100260068107068200140d0853b1c8a002203ac0fb005e03e433d80970081005e01680170022001401280752ada01b4041813f0e06055a041c01101060114012801706be0b4471c4083801a5454081401781be051a007c02f0efd003606b800f01be051c042804501ae004400780df039200942bf8005005a01d4300800d0106005a042c00f003f0264016400f810a035c00f800f035601b40e480250afe001406281e1056e02aa042c0d7003e003c0d5806d004a00140ea853503c205b40428156814f0014288400f8356007c06b80250392001400781a101f200242bf8005034214f40de844d0bb61cf440b9143070a029c035c0ab2fa205c2007c1ab039200942bf92b7102620543ec87610bba093c93d8045005a003c00f806d01ae00940e4800500960754004806b2aa6055a00fc0d7035618441aa850b003d012e002804a808300bc02040ef8a6203e48cf40c780ce031a020c04100450376066820e812f57b404b409d800a04fc77c80f4812759a4016406b8bde394c3f38e7308ea366201fc18f14263d4a01dc0931d9d00c60028008804711840354019859e19ac87a400589f6042c27b84fd09f200ec00884fb000a008c00c835b008a03bc29a81610139008e27d806d003200140118305140d0066008803b09f6006402284f90976129c0da8599106213540e881cf0192037427d803b008a06dc0e480e301f24fa200cc019006213ec27c84f70369006627e801901ae13ec008803b0032037c018804509f2001401f80ef89f6037c01d8045000a055c0aa8141059e02b671c8024807f039405680aa8033001427d835b00760044018804509f20c141c68fdd007e006406084f7021a02b60b080e506860c84062403f89f600141ad8305071a13dc0dd81971f6d00c6018803e813b0d0c0b480c4807f3fac05684fd09f600ec02284f9097601b401f809d01de05840ae907303123e4c2698f6705c2044c3798fce807f13e427d800500da412c1ad80e10076011401f907302c20434085c019005903be27d803b008a13e41e8809d01bb058483940ad89fa13ec002904b06b6035c071409d89f2001427d806d20960d6c070803b008a043400c81211e2e3d9a01fc4d307fe3d9c01f8eeb05c204640bd8fce807713f401d40779f5a42142919080807712ec01d84f900ee13541fe806880ef13ec27c803b09ee01dc0da84a71ece13e427b8077094e13ec0da806d05c213ec27c84f700ee06d425384ed09e2060408490851f5a3bac83d852303324204742907280ef13ec27c81be807713e427d800509fa00ec26985e528e601740a1916910021074056403b89f613e427b81b5094e412c27d84f909a613dc0da84a7097600ec06e80eb00ee001411f852b20e60274775819905ca41ec42084ef0cb502b61ad81bb032e3ee47dd819f033202b49438eb4815b0d6c0dd81971f7901de27d83cd0059010605c84611d1900ee27d802c802f009407f80870b9a0ada002c4fb09fa01dc00283f700da042c0fc970d0356074a002c00500da042c00884bb008207e426a80ef0d56042c1a084f700ee13e400b803a8083042c1a084f900ee02b427b801726be))) (q (q (ReplayFast.packedGroup 6 0xb40678045000a00b42108016819f00c425440c1805a134c2548152811300b40028045019e05f421080d1007e134c0a9403fa0960014016842102fe00fc01d861701121bcc06094ce81133e2c22d86a31da100ee002802d084200d404f864b09aa0f8cb4c803b01110346018802d0951033e7e08f83022e033c94381131eb1032e7be80cb1f75033e0028045005a10848259041019b00b40cf8f831f8240e408984d31eb1032e0898f52818f001403940618246129c8254045805a011401880a9094e018482580e502462f54167806f0702001406195391979018600884a702be412a022c035006200b4054804500c2031c0028f83094e412c06180f702d632d2063c02d00622fcc7ac84d3207205845e64061806200b4008834300ee013406480c712d6034450b8f83022a3b3c01c8060818f00c405480c3006200b40088343000a031429d93fb01ee151c7c040c58cd60b3c064800501f63e0c07b811300e607f41c081df029a43d2022c005006202a45fc89c719f6011407b806d1ef1030e01a802d094e03cc82540c1833e410204ac0950bee5972022c04507022fe2044d0312d323b1a042c089010a40b2014c02920e500260698008803f007c17c40b98506002205ac131001102b600f815a81570ddc00440a98fc20022053ce25001102962fe80088147007c1b8409fa206002204ec01f043902662b48008812f007c6b54093a5160022048c01f0c85021e00f8ffc810b007c55340838d1a002203ec68b001101ee33a800880ef19cc0044075803e3162039c01f014501be00f8c2e80db007c1c64069803e316a033c01f0595019600f897e80bb007c4c24059803e3192026c6910011012e00f8ac6808f007c5d54045803e314a021c54119e90106004834906b206040c48184806b143400440318a0a0022016c509001100ae1a480088043199c334821e803f00241ab801f0041009600d863f141100860048e610c96142428680212a121352010c0091cc2192c26a8009005a42b4015835727de008428480e10a1a141478b81a9141216e4b8780b9001a0104b37818b004900b6004802d00563984324864b27de0d5c85680210a12038428686b307721a7c26a85a3035216e4504402d80120d5c9f785090a0a0014210802d059212bc0a9402d8012398432593ef06ae42b42848627173900ae004835700f5008600483570041008e0118edd033e3b92014d07b03323baa012c1e71f52054403b402382a2063c83740218012008435986910c961354074836f093606b41dc83bf03061fb40b9402180120d5c00fc0090a0a14248568e3b0a1a5a64bcd84a7000a50cc00bc03b2081003e00486731c4a5cbcab4400d8012142414184a680130044016800d003e0174004800f02c604dc298850302d6005a007c025001e013400685e9000a00b41ba837d05a200a41b18023049e04fc207853102720082014c02d06fa003c1ba801f009a003402e81dd005e00842838139030201b476f8d7903ee044c08c818309aa131474e40238cd20df40168025001e003448688130ed60d9409c80210a8e147c0154021803e003400785e901f204242b290aa803f003400f80090d76003c00680e301f2024a00bc02f0a0e01b4006800f01f259a428183750bd215ac2b2856f00b2042442081811cf256242698069013d003e0088009001e04dc006801f001e002408280b5000a028c00681630a6214d401781650a060b4401282550912033c00b81c926a619ec2c181df271648a437a81c2802f047c0c6400f805a003c08e800f002e00340178109004609ac34f817f2265005e006801729a603240ef809900520bc401080850eb21b440aa80cb008605ac30f40218a0602140a34017801e00bc00b80670045005eb87800c801f14c40aa8531005a0034002800f01c604fc02e807c801f003400281670a8e02641cc82b509c10036006803101c50036016801701f2003c8cf800d008e0dd40178e992f3203ac07682f32b06031a00bc00d0a06051c0068503002e00440eb4017804200d4022400f802e003401080050a1601b4018800f018a1284048400f802e00c401080450022003c1af803583d20212018c5030019005e006802d0a160dd400b850303aa00942f880310182105c21d8074806300841be800900da0014a10838d06b603647738f79033a04d200bc02106fa003428181c9002e01140ea804b0e9e1e2409684752c91003600680e3002200bc0068005006200b498d83e3001e14d40fd400f80420df40228005027e0504086800e806300bc0068045000a00b498d83e3006206d401a81d48063004407c8072801b00341be8020801b00240088021008a0014283806d001a059c02680870cd200940e380a9104e483c0e4960901fd0036168800d005a052c0028031027e14c407c811b01e20242018c00d005a052c00880170cd200c403285470e92137a032c04501f2003c08d810c806300340168507004201ac036861b002e011429880ef001e07a40c98031027256743b5806e806319a408480830a7a204c40a881b221e1e143b885492a4e1392007c00f239d0036008803100ca0084043800d03de4f7c2704065806200840028065027e055403ec12f056a01aa032c02106fa0114002806502ea070429891f9001f003c09c8815010500c6016850700da01340108045000a) (ReplayFast.packedGroup 6 0x206c35386a9091e000c12590d912d6044c7c3403b808e01947098e09021250443af40338a7a0b4401980471c0203dc01a8064806714f4173806d0cd201ac35488131036443c3b88013052601241ca8033014207140c48f86806f14d404e4019806a00140189379135d002e002800b005a00c401a809301560b142f6801907020b3c93090f3111e00f40ef8215135e018c123852f250e03ea00cc0050201002e01a803101720014005896917b604ac0ce81da801700c401a8019017200141c08037136233d401e819d21f2506c6e9800b0eed00de1c08035000a00dc409803d221e4a6c49e403780ee00c401a80190af20b3c1c0866b005a00142d686a71ba60a1c2f6853d0c8a12c428a815d01f21bd490680b6803302e40028be11a0226d467c83812496067401e8a6103fa528c0f480f901322bd2005c53d0cd61dacace8793027214642eb807109620d82001c001002a17dc00186011815000e008860100ae17b404980b9002a00043008bff1b9e2adc0f490b30b290006000860100f1000600080190b62002c02085770b5a001403984b3096a12dc01d83e31cfa00fc3e487cb03da07cc3a287550db243bc0168421000600dc00390be80770014258830f220a13543a9803b005a42742108f8f0622136487d40418aee0b3c3338eaf0d923b043a987af07c643bc064800501f6137c039403f8b2e4a6201bc1b91b92000a005c01900a2002c0008577059e182c2fb860d0cce0e040208d8100aa00fc3bb86c909b20014021401980020b3c30680370702436c31880190ebe1d84887877925320e4c0ac800c806f00040168577059e1804333800500e6047c2db87d50daa04cc01a805c80174f4c000c601000201d400085f70c02002a000c001059e00dc02290da806f0e04167860b0c1a199c2d7804b0eda1dac87487610eee36041ca91e5006d012e333860d0c16000402885af00961e4c02682691e91013629e8381059e47f4a6a81390eee1b24a5984b100e1012e16782eb03fa1ea49f282890ea60acc8e6870501661364047819d046a14848fe403787020b3c3b6875b0ed643a4385881b0eee43bc0578dd3072a00dc1c940458ebe1d84887876b0ef209d2000c6010bee17b4000800b00d2024c025400b81720162000c2cf0bee18343338381008a013c000800b011655e43d4876103e21de439396b5072501162f685f70c0201340228381059e182c30686670082436c6c085af042e16c401f87770ef2443c364878105da4a64057803303e21c8c27c917d039607cc07e805b078e000a026c2cf0c02182c2fb860d0bda01340294055870e02f47a4404d81720e0401a8093128621a40264053806a0e044ec890f009b010470440459a1a02e40498af080874f4c30085f70bda34340498af480831d843bc803f872a02f41c9403d859e204c40a881b221e1d843b882ed2a4e3602003c041000d00ee0928006805708e400340298106001a013c241000d009611f80068047112c00440219d2a063c7b1401d9fea3cb47f48791203d006e82d906702a23b6a00bc3430146473a00ac02b000d003e10c829d111d00362bb800d03ca07b4050800f03d20b3c335801500a2014cabc87630e7216da00ac0a1001a0b3c0d3808d22961c4c2ae8813102a068c88787610dbd003e167866b091e15149308813102a443c364876121de360408982270e3e068a006c57707020b3c33593e51ba612e47008df9070e07940f481ed1026014410c80a1221e43bc8f282270e3e1d340d981a3057a12547a34009804600a2003c031005a003401a8005000e004400480a500bd00360028035005a0024006858f000e004402f4009800e1a54004400d801e02e400b802d00c2005400b801b005a003c05c800d20960394250806e8037003c05c80c2802f003c05c80950fa1005600780b9043e015410f8073017200840168015033a005caea8d0c802f048c2fb904b0aa2185c7e14015843e02e402289b6801f00b40038011002a003c02f8e450a8e010a007c0070022003a00ac007002214ec007c0f900bd001e0168035000e02a405c800f0022027c03d8fb5021e00941628b9c800f001401a800f021e005401d869d01b20204007810f003a006c01d869d017e061c00380bb00fa196c00b962f01b2160c30a80270d360844148822f0b9e00b420d4027803a005400780070176019c03f825d0f62021200bc00f021e007400d803b00fa061c00380bf02f655cc00b822d0c2e4f44013403b801e043c00e801b02f6061cab98017009a01dc11686170846009e7f9964f012240bc7628f51204e3edc24682a7004e046404d4017800a003c0168fb4801f00b401d80b90062129c01d803d014e1a6c2c185a30112135c404803b007a00fc04484d7001e08cc00b403d806a00ec01f82030172030401e803f807602d4016803f25e616ac01a822d2d3500fe01a802d007602d404484d70d36013432485a7286600c405c84a7209603cc269806d007e033406540c180ce2e72044c0c7007602e4018808900ee029c2c180b50d36168c002802d09a65cbc0618f831eb208cc28d4089800a087c04480c10a5e004401d8035005a001405c8be316ee26dc0628440818300ec05c8044811300ec05c803100ab33ec022c5f70fa100ee0228005005a00c401a842101120304067904b01a2015401d80f281a3)) (q (ReplayFast.packedGroup 4 0xe0168002800b00dc0004003800648fc0004003806a00042ac8005000614ec017800d000a00a400180010ab214ec07c800b006a0624036800903c6134c00380870ac2419a005c01101cd001e01784d52d320522001c03500da000c26684cf017600bc0038087029200140368001005200d400186510caa196426684cf017600bc25f8007007200ac9a8966f013a57ec00f80e51e5d001e00d80391e5a2b048348fc91f0e3d742a380b0800700d40008003000e002c043800f03c600240ca84d3012e05240c0816f2bc2170a007c035001b5a640a7400b8b5a00d4000806d0016009c01c802500560072005c00b03c5001e014800500221bd405680e6800700a40028011000655fc20f80ad2c45000e01a800100da001400184d5000e078c005801f010e003477081191ec100362af802102323b8a005d0670abe41a2003c0352d31000e269814f004500060008031014500060008031000d00060028011000601cc05c80010062002c1a14001800a000c10f8031002201cc5ed83432cae33d43358001103a379c7739251001e206c009800c800f0014001807317b619ac008834319f6006401e890d19f1000e0188477006200cc168806d006a19a401d806b0006151c834400385ce00d40368109000e04e400b813d1d9247643b6875b0ec2) (ReplayFast.packedGroup 0 0x1500da0004001800502fe41a42a081790211)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42798 : (runProg 6 (evenMask 217) (s42798,get4 s42798 0) p42798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s42798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R Z7647 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),Z4945,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R u63 Z2836 63),Z6376,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4281,(R (R Z7835 u52 52) u116 116),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1112,Z5044,Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z5675,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R Z518 u15 15),Z4663,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1328,Z5289,Z1328,Z1328⟩,⟨(R u108 Z2278 108),(R Z5803 u117 117),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3424,Z6923,Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4832,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u63 Z1560 63),Z5394,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2524 57),Z6048,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3629,(R Z7254 u28 28),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3985,(R (R Z7725 u52 52) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z942 u20 20),Z4964,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5596,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6464,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4347,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5203,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2049,(R Z5694 u117 117),Z2049,Z2049⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6758,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4740 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1375,Z5314,Z1375,Z1375⟩,⟨Z2308,Z5826,Z2308,Z2308⟩,⟨Z3472,(R Z6995 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u15 15),(R Z4852 u102 102),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1635,Z5415,Z1635,Z1635⟩,⟨Z2605,Z6168,Z2605,Z2605⟩,⟨Z3671,(R Z7356 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z4997,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),Z5625,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4459,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5238,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5725 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩,⟨⟨(R Z621 u15 15),Z4777,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u84 Z1425 84),Z5346,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 Z2404 63),Z5850,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3527,Z7059,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),Z4883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨Z2655,Z6236,Z2655,Z2655⟩,⟨Z3775,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4219,Z7784,(R Z164 u20 20)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5025 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5644,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3020 57),Z6644,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z478,(R Z4545 u102 102),Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5259 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z5744 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨Z679,Z4797,Z679,Z679⟩,⟨(R u29 Z1464 29),(R Z5366 u102 102),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u46 Z2469 46),Z5976,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3575,Z7153,Z3575,Z3575⟩⟩,⟨⟨Z869,Z4925,Z869,Z869⟩,⟨Z1706,(R Z5477 u117 117),Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z6304,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3823,(R Z7528 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7652,(R u1 Z7 1)⟩,⟨(R u84 Z906 84),Z4949,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5501,Z1773,Z1773⟩,⟨(R u63 Z2840 63),Z6404,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4289,(R (R Z7852 u52 52) u116 116),(R u7 Z302 7)⟩,⟨Z1121,Z5049,Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z5680,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6737,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4683,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1338 u122 122),(R Z5294 u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5808,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3433,(R Z6949 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4836,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u63 Z1571 63),(R Z5399 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2547 121),(R Z6064 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7266,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4007 u102 102),(R Z7735 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z4983,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1822,(R Z5602 u102 102),Z1822,Z1822⟩,⟨Z2913,Z6484,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),Z4361,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5210,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5699,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6764,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4745,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨(R Z2344 u110 110),(R Z5832 u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3493,Z7001,Z3493,Z3493⟩⟩,⟨⟨Z784,(R Z4856 u102 102),Z784,Z784⟩,⟨Z1642,Z5435,Z1642,Z1642⟩,⟨(R Z2611 u122 122),Z6184,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3696,(R (R Z7375 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4105 u117 117),(R Z7760 u28 28),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5003 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z1862 108),Z5629,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4485,Z440,Z440⟩,⟨(R u84 Z1226 84),Z5242,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2126 121),(R Z5729 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z6842 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4782,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u84 Z1429 84),Z5350,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 Z2415 63),(R Z5857 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3545,Z7073,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z827 1),Z4887,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),(R Z5455 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6252,Z2659,Z2659⟩,⟨Z3782,(R (R Z7459 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4229,(R (R Z7794 u52 52) u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨Z1077,Z5030,Z1077,Z1077⟩,⟨Z1925,Z5650,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6664,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u106 Z484 106),Z4609,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1296,(R Z5263 u102 102),Z1296,Z1296⟩,⟨(R u108 Z2219 108),(R Z5750 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3376,(R (R Z6872 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z684,Z4804,Z684,Z684⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5370 u102 102),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2489,(R Z5992 u28 28),Z2489,Z2489⟩,⟨Z3589,(R (R Z7170 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z882,Z4930,Z882,Z882⟩,⟨Z1724,Z5482,Z1724,Z1724⟩,⟨(R u126 Z2816 126),Z6324,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3828,(R (R Z7537 u52 52) u116 116),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R (R Z7671 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z910,(R Z4955 u102 102),Z910,Z910⟩,⟨Z1789,(R Z5587 u102 102),Z1789,Z1789⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6424,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4299 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1126,Z5193,Z1126,Z1126⟩,⟨Z2030,Z5684,Z2030,Z2030⟩,⟨(R (R Z3119 u116 116) u122 122),Z6743,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z546,(R Z4715 u117 117),Z546,Z546⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨(R u108 Z2293 108),Z5814,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3445,Z6973,Z3445,Z3445⟩⟩,⟨⟨Z769,Z4842,Z769,Z769⟩,⟨Z1614,(R Z5404 u117 117),Z1614,Z1614⟩,⟨Z2570,Z6108,Z2570,Z2570⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4041,(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z998 84),(R Z4987 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1840 u44 44),(R Z5606 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2925 u116 116),Z6500,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4437,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5215,Z1191,Z1191⟩,⟨Z2083,Z5705,Z2083,Z2083⟩,⟨(R u126 Z3302 126),Z6776,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4749,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1389,(R Z5323 u117 117),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5839 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R (R Z7025 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z790 79),Z4870,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1651,(R Z5439 u117 117),Z1651,Z1651⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3719,Z7428,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,(R Z7767 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u29 Z1025 29),(R Z5007 u102 102),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1877,(R Z5634 u117 117),Z1877,Z1877⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z452,(R Z4525 u102 102),Z452,Z452⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5247 u102 102),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u106 Z2171 106),(R (R Z5734 u102 102) u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u46 Z656 46),(R Z4788 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u84 Z1434 84),Z5356,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u79 Z2431 79),(R Z5864 u117 117),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3550,(R Z7128 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),Z4892,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),(R Z5459 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6268,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3787,Z7487,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4253,(R (R Z7806 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5034,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨(R u57 Z3034 57),(R (R Z6684 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4621,Z493,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5279,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2224 108),Z5793,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),(R Z4809 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1544 126),Z5384,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2500,Z6008,Z2500,Z2500⟩,⟨Z3596,Z7197,Z3596,Z3596⟩⟩,⟨⟨(R Z887 u20 20),Z4934,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1740 106),Z5486,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u63 Z2827 63),(R (R Z6344 u52 52) u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3833,(R Z7594 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R Z7690 u28 28),(R u65 Z23 65)⟩,⟨Z935,Z4960,Z935,Z935⟩,⟨Z1805,Z5592,Z1805,Z1805⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6448,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4327 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5199,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z5689 u117 117),Z2042,Z2042⟩,⟨(R u126 Z3199 126),Z6753,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z557,Z4735,Z557,Z557⟩,⟨Z1368,Z5305,Z1368,Z1368⟩,⟨(R u46 Z2299 46),Z5820,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3454,(R Z6982 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z775,Z4846,Z775,Z775⟩,⟨(R (R Z1631 u28 28) u64 64),Z5409,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6124,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,Z7302,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4993,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,Z5620,Z1845,Z1845⟩,⟨(R Z2930 u116 116),(R (R Z6528 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4449,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5219,Z1202,Z1202⟩,⟨(R Z2105 u42 42),(R Z5720 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3306 126),(R (R Z6791 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,Z4772,Z599,Z599⟩,⟨Z1393,(R Z5341 u102 102),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5844,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,Z7046,Z3519,Z3519⟩⟩,⟨⟨Z803,Z4876,Z803,Z803⟩,⟨Z1655,Z5445,Z1655,Z1655⟩,⟨(R Z2638 u52 52),Z6216,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3752,(R Z7445 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z156,Z4195,Z7773,Z156⟩,⟨(R u29 Z1041 29),Z5021,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1893,(R Z5639 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4535 u102 102),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5252,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2202,(R (R Z5739 u102 102) u117 117),Z2202,Z2202⟩,⟨Z3351,Z6853,Z3351,Z3351⟩⟩,⟨⟨(R u46 Z665 46),Z4793,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1440 84),Z5360,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2454,Z5960,Z2454,Z2454⟩,⟨Z3568,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R Z4898 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5473,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R (R Z6288 u52 52) u116 116),Z2735,Z2735⟩,⟨Z3803,(R Z7512 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z269,Z4267,Z7818,Z269⟩,⟨Z1103,Z5039,Z1103,Z1103⟩,⟨(R u46 Z1942 46),(R Z5661 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3058 121),(R (R Z6712 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z509,Z4649,Z509,Z509⟩,⟨Z1320,Z5283,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5798 u117 117),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3413,Z6909,Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4827 u102 102),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1553,Z5388,Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6028,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7248 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z895,Z4940,Z895,Z895⟩,⟨(R u106 Z1753 106),Z5491,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2831,Z6360,Z2831,Z2831⟩,⟨Z3854,(R (R Z7632 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R Z7649 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z903 84),Z4946,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,Z5497,Z1767,Z1767⟩,⟨Z2837,Z6380,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4283,(R (R Z7842 u52 52) u116 116),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5676 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6731,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4665,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1331,Z5290,Z1331,Z1331⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5804,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3425,Z6927,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4833,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u29 Z1564 29),Z5395,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3987,(R (R Z7732 u52 52) u116 116),Z35⟩,⟨Z943,Z4979,Z943,Z943⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5599 u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6468,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4351,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z5204 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5695,Z2052,Z2052⟩,⟨(R u63 Z3231 63),Z6759,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z574,Z4742,Z574,Z574⟩,⟨Z1377,Z5315,Z1377,Z1377⟩,⟨Z2310,(R Z5828 u117 117),Z2310,Z2310⟩,⟨Z3488,(R Z6996 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z780 u15 15),(R Z4853 u102 102),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1637,Z5431,Z1637,Z1637⟩,⟨(R (R Z2607 u116 116) u122 122),Z6172,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3672,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4095,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z4998 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),Z5626,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2947 57),(R Z6552 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4463,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5239,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),(R Z5726 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,Z6826,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z626 79),Z4778,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1426,Z5347,Z1426,Z1426⟩,⟨(R u63 Z2407 63),(R Z5853 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3528,Z7063,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z819 1),Z4884,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R Z5450 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6240,Z2656,Z2656⟩,⟨Z3776,(R Z7452 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4221,(R (R Z7785 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5026,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5645,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3021 57),(R (R Z6648 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4547 u102 102),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1277 121),(R Z5260 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),(R Z5745 u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z680,Z4800,Z680,Z680⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5367 u102 102),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z5980,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3577,(R (R Z7156 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z871,(R Z4926 u102 102),Z871,Z871⟩,⟨Z1712,Z5478,Z1712,Z1712⟩,⟨(R Z2745 u61 61),Z6308,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,Z7657,(R u1 Z10 1)⟩,⟨Z907,Z4950,Z907,Z907⟩,⟨Z1782,(R Z5503 u117 117),Z1782,Z1782⟩,⟨(R u63 Z2842 63),Z6408,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z303 7),Z4291,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1123,(R Z5051 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1995 7),Z5681,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3103 108),(R Z6738 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z535,Z4687,Z535,Z535⟩,⟨(R Z1339 u122 122),Z5295,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5809,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3437,(R (R Z6957 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4838 u102 102),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1585 79),Z5400,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4023,(R Z7736 u28 28),(R u1 Z39 1)⟩,⟨Z958,Z4984,Z958,Z958⟩,⟨Z1825,(R Z5603 u102 102),Z1825,Z1825⟩,⟨Z2914,(R (R Z6488 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),Z4363,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5211 u102 102),Z1182,Z1182⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5700,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6770,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z583,Z4746,Z583,Z583⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨(R Z2345 u110 110),(R Z5833 u117 117),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3498,Z7003,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z785 79),(R Z4857 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1643,Z5436,Z1643,Z1643⟩,⟨(R (R Z2612 u116 116) u122 122),Z6188,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3697,Z7383,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4107 u117 117),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5004 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1867 u116 116),Z5630,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2956 121),Z6572,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z441,Z4487,Z441,Z441⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5243 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5730 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6843 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z652,Z4784,Z652,Z652⟩,⟨(R u84 Z1431 84),(R Z5352 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2418 63),(R Z5858 u117 117),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3546,Z7077,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),Z4889,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R Z5456 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2660 u116 116),(R Z6256 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3783,(R (R Z7466 u52 52) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5031,Z1079,Z1079⟩,⟨(R u46 Z1926 46),(R Z5654 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6668 u52 52) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u106 Z485 106),Z4611,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5264 u102 102) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2220 108),Z5789,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3378,(R (R Z6876 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z686,Z4806,Z686,Z686⟩,⟨(R u126 Z1539 126),(R Z5371 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2497 108),Z5996,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3591,(R (R Z7172 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨Z1728,Z5483,Z1728,Z1728⟩,⟨(R (R Z2821 u102 102) u117 117),Z6328,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3829,(R (R Z7559 u52 52) u116 116),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z7673,(R u1 Z18 1)⟩,⟨Z915,Z4957,Z915,Z915⟩,⟨Z1790,Z5589,Z1790,Z1790⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6428,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4303,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,Z5195,Z1127,Z1127⟩,⟨Z2036,Z5685,Z2036,Z2036⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6745,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z547,Z4721,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5817,Z2295,Z2295⟩,⟨Z3446,Z6975,Z3446,Z3446⟩⟩,⟨⟨Z770,Z4843,Z770,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5405,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6112,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R (R Z7285 u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R Z7742 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z4988,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5617,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2926 u116 116),Z6508,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4439,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,Z5216,Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R Z5717 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3303 126),(R (R Z6777 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4768,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1390,Z5324,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5840,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R (R Z7036 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z794 79),Z4871,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1652,Z5440,Z1652,Z1652⟩,⟨(R Z2634 u52 52),Z6204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,(R (R Z7432 u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R (R Z5008 u102 102) u117 117),Z1027,Z1027⟩,⟨Z1879,Z5635,Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6592,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z454,(R Z4527 u102 102),Z454,Z454⟩,⟨(R u57 Z1245 57),Z5249,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5735 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3337,Z6848,Z3337,Z3337⟩⟩,⟨⟨Z657,Z4790,Z657,Z657⟩,⟨(R u84 Z1435 84),Z5357,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u79 Z2434 79),Z5866,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3563,(R Z7130 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z4894 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5460 u102 102) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z6272,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3789,(R (R Z7488 u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z247,Z4255,(R (R Z7810 u52 52) u116 116),Z247⟩,⟨(R (R Z1100 u30 30) u54 54),Z5036,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1933 46),(R Z5658 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3046 121),Z6688,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z496,Z4623,Z496,Z496⟩,⟨Z1316,Z5280,Z1316,Z1316⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨Z3386,(R (R Z6899 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),Z4810,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1545 126),Z5385,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2504 u110 110),Z6012,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,(R (R Z7200 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z891 84),Z4935,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,Z5488,Z1741,Z1741⟩,⟨Z2828,Z6348,Z2828,Z2828⟩,⟨Z3835,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z4961,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5593,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2878,Z6452,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),Z4335,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5200,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2043,Z5690,Z2043,Z2043⟩,⟨(R u126 Z3201 126),(R Z6754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4736,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1370,(R Z5307 u117 117),Z1370,Z1370⟩,⟨(R u46 Z2300 46),Z5821,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3469,(R (R Z6990 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z776,Z4847,Z776,Z776⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5410,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6128,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3663,(R (R Z7305 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4077 u102 102),(R Z7747 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z4994,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1846 108),(R Z5621 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2939 57),Z6532,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4451,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z5220,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5721 u102 102) u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3315 u127 127),Z6798,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u29 Z605 29),(R Z4773 u102 102),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1421,Z5343,Z1421,Z1421⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5845,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3521,Z7047,Z3521,Z3521⟩⟩,⟨⟨(R Z810 u72 72),(R Z4879 u117 117),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1656,Z5446,Z1656,Z1656⟩,⟨Z2639,Z6224,Z2639,Z2639⟩,⟨Z3754,(R Z7446 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z159,Z4203,(R (R Z7774 u52 52) u116 116),Z159⟩,⟨Z1046,Z5022,Z1046,Z1046⟩,⟨Z1895,Z5640,Z1895,Z1895⟩,⟨(R (R u121 Z2964 121) u122 122),Z6628,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z472,(R (R Z4537 u102 102) u117 117),Z472,Z472⟩,⟨(R u121 Z1265 121),Z5253,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,(R Z5740 u102 102),Z2204,Z2204⟩,⟨Z3352,(R (R Z6854 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u46 Z667 46),Z4794,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1443,Z5361,Z1443,Z1443⟩,⟨(R u46 Z2456 46),Z5964,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3570,Z7139,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R Z4899 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),Z5474,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6292,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3805,(R (R Z7520 u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z270,(R Z4269 u102 102),(R (R Z7825 u52 52) u116 116),Z270⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R Z1947 u54 54),Z5672,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3059 121),Z6713,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4651,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1322,Z5285,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5799,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3415,Z6911,Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4829,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u29 Z1554 29),Z5390,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u57 Z2515 57),Z6036,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,(R Z7249 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z897,(R Z4941 u102 102),Z897,Z897⟩,⟨Z1754,Z5492,Z1754,Z1754⟩,⟨Z2832,(R Z6364 u28 28),Z2832,Z2832⟩,⟨Z3858,(R Z7633 u28 28),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z904 84),Z4947,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1770,(R Z5499 u117 117),Z1770,Z1770⟩,⟨Z2838,Z6392,Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4285,(R (R Z7846 u52 52) u116 116),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1118,(R Z5047 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5677,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6732,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,Z4667,Z522,Z522⟩,⟨(R Z1336 u122 122),Z5292,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5805,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3427,Z6937,Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4834 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5397,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7256 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3999,(R Z7733 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z4980 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,(R Z5600 u102 102),Z1818,Z1818⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6472,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4353 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2073,Z5696,Z2073,Z2073⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6761,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z575,Z4743,Z575,Z575⟩,⟨Z1378,(R Z5316 u102 102),Z1378,Z1378⟩,⟨Z2336,Z5829,Z2336,Z2336⟩,⟨Z3489,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z782 u15 15),(R Z4854 u102 102),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1638,(R Z5432 u102 102),Z1638,Z1638⟩,⟨(R (R Z2608 u116 116) u122 122),Z6176,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3689,Z7364,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4999,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1857,Z5627,Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6560 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4477,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5240,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),(R Z5727 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z6839 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z629 79),Z4779,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1427,(R Z5348 u117 117),Z1427,Z1427⟩,⟨(R u63 Z2409 63),Z5854,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3531,(R (R Z7066 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),(R Z4885 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5451,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6244,Z2657,Z2657⟩,⟨Z3778,Z7455,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4225,Z7788,(R u84 Z183 84)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5027,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5647 u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4595,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1282 u93 93),(R Z5261 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2214 u44 44),(R (R Z5747 u102 102) u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3373,(R (R Z6867 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z681,Z4801,Z681,Z681⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5368 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u108 Z2486 108),Z5984,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3578,(R (R Z7161 u52 52) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z873,Z4928,Z873,Z873⟩,⟨Z1715,Z5479,Z1715,Z1715⟩,⟨(R u126 Z2809 126),(R Z6312 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3826,(R Z7530 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R (R Z7658 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z908,Z4953,Z908,Z908⟩,⟨Z1787,(R Z5504 u117 117),Z1787,Z1787⟩,⟨(R u63 Z2843 63),(R Z6412 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1124,(R Z5052 u117 117),Z1124,Z1124⟩,⟨(R u7 Z1996 7),Z5682,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3107 108),Z6741,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z538 79),Z4703,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1340 u122 122),Z5296,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5811 u117 117),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z754 79),Z4840,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5401,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),Z6092,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R Z7270 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4035 u117 117),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4985,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1831,(R (R Z5604 u102 102) u117 117),Z1831,Z1831⟩,⟨Z2920,Z6492,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z395 1),(R Z4427 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5702 u117 117),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6772,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z586,(R Z4747 u117 117),Z586,Z586⟩,⟨Z1387,Z5321,Z1387,Z1387⟩,⟨(R Z2346 u110 110),Z5835,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3500,(R (R Z7007 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z787 79),Z4868,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1646,Z5437,Z1646,Z1646⟩,⟨Z2613,Z6192,Z2613,Z2613⟩,⟨Z3716,(R (R Z7390 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4109,(R Z7762 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5005 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1871,Z5632,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6576,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z443,(R Z4519 u102 102),Z443,Z443⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5732 u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3326,(R Z6845 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z653,Z4786,Z653,Z653⟩,⟨Z1432,Z5354,Z1432,Z1432⟩,⟨(R Z2423 u15 15),Z5860,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3547,(R (R Z7080 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4890 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1680,(R Z5457 u102 102),Z1680,Z1680⟩,⟨(R Z2661 u116 116),Z6260,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3784,(R (R Z7472 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4245,Z7798,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5032 u117 117),Z1082,Z1082⟩,⟨Z1928,(R Z5655 u102 102),Z1928,Z1928⟩,⟨(R u57 Z3032 57),Z6672,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z486 106),Z4613,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5266 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),Z5790,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3382,(R (R Z6881 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z689,Z4807,Z689,Z689⟩,⟨(R u126 Z1541 126),Z5382,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2498 108),Z6000,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3593,Z7176,Z3593,Z3593⟩⟩,⟨⟨Z884,Z4932,Z884,Z884⟩,⟨(R Z1734 u42 42),(R Z5484 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2825,Z6332,Z2825,Z2825⟩,⟨Z3830,(R (R Z7566 u52 52) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R (R Z7680 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z917,Z4958,Z917,Z917⟩,⟨Z1791,Z5590,Z1791,Z1791⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6440,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4307,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,Z5196,Z1128,Z1128⟩,⟨Z2038,Z5687,Z2038,Z2038⟩,⟨(R u126 Z3195 126),(R (R Z6746 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,Z4723,Z548,Z548⟩,⟨(R Z1364 u28 28),(R Z5303 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2296 46),Z5818,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3447,Z6979,Z3447,Z3447⟩⟩,⟨⟨Z771,Z4844,Z771,Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5406,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6116,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R (R Z7292 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R Z7743 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z4989,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5618,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2927 u116 116),Z6512,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z405 1),Z4443,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z5718 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3304 126),(R Z6783 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4769,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1391,Z5325,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5841,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,Z7042,Z3506,Z3506⟩⟩,⟨⟨Z796,(R Z4872 u117 117),Z796,Z796⟩,⟨Z1653,Z5441,Z1653,Z1653⟩,⟨(R Z2635 u52 52),Z6208,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3742,(R (R Z7442 u52 52) u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z141,Z4189,Z7769,Z141⟩,⟨(R u29 Z1032 29),(R Z5009 u102 102),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1885,Z5636,Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R (R Z6596 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,(R Z4529 u102 102),Z461,Z461⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5250,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5736 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3339,Z6849,Z3339,Z3339⟩⟩,⟨⟨(R u46 Z659 46),Z4791,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1437 84),Z5358,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u79 Z2440 79),(R Z5869 u117 117),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3564,(R Z7132 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),Z4895,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5461 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6276,Z2665,Z2665⟩,⟨Z3792,(R Z7502 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z267,Z4263,(R (R Z7815 u52 52) u116 116),Z267⟩,⟨(R (R Z1101 u30 30) u54 54),Z5037,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R (R Z5659 u102 102) u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3047 121),(R (R Z6704 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z497,Z4627,Z497,Z497⟩,⟨Z1317,(R Z5281 u117 117),Z1317,Z1317⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨Z3388,Z6905,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z4811,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5386 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6020,Z2507,Z2507⟩,⟨Z3614,(R Z7228 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z892 84),Z4937,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1746 106),Z5489,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2829,Z6352,Z2829,Z2829⟩,⟨Z3837,(R (R Z7603 u52 52) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R Z7696 u28 28),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R Z4962 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5594 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2888,(R Z6456 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),Z4339,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5201,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R u126 Z3203 126),Z6755,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4738,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1372,(R Z5308 u117 117),Z1372,Z1372⟩,⟨(R u46 Z2302 46),(R Z5824 u117 117),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3470,(R Z6993 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z777,(R Z4850 u102 102),Z777,Z777⟩,⟨Z1633,(R Z5412 u117 117),Z1633,Z1633⟩,⟨Z2593,Z6136,Z2593,Z2593⟩,⟨Z3665,(R Z7333 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4079 u102 102),(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z4995,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1849 108),Z5622,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2941 57),(R Z6536 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4453 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5235,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5722 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3317,Z6818,Z3317,Z3317⟩⟩,⟨⟨(R u29 Z609 29),Z4775,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u84 Z1422 84),Z5344,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R Z5847 u117 117),Z2401,Z2401⟩,⟨Z3522,Z7048,Z3522,Z3522⟩⟩,⟨⟨Z811,Z4880,Z811,Z811⟩,⟨Z1657,Z5447,Z1657,Z1657⟩,⟨Z2651,(R (R Z6228 u52 52) u116 116),Z2651,Z2651⟩,⟨Z3756,(R Z7448 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4211 u102 102),Z7777,(R Z162 u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5023,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z1897,Z5641,Z1897,Z1897⟩,⟨Z3018,Z6632,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4539 u102 102) u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1270 121),(R Z5254 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,(R Z5741 u102 102),Z2207,Z2207⟩,⟨Z3353,(R (R Z6861 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u46 Z670 46),(R Z4795 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u29 Z1458 29),(R Z5364 u102 102),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u46 Z2458 46),Z5968,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3572,(R (R Z7143 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z859,Z4901,Z859,Z859⟩,⟨(R u65 Z1703 65),Z5475,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6296,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3806,(R Z7522 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z290,(R Z4271 u102 102),(R (R Z7830 u52 52) u116 116),Z290⟩,⟨Z1107,Z5042,Z1107,Z1107⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6715,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4655,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1325,Z5286,Z1325,Z1325⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5800,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3417,Z6912,Z3417,Z3417⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4830,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5391,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u57 Z2516 57),Z6040,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R Z7250 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z899,Z4943,Z899,Z899⟩,⟨(R u106 Z1758 106),Z5494,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2833 63),Z6368,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3859,(R (R Z7641 u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R Z7651 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R Z4948 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,Z5500,Z1771,Z1771⟩,⟨(R u63 Z2839 63),Z6400,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4287,(R (R Z7848 u52 52) u116 116),(R (R Z298 u69 69) u102 102)⟩,⟨Z1119,Z5048,Z1119,Z1119⟩,⟨(R u7 Z1992 7),Z5678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6733,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4679 u117 117),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1337 u122 122),Z5293,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5807 u117 117),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3428,Z6941,Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4835,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5398,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u121 Z2542 121),Z6060,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R (R Z7263 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4005 u102 102),(R Z7734 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),Z4982,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1819,(R Z5601 u102 102),Z1819,Z1819⟩,⟨Z2907,Z6476,Z2907,Z2907⟩⟩,⟨⟨Z387,(R Z4355 u117 117),Z387,Z387⟩,⟨(R u7 Z1148 7),Z5209,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5698 u117 117),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6762 u52 52) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4744,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,⟨(R Z2342 u110 110),Z5830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,(R Z7000 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z783 u15 15),(R (R Z4855 u102 102) u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1641,Z5434,Z1641,Z1641⟩,⟨(R (R Z2610 u116 116) u122 122),Z6180,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3691,Z7365,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5000,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1859 108),(R Z5628 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2954 121),(R (R (R Z6564 u28 28) u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,Z4479,Z436,Z436⟩,⟨Z1223,Z5241,Z1223,Z1223⟩,⟨(R u121 Z2125 121),(R (R Z5728 u102 102) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z6841 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4780 u117 117),Z632,Z632⟩,⟨(R u84 Z1428 84),Z5349,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 Z2413 63),Z5855,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3534,(R Z7072 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),Z4886,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),Z5452,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2658,Z6248,Z2658,Z2658⟩,⟨Z3780,Z7458,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4227,(R (R Z7789 u52 52) u116 116),(R u84 Z187 84)⟩,⟨Z1076,Z5029,Z1076,Z1076⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5648 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6656,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z483,(R Z4607 u117 117),Z483,Z483⟩,⟨Z1288,(R Z5262 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2217 108),(R (R Z5748 u102 102) u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4802 u102 102),Z683,Z683⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5369 u102 102) u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z5988,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,(R (R Z7165 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z881,Z4929,Z881,Z881⟩,⟨Z1718,Z5481,Z1718,Z1718⟩,⟨(R u126 Z2813 126),Z6316,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3827,Z7531,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7662,(R u1 Z15 1)⟩,⟨Z909,Z4954,Z909,Z909⟩,⟨Z1788,Z5506,Z1788,Z1788⟩,⟨Z2848,Z6416,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z313 7),(R Z4297 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1125,Z5054,Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R Z5683 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z6742,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4709 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1341,(R Z5299 u117 117),Z1341,Z1341⟩,⟨(R u108 Z2287 108),(R Z5812 u117 117),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z758,Z4841,Z758,Z758⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨Z2560,Z6100,Z2560,Z2560⟩,⟨Z3647,(R (R Z7276 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4039,(R Z7740 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z4986,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5605 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2924,(R Z6496 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u1 Z396 1),Z4435,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,Z5214,Z1186,Z1186⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5703 u117 117),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3301 126),Z6773,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4748,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5838,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,Z7017,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z788 79),Z4869,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1649,Z5438,Z1649,Z1649⟩,⟨Z2626,(R Z6196 u28 28),Z2626,Z2626⟩,⟨Z3718,(R (R Z7397 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4111,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5006 u102 102),Z1023,Z1023⟩,⟨Z1873,Z5633,Z1873,Z1873⟩,⟨(R u121 Z2958 121),Z6580,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z446,(R Z4523 u102 102),Z446,Z446⟩,⟨(R u57 Z1239 57),Z5245,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5733 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3333,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z654,Z4787,Z654,Z654⟩,⟨Z1433,Z5355,Z1433,Z1433⟩,⟨Z2428,(R Z5863 u117 117),Z2428,Z2428⟩,⟨Z3548,Z7084,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),Z4891,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5458 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6264,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3786,(R (R Z7481 u52 52) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5033,Z1088,Z1088⟩,⟨(R u46 Z1929 46),(R Z5656 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3033 57),Z6680,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z487,Z4615,Z487,Z487⟩,⟨(R (R Z1312 u28 28) u58 58),Z5277,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2223 108),(R Z5792 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3384,(R (R Z6883 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),Z4808,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1542 126),Z5383,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2499 108),Z6004,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,(R Z7192 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z885 u20 20),(R Z4933 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1736 u42 42),Z5485,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2826,Z6340,Z2826,Z2826⟩,⟨Z3832,(R Z7592 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R (R Z7687 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z932,Z4959,Z932,Z932⟩,⟨Z1794,Z5591,Z1794,Z1794⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z6444 u52 52) u116 116),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5197 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5688,Z2041,Z2041⟩,⟨(R u126 Z3197 126),Z6748,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z551,Z4734,Z551,Z551⟩,⟨(R Z1365 u28 28),Z5304,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2297 46),(R Z5819 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3449,(R (R Z6980 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z774,(R Z4845 u117 117),Z774,Z774⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5408 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6120,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3658,Z7298,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4059,(R Z7745 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z4991 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5619,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2929 u116 116),Z6524,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4447,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z5218 u117 117),Z1198,Z1198⟩,⟨(R u57 Z2099 57),(R Z5719 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3305 126),Z6788,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z593,Z4771,Z593,Z593⟩,⟨Z1392,Z5340,Z1392,Z1392⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5843 u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,(R Z7043 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z800,Z4873,Z800,Z800⟩,⟨Z1654,(R Z5443 u102 102),Z1654,Z1654⟩,⟨(R Z2637 u52 52),Z6212,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3743,(R Z7444 u28 28),Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z152,Z4191,Z7771,Z152⟩,⟨(R u29 Z1038 29),(R Z5010 u102 102),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1888,Z5638,Z1888,Z1888⟩,⟨(R u121 Z2962 121),Z6600,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4531 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5251,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2189,(R Z5738 u102 102),Z2189,Z2189⟩,⟨Z3341,Z6851,Z3341,Z3341⟩⟩,⟨⟨Z663,Z4792,Z663,Z663⟩,⟨(R u84 Z1438 84),(R Z5359 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2448 u103 103) u127 127),Z5956,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3566,(R Z7134 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),(R Z5462 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,Z6284,Z2732,Z2732⟩,⟨Z3801,(R (R Z7510 u52 52) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z268,Z4265,(R (R Z7817 u52 52) u116 116),Z268⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5038 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,(R Z5660 u102 102),Z1937,Z1937⟩,⟨(R u121 Z3048 121),Z6708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,Z4643,Z503,Z503⟩,⟨Z1319,Z5282,Z1319,Z1319⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5797,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3412,(R Z6907 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z704 u110 110),Z4826,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1547 u93 93),Z5387,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2509 57),(R (R Z6024 u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7238 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z894 84),Z4939,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1752 106),(R Z5490 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2830 63),Z6356,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3841,(R (R Z7625 u52 52) u116 116),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3983,(R (R Z7703 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),Z4963,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1815 u67 67),Z5595,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6460,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4343,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5202,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5693,Z2047,Z2047⟩,⟨(R u126 Z3208 126),Z6757,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4739,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1373,Z5310,Z1373,Z1373⟩,⟨(R u46 Z2304 46),Z5825,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3471,(R Z6994 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z778,(R Z4851 u102 102),Z778,Z778⟩,⟨Z1634,(R Z5413 u117 117),Z1634,Z1634⟩,⟨Z2596,Z6160,Z2596,Z2596⟩,⟨Z3670,(R (R Z7351 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4091,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z4996,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z5623,Z1851,Z1851⟩,⟨(R u57 Z2945 57),(R Z6544 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4455 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R Z5236 u102 102),Z1206,Z1206⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5723 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3318,Z6821,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z618 29),Z4776,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1423,Z5345,Z1423,Z1423⟩,⟨Z2402,(R Z5848 u117 117),Z2402,Z2402⟩,⟨Z3524,(R (R Z7051 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z5448,Z1658,Z1658⟩,⟨Z2652,Z6232,Z2652,Z2652⟩,⟨Z3763,(R Z7450 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,Z4217,(R (R Z7780 u52 52) u116 116),Z163⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5024,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5643 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6636,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4543 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1271 121),Z5256,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),(R (R Z5743 u102 102) u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,Z6863,Z3355,Z3355⟩⟩,⟨⟨(R Z673 u30 30),Z4796,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u29 Z1461 29),(R Z5365 u102 102),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2463,Z5972,Z2463,Z2463⟩,⟨Z3574,Z7152,Z3574,Z3574⟩⟩,⟨⟨Z864,Z4922,Z864,Z864⟩,⟨(R u65 Z1704 65),Z5476,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6300,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3809,(R Z7526 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4277,(R (R Z7832 u52 52) u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,(R Z5043 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),Z6716,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z516 u15 15),(R Z4659 u117 117),(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1326,(R Z5288 u117 117),Z1326,Z1326⟩,⟨(R u108 Z2274 108),Z5802,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4831,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1558,(R Z5393 u117 117),Z1558,Z1558⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7252 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z901 84),Z4944,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1761 u102 102),(R Z5495 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2834 63),Z6372,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3860,(R Z7645 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42798 ok42798)
