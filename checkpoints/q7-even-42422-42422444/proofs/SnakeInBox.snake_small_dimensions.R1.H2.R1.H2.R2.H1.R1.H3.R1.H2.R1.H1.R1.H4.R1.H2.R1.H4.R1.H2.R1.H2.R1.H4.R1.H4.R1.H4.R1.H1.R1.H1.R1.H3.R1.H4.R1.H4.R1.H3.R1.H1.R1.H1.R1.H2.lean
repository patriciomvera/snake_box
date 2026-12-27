import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s32251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 900818886352863260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 1117002666804510792) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 936836690403262496) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 900799099506311300) (lf 136347495137291) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 1053968763756265500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 7305586267904576503816) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1071971067906293840) (lf 16712130743) (lf 16712130743))) (node (node (lf 7674638256168252833928) (lf 1026926277217255488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 8043645206227906461748) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 8191020978444014092300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326223)) (node (node (lf 18143888187405) (lf 1116987273641295896) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107355) (lf 8043645209526441345082) (lf 12685107355) (lf 12685107355)) (node (lf 129757741858980) (lf 828753600967917590) (lf 129757741858980) (lf 129757741858980)) (lf 3473729))) (node (node (node (lf 1335429) (lf 9059926040) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1035927976698888220) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8634112172065223917654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11610988677) (lf 864790093561856052) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511117) (lf 8486340038001930223660) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 8191075019440519381000) (lf 62127843434569) (lf 62127843434569)) (lf 17181802684)) (node (node (lf 1220629) (lf 117656804655190) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1035926877187604532) (lf 12550824083) (lf 12550824083)) (node (lf 122060489179290) (lf 720652913172807692) (lf 122060489179290) (lf 122060489179290)) (lf 3244315)) (node (node (lf 1302683) (lf 1026926274868150296) (lf 1302683) (lf 1302683)) (node (lf 1581243) (lf 1026922976333529146) (lf 1581243) (lf 1581243)) (node (lf 135805189808295) (lf 909809595080851478) (lf 135805189808295) (lf 135805189808295)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 131950455947288) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 1053947873035026460) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 1053967664244621408) (lf 13490512009) (lf 13490512009)) (node (lf 141303419363505) (lf 909820590197129258) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1433745) (lf 864791193073483830) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8412679162496524402732) (lf 11879702695) (lf 11879702695)) (node (lf 12470404365078690807826) (lf 999900281473581064) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 17249018049)) (node (node (lf 84023517546408279848181766) (lf 128651921014880) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 828761849185206420) (lf 8043645207327418089526) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038159) (lf 5903633724897170210836) (lf 14967038159) (lf 14967038159)) (lf 3195179)) (node (node (lf 53330676293649) (lf 119853210615832) (lf 53330676293649) (lf 53330676293649)) (node (lf 21475368992) (lf 8855337980866691924032) (lf 21475368992) (lf 21475368992)) (node (lf 66528037642313) (lf 7674737332057157451802) (lf 66528037642313) (lf 66528037642313)) (lf 3490145))) (node (node (node (lf 188423) (lf 119852807454731) (lf 188423) (lf 188423)) (node (lf 32438747488291) (lf 1117010363385823260) (lf 32438747488291) (lf 32438747488291)) (node (lf 8634058124478159274122) (lf 5682227753418909384712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 936857579513495620) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 900822189115768890) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333678096) (lf 8634112148975479734316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 8191291192222633558024) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 50031738724379) (lf 102258473926680) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 81370840334356) (lf 15772475619) (lf 15772475619)) (lf 3473717)) (node (node (lf 3422871587) (lf 1117024657037197336) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 8855464081656258527296) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458493610) (lf 7674611234566125731872) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539307)))) (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 1026919677798285340) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503521126143666798638) (lf 765702103586127908) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 352267) (lf 900814488306286603) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1117021358502264860) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 5903651732698609958920) (lf 14027448523) (lf 14027448523)) (lf 16577781975)) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 8043681235024925491252) (lf 3959857203) (lf 3959857203)) (node (lf 2040009) (lf 675616916899020812) (lf 2040009) (lf 2040009)) (lf 3277077)) (node (node (lf 1302559) (lf 100062001020952) (lf 1302559) (lf 1302559)) (node (lf 12550758555) (lf 7896107285733515526202) (lf 12550758555) (lf 12550758555)) (node (lf 61029942616103) (lf 828755799991205910) (lf 61029942616103) (lf 61029942616103)) (lf 3195205))) (node (node (node (lf 1597575) (lf 100064618266648) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 900822184887795740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1035947767908532314) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911023) (lf 1071957877524906022) (lf 16040911023) (lf 16040911023))) (node (node (lf 385041) (lf 963869282075574283) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 864785692898099244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461298454544) (lf 738665112659066888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248936159)) (node (node (lf 10182728842672787832836) (lf 1080981567373705302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 169328347856932) (lf 8486529193584326639668) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 828755799320117260) (lf 745501) (lf 745501)) (lf 3178785)) (node (node (lf 1826975) (lf 1116998268757737496) (lf 1826975) (lf 1826975)) (node (lf 1581231) (lf 8486529196882861523002) (lf 1581231) (lf 1581231)) (node (lf 1108012517094375590) (lf 7305631313796454940698) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 94560953008139) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 981894675969933340) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 1080990361923141728) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011731837136) (lf 96764003123248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1695883) (lf 100064618610742) (lf 1695883) (lf 1695883)) (node (lf 1433771) (lf 8486484153190006341676) (lf 1433771) (lf 1433771)) (node (lf 1728659) (lf 909801896486141960) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 963857191810515078) (lf 131948912312331) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1396180759362289702) (lf 900819987475267638) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332689952801) (lf 7305604288900155785236) (lf 53332689952801) (lf 53332689952801)) (lf 3391789)) (node (node (lf 87046201075363972919787536) (lf 125351037239320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953526449) (lf 8486466149786613104704) (lf 12953526449) (lf 12953526449)) (node (lf 1925227) (lf 738678304382681120) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 1237127) (lf 9328918556) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1053962166686400540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15839396042) (lf 6493884492663606050824) (lf 15839396042) (lf 15839396042)) (node (lf 1728691) (lf 936859778536783940) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 102263641866298) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 7896026217641687826484) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 5534689831825006821388) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293449)) (node (node (lf 120409073901723) (lf 119852807454744) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 1026920777310273590) (lf 16711622839) (lf 16711622839)) (node (lf 15772442787) (lf 7453178242589612261398) (lf 15772442787) (lf 15772442787)) (lf 3408183)) (node (node (lf 12013838499) (lf 864785690750451740) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150620994035402981440) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 7674638256163890004000) (lf 15906726117) (lf 15906726117)) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 1116991671687872540) (lf 11611185285) (lf 11611185285)) (node (lf 113812943986883) (lf 981902372954128470) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175194347) (lf 7674737337554715590692) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400971) (lf 94564442800139) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 8486313016404165951532) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13893198023) (lf 7453178234893030866952) (lf 13893198023) (lf 13893198023)) (lf 206716307161192)) (node (node (lf 12013707411) (lf 981894679258415176) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 963869282746941492) (lf 12282405043) (lf 12282405043)) (node (lf 6107586587) (lf 7305604284502109274124) (lf 6107586587) (lf 6107586587)) (lf 3277079)) (node (node (lf 2080595991) (lf 102261024309272) (lf 2080595991) (lf 2080595991)) (node (lf 12685107381) (lf 8633977048683239768122) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 891813891356016662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439))) (node (node (node (lf 1335443) (lf 109960223064088) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1080966172666970140) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 8486529214475047567450) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913457) (lf 891803992664358950) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 385031) (lf 1026919680147488820) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 7674593206973476683784) (lf 16174948553) (lf 16174948553)) (lf 2023663)) (node (node (lf 1237015) (lf 1026940571136852058) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9150620987438333214772) (lf 101716973740181) (lf 101716973740181)) (node (lf 105784551419033653416149022) (lf 792710507210866700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309861)) (node (node (lf 53328528793625) (lf 1035937872303685656) (lf 53328528793625) (lf 53328528793625)) (node (lf 1532087) (lf 8855473085556978401338) (lf 1532087) (lf 1532087)) (node (lf 66527500755045) (lf 6272640667264605274138) (lf 66527500755045) (lf 66527500755045)) (lf 3342675))) (node (node (node (lf 10000343173) (lf 100064886702108) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 1053952271081603100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198019) (lf 1117024657037197408) (lf 13893198019) (lf 13893198019)) (node (lf 1153054011731607728) (lf 108863999754308) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1695903) (lf 1026920779927552054) (lf 1695903) (lf 1695903)) (node (lf 1958063) (lf 1026915279752134700) (lf 1958063) (lf 1958063)) (node (lf 14698569923) (lf 1071931485487398920) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 18143619768341) (lf 136348770959456) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639143) (lf 9150485880549023481910) (lf 12416639143) (lf 12416639143)) (node (lf 6913040483) (lf 7674566191972782178324) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 105563922088080) (lf 136347495694360) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171377) (lf 9150566950839874437184) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630361895557480490) (lf 828753601639006240) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408231))) (node (node (node (lf 9739988966106397196292) (lf 126452897726492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204227498147) (lf 126450683084828) (lf 129204227498147) (lf 129204227498147)) (node (lf 15839395980) (lf 828743704423596040) (lf 15839395980) (lf 15839395980)) (node (lf 8121147479) (lf 122052770775108) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1080966174210916410) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 8855256909476329340980) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 6124985642184786214924) (lf 16577716439) (lf 16577716439)) (lf 3244301)) (node (node (lf 981886983952621706) (lf 128649974218776) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711688377) (lf 1116992771199860790) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 828750302432985110) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 15235080355) (lf 94564442800156) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 8412679177889687191624) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 999900283084193824) (lf 1974509) (lf 1974509)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 963870381587218460) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 1035945568885276758) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192058031) (lf 828755801064947750) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 1080958476085461003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 9150404810258172526636) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 828750301493461000) (lf 16040714439) (lf 16040714439)) (lf 140754200477880)) (node (node (lf 14161207443) (lf 1026930672914726923) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 8412697181293080428596) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 828750301761896460) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 10805829783) (lf 900825483422728216) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 8412697184591615311930) (lf 12685058221) (lf 12685058221)) (node (lf 127008828350631) (lf 891795194289618966) (lf 127008828350631) (lf 127008828350631)) (lf 3293511))) (node (node (node (lf 1089541) (lf 6442647563) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 981890277923356700) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 8855473103149164445786) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138928) (lf 792726999885283370) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81605370723245044590002182) (lf 1080962874132037643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 8486403088396713525292) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360086160) (lf 792708305771692040) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2105593)) (node (node (lf 47832447000599) (lf 125351037239307) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 837769592691966006) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099727) (lf 76972793823244) (lf 122610245099727) (lf 122610245099727)) (lf 3260711)) (node (node (lf 53330676293661) (lf 117654187327512) (lf 53330676293661) (lf 53330676293661)) (node (lf 1499295) (lf 8043681241621995257920) (lf 1499295) (lf 1499295)) (node (lf 66527500755017) (lf 7453250302382673575962) (lf 66527500755017) (lf 66527500755017)) (lf 3277151))) (node (node (node (lf 11074183301) (lf 109960223064092) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275464) (lf 117654187327516) (lf 101166882275464) (lf 101166882275464)) (node (lf 15772246211) (lf 9150639028225121796196) (lf 15772246211) (lf 15772246211)) (node (lf 811059) (lf 114361558171728) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1080963973643681803) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1116987273641721900) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 891787499989942280) (lf 1761367) (lf 1761367)) (lf 3482023)) (node (node (lf 1261025489527685140) (lf 1053968765970890854) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282388647) (lf 8486466144289054965814) (lf 12282388647) (lf 12282388647)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 3326257)) (node (node (lf 2617548835) (lf 1053968763756265496) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695649) (lf 1080969471202164800) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411765419) (lf 8191102054232423186464) (lf 131407411765419) (lf 131407411765419)) (lf 3359083))) (node (node (node (lf 9740205143287027277830) (lf 131950455947292) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 1035953265466703900) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 999907975907491910) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 963875882433953856) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 837768493180338228) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650839) (lf 666609715228344332) (lf 16577650839) (lf 16577650839)) (lf 3211535)) (node (node (lf 18143888236557) (lf 981879282806915096) (lf 18143888236557) (lf 18143888236557)) (node (lf 172627285393434) (lf 8855473083357955145782) (lf 172627285393434) (lf 172627285393434)) (node (lf 130307497681061) (lf 720658410730946582) (lf 130307497681061) (lf 130307497681061)) (lf 3350935)) (node (node (lf 1351717) (lf 1116987273641295900) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1026930672914923592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941677) (lf 87967910101024) (lf 1941677) (lf 1941677)) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 963869282075574300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 8486529204579442917448) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833839) (lf 828753601907441700) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1138699) (lf 810742494416699403) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1080990361923141660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 7674521149379438624776) (lf 6375989319) (lf 6375989319)) (lf 2023655)) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 864790090944610356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761481) (lf 666609717644263436) (lf 1761481) (lf 1761481)) (lf 3178773)) (node (node (lf 2214830101) (lf 864790088797028376) (lf 2214830101) (lf 2214830101)) (node (lf 103916399583387) (lf 864793389479493690) (lf 103916399583387) (lf 103916399583387)) (node (lf 15839568036) (lf 747680006079299606) (lf 15839568036) (lf 15839568036)) (lf 3522881))) (node (node (node (lf 1597573) (lf 1879244811) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 1053942375476805660) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 9150621006130030886998) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040943823) (lf 936849888703545382) (lf 16040943823) (lf 16040943823))) (node (node (lf 774698310208405636) (lf 900818890580885556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 720650714149552136) (lf 62128917192777) (lf 62128917192777)) (lf 17249001711)) (node (node (lf 29138736029715) (lf 1026938371845161046) (lf 29138736029715) (lf 29138736029715)) (node (lf 6863008549520194945170) (lf 1053941275965521972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410617757850) (lf 7305649320498383061004) (lf 120410617757850) (lf 120410617757850)) (lf 3277083)) (node (node (lf 14966579355) (lf 1035933474257109016) (lf 14966579355) (lf 14966579355)) (node (lf 12953510063) (lf 1035930175722487866) (lf 12953510063) (lf 12953510063)) (node (lf 1108016365720846534) (lf 936831192845123606) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 131950724382744) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 1080969471201902620) (lf 12416589991) (lf 12416589991)) (node (lf 14027399305) (lf 1080989262411497568) (lf 14027399305) (lf 14027399305)) (node (lf 132507191877809) (lf 936849889374634032) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 9150548925446248644652) (lf 1450159) (lf 1450159)) (node (lf 1761491) (lf 101164197412872) (lf 1761491) (lf 1761491)) (lf 17248952513)) (node (node (lf 84023517546408279781031942) (lf 128649974775819) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846776247694688404) (lf 864791190456238134) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967038111) (lf 828744804740546580) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 87045020344130017658339344) (lf 1026940568519524376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926222913568) (lf 9150485886046581620800) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282196226605860044900) (lf 936833391868379162) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3514795))) (node (node (node (lf 319495) (lf 119856096296988) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 119853210615836) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906513099) (lf 5903588682303826657288) (lf 15906513099) (lf 15906513099)) (node (lf 2023603) (lf 999907975236206660) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 963872583899070522) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 8855473077860397006892) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 65426780905495) (lf 936823496263729160) (lf 65426780905495) (lf 65426780905495)) (lf 3211529)) (node (node (lf 85231410240267290920763402) (lf 105557411463192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288719541) (lf 8634058111277509328950) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 891794097059708948) (lf 15504007363) (lf 15504007363)) (lf 3506485)) (node (node (lf 6644097059) (lf 810742494416699420) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 9150611986836148224064) (lf 5570601027) (lf 5570601027)) (node (lf 1062978719843958954) (lf 765699904562872352) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3162479)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 1035926877187244060) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 9150620998433449492552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143398363182) (lf 7305703376888051138596) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 614411) (lf 963864884028997643) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1117024657037197340) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 6272586614173472079880) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 5570256915) (lf 963880277192015879) (lf 5570256915) (lf 5570256915)) (node (lf 3557187603) (lf 900818887963639860) (lf 3557187603) (lf 3557187603)) (node (lf 16644751560) (lf 6125012663782550487052) (lf 16644751560) (lf 16644751560)) (lf 3162391)) (node (node (lf 2214846491) (lf 1026920777309929496) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 8043681238323460374586) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 765694407004733462) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 1204363) (lf 100059182202891) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 981886979388424220) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 1053962166686449754) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 891803990382641190) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647185) (lf 981883684142137396) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 8412580083304722071596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 828753600028393480) (lf 14027448521) (lf 14027448521)) (lf 2105583)) (node (node (lf 12147925139) (lf 1117010364392734806) (lf 12147925139) (lf 12147925139)) (node (lf 169328347856916) (lf 8855464075059188760628) (lf 169328347856916) (lf 169328347856916)) (node (lf 794653) (lf 7305676342096147333132) (lf 794653) (lf 794653)) (lf 3244321)) (node (node (lf 1318945) (lf 981894675969933336) (lf 1318945) (lf 1318945)) (node (lf 1581215) (lf 8855464078357723643962) (lf 1581215) (lf 1581215)) (node (lf 1108016365720617126) (lf 7453205266386399789082) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 98959536390155) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 109957605818396) (lf 11879620745) (lf 11879620745)) (node (lf 12175328513094792527882) (lf 1117019159478976608) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837104) (lf 7674737344151785357360) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302663) (lf 100062001020939) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 936823494653018120) (lf 14698602707) (lf 14698602707)) (lf 3227907)) (node (node (lf 963870385950048390) (lf 131950724382816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1396180759362289686) (lf 8412616117599299239990) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510223393) (lf 7674539170375017906196) (lf 6510223393) (lf 6510223393)) (lf 3440941)) (node (node (lf 105563922088080) (lf 126450683084824) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953526433) (lf 8634040102376557953088) (lf 12953526433) (lf 12953526433)) (node (lf 61030076604459) (lf 7305649331493499338784) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 1368199) (lf 125353386082332) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1080983764853276700) (lf 102816082665643) (lf 102816082665643)) (node (lf 13960298636) (lf 7305541231908302716936) (lf 13960298636) (lf 13960298636)) (node (lf 135255098540210) (lf 111057654333508) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436219409) (lf 1026922978682372154) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8043600170231632674868) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 5682263784414951669772) (lf 14430134471) (lf 14430134471)) (lf 3326217)) (node (node (lf 120409073868947) (lf 6442680344) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 1035927976699232310) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 6051252714582900473878) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424567)) (node (node (lf 15235063971) (lf 900814488306286620) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9150666030031676768320) (lf 14161600707) (lf 14161600707)) (node (lf 1941739) (lf 792721502327144480) (lf 1941739) (lf 1941739)) (lf 3342703)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 837769590141796380) (lf 15369347237) (lf 15369347237)) (node (lf 127007083520195) (lf 8412697199984778100822) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090831) (lf 891802893152731172) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1663115) (lf 1026915282100977708) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 7896026213243641315372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 7674539163777948139528) (lf 14966972619) (lf 14966972619)) (lf 206716307161192)) (node (node (lf 14161191059) (lf 109960223260744) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 6107521051) (lf 7453178237092054122508) (lf 6107521051) (lf 6107521051)) (lf 3293463)) (node (node (lf 6375596059) (lf 1026922976333217816) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 9150485882748046737466) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 999900282413105174) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 1597587) (lf 117656804573208) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1116994970222805020) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 8855464095949909688410) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856716849) (lf 936839988938145830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 385055) (lf 1026919677798285323) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 14027399313) (lf 747672311913824264) (lf 14027399313) (lf 14027399313)) (lf 2023647)) (node (node (lf 47830433718291) (lf 1035947770391609434) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995733) (lf 9150666023434607001652) (lf 103915996995733) (lf 103915996995733)) (node (lf 12913153249393756454942) (lf 936849886958714892) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162407)) (node (node (lf 18143888220177) (lf 1080973869248479256) (lf 18143888220177) (lf 18143888220177)) (node (lf 1532079) (lf 9150620990736868098106) (lf 1532079) (lf 1532079)) (node (lf 57731273498697) (lf 828753601236353050) (lf 57731273498697) (lf 57731273498697)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 102258473926667) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 1080973869248479260) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698537163) (lf 8855473108646722584676) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011597390000) (lf 12348883012) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1695919) (lf 1035927978913873974) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 1035922479141093420) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7453376393276635529224) (lf 14698569875) (lf 14698569875)) (lf 3326211)) (node (node (lf 13745439023113) (lf 1053967664244621323) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639127) (lf 8043744286519220420662) (lf 12416639127) (lf 12416639127)) (node (lf 7181475939) (lf 8191075026037589147668) (lf 7181475939) (lf 7181475939)) (lf 3211569)) (node (node (lf 105563922088080) (lf 1035953265466703896) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171361) (lf 1026926274868412480) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407546245323) (lf 747685503637438496) (lf 131407546245323) (lf 131407546245323)) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 126450682527755) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 128649974775836) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 7305577260705321746440) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 130849266532420) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1080966172666970123) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 9150404814656219037748) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 6272559594774731063308) (lf 14967038103) (lf 14967038103)) (lf 3260685)) (node (node (lf 981886983751221386) (lf 131948911755288) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116998273120780468) (lf 8486529194683838267446) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1603338648727339076) (lf 7305631311597431685142) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391803)) (node (node (lf 12013887651) (lf 1026915279751708700) (lf 12013887651) (lf 12013887651)) (node (lf 1017928978064261315) (lf 981894676372734024) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 16175177901) (lf 101165808025632) (lf 16175177901) (lf 16175177901)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 9060483083) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 981884780365135900) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 1080981565830070358) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 828759099599880230) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997286160605194) (lf 819754097288069172) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 720650711733633032) (lf 16040845519) (lf 16040845519)) (lf 2105581)) (node (node (lf 12013756563) (lf 1035937874518523976) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8486484157588052852788) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 720652910756888588) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 1319071) (lf 963875879145439256) (lf 1319071) (lf 1319071)) (node (lf 864795044787683500) (lf 8486484160886587736122) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 135805726941383) (lf 82470351962134) (lf 135805726941383) (lf 135805726941383)) (lf 3342663))) (node (node (node (lf 872488965) (lf 9328918552) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 105559559241756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 9150639022727563657306) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792259289136) (lf 101166479114282) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 7305703361494888349704) (lf 1728595) (lf 1728595)) (lf 2105585)) (node (node (lf 47832447049751) (lf 125353654517856) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 8412553067204515938358) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070935) (lf 7674737324360576057356) (lf 14967070935) (lf 14967070935)) (lf 3309863)) (node (node (lf 35736342700049) (lf 1026938369496236056) (lf 35736342700049) (lf 35736342700049)) (node (lf 864793395251757214) (lf 900825485033406528) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 66528037642341) (lf 7453277323980437848090) (lf 66528037642341) (lf 66528037642341)) (lf 3318163))) (node (node (node (lf 738671712145571973) (lf 109955994845195) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101166882259080) (lf 1026938369496236060) (lf 101166882259080) (lf 101166882259080)) (node (lf 15772377291) (lf 9150666049822886068324) (lf 15772377291) (lf 15772377291)) (node (lf 679987) (lf 1071971072872398928) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1080963975456096310) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446929) (lf 8486529189186280128556) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470535) (lf 8781541966586139164680) (lf 52232641470535) (lf 52232641470535)) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 94560953008152) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282388631) (lf 8855401025763917086774) (lf 12282388631) (lf 12282388631)) (node (lf 15772459235) (lf 747678908983590932) (lf 15772459235) (lf 15772459235)) (lf 3375413)) (node (node (lf 2885984291) (lf 1080990361923141656) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 1116998268757999680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129207851638955) (lf 747685506053357600) (lf 129207851638955) (lf 129207851638955)) (lf 3391851))) (node (node (node (lf 9731907717) (lf 131948911755275) (lf 9731907717) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 1053967664244621340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 6124994647185017716744) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 1071965570348154950) (lf 2040055) (lf 2040055))) (node (node (lf 11879587985) (lf 981890280943468608) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 8855274923874838855732) (lf 12953460881) (lf 12953460881)) (node (lf 122609976631495) (lf 7305577262904345001996) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 2214830107) (lf 94564442800152) (lf 2214830107) (lf 2214830107)) (node (lf 1414162721943142426) (lf 9150620988537844842550) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15839568098) (lf 8781370837496880168982) (lf 15839568098) (lf 15839568098)) (lf 3375425)) (node (node (lf 55528894275619) (lf 819754091852234780) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 1035937872303882312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 7674737335355692335136) (lf 1957999) (lf 1957999)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 981883680853491740) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687948871) (lf 8855464086054305038408) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143666995246) (lf 828755800930730020) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 106507) (lf 819749693805658123) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1117019159478976540) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (lf 2023639)) (node (node (lf 1543675923) (lf 1080969472745799744) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 8781316788803793485836) (lf 2040023) (lf 2040023)) (lf 3195157)) (node (node (lf 2214830093) (lf 98962489376792) (lf 2214830093) (lf 2214830093)) (node (lf 12550824107) (lf 8412580091001303466042) (lf 12550824107) (lf 12550824107)) (node (lf 1892455) (lf 7305658333195195957270) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 1204359) (lf 94567060045848) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 1080963973643681820) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 9150666042126304673878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 999900283486847014) (lf 16040943791) (lf 16040943791))) (node (node (lf 139275) (lf 900818886352863243) (lf 139275) (lf 139275)) (node (lf 6936768500368374268044) (lf 7379562415175108132908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396644407632502259728) (lf 6272631650169745866760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17249001695)) (node (node (lf 29139004497941) (lf 1026938369496236043) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1080962874132398132) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 738667311682322444) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326235)) (node (node (lf 1302679) (lf 1053947873035026456) (lf 1302679) (lf 1302679)) (node (lf 12953510047) (lf 1080966172667281466) (lf 12953510047) (lf 12953510047)) (node (lf 1108016365720846502) (lf 1071939182069088278) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 136348502523928) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 1116998268757737500) (lf 11879637129) (lf 11879637129)) (node (lf 114362699792520) (lf 1117018059967332448) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507057660081) (lf 101166881767472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302667) (lf 963870384875814966) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 981879283209945132) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 1071957875511640072) (lf 1794259) (lf 1794259)) (lf 3162371)) (node (node (lf 118209782145171) (lf 128652189450336) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163456660) (lf 8633941017687197483062) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1004422578034032798) (lf 8191029990041315360788) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260715)) (node (node (lf 87046200935750735069642768) (lf 1035947767908483096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 8043744292016778559552) (lf 175926222913568) (lf 175926222913568)) (node (lf 13282160193960349040712) (lf 1071941381092343834) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375461))) (node (node (node (lf 581639) (lf 9060483100) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1026940568519524380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027415693) (lf 6051162634893771505672) (lf 14027415693) (lf 14027415693)) (node (lf 1859795) (lf 108858631045188) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 963872580610506763) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 9150638997438796218412) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672326) (lf 999873891047030792) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227913)) (node (node (lf 85232590831888008332066826) (lf 109955994845208) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639157) (lf 8855419040162426601526) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 1071938082557460500) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 11208532131) (lf 819749693805658140) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8634112159970596012096) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 792721499911225376) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3244399)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1053941275965161500) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 9150639012831959007304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 792723701350400036) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 981879282806915083) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8043591158634331406380) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 693629113969360904) (lf 14966989007) (lf 14966989007)) (lf 16577650871)) (node (node (lf 10134659219) (lf 963880280480464968) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8486403092794760036404) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 2214846487) (lf 1116992771199516696) (lf 2214846487) (lf 2214846487)) (node (lf 846779546229620890) (lf 900822186498523194) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 56631493189671) (lf 792716004769005590) (lf 56631493189671) (lf 56631493189671)) (lf 3293509))) (node (node (node (lf 1335435) (lf 102263641554968) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 102261024309276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1080983764853325914) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 91266444984358) (lf 1974385) (lf 1974385))) (node (node (lf 253963) (lf 98965106982964) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 8486367059599694495788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948559) (lf 747672309497905160) (lf 16174948559) (lf 16174948559)) (lf 2105567)) (node (node (lf 12147925125) (lf 119856096346202) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 9150611980239078457396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 765688909446594572) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 18144022470681) (lf 109957605818392) (lf 18144022470681) (lf 18144022470681)) (node (lf 12550856879) (lf 9150611983537613340730) (lf 12550856879) (lf 12550856879)) (node (lf 9076870067985174806694) (lf 7674566195271317061658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293521))) (node (node (node (lf 4630814725) (lf 100064618266652) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 1026930672914726940) (lf 12416491657) (lf 12416491657)) (node (lf 12175328519692063694858) (lf 1080992560946430048) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1085498367919390896) (lf 891809490222497840) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695879) (lf 100064887046198) (lf 1695879) (lf 1695879)) (node (lf 1433767) (lf 8855419034664868462636) (lf 1433767) (lf 1433767)) (node (lf 14430134467) (lf 999873890375729160) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 963870386419851398) (lf 136348502524000) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437512780695877238806) (lf 8486403093894271664182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457250336) (lf 828750302298767380) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457325)) (node (node (lf 10805821584) (lf 128649974775832) (lf 10805821584) (lf 10805821584)) (node (lf 17248559289) (lf 981890278326222912) (lf 17248559289) (lf 17248559289)) (node (lf 1630363545429098570) (lf 7674584212968361459744) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539301))) (node (node (node (lf 1630343) (lf 125351036682251) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1117012562409111580) (lf 129204361732267) (lf 129204361732267)) (node (lf 129756332376204) (lf 5682263782215928414216) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023543) (lf 999913472794427460) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 819754094670823476) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 5903624713299868942348) (lf 14430134423) (lf 14430134423)) (lf 3178765)) (node (node (lf 837756402512576650) (lf 125351036682264) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136902151184565) (lf 1053942375477149750) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 6125039690877872898070) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 11476983971) (lf 963864884028997660) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8043744296414825070664) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 101165807730720) (lf 15906726061) (lf 15906726061)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 9059893259) (lf 548883) (lf 548883)) (node (lf 12148056197) (lf 864791188308672540) (lf 12148056197) (lf 12148056197)) (node (lf 127007486189767) (lf 8855419057754612645974) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192090799) (lf 936838889426518052) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 1026915279751708683) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8043600165833586163756) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 693629116385280008) (lf 16040714443) (lf 16040714443)) (lf 25233924214)) (node (node (lf 10403111059) (lf 109960491696200) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 7674539165976971395084) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 6375596055) (lf 1035930175722176536) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 963872581281824826) (lf 12953559221) (lf 12953559221)) (node (lf 131407143526599) (lf 101165136936982) (lf 131407143526599) (lf 131407143526599)) (lf 3227975))) (node (node (node (lf 1597603) (lf 119855827861528) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 900825483422728220) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 9150612001129799385178) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454063665) (lf 828759099868315690) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647199) (lf 1035926879402246196) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 8043681230626878980140) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 6494019600652427411464) (lf 16174948497) (lf 16174948497)) (lf 1958111)) (node (node (lf 30238650343447) (lf 1117012563684425818) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 7379535399074901999670) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913153249393488019486) (lf 101164465848332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3211559)) (node (node (lf 35736342732825) (lf 1117002666804314136) (lf 35736342732825) (lf 35736342732825)) (node (lf 1532063) (lf 9150666026733141884986) (lf 1532063) (lf 1532063)) (node (lf 66528037642343) (lf 6494019610548032061466) (lf 66528037642343) (lf 66528037642343)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 105562176487452) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 1117002666804314140) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772278987) (lf 9150621013826612281444) (lf 15772278987) (lf 15772278987)) (node (lf 974947) (lf 108864000032838) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 1053942375476805643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 1053936877919010860) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728661) (lf 7674737322161552801800) (lf 1728661) (lf 1728661)) (lf 3350935)) (node (node (lf 18143619768329) (lf 1080989263955099748) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 963870382258569270) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 720657311219318804) (lf 6778806339) (lf 6778806339)) (lf 3244337)) (node (node (lf 12886220944) (lf 1080989262411497496) (lf 12886220944) (lf 12886220944)) (node (lf 106115288670369) (lf 1035933474257371200) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411962059) (lf 7305658338692754096160) (lf 131407411962059) (lf 131407411962059)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 126453166161948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 131948912312348) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 8191020976244990836744) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 909835983359918150) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 1116994971229945914) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 7379535397975390371892) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650887) (lf 6493920523659648335884) (lf 16577650887) (lf 16577650887)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 136347495137304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 8855464076158700388406) (lf 1531963) (lf 1531963)) (node (lf 1603338648727339044) (lf 7674566193072293806102) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440955)) (node (node (lf 15235113123) (lf 1053936877918584860) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 8486484168583169130568) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941733) (lf 891800691847757856) (lf 1941733) (lf 1941733)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 126452897726475) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 100062001020956) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 1117010363385905238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 101166210383910) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940485) (lf 819754091852234763) (lf 9731940485) (lf 9731940485)) (node (lf 130303739125925) (lf 8043618180232095678508) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 7305631303900850290696) (lf 1712209) (lf 1712209)) (lf 2105533)) (node (node (lf 14161240211) (lf 1080973870792310856) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855419039062914973748) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 7305631306099873546252) (lf 122060489244874) (lf 122060489244874)) (lf 3162395)) (node (node (lf 14966595743) (lf 981890277923356696) (lf 14966595743) (lf 14966595743)) (node (lf 12953542839) (lf 8855419042361449857082) (lf 12953542839) (lf 12953542839)) (node (lf 135805726941351) (lf 7674737329858134196246) (lf 135805726941351) (lf 135805726941351)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 125353386082328) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 1026926274868150300) (lf 11879637157) (lf 11879637157)) (node (lf 14027399367) (lf 9150666044325327929434) (lf 14027399367) (lf 14027399367)) (node (lf 132507192107217) (lf 7674737340853250474026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187975) (lf 837769595309211702) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 8043744281021662281772) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 101164197117960) (lf 6107619411) (lf 6107619411)) (lf 2105537)) (node (node (lf 84022336846697872777953286) (lf 126452897726560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 9150422830154240180278) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070927) (lf 891789699013197836) (lf 14967070927) (lf 14967070927)) (lf 3326247)) (node (node (lf 53328528744465) (lf 1035945568885194776) (lf 53328528744465) (lf 53328528744465)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 62129454227529) (lf 936833390257668122) (lf 62129454227529) (lf 62129454227529)) (lf 3342687))) (node (node (node (lf 1105927) (lf 117656804573212) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1035945568885194780) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 9150666050922397696102) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 130854232637544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 8855464070661142249516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 7674755336560062316552) (lf 47834326425623) (lf 47834326425623)) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 98959536390168) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282290327) (lf 9150548930943806783542) (lf 12282290327) (lf 12282290327)) (node (lf 15369789635) (lf 101165002719252) (lf 15369789635) (lf 15369789635)) (lf 3391797)) (node (node (lf 3422855203) (lf 1117019159478976536) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 8486529200181396406336) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690250) (lf 828755800662294560) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441003))) (node (node (node (lf 13490004101) (lf 131950724382748) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 1080989262411497500) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 828744803935240200) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 936859780147445834) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 105562176749632) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 9150422829054728552500) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068487) (lf 7453151215494289850380) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1026915279751708696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 9150666024534118629430) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 129757741858980) (lf 828752501456273430) (lf 129757741858980) (lf 129757741858980)) (lf 3408193)) (node (node (lf 55528894341157) (lf 837768490630152220) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259681832964) (lf 1053952271081799752) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129856929895) (lf 8191246169420499304480) (lf 62129856929895) (lf 62129856929895)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 98962489376796) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 7305676355290286866468) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 221195) (lf 837764092583575563) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1080992560946429980) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 675614717875765256) (lf 7449862223) (lf 7449862223)) (lf 2023607)) (node (node (lf 1812111379) (lf 1080969473014235200) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8855301945472603127860) (lf 3691421747) (lf 3691421747)) (node (lf 16711868617) (lf 828744804203675660) (lf 16711868617) (lf 16711868617)) (lf 3227925)) (node (node (lf 10477894764999764770828) (lf 864791188308672536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550824091) (lf 8633941019886220738618) (lf 12550824091) (lf 12550824091)) (node (lf 61029942616135) (lf 747680008495218710) (lf 61029942616135) (lf 61029942616135)) (lf 3178821))) (node (node (node (lf 1335431) (lf 98965106622488) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1116992771199516700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 1026940568519573594) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 101166210678822) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 963869285364187188) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 8043645201829859950636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226540187664) (lf 6493992579054663139336) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2105591)) (node (node (lf 29138736029701) (lf 1035945571099918422) (lf 29138736029701) (lf 29138736029701)) (node (lf 29140480991253) (lf 1116991671688233012) (lf 29140480991253) (lf 29140480991253)) (node (lf 794715) (lf 828753600296828940) (lf 794715) (lf 794715)) (lf 3440925)) (node (node (lf 14966579351) (lf 1080969471201902616) (lf 14966579351) (lf 14966579351)) (node (lf 1581239) (lf 1116994970223116346) (lf 1581239) (lf 1581239)) (node (lf 1071983720075411622) (lf 6272613645666841002010) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 94560953008135) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 963880277192015900) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1053968763756265568) (lf 1663051) (lf 1663051)) (node (lf 141303419117745) (lf 1071957878195994672) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1433739) (lf 981884783385329718) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 891787497708224520) (lf 1728707) (lf 1728707)) (lf 3187075)) (node (node (lf 819742003734659206) (lf 131950455947360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 675621314945531924) (lf 6510338081) (lf 6510338081)) (lf 3375405)) (node (node (lf 87046201075363972919820304) (lf 1080983764853276696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953559225) (lf 963875879816708160) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757368004680) (lf 828752502127362080) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391845))) (node (node (node (lf 1122439) (lf 6442680331) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1035947767908483100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463885) (lf 6272523563778688778248) (lf 15906463885) (lf 15906463885)) (node (lf 1859763) (lf 1071965570347876420) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 981886979388424203) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 1071931485487693832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260681)) (node (node (lf 85232590957989897410068490) (lf 117653515763736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526455) (lf 9150566945342316298294) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 6272586621870053474326) (lf 15772442819) (lf 15772442819)) (lf 3359031)) (node (node (lf 11476967587) (lf 837764092583575580) (lf 11476967587) (lf 11476967587)) (node (lf 6644359235) (lf 8855473088855513284672) (lf 6644359235) (lf 6644359235)) (node (lf 16175177963) (lf 7305703374689027883040) (lf 16175177963) (lf 16175177963)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 12148121765) (lf 1080962874132037660) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 9150666034429723279432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090855) (lf 101166076461092) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1269899) (lf 94564442800135) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 810742497369554988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 7305604282303086018568) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 10403094675) (lf 981894678989979720) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 8855337974269622157364) (lf 3691405331) (lf 3691405331)) (node (lf 6107586635) (lf 828747003226963980) (lf 6107586635) (lf 6107586635)) (lf 3227927)) (node (node (lf 6375612447) (lf 900822184887795736) (lf 6375612447) (lf 6375612447)) (node (lf 12953559227) (lf 8412616119798322495546) (lf 12953559227) (lf 12953559227)) (node (lf 61029808136231) (lf 101165136642070) (lf 61029808136231) (lf 61029808136231)) (lf 3342661))) (node (node (node (lf 1597579) (lf 105562176487448) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1026922976333217820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1117012562409160794) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913489) (lf 7674737338654227218470) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 385035) (lf 98965375418420) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8633941012189639344172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595529) (lf 7305658325498614562824) (lf 132505178595529) (lf 132505178595529)) (lf 16577847519)) (node (node (lf 98966046916740) (lf 1026940568519524363) (lf 98966046916740) (lf 98966046916740)) (node (lf 169328347742228) (lf 8855473082258443518004) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 7305703363693911605260) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)) (node (node (lf 35736342749209) (lf 1026930672914726936) (lf 35736342749209) (lf 35736342749209)) (node (lf 12550856863) (lf 8634112156672061128762) (lf 12550856863) (lf 12550856863)) (node (lf 62129454243941) (lf 738675008263716890) (lf 62129454243941) (lf 62129454243941)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 100059182235659) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 1035937872303685660) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1117021358502264928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464107209818288) (lf 1071953475720249392) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433759) (lf 1026920777309929483) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 74773770567688) (lf 14430134419) (lf 14430134419)) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 136347495694347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639155) (lf 8855337975369133785142) (lf 12416639155) (lf 12416639155)) (node (lf 1859683) (lf 7305631310497920057364) (lf 1859683) (lf 1859683)) (lf 3522861)) (node (node (lf 12886220958) (lf 131948912312344) (lf 12886220958) (lf 12886220958)) (node (lf 12953460897) (lf 8412697187890150195264) (lf 12953460897) (lf 12953460897)) (node (lf 1630363545429098538) (lf 738678306798600224) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359079))) (node (node (node (lf 1122313) (lf 125353654517788) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 125351037239324) (lf 102815948431523) (lf 102815948431523)) (node (lf 15839346828) (lf 5903624711100845686792) (lf 15839346828) (lf 15839346828)) (node (lf 8121147495) (lf 114356189265988) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 1053944574500093963) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 8486322028001467220020) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 6051198665889813790732) (lf 14967038151) (lf 14967038151)) (lf 3195149)) (node (node (lf 981871590588432522) (lf 126450682527768) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1080963973644025910) (lf 16711622837) (lf 16711622837)) (node (lf 55531981545509) (lf 6493974572352735019030) (lf 55531981545509) (lf 55531981545509)) (lf 3522871)) (node (node (lf 12013854883) (lf 981879282806915100) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 963880277863219272) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 891813892027105312) (lf 16175177957) (lf 16175177957)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 548899) (lf 548899)) (node (lf 15369412773) (lf 900819985864507420) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 1026938369496318038) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194343) (lf 1071946878650482724) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 1053936877918584843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 819749696624312364) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (lf 25233924200)) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 981883681256456244) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955)) (lf 3408153)) (node (node (lf 10805829787) (lf 1116994970222805016) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 981886979791339578) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 1071957876451164182) (lf 131407143526567) (lf 131407143526567)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 9060483096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 963875879145439260) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 8634112174264247173210) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792662138960) (lf 7305703380186586021930) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647215) (lf 1080962875676033076) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 900814489917128748) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 7305676339897124077576) (lf 132505178546321) (lf 132505178546321)) (lf 140753999085790)) (node (node (lf 47830836387863) (lf 125353386082400) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 8043618185729653817398) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913148743045081579550) (lf 891789696731480076) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3227943)) (node (node (lf 53328528777241) (lf 981902372551442456) (lf 53328528777241) (lf 53328528777241)) (node (lf 1499311) (lf 7896107289032050409536) (lf 1499311) (lf 1499311)) (node (lf 62129454243913) (lf 828755800259641370) (lf 62129454243913) (lf 62129454243913)) (lf 3162463))) (node (node (node (lf 11074117765) (lf 105557411463179) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 981902372551442460) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698504387) (lf 8855491123045232099428) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 1071965575314260038) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1080963975187660854) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 1080958476085887020) (lf 62126769446959) (lf 62126769446959)) (node (lf 1720468) (lf 8191246156226359771144) (lf 1720468) (lf 1720468)) (lf 3449251)) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 8412679167994082541622) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 738671709728833556) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 1335331) (lf 1117018059967332376) (lf 1335331) (lf 1335331)) (node (lf 141300197695665) (lf 1053947873035288640) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407411962027) (lf 7674593220167616217120) (lf 131407411962027) (lf 131407411962027)) (lf 3342697))) (node (node (node (lf 9740205143286557491204) (lf 128649974218763) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167055019) (lf 136347495694364) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465223) (lf 666607518621007880) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 936857581124190278) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 900825487650652224) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 8043618184630142189620) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 828743704692031500) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 18143888236565) (lf 864785690750451736) (lf 18143888236565) (lf 18143888236565)) (node (lf 172627285393450) (lf 9150611981338590085174) (lf 172627285393450) (lf 172627285393450)) (node (lf 13134550210374361710628) (lf 8191075027137100775446) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473723)) (node (node (lf 8338730055520019054755) (lf 1080958476085461020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459205866317692932) (lf 9150566955237920948296) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906676909) (lf 999887084515262496) (lf 15906676909) (lf 15906676909)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 136348502523915) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1026920777309929500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9150611998930776129622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943847) (lf 891813892429758502) (lf 16040943847) (lf 16040943847))) (node (node (lf 11611021453) (lf 837768490630152203) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 837764095133827116) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 7674566185375712411656) (lf 53331750412361) (lf 53331750412361)) (lf 1941693)) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1026919677798645812) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244826) (lf 7674566187574735667212) (lf 122060489244826) (lf 122060489244826)) (lf 3195163)) (node (node (lf 10671579287) (lf 105559559241752) (lf 10671579287) (lf 10671579287)) (node (lf 12953542815) (lf 9150566947541339553850) (lf 12953542815) (lf 12953542815)) (node (lf 131407143297191) (lf 891795196571336726) (lf 131407143297191) (lf 131407143297191)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 126452897726488) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 1035933474257109020) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614601) (lf 1035953265466703968) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363537) (lf 891806191687614506) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 963864884700430380) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 891813890416492552) (lf 5839151123) (lf 5839151123)) (lf 17249018097)) (node (node (lf 84023517438318590189256710) (lf 126450683084811) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571348) (lf 7379562420672666271798) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967070879) (lf 909804097522712588) (lf 14967070879) (lf 14967070879)) (lf 3162411)) (node (node (lf 53330676293657) (lf 1117010363385823256) (lf 53330676293657) (lf 53330676293657)) (node (lf 21475369008) (lf 8486403099391829803072) (lf 21475369008) (lf 21475369008)) (node (lf 66527500738633) (lf 84669375217690) (lf 66527500738633) (lf 66527500738633)) (lf 3440993))) (node (node (node (lf 73735) (lf 117653515763723) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1080981565829988380) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 5460866824533992112136) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 909835981346619460) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 864793392096739386) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 9150611975841031946284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65427317907527) (lf 909801898499457032) (lf 65427317907527) (lf 65427317907527)) (lf 3383707)) (node (node (lf 1269787) (lf 100059182235672) (lf 1269787) (lf 1269787)) (node (lf 16577388711) (lf 981884780768084022) (lf 16577388711) (lf 16577388711)) (node (lf 15369789603) (lf 891794094777991188) (lf 15369789603) (lf 15369789603)) (lf 3424565)) (node (node (lf 2886000675) (lf 1117021358502264856) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 8634103152771341254720) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690218) (lf 765699902146953248) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457387))) (node (node (node (lf 13490069641) (lf 136348502523932) (lf 13490069641) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 1117018059967332380) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 675614715459846152) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 999913473465630800) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 105559559241739) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 7379562419573154644020) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 7674512144379207122956) (lf 122609976533143) (lf 122609976533143)) (lf 3293455)) (node (node (lf 1946378261) (lf 1080958476085461016) (lf 1946378261) (lf 1946378261)) (node (lf 12685107371) (lf 7379562422871689527354) (lf 12685107371) (lf 12685107371)) (node (lf 15369781412) (lf 738672809240461334) (lf 15369781412) (lf 15369781412)) (lf 3440961)) (node (node (lf 55528894275589) (lf 864790088797028380) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 1080973869248675912) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 891800694129475616) (lf 62129856897071) (lf 62129856897071)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p32251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a40a44e8f811e3a3a0b7c08f02dd05b6047816c82e7023c0b9442180da1082211c06d08451076036841c9d6f0fa475b4e8580d63a127f2c2d11ee53f8e2fa86a08387070c0384f2d80d23cb27f0c087020e05dc0b14fdf8ace00da382c6e3101e1c140944fdd85261d843a6c7f30e993d760718f5c9fb701a40cc81469fb30e642fc82a69faf17e423447459dc2087a212c06d08491c8e3a287228f471de43d14fd5896211a238ec80d0e393f4e082815102793a760cc80d48dfb024474e422980c608a205cc6fd01713f4607f8fcf891603527e6c0ff1f97123406a4fc985d60352384c7e70e113e762188fb08def02e47ce86f69f8f1e443704fc58fea1e143c183c49f871c7c3c94f438b221fe43e846f987ca02e47a186f89f830234049846c9f3f0f947cf4f419e8202e278fc2b91e3d3efe07f8fbc8f3f203c3cf4fbd81220afc06a4fbb80be02e437b880d0dc201d40038f2285f30be406a4fb981f607327a1c80f0f3e11223cac0b91e8604fa37dc0b90dee1bec40687fd0dc21e540398009080d118604984609f6f1e942524fb580d60b0406a4fb3886e12927d8c633094d00a601484609f5f00ec04c4fad8dca1d0a7d5c0e308fa3e627d3c47500be0f947d34fa980be3e9e21884089f4b038c241858b1f3100a601480d48e031c0405c4fa381721bdc40686e100e93e8602f8155027d3e7e2e5844e9f0b15247c24f9d901a1e942534f9b8dca1ea27ccc4330d9b017c3664f978dee02e2791cf2304511fe640887f90cb93ace02c8eb29f23017c7c84f958dca1d527c9c0e100f3017c03c4f91807e01c27c7c15501c20ad439d4f8d80be3cda7a6c05f008210e40394f2b8a9212a239dc05f1e9a1eec39d82270026001c7954f4d80be1ba43898f4c9e833d041164f8b81a612e27c4c069034e13cc0a4478b8ffa1e2a3cdc7790f353e1e37c80b89d4f02e475384a49f0b02e42548ea79d4e1bda7b7cf810789070e7b781c29f071b943784265811209923b9c8110ee51d163f387449eb71ebc3bc86f4853f0234078829f1eb53e063bf8803900a200a37fc6ff01711dc6184832a8dbf0efc36f87709eff3c1c1944f7d86120ca27bdc5b11d313de61ed8f7781de3cea7bac77110261ffc3494f73891e035236ac0ed0da93c5e05f80c51e2d3dc603481a506a6051a7b4c3091ed11cfe406873e8e6f1ff439b4f6f8e561b963fe86e49ebb018c7ae4f6d82aa070a7b5c06101723d0c0a14f6986523bdc1bc4f6790261dc27b2c0fd03a53d8e042828d01313d861948f499e0e1a4a3a0c7411e920b7a7afc0511d7d3d7601e80709e133c2434946ef901e1bba78dcf1b05bd3d6e02b80a29ea3022403181df1ea2099c39a8f59901e1d027a0cf410e6d3cf60318f508e67037414682de8dab023402780a28da31e6c05c86d50e011b1e399873b0d8e1b4437087991e793d5e37d80b88d9b02e437b86fb0d8e1b3437087951e7b3cf403a4f558ffa1e527a9c73b0f761e627a8c1df04513d3e1f284e1081d3d36038800502793d2e3778f49901e1d4a7a3c0931e8b122406a4f3f9e7e02e2387c7fd0e1d3d0e3878f418ffa1bea79fc6fd1d7604f23abc6d10ead3cf600484089e77023478b470b901a1c2a79cc061007e03840aa8f3780e23c6605c8f190dc13cd63f387229e4f3c9c3994f33832204f2798c80d0e651c7e407871e8f2320343c84f2f8e5207120b8c08f02e13cb608681468e231c443f387389e5704f40388f298e163c9e40686e09e4302447904eb581263ad2792c6d10e751f6e40887da9e471cec05c86d10dfd3c86164827e82eb023c0ba4f1f83be089a0bac11502e93c7616e8f1b81721d4478cc80d0ded3c5e02a80a28fe30da434c46d98db21fc278ac49d08d13c4e10b8ece8edf023c0ba46dd8dba1dba77bcef70ee13c460f781f10cd53c3e33785b90d213bbe77787709e1b0c24785c6951e130cac783c8010ebb20443ae46d790061b5c3bf83be9e0b0b4c1df4f0386220cfa780c12106553bfe35f86989dfb07ac01b46df8dbe1dea77dc1bf07813be63bd876790261d9a3afc75f07821b5c3bf4ef790261d6a77ac30706553bce09c834a9de312d4327471b823a046c33546db8db61c6a777c8130ffd1ece40987b29ddb3ba43354eeb900a1d7a176c30105da0352774c031006615aa773c6790272139a772c2c904f53b8e163827c9dc317d42344edf8bd63b7622d84689db71ae434c4ed9871a02440f382c904f90a660f3829904f53b5e27f84fb023d3b5619a8ed3822204ba768c09309220fa42304ecf86d63b361ca833c9d970b7c399880d0ea13b261c9838c9d8f1af4762c3970d413b0e06180d103993b06036841f0d12107275fc06701ea020275ec7971d771f9c3884eb987220c4c19e41eb83d207ac3354eb780da124420e4eb589261182759c339025d3ac603380fd08860202757c49b01a93ab624687b7833a15120eac80d0f6d073e0ea80bf039d3aae24684b89d5312943c88ea7901a1e92752c2170b053a8e0ce81cc9d3f122c74f443f80ce122c21f841e9d43122c21f841c9d3f10fc25c4e9d859609fa74dc1ed04f53a6634985751d2f20043e3c8110f8d3a562fc86a09d27167c7424e918ce21a52747c11d02dd3a3633986949d17131c26480369d130b6431d4e87861a0dda742c1ed058e08ea741c2d9051d) (ReplayFast.packedGroup 6 0x1b6440350fda1263a3282ed05d080d43ee07e80ef19fd41ae23b843120d610321f6c4ef07da1adc2ca841e8e83172c3a050f98a2a112287bc59f047543ce1a383cb0336074c06083bb062643ca87acf350de6025a879c50506e53d2e0228f4a9f2f3e5c37850f19f36129a7cecf9d0de143be2fa857aa1db024416480d4a1d717ac2ef50e9820a042467550e782361dba872c6c90dc5438e37186ef0fc51e5603087949f5b3eb413250e183be099286fc56321bb1a2c33550db813e0aaa86cc4850b0e10227a5c28d01323d2c16f50d7833e04540a750d589de434e24b8422a17b124485e50d183420e2416483baa19f0e2477250cd9dd61dfa865c5510ae94326107833ca18f1b0435050c58996147a861c10f02d9430635f9016a17f179c35050bd87d2107a3e4c5730f921f7285dc5ef0ca542e63b28328a16f0c4c1c650b5898a135a859c68d0a0142c636182fd0c9542be1ca86a0a15b0c441a050ab872a0cfa854c7cf0e8d429e22d8522a14b1dd47758770a14709cc76450a188b6147284fc3050655427636182fd07b5426e3c487a6a133200434a493f8abe157401b4873898a147217cc873127d0b9e17382f8a12f187406a50958d2a424e7c083c0a1231f744018694a11f0b64148508d8bf2422e1c986a0a1131d3c149508787021a82842c2730bbd420e184837aa103079c13e507f8116022483d48738a5621ca83ec8030fb941ee2a985d0a0f3018c3cc8f551e4a3d5c0078228a0ef022c24087c2a0eb023407780d4a0e71a7c23450718dde1e4a837c3e5086641b6204906b9f8e01d2834c497032e13ec28c8544a0cf067407e8fcaa0cb018427087fb1d7a050a831c04101c610e403a50618ac2177282fc041085a102482ecfc700e53f6e08a8fda8a7314e482dc4cb0a3941660cf811502d9415e2fc846ea0ab18bc2c38606a01717a4805505382da05c408e851ca0a31bbc04c4741850e076c3a0504f8dc201d27efc5691fbd4136019811102261094825c5950b3619aa824c4c50a45411e1618302a08b0fb41f5866aa0871e6c20350419e4e08a281fc48b083d40f615086d4a07710f420e50398c361ada81bc52f038940d607d81d2a06713dc0a5503186220cf2817c441010140b623c87c287a30f44350502b807610dc7a880728c8317c432086a0a05317ac2f150278ab615ea812c5e7204718442f04e9d80d23a72322c6470c8a1a82810c50d02cd407e0d483baa03b17c480dc6bb0d41406616181a91f99405e2f886a09d5f06a4757501587be101a309c61301a9404e0d280691fc940460a480330839070e01d81790385403e11480170811403615a85890c62181a757c2d11d5d402e2ad85e2a013179c2f1500789de401624b841ca0070c241bb5001891610727ffc3290eba1df41df46cf827e3aec3674ffd8dc23d721e6c3cd0d413fee277841c9d970ad42c486311d9608a27fcc78907f53fde27081429e5f1f0c7974ff58d5a1a82304c7bb0c113fce7f383ba9fe30694279814c9fdf0dd41dd416386ea058a0f5c1eb043d3fb67938f1e9fd71b9403a4fe98da61d6a7f3c2d10d6d3f4e1ef84089fa3034c1dd4fb38d0a1ada7d7c1a51e593eae16882a989320352152c2a90d3e0a927d4c4b10ca51d06159874104cd3e962f586a09f43066c1e581d29e671c2c7994f9f86ea0ef41dd4f9d8dca01c23a2c055025e028c01880f30e891c1601e870500e13e5e38381289f1f064c3e14f5380e23ca47994f518dc61bbc04b4f4f82aa3cca7a0cf5308113c8e0318f229e73018c7a04f2b81d63e72409c08b1f55204615a8fa48d8f0194363480f831a3ce2406c0e51f65201623c8f2a8ffb022c7cf47fb88fe3d3a3fbc18d1fa51fce0368fd08fd706347d047e9831a3e3a3f3c4771f511f8e0428fae8fbf0ae47a8407580be01d2038c05f00e101de02f807680e7017c0394163810e058a113c063044d0266042809884cf02241334165810e05920b3c08702cd102e032840a88130194204444b8116112a203c065080d103e032840e881b0194206422b80c608aa117c063045d08b6031822c828701840a1413f80c204fa0a0c061028104f6030813c8893022c224444d8116113204bc085012d026e042809a84d30224134444f8116113a3dac8050f691dae402876a8e33201438c47c9900a1f223a4c8110e911b2e3fe86ca8e0f1ff438347c3901a3e5a362c80d0d891e7640687e28f0b20343ce47838f0a1e0a3b2c7850ec91d3e3c2874e8f831f0c3e047d98fe61f7a3e9c7f30fa51f2e3f987ca8da7204c36947cf90261f623bcc8130f9d13063bc84c08faf1de43f547d58ef21f5a3dec7790f791ebe3bc87ae8f1f1de43c747bb8f761fa23dcc7bb0fa91cc63dd87308f631f9c3dc472d8fce1cb2364c80f0d911e2640787888e5f203c397465d8ff61972369c7f70cb913063d884c080331b4c00c46cf8d9e0062365c6cb00311b2636480188d8b1b1400c41c381c2017c0e14f1f80c63c7a799c10900c23cca7f0c18b1fc13b8e0488ee29dcb02447724ed580b23b5214cc09105313a860368ea09d3f03e474f4e9380d63a4a11dc06b04750a0e048828284f7024413d427d812209f213fc09104fd3a6e0488e9a85030244140441f80da107a0a3c069028d0536034814c829f01a40a7408180ce0202051c08d0145052e034814a8293)) (q (ReplayFast.packedGroup 6 0x325c6cc81551be9471e26184d6a38b1a248ca51c388b61772410c52b104146de03691a700ce032c05e854b039a3272368c6d1081d46ce2a5815ca36307648c751a780ce469621784310852333a8ccc4270a1544fe2f88648a2431a0c8d24f9781161be276dc3e5089132260c8912098df1d741944c6da27e1a5a630cc6118de317c0bc8c6c98c33184631817d191131860c0817718c135ee7cb8096924f1d7c3b846c78a0a46644938edb0d8d234e1b4919c8d8f46c449380cb236a02f40e988d3234e0394036806b00d235dc6bc8d731ada11dc2c586c720da35ec114506d802e001c8364d7b857a1ad46bd51b1924e032c8da80bd03a601a403391b1234e31e28d8c92723323b6e76d8139235314244864edb924e19ec76d83690a12230a8d3c5092351249e06591b5017a46640e988d30cf63b6c8d891a7236646dc09c8369124d46de036806900ce321c2178c80a36301b4034843b0862367c0aa8dfea34f01b40338ca3085e32728ccc8d3238219ec21391b5019602f441b81d3236246942829199236e01b42a591a7087637fa8e0c509106146fe2f7857aa37b010403983f90f121b8a8ddc39705ee0f6a6a1c06900ce350a6c4c25f1b1146e63708791080d46de0368067236e39e421d8cd6a36f10c42178ce4a36b19ec36051b1906e128c42051af9f221b8411287c29fff0c1c7ff505f87be417a8d1d0b9219543d67ca82de9a871c446a18c7100d2019c6a6c15118f9350e034871100ce3262388c71102aa055c6a147119a9a054c6b8422f845e1c440a14df1a1ea05926bac1551be1325e06580bd0399320e06680bd0be212e263ac06900ce3214650815118e92406293883491a719ec36088d3120246ba482c01b004e17d42fc821e9203234c6ba919d06d219ec3608927120206fc33d80cd017a01b403480670a0a142449089130272320c64084b90802469449e49018cf64674360836911a6249c6ba8901120601b403480670a0a142447c88f70272468a480d19d0cf61b041b488d3124e46548d28901120a033405e80690a0a142447c88f7097204e42de8da2924f23240df88c091a735d406580bd0cf6467436081d306d20334036806b00ce325c6518c9f193a162c49388d3234a142425c49278cf6032c05e86c103a635d40338ca1234e01b464e8ca300d6325c2c5806918f204e435a85ab0a0a249a8d3c06700da3274651806b192e162c8d3883ea3570b4c12a51a9922620c40df88f69aeb032c05e867b233a1b040e98369019a01b403485050a1235d425c91a5235246ac49e883f1206234c49381bf027235e42198d72a35746a405e80cb03a601b403491ab236235e46cf8401233246ce49081bf11f146c68d480cb017a074c8d8806d1bfe10b46fc51ab819602f40e9806d086610e48d58df5236305548d7c837235b20bc0dc8820a35710e4219806d00d236628d4c0cb017a074c036806b00d2244c41888f71186243448d81bf027235b46bc858b1ae54696036806b0c2e16aa6bac0cb017a074c03491a9234a244c41888f7118624340df81391ae946a6036806b00d239fc73b8da31c0205548cc91a78d6a16aa8d2c06d086610e473051a3880232028d0d1951079467e1c886a0a33b19ec76d519b80da01a40338d91197e05546f75199907e20c42008832a32f01ac034831106c14656036806b232715642d451918dce1e5c2188407001201ca8c7c2b51e45463636382289df33be41e0518b8cca19a40fb5189833e461e27b8148a30b07648c1c2bd045146062528feb9fd61ea28bfc04f01da02028bec47508920fdc8bdc78b0f4145e624c841ea2ef15842f250398d7640e23b7c0d10186074a28cc5190edd059e28a8166a2eb01840ca86fea2e71334328c3f10cd51936326869b0ca114e62298538a2e301642c0516f837e45b68498696a2d70e3c35051698c2e459e34186b6a2cb19bc348516389861a3433551618aa615ca8afc4cb0a3a42f4280515d833643b2360c3710d81456e22d846ea2b315642bd47c98aa61f242e65157862e04ac1a151558aa61f143e785cca2a717f42ab85cca2a332ac70e842d1c3d453e70c8e210b9638a28a6c67d0d831b0434c514b8aa615d485cd0b90f9945261078344a083410403a51479c7634d41448e449a530a3469441c38316070a8a2c67d0d3121a68a288690a5245144a8892ca047179c81151458a5625442938862a2870bf43295141842e15f289fc8010eba1dc289ec57522771f2c3b0512f872e023404882f7225d44e61838125065544de240860b0f761bfa89aceeb1ef944ce400875d1ef944c62a985749de719e477949518126023c82449358126023c4a88527209224d2896c399225944be2f982aa8eef1f643bb506f88fa41ba811c0930122408a896c20f055944a63399128a2571dcc3b4512986961b7634a86dd1015449e25c846ca1c700ec87180729a2b06040bb8d14a24b07cc0fa866aa24719ac0fa838c8d8b018c0ec86c4a24304243ca511fa18a118288ec08b08fe1f0a88dc1a1071205b288cc0fb222f066c06a511581f6444e0ce80d4a2231264211510f857e0a54886c1e704f5442e084819100c23e1c7ab8f6b0d921cdc201822ea213014c0404c098b7e16ec6044c058b6a16e42d88c04a20f3a5c3495105841e0952881d0ed01aa023c1c6507da0fa173a880c63921ff) (ReplayFast.packedGroup 6 0x12e41518c810c7e055c070803d00da19146358439093d31ae0ab803d1a7a39346398f831eb918fe06680bd084e12e4641846502ae038401e806d00ba1a84322863f18d60af465784391cbe39e40384caf857a055c070806d00ba39d472690771ff9320619b806d00d638ac21c8e3085470a8c19b81e302ae038401e806d190210e469e8f9d18e53206151833703c6055c070803d00da127e03886e30dde31cc69b42a3819a02f421384b90036127c15180a2893f02f400d849f05e6028a635ce67087239ea24fc06b239d0cde033806d00d232040f18337192e32740c6810502a204fc387872b0e261d5c38684271972335407491a7038a060463580e900ce01b40348c81031a04140a8813f0e261d5c75d806b195e02f402e801b01460a1424f8cb719660a5c25184a11976206c15a80b8893f03a4033806d00d232040c6810502a204fc387872b0e1a3d640358caf0196009404482b903be1e54132849f06ea07140b68177191d32e6033806d193a033405e84b90c5a32e40258cc699731bbc033806d00d23204082806b195e01746398c6b198e11946598cd3196e0f846564cb3817a006c051828500d601b40338caf052e32ec15a80e705bd31ce0c08c72995b02240ef86c898e7036c04b49038e0e1c8241fc04301b635ea19bc33703c520762bd88158cca135a323c8070d210cde21384d900da019c28586c700d232040908c97193a054441b852f216a20d20f1c427019a02f4036806703c6205472484b9190632f440e8c7300ce01b464b8c9d19b201ac6578647066e18fc66d858900da01ac2d3864b127a20fc36189028c8f191c19bc3370d4120762138c83019a02f425c806d00d601a40338483103a32b463f8ccf192e0654270858b193632cc65c86430b4e33448ef893c9967162c15a80e720f2103c0088017231d20762138483019a02f464184b900d601a4033802500360f7c2158c77190e138464b8195194632cc8eb806d00d6019c2d38cd100ba0af42c7893d107e20742078f55037a3d5a65ec81500da019c65e8cbe9c93205403680671c92331c66a843519b139266588ccf0852338a658c42f23b920567248439102a01b48ec91d1084e39cc7248439102a01b46b180cd017a12e403680691b3e055441b8cb1235947467248439086e20548f151c58dc201c2739ce49087210dc40a842700da320c73b4e519cc210ec7324e4980da20547288d5f00d23664724815523a139260368e65004a006c724884506de04ba724c5b90b8216fc41f8841107a38b62f7915899cf201c34b4815902a10cc2168ce6902b078c2168431086641442708195090647a4737881500da01ac02e8e2d23c2392432185a7238a39ca8f4c42d086210cc06680bd084e12e4737505180d2366a1ebc6e3051a41421e8c3d707a1479e0ec8226a3cb097c74351e181c60ad43e187950dc2001403851db83be3c8a79ec2b91e79475630f9060a38b163c41f45ab8e5e1d4a278c6731e923bd20f1c5ab0d8e4754278893d03c610b44a685b9106e339e0348d9b02aa325c6fc41e38b564754278893d0d8e25342dc81e3084e033405e806b00ce330c6598ccf0b1e10a48ed8ce689e316ac0f191d509e21b1c4a68427019a02f4036806b00ce169c65e850b238a333c21491db99c6476c25c4cbd997a330a278c43109e147562d586c7129a47548f0843b0b7213c449e51e1a3aa16ac8f051e380da39da8f0c83700da01a46cf815523b3325c6ff51d58b561b1c4a6842700da019c2858cd9238b16e42df893d238a24da3dfc8010eba3bd20f1c6c70f7d07860f181e10da5472e36987fe8b571b1c2d587bea3431e5c7aa8ebb1eae003409f47bf884e1b468e3850a8b571b1c2d591a7084e033405e806d00d6019c36887bf19aa32fc25c8c83196246848ec85a7107e240e0df8902866f009400d8336a343019c03680cd017a109c66a84b9190601ac0368067195e33648ec858919b532c6012801b0d8642bc09746d18b56469c21386c7019a02f43df91a1239632c425c8c8323be47542c786d0a3bf17ec036806b0b0e169c41f81bf2162240a658d1a70b5646848e5806b00ce32c42c791dd0da1472e21380cd017a019c8ef84b92395477e213806719a2476c8e551dd8856332a8edcc8323b13346673842b19a14766012801b23af18fc3508337866e04ba8eac06b00ce32ca368c2bd090a17ec36391a70b561efc213806d00d601a4033805d190e169c0c6850b107e207466784d9037a0f7c36851a18b56019c66180670b5632f62158cbc8f7f15343df88030e32057442286951e1e1a5c336883f0b7e46828e9c5590af9473e0338254a397332c2158ce29cf341dc3704e638a5621fa2d5d1a71cf213c62788427019a02f42d5842d239639ba2d5c06d019a02f48e58e7689e301b421386c700d210e421991d30a16398c6cc84f102aa46542d551cba24212e273cd1cb1cf210e48e791d380da474664b8df4a39f10e4363806d00d236640aa88450b7220fa73cc4271cf14736361916a9cf301b40348d9f1cf21b1c2858c971bfe0554293853b1069472e0358069085a10cc6cd8e2d1ce2325c6fc8155107e163c35a8e72a39314ac43851b78eba0cba2d5c8450b7e20f22d3c5ab0cbe169a6bdc1811af536a68db8da902fa34728dbc18102ee34428d3d1b7086e469c03680691042))) (q (q (ReplayFast.packedGroup 6 0x19aa447ce67111e07f493d88010d2e49142df8ffd17f549ee262927a911f154c262888f156e16fc34b88010f8e1d743ed85750ae641ec2e681fb03fe0fd415d84d704ca04843a1832b06161b2a940c4c50a3e489429585f12502155c941528197f2111c94085b925073ff461f52818d2e20043ed927ea4f71d74933d239065d4986262851f0be2489493d8a091402154c35d8ffd24c21a8450585fb24ce19bc9348a02a4f714ac93d8b1ea4ff173493ec5fb24c149ee262851f244a17c42a98b0b0d763ff493086a1164217ec933866f24d22c42912c5f1244a12c426b805508e148e609084d6a3072c9c2958a10a1b7131428f845308ae17cc1c98169098a024c93d918305ce48e486d527b8036489293cc9ff0a562c0a93bc4c524eb016426b520f8bde483a939c37105fa094a8a1c6c322851b5e36b8692a20f441c8b052498bde4922938c52714d1426618387f921314926907924908c149be2708d00a4db1ee43cc5269880216e49348694a4d71de43ff5269900e1f4c2c85267870238f2932c5510cde3dea931c3070cee1b4a930c6bb0d6e1984843851ea4bf44ec197525d8d160d8292dc1fd246f48dc7464f7f860e3dfc34a52598d7e1a027e4c2ff1f91495e0dc81b513091a0634087f0a4ab19ec35b525383fa19dc7bd525183fa493e18383288ca30fbc328524d8bf6168a925c6bf2493122424a8648a1b7436c326524785a60a9a922c5b122c9490e1f8856aa483122424a864ea47f0bcc329523d8d12168a86dc093092a0b4486d523b83c6244a91cc39308ca19141555237860e3dfa86dc2e721b6035291ac6850cd548ce24484b896771dc41958307167548c60dc81b5139148be29389c2a3db0e5c8f651b7a36e1a52783cf070d2d48b6230848908e146ee8dd8a3ca45706e44b85229872e431a913c10f025d48968f8810f09ad488e0dc90fca443078c48f521f83c623da8f8c12f09ad460e0b5826f072613148c18037013e11c426b80ff23e1487625980d4a437133401b4f6f9ede1a5290cc6730d25485e1f88460a42b1af435b52139dde400a908c6830b59483e1f8857aa12319bc8489152a41b16d48b2520b833e04540b7520981fa12e2903cf7f0d2d48162dd8638a4071f74900c8030d2d45ce8b98460a3ff1f6c3f68636a3fb19f42d147058e0a0f128dbd1b7100147ee01b832123f3133c33551f7899e051485951f5a19a0f1237bc0eb0ded47ce2dd8e98a3e301641575083a1063bdc7be51ef880216428f6c2ef055d47ae25984708f7f1efc746421d843a16028f4c4b10889478e0cb80d4a3bf16e461f51dd8ee63a1a451c1e3114547661098582a3af29542dd8a52a3a3084c2be51cf90021a428ddc1b7134146b60f18858a34f06fc4ae51a38596192a8c8c1ed058e0a0a8c6c43d0b4d07460cb81d0a3130bc4157518384d605a406a51818b5e468a8bec0e523010fb627a83ec9b3312546cc516981ca464288cc3e122f941ae072906aa0cb06548325055890a4152826c49920993cae23d8f2a936b12744da4c838bda320a7b1c0451ec532b60318cac996310cc65841678326059a604c5b1181143de06f8096a1c30b0c88c4fa98be23ea2815c0df2055201607488048ffb11f43fe47fb80ca1fea6cec4751b3942a60d18cb298e7010c639509b8d8646ea844c199029141de08a9188a0db16bc8655051859e43da3fbc0610fed1f8e06c87e28a33068c28c429985920a627fec6bb22d13a6e1638e9a9ccf3ff40428089112224e473389428fc30214044887710921f844364ffd912207f449c4fad9eba23b27cec24f0c993e062c78e489ebb021c04490829dc707f41494e799cf222542f488969cf317dc2f689529ce71a642d2823f0afd1f8683f81fd21121f82733c293215241fa37dc6fb0006004482e4e5f8cce16a2728c55b0bd215f2725c63b21fe1a5a724d06d231938f629d90c498ab16f42db85c118a926d62188336936326d42da89b09c630e3414a8ed8981716bc2de85bb181530166038c051805146608e85189c5f110c8bf4e2b898a147a708c1a3218537062b280369b3b0f842244d998bb2447a6bdc1ed1dc534ee02684350ae20fe269bc1151ee1336e2f5856708b2177265ec1e50475320e13982a698ff0fdc84d84a48547163c8c141e383c60a8c034806718fe10b42158c8698ff01a403381e3054631fc219905083c7078c65e815319060a8a65ec1e30546336c0a88067192e32f42158c9a99b70a8c0f18c83884e320c668c121238d320e641850a997f147c2304cbd80ce325c6514c8399061b1a65dc735045132e636b8696996f14342a24cb38a3605ba14cc37f053132be1a390d0990713844194c81832a31ae270813e8e0b3e0434b42a3992e0a8a24fc2d907890cde7288437087239da151c337054601b46ff84391be90a8e24f82a28c7f01b40348d9e854718fc151833703c601a40368d9d020a055c07087048c7f0a8c19b81e302ae038406580bd00da01ac012801b030205dc6358e2f1a763704051816d050a0dd431f829f052e384471e8f9103b20ae47d6463f804a032c0b6837500da01ac7178e4b0c7e3d74370873f2236438471e4c6b866e10ec21b806d1cc918fe0368025056a0ae488d8e36893f0cdc0f18157234e20da151c2a3031a0cdc034806d1b3e10e46cc42a3866e078c21380cd017a) (ReplayFast.packedGroup 6 0x4e160a89384843b17e410e51d98bee47629c3c5f50b01320e1c98c829ec703747b1515b8bd6456a7f3c6b91fcd08362fb820ca6af0e449ab51af80c646ba885c087221544de04591369e7f018479f51a180c24682739c67d1ce53d062c78f4105454e160c69352a70710dc0208072a2d31ce43738071000e08a282ec15522d210c475d87eb002a001482e4c89810e32229c0c4d50a3947d68fa8770a6ff158c20e4fe78cf63f9a9bec051010143261cc90c8a6f70e6474a537987321a829bbc0fd1ee54dd61078eb8a6e7424c349537186124dbe0928f0aa12f186c84b536d88a614729b5c3ab075203528a0c559228116b62ef8e9b0b594da6046809308dd4d9e04780930a4540fe85e903f08d14d9634e8652a6c71984331811ea6c315742bd535f8bde4afa71ac23103ed381638f86e29a9b16743354c718d1616a2106c55f041a15f2266c4cd07e50a3e12f828e8e231c4464c8d4d18e134a671a8d291c094cd634e864a857f0afc13f52b7a66a4ada907d20f08c14d7612f8376a6b7067c0a450f7808e43da9acc1e705014d5e189833ea6ab067c08a8146a6a7041409f4b5596aa2d7a9a8c2c905054d3e1b0934d834a05229a5c4e119114d2634593410cd54d1e1b09345823219aa8fcc68d23f14d0e18a8317006d4d0618d934089db13e4276866aa6830c7401b51e180c6478299fc68d099e0c74335533d864619aa37dc0650df54cee08881130cd54ce6184830716714cde358866aa3e716ec2a981fd23e6195c8a5446388c61a8299ac6890b492f2e5db8b3f027226625a2cb45134a04e45e553338b6216ec59753318aa61732014c49500514cbe12c910904a531762d98c5ca65b0b4c7d4532ba62a0cf2994c5bd0c7547be2fe91ee95cf2b9c0fe8b32a64f1e7c3d350b9a17215d2992c4c725314c8e344866b1b83158c6e04fd58be23f52990c4c709ad339e6738574a28717c42589142a63f0b64744854b07893fa60fe83071fd14c760df931b827235c298cce8b09ad4c5e342850aa62b082410a8036a6271a2c11b8563082616a2988c5f108e14c3e3a4877ca61b133486f530b9eb61292984c5bb24194c1e35d8617260b3ff432590190c914c0e3c286ec99cf1f2c67352f9a5f21a5a980c0eb0c660adc78d52ff8be211ba84cc67321314bf612e85fb0b9d4bee34892f99d2e44c297bc7b30ffd4bd62848b0a9fd319e47f4924e8053024c01452db83fa4b6a8a6c37122994bce2a887f8a5e304840ac52ef809a4462976c5530b9d448e8919282a5d74a6c3fc52e9a49e44ec89852e783fa452a972c2d91f8b3f1431d52e385b23a24970d2d3077d433677d90cd06554b7e3ae8716a5bb124c2a2521d892a19442304ac189564872154c06d055125f64be813915814b6e1839180a5b30dbc8ce52d78ca6092c22252d5a08a1092969c6d90f0139ce2ac8e72a5a3126c2a252cf8232052a966c4cd24693c562238f14a597111c2344ee7897a14bc77352c985b218e2963c5590afd4b1620b923ca58717bc2c152c1837e0f1286ec55921b94afe10c8582a41b0b6436b507da0fa1a4a8e5c66f0aae472c90652bd860e19cc1a452bb8b1e463a95cc45308d1449e046809301760324893483183c620c295bc41d0b4d4ad6249849524a94ace2ab85fd0b9d2ba6339867115d12c362e08b0ca563130c91a52af81861512956c31f064200da955c4a31d1148b6916846ea55311bc07984b8a54f0b641df52a5857e09f25aac4bd16a94a8e338867316a94a860698544a53f17bc80d529d8d1608dc2ac85a4a53712ec32d8f00a53316a42d2849908394a5e2fa91589e033c0426b52958bea160a949c2d90946170472552918daa111292ac6b924a93c1e783832e98df3a64400865918dd42e632b90b8a51f17d435e916aa4e31d24400488f828e14020ffc1ff111e2c8e591852b24e12c8e615852914e52836506852b1645492e2f9908a944714ac5114a898a562a220ffc88f03fe17c49258f7b88c200cc01183ef23e1223e262851f0be2223a0ffc1ff1ef64a1a946c68b25171594335528980aa03c40515287a50e30bc2948a76a50f149c942c52b14d93dee7bd81ff24cd4a0e1c682c904f9499e9338a070a522c5a933c52724a714ac502524996d2149c5b04f7ba4a607fc2f892490aa61aec7fe908b24ce149c4f78f7b14cd499e4f88f7b14e149260ff92530d7649249335281824246da93fca390a4e28ea93ec31922c5499e532852714dd494e2f892670aa607fc35d8ffd0762422c294852b158a2d7c9298c28a4f71b54238526783fe14a429586bb2492309a930c5f123993dee3378f7aa44b048477a4f7b83fa3dea86dcbdb0a5629120ffc1ff0bde1314447851ea10f157c105857c911f1aec84341ffa1b607fc8c18847111e111c26289f903fa154c91285cd0e861f72912c5f124f9223e86d81ff2306211c2958ad903fa17c42a984c5088e1d0c3ee927e908f29fc2958c448e873bac93341ffa1b6498444787e1098a147c9128375088e4a040ff8801248a1a5c2df8ffd149d07fe2a984c50f8e1d743ed927b20f617340fd81fd03fe0aec42389eb04ca16fc3a1916107ea135c365812106160caa940c4c50a3e489452692831e1e4a02941c5f1088e20043ed927f0aae4a067fe8a78911f14ac262851f21b649849128375088e223c9404e678d12)) (q (ReplayFast.packedGroup 6 0x22c48ca88b50b6a450c45b41338b7616c445b88b50c2e20da091c06700da111424e806b024622dc48285f504aa22c416985bb0c75033602e8139019a22b2091c63d106d033602e8307027244a2052c139068e077406580bd00d2074c1b989411ae20c1c0df9129121101760f181dd019602f4035806900ce017429686c7014a074c09180cd1136205c1b988c111ba350c8cd81bf1d2219c40908d71193237440e091b71bda04cc36240cd8246032c066805d0a8a14b436381dd014a131428583b103c22284484870311bd07860368067037e0c2c45d8e9103c22022185c1bf00da019c09388f509ae04843b8876303c31f049c4854c824f3a446c1880a8247032c066805d0a8a14b43638827105221141d8867109ba20b2052c1dd074e244a02ec1e303ba0c2c297805d07420e9c44d88c3118e22f4284870311b9017618581dd0a8e077418587091032017490f88c10762237c28481dd0a5e23ec381890880bb0c2c05e80cb03a61c240368067004a006c02e84e1193a054c0978d4e80bb0c2c05e80cb03a601b40348d7309b6137c0338c791ae207743848819103e078c02e8efb0efe1dec38c81e102b2049c09180a500ea1b847988227045602bc20190e4814b01a40f0806718f201b46b9805d0152029407182271ade1cd412486c91ad60f9c19386d2905f1b6c6c24819914206fc40c83c0903f01b403580691ada13846ea481991461dfc4018e910a1222ea3fbc6711e191c260ee8829076220b4185852f106a209c27188450e0719c426e44e383c6470226ecf0d097f048485a430b83c6077406580bd00d2019c363830b108a209c41486711d220e9c1d888010ffe074c417882d0eba1ecc0e08f0d1efa14ac25f804902521c0c384870b0dce01cc65087f719090c2e36381e303ba032c05e806d00d601a4033805d1b260c2c46e881f074e0ec448481d31a8223d40df812123ea35dc6508dd91bfa37dc3b880e309ba04cc271804107be1d6c0f090e48617364c0ee8e910ce214ac42688010eba07740f180cb017a01b40358067074e0ec40e98c7502423c3446f8819037e0704195832f194237646fe8df706161b161ef86c49b27077436388bb11363a441d3880b1142360e3c18efa9aeb1b9c0394d5380da01ac2d34d458ac2421263ac06918ea35d46a981551a8935d60a981571aed35060ee80cb017a01a40e9890918ea06fc6a981531aed330629381dc89cf07e412a41c190161e0c40487c10382153407583c4897f041425f84e698f708942c9494d9b2635d46604947890a07647a0494180d2228498e889a927b1dcc4904937860e4dba490c30906f1244e295884c91fb10b473748ad908a077406580bd00d2009400d887f025e07340db81251a8120de03382fd00d6095400d802721624e3c2f7821e8dbb1984187c025003647c2111c68500da01a4265822283bb078c48981dd0a062482111c53b0a0107760ee86dd127a0c3c45688370445232687f8692906f1a2c1b29196861f1b7449e830f119207749c9894d0ce201b40358c710c7e20dc1b388fd0d2a31ec4058f0b0f0605441e046dd83ba1b74111c223119121962ad881b8bd215ea36ec81b10ca4e4c4a688371d2220043ae836706ca22b405e80cb03a6077403389470b6a23a43b886dc91d3054c0a88ca290cb4e4c4a6867100d6019c12c82d3074e23f440d89470b6a1b5a40dd38b247518fe03580690cce197c1b0458d86121b4a2bbc06b00d20d94188868706c1143e3ae830907874a6c369430f83ba088e09c883683bb0774111893c83bb4e4c4a681dd03c6244c03680670b6a47a44a342238d0607749c9894d232a24dc2dd9121128d07769c9894d0ce21a44405878310121b6c0ee806900ce20dc2878941127a088c31f84030aee0c3418788e9074223f464381e3103601741e190e5007a05640da88648787038c07083c28aef250449e863f080607742c6850f04464e4c41b894d0ce21a4440486db10021d743e387f9097612fc6c1857701c2361691c81588aef078c40d806900ba1b14872803d00820cb42bb88ad126e085c6bf46c5807e1b148274d8380d2019c6434941a72625343388691100e1b64036806900ce367c643868327262534890894700d6078c03685a70bf646542d489370a9e339c31b803f08ee45f2287d393129a19c434888070db220043ed875d03c601b403580691192360c49e91210b4e1a2c6388d95128e17ec8ca854f0ac20d9449b8941115a31ec74c9107266218dc3fc832b0092143c88c4d8391924e4c4a686710d2220043ff81dd1b0618fc2c68d851b2e0d944568c7b0ff1365e035806906c20c143694d8583ba18fc2c7806909b636146c986b51b2d36169c9894d0ce21a44400875d06ca4a6c4564d838d0e232264bd0cb1d2e459263dc3090dbb0ec447441dd80d2019c0358c7b2726253433884d9106e142c2138d8103ba055c64b8d6c83bb01ac034883700da36140338c7b019602f46c183df00820774456836b11fa074c43281b51ad9077641b806900ce01ac63d9393129a206c06580bd00ba1b74464836711fa074c6b691b71e1606ec0ee830b21cb439403a46dd860e1b741a6539383c61424489539189c241721a4c30d06914bb697681f904ba0a9a9c7c5f30d860bdc325538d8cd613541a1538b80da019c8f450858bda42129c4c49d0889) (ReplayFast.packedGroup 6 0x25ec11f824305b207f470641fba29a1ae434081fb139a15846c28d77046a407a0fdc991030a0dbc4c2914d133e1ae434089891bee273c94b89c90d064ba40fc81fb0bf61adc0d483bb01a60b0c16682550b4a169c2b184ef088210720fdc30725d207ec2c2883912d614a44e085090a0a13144d689b9052219e43b4877d0fda0d2c1a483bf0c6e04ec16b82db09423c8a41bc6d91bee273c77d9297139217ec30f9205139a1c0e1698702830b06147c047cf89de3ada1f7c3ef0a2e11820c2cefb0d0620ec0ee8185139a158430f85df20c21f3c4c2883713120c4433583ef1efe1a747414f7fa0623c0c02c81e71e8b4cec01b4e838ac21a0c188866b1df6187c83086b70772360c28b91630a8920de3e789851df606144e6861f0ac2177c94b89c91bee273c2dd8f7f0ce6097434988010e921dcc743899104e63ae44bd81f91d051f3e0c289cd0c3e158477d85df04ba4a5c4e48df7139e16ec3e789891bb20c1c785880112f61dcc139837713211f3e0c289cd0da708dc1f1c61f0ac20f8a148c75d24721dc20c2c1850da626120c2c18512f64dd414846d385224a5c4e48df7139e16ec1d886478aa626246ec8673060e20043ff86d30eba4a6a148d2971392154c6fb89cf0b76264414889850c8e26246ec86730e8f200428787fe8c8f0a444c28991252e27246fb89cf0d0608dc3a385bb0ef61994323477b86c206949a3916302911d1e2dd89910cd2191e26b8513824231b21f1c6830b490a460c2897b0522262418890c8852306144bd8991252e27242a98df7139e16ec77d858505221f2c8b08575009a0f8c763899e87c70c34339869310021ffc40587730ff21d9c3c18e8706f20f8c1a483bf0566077c0858836852319cc94b89c91bee273c2dd8646830b4a5c4e485531bee273c7a2899104be3e8c32b86730ce226244dc85130e8e1dec1d3899f12d60b6424f81850521144e7b387cf0a253e8e94b89c90aa637dc4e785bb1df61a4497d8801100e07f43ed86d9130a17442238469093a3a247bfc99f0d7a42ba7a2d297139237dc4e785bb1e8a4bec0fc81fd1d7226127a2c6731efd144e12f837b0ba2057c2898e3d138138462918e110a393bee2fc897b0bd6273434f8df7139e4a5c4e48f451f4626147d889d10b763bec0fc90311d720cf44c48991060a19cc12f869110021dcc1bb4fb19e8a46727d1cf450bf225ec94b89c903fa3bec7c0d19d13a13d162fc897b0bd627346fb89cf252e27247a289851f024b9c7d185bb13a13e8e94b89c91bee273c2fc897b0bd627347a289851f024b9c7cac5bd0a1226b27c0c309060e26447bfc3b113113d167a2836f13a13d1694b89c90bf225ec6fb89cf0b763d0634b880b0f060dac953899e9e1707f44144efba52e27246fb89cf0b7617ac97c89cc9ce7158420b861f247937f630f85a29bef17c40ee883b260d376690c89889b2f1ae47394d938d76185c2f793049b0b187c92a4d838936124c8304d778d06187c2d24d738b6e47ba46fc0e30c6a237a0e3c549038d24064808f909adf16ec53c4d6da03249526b5c3e1089645ec1fc4d4f88f6151a6a4c7350dde3d8a6a1c10f0226147a6a0c365206134363079060997702441659376995b115c1f948a18b162282650c4851f01321606c807498f30b2c14147b58916108a36fc6df1d0d196e3b587b5069613a632d84e8919333ec6a781791a9118ee464863a98eb00fc0394c6f806204ba4cdc109027d250699d812e927b449413d490983420e2482949058a1a05ba16ec28905660b72480cf9505b923ee01d807286f30c341bc48f9834605b247bc1a7029923d604480871a19238e0a88cf691bf0acc17048c78f1e1bd2460ca7112de06fc51f48bd822a4d6a45dc0f503a522d60a6814b017e007c04048ad89220fa421248a78b12461439e87d50b89228683c84091137004400b8f2290bb21740df81b912cd21764cd81b7146d21362f790b0861f17a4187434d80c2018c1a64837995a32ea41ac10d029520ce0d2814c905320a4416c655217120a66378692904f038c87a8074903f11d4253481987220d0a40bc563083216a23e0c5eb218d1c261ca870886c70d8c781470986c640c2381c5530f961f6497685748dbb47fc2e646c98a76416a362c5151b6515360cb808f01fa3d122a3c0eb1f61139e02f8fa289c72d1c2938b4889bf03ac16f84a70f5e1d6226ec03d020e05dc07081651c0a01ca26dc0f900ce06a47e5440388fa0f9420343fb820e062c0b243e784fe09ec0fa85dc87a306547fb43278bda156c8e8430f8ab6177a185c6110c95078649e877c814b18442ef405d814a017441980cb017a0c2c0e68d42814b017405281e11256229c035806707920e9c462867309ce3dfa185c025003604ba0f0c05d014a229c1b983b111c623e441981dd0246049442e41338cd2135a091c3092199029602e81e32351017602e80a502461424451412389c604e4363852d03ba14bc33c81e3060e0d2c3b4876b0ee61dfc284890f098a147c0af892111c20e8477d88f6814b0294091890103b9048e262830e819b17cc76340a58a16017405280cd117604e474888070db222ec0f186dd00da01ac03480670036009c09181331b2a321c6cf8d9b07be078476383d1043e09520f0cd9b008215b42c183fb04921e3c6c686eb0383038c03a41338266)))) (q (q (q (ReplayFast.packedGroup 6 0x4e5600b82a2a72703ac15e843119411f7e14387de89b711f423b8cfd19fe024c26d538b8a363b42980c6310b1221a415a806303ae003c00b800703be33cc164827d05060a141c482df19d61d547aa86e521b201d467d8c5f26023404243819327014c0603682c9092e06a426d90ed19fe03d423d9301031633b2303c6310b120ad49c08089010e003c6798ceb1d9608a41c482c9050a1cf413f87d70b92181a9c0c2b500c63c8c37f91b11e36075c0ef87bb19de0a1467986070532433c77285c9070a4a0a8f9c589208247ca9bbc49100da16248768cf303be3cf47658f31050e1b846778cf920c6317c9adc24d19ed49fe05a8cff0a8e33ec93f83e9092218c423085c9094e40343dd87aca4ff33fc2a38cfb0b1202d40c482b526b633ac0c8819319d2340427f814d068e08b493f873ca6b7146c680819526b633a29bac7d70c154d6e69b8cf6a63b11ec982c47925db3414974c6b51a014106001800f2081415604584751f751d6691e8cf68a8f161c21784770eb210247aa85468eb310bc23b87590a8f1ea42a34759802e002431982b701d61d6416f82850b0e10bc23b86e50e6e01d41148c5f19e20904677828719e635ec2e490550f3a1e942a34759885e11dc93f8758a51733d415b80eb08623284678928b25cf08fc67b528b99ea10c423b80eb19de00fc03a86eb24ff1ebc2a3523da47a33b4923c3cb039d48f60c5935519d548ee35a8d04a47321a4317863119fe33d416187f2a43f1aec06a90972072123432744fd8be60bcc15344eb89ea13ac33544fb89f613f47884f6d81c23db290cc4cb2141484e1f584d69fd703947f5881ea41b05540a051ff87be4362871c0d921c547ce15e8fbaa06f064475d8f350e5a04fc81b8164a3df1e548d091e9802a101a764c1a11d91477608d816ca3a303e49be42dba046184416d92550a5a1b1a733c4c31ccd473604980912011470612f82d90dbd45062fa9140a36f17d49b4512d9d1a3bbc7434931811a02448964915922a254448849158a4e2452437c9310a5221ba89fc6bb096244fa8d4c08d01221a6c34e82ac9f8f00ec7e38c84a2ef024c04891769b53198c33385a2994f12f4931433788660cda062c0c9018a2544282854498d3199c2bf48c99b522322633c5ef239931966338ca718ca0a1c6344ca785120a2c6534e5f8cc6397a8c6c28719e945ee677857119f142de36190ae9f8705e40e24cb58122023c1c890b6994b1fec7e1816698cf319c652828d196937f634185611bf944a634e869f247d4466258869d0d3e43fe2388583053e3ea287ac03500660c8a865c815270d431e341928aa17300cc26888f98a4623e428e5085813e0e4c2fc9188a0fb40c482dcb97209f14ac51550318a52149c516500ba4fe14ac2948bcc9fef306c2818bfe9f97115c82b4fb18122024c80542a78732083c1534fa38a763eca7cac0f522113a5e74b906c9f0316ec2da89d293b716c44ed4b2ba6662ca42da8b2a9eff04140ca813e9eeb146c3db422b83b208aa7a4c6731e92493a7a0c659065105fe0bf89ca9df73f1c20144c185e63ea200cc4c100313a0e15a82289bef1bbc6394dd981ca4e0a6bbc67326e520ee2a09038906f16d44ea461d8c3a192a3f6c25f06f50b6e2f386110d7219246b6864a83f7155c2fe85b520f906162b0861f0bbd05fe0fd89d1030a37dc4e7929713920b6c4e68561106e25ec3f6899f02fe0e641b983511aed1fb64e6861f252e27246fb89cf030a07ec4e88efb0ac2177c12e883712f635144c885bb06ce0dac4c292131bb105fe16d89cd0c3e4a5c4e48df7139e06140fd89d11df615842ef825d106e25ec6a289910b7605fc1b2883b131247743be417fa52e27246fb89cf03f627442dd89850fda0b6c4e6861f252e27246fb89cf030a07ec4e88efb0ac2177c12e883712f635144c883090eba1dcc3b8837b02fe25aa41dc365041e26243b486731ee920de2dd8f0b1e822612323c67324190b6e94b89c91bee273c0fd89d10b76061416d86bd133e191c1b289890ce61a4c4058783106e4a9c4bd48378c8e0b6c35e899f0d3a20dc94b89c90aa637dc4e781fb13a216ec0c28365131219cc74c81f91df61a4c400877310161e0c3b4899106260d0c3ed8d8504ba1744223896b0a52270429d9380906f0b6c34e92971392154c6fb89cf03f627442dd81850c8e0d944c486731d3207e477d86bd133e1a4c400877310161e0c3b4899106260d0c40388370d0620ec0ee8d851d0609bc12182af00aa455c74580370ac619aa741c7db1b0a09742e8844708d246342854d859e0a0a9a3b4ce87077e09749234647a52e27242a98df7139e07ec4e885bb130a191c4c8869710021ffc3ae87710242143c26b8671098626e2323c18503f60b6c35e83b106e50b6e94b89c91bee273c0fd89d10b76061416d836706d6191c4c242dba52e27246fb89cf03f627442dd81851df60b6c1b2898523e625ec4c2908b132225ac250867113721da43f6c8010d2d1da63ae85290ee2270409084cb09ad12862a987470d250b6e4e8898906e619cc34986a110020e641c8877312f647944c841fb9bee273c94b89c91f2a07ea148c1a90a8907ee0c2836f130a1ae43408989060e3bec94b89c903f60a444e692e7211625ea148c1fb030a0dbc4c2914d133e37dc4e792971392158430f8d451aee) (ReplayFast.packedGroup 6 0xa14192868f077a3b941d783728027340c00980e127b5004e0098cfb08663b046358f4d9e5201e2009c0131d83066c0d28ced02aa33a2009c43d1d8233f4045802719e206a468080130312403468293ed1e9a33e29f6c02719e2018c0c480d1017e1b8488e82b519ea4fa632184b89d8310f476051f3857a47ca760c3e9004e33c40d480d1019e42f475b8ec10b0a33e4020843900ea1b847988f3d19e64fa4768911f099605a49f5d12505054fa62b085d90b49004e90693d91a0a02ac0d48d01090633ec00986e127834f0403a53e58906069e0d48d0080273cc438e870b016e009c67893e50b0a3cf41148cf303ae004c0d38ce9033606a46768d010fd611fc26c8cfd27cf10f475b41a783120344067819f034e33ac680847f19fa0fa42ec9021850611841ba9020a7cb1c2c0cd81a5034206a46768ce921d234043f5847f09b222b467e4027a7b64ef4013815527c7069467453e18eaa1b949f053df81ce038c2e2cced114e317a013d3e30e164f7c0c481a5034231ac67490e919f6171409f8d05004e4142635c189034a06840d48ce921d231ac68053e38dc24ef468193b927c3418c67c53dfa5ce33bc9dc8cbb18be00fc1a380e300e21b843858f4f833606940d08ced1e9e33a29eed21308394f6e0cd8ceca7b31214243847b090233ec6808cff19fa10f43e753bf89c210322e2c19b19da17140aa93bd9976317a9dcd15d19e9171665d81a91a02121c0d08ceb0312317c07093b90b8a340a7a7cf4f19d545761218cf68b8b034405f80cf0196317c05482bb056e33cc67a81ed22ba06940d081a919da33a467590e91a02055411e8cef007e01c47a986e10dd20d1c38587b9047632042c28cfb0b3233e42bf917b087226bc2e2843d0c5e33fa9dcc08726ef4f047c6500d80be0af42c48f230f86001c8e24fab80da21a406a90ed05620b341618cf319e233d40ef8fab0452038c39e87d7201a172c9bb8cfca75f0af4239860aa4df0394273402783da33cc0f28cef005a009c9d7859f03e249bc67d53af89b200d49d28f2719f54e9624c842482830aec68282b319ea07c40a04e9d81f63a72936c47507c2112a8c7ccf907be49b28c6c245274a33d2453c8a71977091c67b48a79a0603d467888a7197633ec220918f1d7e44246798023007233bc8bd81df23194d1631a881e997733c4681858b19f210ac1ef93bf1a02120c20487991e4a3cf467988a719ee0934127819b19de32ec67a45ab83be0ae467c8cef22f60134143939f0b56080a8c6d1790b0a3cf439a872f19ee080c127918c914f34149a28d0319e216249d78cef22f6229c8c284270e7a1f542e1868f0da14ebe68180f500a64424758844119fe4ebc67d53459a0618c49d648a799de45ec453520d887233e28c7c49901ea019c8ae4cbb8596024407a8067197633fc9dc80d49f5721a42c5858919f63eac682422f801a003c11750d78112077c8c7506b8c661bda78dcd05090a121c67d8c7589de3402275c56121d507c6044859f19f6019468180d7018602fc06080bb03e2317c07c80f5278e33fc6768cf508ee18d415982871e36063c9de8d0083e3076c0fc859f19f6340c06b803f086601d437086e303e21cbc67a828722f6080a0f8c0ff19fe07c423b847b19f6167c68241f181f633b407f8cff01ae02fc01f8585011207c467d906b09b213ac15d8d050b2e167463a8ce91e4f13849744c7586ba053c27dc117268913ae02f880f0f8633a40c58ceb06ba435a0f8c0ff19fe00fc681843b276216140fc86e10dd23cc43dc81f119e2167c6828d03087618bc8bd85c483e3076c15c822883df3c9c03a414181ee317c01f80fb19da03fc67f80d7018206340aa93d919e2050423a847709f633f467d823b115a0d1c26c80711e5248320a0c0d701ee317c07f8cff01f633b49ec8cf102aa063401f80c3018207c467d81ef04760d1c03886e10e1605041ac835f09b24b520f8c0fb19da03dc62f8155031a022402f80ff19fe035c218905d09c231d468086e10f860aec91d41ef81ee317c07f8cff01f633b49ec8cf103de07c401a80c309d6109227dc47508ee11e467e8cfb1a0213ec45653d981120ae498e880e9f3f0554480c14719d10996159828712023e7c13253b589b213849da4fdb832a064c0c78ce919d63f6c67653d78866340a7c2c4791f094f5621e8cfea7a711ec67f53d18bda3b1a9e7ccf7047e33ba9e6c5c905054f2e9ad8ceea793004c11453c780ce03dc06a4fbf856a0ae467a8fbf19e54f1698e90faa7870fa475053c1808233e21aaccf706aa33a29dfc0f51d454ef60c4818d031633a467584f3022a05229ddc1a702914ee60ec82b508ee03ac24d84951a0233f404593b919da063c9db918ea773022c23b806527464ee43cc8f551e4a3d5c113819503260d1c6748fdb19d54ee61f28409276f162c68153b5829e33a2937ceaf24dd136e24184db1a014ece00f8ebea763039403a53af99f20f7c68285470c5e33d4125926ca75b33d49d5c24f19ed4ea6075863509514e9e2c58228a74b151c68153a3885233e29d0c6bb24954e7e14382dea73b0d5467b526d8b0e33e48bd842b21b249b42e247fd87ca1ff43d08f5521b210ac67c43ef89260fba9cdc35119ed4e661c280c305320b2414a8e3106061724311862d0c0a34128edc08923b54e5e67990d119d5)) (q (ReplayFast.packedGroup 6 0x11cc06184090fce38126a6c11519d6021c0578473016633c403180b91e6a1c043d186cb1a0a3d5c7aa80c30206007c0188cfd1a9a0a0c1ba81671a02125c2468cfb19fe163c1f28fa70812381662f84270101353667e8473010e02bc03187010f46172422685151a02125c67d83e508951136239844c8d9711cc08180310932126c24a8cfb1a0233f428a816707ca1b2a69bc5d50ffb1abc3354759804a00ac00980d70b8a03542478cfe8e4b1624681471f822e045424384850902340467d8cfd1dae22b2366c117022a00cc012802b0026121c23d84851a0233fc67d8ac11dae4002059d39d01651686242918d18be10c436685998b0e340a059c119022e00c411d80b319f60d762cc85a10cd502ce08c8117006208ec17a8d050b0a045467580af06ba32ec62f80b3090a040c01885c519fe12242468cfd1a02340c1f28515086610243fe879319e61c7c3cf81670d97113c2d5c375279902ce65d80b318bd0d7608c8117006208ec17a8d05004a00ac00980d506ba317c8c680f919fd0d7601580250026035406b8119022e00c411d811519d602bc059c2f51a0a12142c280871a0610cc3ac86cc815f0ac4059835d1a0a00c405785ab0c3e08ea2ebccff21f603e46768c5f02aa10cc03c45aba73602ba299c033006241442cf85d5063a14ca1aec35d015d14ce8fc93a486ff009401580f91f9d02ce05780b31a0a0d7615b93b883e30dfc0a140b3815e0ac408180310166123c24c849b092a33fc67d8d0119fa07c411d834727460d7467484e107a20dfe75e840286bb00c405782b103e20d7411d41f18c4e02ce05782b1004a00ac018801301aa02cc1418cf3056633d414a81f1279d0a5617f862a816700ac1588025015e00cc00f8031255a0a5405982f58b2e353214ac03306ea02bc158810300620464269811d19d211846758cfd016616142cf8cfb194a4ba2059c3b1047502be05482b1020600cc00f8025005600c40098cf1057a0ad415c8d0519ea33cc74f8cff015e43849e38ced18be02cc1ba92ad07120dfc675829504fa38c41738cef0d6a18ac01f8d010a920bd408c84d319d211840aa8cfd1f2238140b342f5816e412c67d843122f90a5667882bd1a0a4ba467882b919e60af468285d919fa1724059838919d60dd405b81030a2a059c39287a3089902ce67882b519ea004c01582b1015e4f1c62f802521c233b406a8e9f19fe0ae467982bd1a0a02dc054803300620a0c77285d705ea0eec18e91f90d6a34dc30f8d0102324e94674939119f502be67882bd1a0a125467e849919f60f9424d8d01004a3a7c67f82b919e60ad467a80b7016602c405782b1020600c4311827d05060a541ba838919de33ac0ec851502ce1c8439286cb0f7a00fc2998c5f0a9216aa74fc2bd1a0a004c2478fbe9a6f1ac42eb866a92331adc32f85dc89f311e429680131a6e0d4c7b88ceb029a045c26784d909ee13e467d866b0862246467e851508061e5c6ccc7b10a6d24667b8803300260d4c0a68d37123233d46cc8d05057a090c6784d99892a175488f4919856e0acc6828d9919e51f5e1a9923c8fab063c7c247878b120af4114873d0fae4eba39cc47b090a120467f8cfb19fa024c3f945c3807e14c611e8cee887f0ad44538ced01ce12640c68063088214c42c2841f217a43541ee8cfd1a0233e488e8787087d14c615a80e7031a076411487350e723c943c487b10b86340423c91750a92476c0458cf319fa176475b8ed109b2143429845c3893213bc20e8cf907ba10fe69d8d02844b0b147b941a7a342101a013d00707d211ac80383e925fe3a7a009c027002633fc0c4ccf9086a340a01cc43b1a05009e0098cff004e11e40d340279232317c01c8cfb0882004c67f819b19da06a468085490b8a089421f802719e2062406880bf22120204677802303b2107467c8f23057a341468187d50b8531ae01180809233066c676801319fe17140d48d01034a06847608ce919d643a403c86e702f640da2e2c0e501d217122d5c8a719d908962c2803919f6089462f84410b551f5601c8cfb07d2009c67882b919e606840d48d988b87004c67f802719e2018c0c480cf19fa0f8425287a90f4e1e943c5879f0f8634ec22582b9056a33bc2e48cf319ea079c14a827c8b5700e467d8013217a11aa112c5ab004e33c41128ec11e9a3d3a2d5c18919f20104273843f810e0684675403980724f8a102c429202900e601c84e1034d00e60098cff033633b40748477004e33c40318189034233ac0438039040a3d5c7aa93a3081908160138cf1056a33d40098cff033633b423b80e920ba081201cc027276e33c2009c03919ea004c102d3ab18bd00e60098c5f0886034405f8205004e33c415a8d030026317c0678081221245ec94a8021004600e467781d9087e08a439a872f04060a141438cf304fa17ac23785d90bb6341495b863118a510fe2c2858b087d08160098c5f114e33b4073802719e20ad46818063031202fc316935b19de08140ec808122f64b0c0118919135e16ac3aa87510e6e1f0c11493e50b0a10fe21f8cfa8b5733b4073802719e20ad417081b5149908163168d0322f6009c6788cef03b20b4c129801318be229c67680e7056a340c05f8cf90b5601342158cf319f602040108023087e161411487350e7a1cdc39787d50eaa080c10285c305c2) (ReplayFast.packedGroup 6 0x2cc1a3806319d202bc009815519ee33b467c8041052a33c41178d0509ce0f2c87982d101120eec08f838919e50a560578e8519e60224273422d81660d1c0318ce9015e040c00f803101a6030c23984970922122c24c823b1a0233f467f8d0519e2065404585c519ee08b43ca822f01023e8462f815519d908be213844109fe317a116c48b19fe17140318ce900c211cc24b8d01032a02bc2488cfd01161f0c37080b30066136409c84210882050e67c938318bd02ce0318ce900c202bc0818033016611cc24b8491091612646808cfd19fe34140ca808b0b8a1c047b587af09b2050c21084271a0618bc40f41438166125c680806319d211cc0ca848b19fe1714057849119fa022c03086ff0f76126468285851a0618bc30540b3803e02cc1168cff0286317c07c8080828708bc67a822d19fe00cc059841d099e136420f806319d2040c00984ef1a0206540a18ebb052a055467b8ced21f63d9425c83d307b2405a14ad3df0b0a018c67480af22d233c41ae859f023634146758487191108be1168cff006602cc20e80250056004c2d580ff044a3c6a116c0330166107463a85c5006602cc20f8585083a133c26c806319d202bc081819508f23dac043822f19d633c408d835c816708b475d86e70882317c2998cf1052a33d40598cf8852b00ac00985ab05823ed43f98739052a33fa299c44118be08b475d86e70e263c9421380af0d9614cc67a80ab0b5514ce21380af0a6601d2365c1c10a67001c113422d80c633a401980130d9602d40ca818d032234046768ceb114e046c08e8c5f0a6633c42778425045a412c87d816782ce3412116c5ab19ea02bc01984250b0a412c1168d050e7a18cc9ba46cb884e018c67480af020600cc012802b028604f426c8441084a317c2c28155087a33b467b8cf919fe340c87080410b8a4c7467a86cb0c6a33c4273859f06a2193446c46cba0823ce22d5c2c300c633a40578103004a00ac00980d50fe64f1c06b80fb19fe317c6768155031a04f479f8ebb00061b9c01c80728a67018c6748033032a06340c88d0119da33ac834811b06ba13bc212444fa2ba33c214ac4751a0a33f42cf8533052902ce8318d0280c702cc03182ed85a23412031c0b300c60b0c67a40638166018c1668cf080c74f7c176811519d6021c2278d01090e018c62f872527be16aa306d3df0b1e16ae8d893ca80c70bb4031811519d6021c0578f571eaa1bfc79280130b5633ec2c782a31e72005c1a3840f09b205322d5c2ed0166034c00984ff084e13dc80844ffa3e6340a227c0af0026113c23d848509021c7c67f8cfb19fa161427f93c319f2317c68190630dc23cc411683470299113e176844e8a4b109c7dd444fa7be11363038d0285db02cc06980c1022a33ac05780250056029c05a8193031634046768eaf114e0b346828c5f19e20b8467d93d719410b8600981679f56340a059c11519d600cc012802b002602cc678844d01aa035c1708d0502ce33f41768cfb0a4a33b407e8e9d19ea113c0c98d0109fe1074213927f1a05113e01580250026113406a852519da43ec1708d051d3a33d4319847b01ae02cc678811519d6021c22793808a4b0b8468286cd022a33ac0c5844f02ce33f41708d0500560094009844d01aa035c0598cf100c6021c0578103006600c405c86ff1e6a1eec8ed860d19e61724810444f85da33ec0b38cfd0b0a13dc45642ed82ce33f41708d0500560094009844d01aa035c0598cf100c604546758087023202bc019858f090a1494676818b0dfe0bb43dd8cbf0b9218320b3c2e11a0a00ac0128013089a035406b80b319e2018c08a8ceb010e02bc08180310902113c67d858f0a4a33b40c580b90dfe0bb48ed8f350f76340467981670b561832292c0d7114e43ec9d18ca118bd113e1708d05090200ac0128013089a035406b80b319e2018c08a8ceb0232045c0578033089e109420e85850d06109c33585611a0648e489b860b03161f9467687371d3a08a49808cf4889f0b84682848100560094009844d01aa035c0598cf100c604546758087022e02bc26c8ed71a02064c28a8d9901710bb60438f39068e3fc2170c02b004a004c22680d501ae02cc6788063022a33ac0438119022e02bc081803300621ac435a866b1a02064c2928cfd08fe447428a80b90dfe1c043a88f350f623c943d181670a6e0dd426c844f050633cc8ed8f1f0b0a0d1c31583bb0c5a0ef417682e119e9113e2e48561089e4e941f28cfa8a4b175465f444d816633c429286cb19e611cc031811519d6021c05786f919f6125c24884991a0233f468281930a2a172c38087a308991be66a68cff016633c429286cb19e611cc031811519d6021c05787e71a0a126c24a8d0119fa064c28a86f88fcf077c239811519d602bc00f82a30b1e1cf48ed879b03261f9c68083e5092633f26a6c5250d9633cc23980c3016633c408a8ceb015e00ac2459013091a33ec6828d010b1e064c8ed45258166045408c80130b8a1d6467f848d091214946a68c5f01c6038467a8ced079e3d926a6cceb0b8a33fc2448cfd091a340428a848b1a0a169c4538ced19e2171467f848b19f6163c53381b313891b2e36587d719ed1b2e23980b319e2018c08a8ceb010e02bc00f80b90dfe3d5c3808f351e4a3d543d186cb1a0a3534248848919f633fc2c793950fcf))) (q (q (ReplayFast.packedGroup 6 0xd1c018813f19e20b3411d811d02360bd41af8cf3011234142c2806319d206540138cfb09c201840578103004a1e5438085a10f3633fc9df87fb05da33f4471854d19d90d7e86886bd22cd02e609f8cf1059a018c6748195004e33ec27080b319d6047408d80af020600c41e887150f3602e47b58089011600446798cfd081e0e242c291910476176c1af866a8173009c67d87591a0a166405c42ed848e340c2198c5e827f134c67682ed19ea009c67d84871a0a163c0318ce9015e33dc09f80e1089904fe0ca84e1027d134e1768cf501f6004c67b83c90395121e1768cf500260b1411a84871f7233b211ac0b319d600cc0188089011633cc11a8cfc890f0bb467a82c50eb2018c6748195004e33ec27080af02061e540aa88e3089b093c62f44258bb231e220fc58f027d0bb69ef806319d206540138cfb09c202bc134d3b7027d08d624a85d9050605ac230413fa0f2226c20740b3816604fc682806319d2021c0138cfb015e00940158013058a1d6411a80d5278e03ec07f8c5f19da33fc0aa847726964ba211ac13f1a0a018c6748191010e009c67d8061015e11cc24a849b091e1c0467e8d0119fe1e6c11a40b3827e34140318ce90322021c0138cfb00c202bc67a93df083e1c043cd80b3092a126c2478cfd1a0233fc11ac3e509c24e8c20340b399ea4f7c0318ce9032202bc0438061083e1c043de8f871eb20bb467b8347046a04fc68286b51a02109467980b319e2077c0138cfb00c633a4270813f1a0a0644057803300261aac29b850d0a2a33f423085c90ba609a41ba83bb078e1a82212c02719f6018c674813f1a0a33d435a8d0109c24f7c0c880af010e018420f87010f7a00cc29b850d0a2a33f42ec8460883f04fc682802706fe33ea176ccf5046a02cc678802719f6018c67480250056004c176847308ee136c06a90fb18be1fa467642ed99ea4f7c09f8d0500c633a40c88087004e33ec05781031e4e3daa11ac2ed027f02cc678806319d206440138cfb015e163c242841f004e33ec0598cf10b1e018c6748103004a00ac009813f046a035c2e293df01aa33fc67a848d091233dc6808cfd07923fbc6524235804e33ec24280b319e2163c0318ce90322021c03080af0dfe1c04792879b046a109467a860d0546317c00b8007081e04e479b442580c633a40598cf119ee009c67d8485032202bc04380610dfe3c942c78249230a33ba11ac02719f612140318ce9032202bc04380b319e2163c79c413f804e33ec24280b319e2163c0318ce90322021c05783471e7202e60138cfb00c633a408180250056004c06b85c501aa33fc24684891a02419467e40b3804e33ec0318ce9020600940158031002602cc05c80d70b8a4f7c67f8cf505823ed41128fcd047612246828d01068e33f4681858720c902e6059813f00c633a40c88087004e33ec05780b91a0a33dc1238d0318be161c7cc411f891a151205cc08700c633a40c880af00c2057c059813f01723aec0138cfb020600c400982cf04760d1c18e8f6b07a2047c26c8d0109a64b4209fc02719f600c42428d05059e4e6c11d40b382be018c01380b3046a33fc0af82cd027e018c6748191010e009c67d8061015e00940158013091e340c06a85d70dc21f0c1bfc48325d108d60af82cd027e16140318ce90322021c0138cfb00c202bc23b85a10e0234143cd8d03085e08b69df92e8827f009c031875901674d8c6d485a30cca047a013c06319d20184057822d0b0a009c0598cf10b3e3414681813f19d6021c0c882350dfe1eec8ae8cf50c62182a11ac22d016633c411a80250056004c06b85c501aa122c67f413f823604741ae40b386fe317c116858501660d1c0318ce9006604fc67b80a7032a06340c881351a0233b46758497079643446798f3d1e621b8403c84271ff504fe019802b004a007c0318ce9016602bc1168585004e0dfc62f841f068e004c67b813f19ea0f241dd92ad0fe633fc2e2806123b633cc8688ceb023e021c2678f231f761bfc0ec84270f7633bc9cc841c827f018c6748cf706fe317c013822d0b0a02bc081803327be109424c844d079633b40aa91691d7604fc26c841d084e41047dd444d845a10942ca859b093202bc9ef80270b0a0dfc62f91db19e602cc20f83470066007c012802b0062004c1dd90d123f633ac20e80870a4910969ef8027089a341220fc2c3059233d467993df23b50dfe0558013045a009c0318ce9114e33b40c6841f06fe33fc2e2858519ee093c1268cf519de340c8d88607010e3414675859b0b2a1c6a20fc585058608d41648cf519e233cc9ef90d6815732ec67840278156317c2398033004a00ac009802701aa0b4478d8d051d424f4a013c07f01f2009c67f84791a0102ae239806319d200940158013015605549ec8ced1a0a0b449e280d48157107c05580b508e608b42c2806319d202bc081803300f2109c20e84d9027e3aec8b48cf10b3e4f64682441f883e4c7467f441f806611cc08180b500c633a4370870b027e136481d422f804a00ac80c422d806608b420f822f27a90f6675d86e700ed08be019822d084a08bc63a43d38c6648ea14ac5c5094d08be2e28033045a107c0318ce9032a11e4117844118bd08be019822d083e109c21284d900c633a40578103045e04fc3ca8ebb000635d2117c033045a107c2138425099e) (ReplayFast.packedGroup 6 0x47424b814f1a01047605a8cfb0156317c002811d19d20704009819119d6023c03681951a023abc0b3422f804e004c0a441e589ee33ea00bc7a9094900160f28cff038202d467d806d002e001467882b50156317c9ef8013045e33cc67c8041086e139c0458cfd092243b2117c1e519fe070400b800519e20ad40558c5f27be017c0448f570dca08b667c81f1808210dc9d841e583ca02d467d806d0916004c43483d083db063467641e59a0a02d467d848b038202ac1708c5e838311cc05a8cfb00da004c9ec8d050382340423c847f19fe33f421e8f47217a186425c41c1a7b248ea08ec0b519f6009c0099186816b009c00981c1016a047209ac347004e004c09a89008383001467893b70156317c00b82b527be10fc681411d83da04740f6806903ca11f40e08cfc83cb005c0028cf1056a4f7c13441c183ca33fc0558c5f00263d1c9eb8017000a33c415a80ab18be4f7c6508d051a060b2c2c58cf31e7a1cf4798879b0dc2102c00481c083db005c0028cf1056a02ac62f93df03da16140f88d051a060dfc21f41f183da16140558c5f002e00146788ce903ca33fc15a93df00263284242841f03c6476c2708cf31a02123487641ed99d2005c0028cf1056a02ac62f93df00be07b4682858f090a107c17c8f231e721f0c0038139238907b600b800519e202ac62f8d030b160be440892e883cb005c0028cf1056a02ac62f93df086211dc9db8e48800b00141638cf3059e341400b93df0156317c681863125ce33bc9f082a8800b01ac009800519fe3d1c67e81ed03ca33ea0f6c00519fe01ac009848b03d907960028cff00d6004c0f28d01091a07b643480d483cb001467f806b1a06005c0558c5f002621a406a848f1a0a161c15b8813029f08f467b400580d6005c16980ab18be004c6818869087603540a781e519f6151c68281ed0936125411d8d0119fa0d1c11a835509c207c420180050f361bac05c414f8156317c6818017004e004c1718cfb0b3e125c248841b1a0a340467e8237029e08b411742e38b0a02ac62f843b002e18d49ef80130a8e341424d84950c42340467e8fa70f323d543ab87a9100a33b40e983bd11be0b8c67982851af50aa6159939e847b1f5c116c19519d108ae02084371fd5005e00b8cf4817310c49d84017802e340a059cf9f19d9005e227801710d2004c2c4858b1a0a33ec16282a8802f02ac62f80b900d201ac0368ce9016633c467d843319ee092467781d9007e01d437087911e62005c1148d05016e08b20f7c22b007e07ba05cc44f047a3414055801307aa3ef467980b91e7a3cc437080ab18be483405593c118bd0f5615e88690156317c00980d308e60f5421f8cfb0fe6125c2488cff1a0233f4317843b20aa1e1c0c981df19d633cc1c4910f03b233ba21fc4331c910f5605580b8847b21a40558c5f0026018c1628cff01aa171424c849519f633f47d387991e4a41bc01f8cef047a33c479e8cf30c460f3e887829907120e14718435f856e3d5a055d3ad26b60f54682886900ce0d7c67f80f900260f3c24580d519de02ac68193df03b23b2c14382c919e50f56434806706be33fc07c8013079e122c1e843cf86be33fc07c886900ce004c1e78fe51a090f4616880d4879f33ec681863126b6463a1afc0ab1a06009c00983cf19d20d7c1e8918719f50f4615a8477085e162c9d487a91eaa1cdc80743cf856a4f7c68188a719da06341e78cfb08ee10bc45043cf914e33b40c68d0327be11041e78cf70c0e0934682843f19dd0f3e23a847919fa1f3c680435f914e33b401385491f123402161c47708523f4a151c18f19d907b6682849519fa126c68093a307ca022c03285c508e6009c00981ed19e60acc1518f571eaa101c9da84e106a90a8e11a8fda83cb33d431a93df093212446828cfd054607940f68cef0e8233ca151c49119fa125c68084991a0a08ec11a93bd045f10ec1174235832a0d52117c05f01160adc239906a844b00e42778cf9115a010467e8d0322ba33d431a8fea802f3cc43c882a3002e43620e8c55b0b0104fe88d8cea823b13640a440b998be02ce0708ced27be33d42e28cff002633dc1ea8f64815f17b4157406381fe0892013c033004e33ec0598ceb023604740318473090a120c23e8d051a0233f428d8d3708c1018e05c8d0100c617149ef8cff045e33d2031c02719f6018c674813f19e202e468080b319d6009401580af031a33b445386b518be34140e8906719fe4e4c67a9115079e1dba0e8c0c107520742057c13f19e2009c67d80af05860b241688cf519e6341404481df257502be057823506be3412057c13f19e20f441a3802719f64edc09f8cf1016633ac0318ce900c202bc01891db1e4633cc0ec8389219e4344677910f050a0ef478e8cf487a302e4680923b027e33c40138cfb015e163c79c835f804e33ec09f8cf10b1e17ec05c8d01016633ac019808901160be46798cfd0926146c23085db242104fe16680b91a0248ec09f835f18be009c67d915d25150d7e013918d19f50bb62498f74827f02e4680813f016633ac0138cfb00c633a403080af004a00ac0098cff20ce123467680d5031a03e462f815505da13642a2850d0a363e5c67e42ed804e33ec05793d70df504fe012802b0026035c2e280d5091a33fa05cc13f19e202e49ef93b8817302cc675852d0172)) (q (ReplayFast.packedGroup 6 0x1ddc1bb43d38af6409c2ae922c87a3043c0cb816e879704940ac92df1de90dfe8228420800f001c62a837f0b7e16e4629437f98aa0dfc62d43c98bd6470a1bfc56d18aa31721b1c03504f60a041658cda86bf116c81243598ad206221aac04701b605e46f842f787121462175c93f0afd0b8e2f6827307260ab2170c1b51aed0b7e35d82eb0c390b3e2bd92bf127d0b1e36185f305ee194a154c6150c250a8e6348f12853b15fc2c186670d3e0d0a14ac1b5024a47d2117c66f185208bc3398b5f253a309c3388c11052a2fcc2df83a7179a27048b681b514c50a660da916c852b105c11b85a684d31a5c0ac823d8db6202211ac5630832168a117c5fb045e08d411e86290c4e185c6168c2b125a19cc5af81dd0cae19541dc83a701aa2f3413482d305b22b140598c27013e099458b914b03f20a9412e92030b9d09a63398b5f074e2f34970863884cb0e641078d40849309540fc8ce6847b19bc61442358cde08d46168617185108d6338866f0ce619b42dd85c118522fcc6088b5f184e105c11b9192845f19bc30f8c28845b00cc011812e844f024c24991128027004c6988d25050e34b2112c9b70a4e26e210dc1a325b907b62fe85b70c6d079639181648383115c20983f28313116c8144167843604b41a1414f9cc607720a1c0a3018203cc76f827c82831a6c09fc469027b11bc09ac0f3014502de087816e816717dc10991d281570b4488b403f81ce0d7a013c051205d004e0098e3905163832009c28d05123822007c0e9205900261ca8362800f30146048c0b181d001601f8cf122ba009c1a3803f19e2002467480ab18be003c6768155000e02dc00280d719ea0acc0098cf319f63a142c2905f19f1009e0048ce90156317c0078ced02aa001c00280d7004e02cc67a82b3002633cc67d8d03086601e488d86e11e6633aa059c03f19e2001c0048ce9000a02cc67981410a6102ce01f8cf1001233a40558c5f001e33b40aa800501ae009c88d8ceb0b863d4a01fccf7000e0af46828005017a3a7c67f80ab18be003c67680b7016633bc01f8d0308761ad4680854922f902ce00382b5049233d2009c007056633cc15b8d05056a33c49cd8e92800f001400393c5000e02ac0a18005020204d467e8ced027a33ec0048ce918be004c67880b30dc21c2c798843d1d6e42f426c858527921faa09ac48108fe4bb2059c13f0165004e9e7800919d202ac62f8155028633d409f800501ae03040098f910dc21cfc0a7813519e5053e37487570dc21e740a18cf5027e001c09e8cfb000a035c7428e930b0a3414681863105be0a146bd85c90c09050e00380050182004c07f8739260a33fa09fc007068e4e6c678931d001233a400280ab18be33fc87d80ff19da1fa467a413d890a120c976403986262062003c007001233a40558c5f02aa33b4007d24719ed001e0048ce9007207b401c800919d20654680800719e2003c0a7813d06b204fc67d800521f602ac62f928b247504fe00290fb001233a40ca8d01032233ac0558c5f044a41a41ae413d800a00e40a186e10e7e0024674819119d6001c678800f029e33d406b80c10156317c0138013223633cc9e7813583b6099201cc00f027a0012007c0270112021c09f8cf2800f0024674800501ae03040558c5f004e004c0038cef03b200e4370873f1e62089c1a38cf7001e059c67a826519e604d41e58ced101e021c09f41358156317c009800719de076400280d7018200e43708f31044e0d1c007873f02ce33d41328cf30452002467481c121a246bc0c88cea801f0024674800719de076401c86e11e62089c67b800501ae02ac62f805f02aa04d467687c30796003a01cc00719de02ac62f803f001233a400280d700e201d40aa8ced007243ea003c00919d200140558c5f000e055467690fb03121b8411641898156317c0048ce9000e33dc0aa8ced0796001406b805f1e62003c3e18135032206541138f1f19d634040eb8cf3219e0a6414e8ff4801f0224043800f19e633ac6578226800f0024674800501ae02ac62f8189077a001c37381e50e5a33b40c68f6d0a560722003c00501ae02ac62f80710286000c00341e5879633da0c4c16719ea070400381430dd61ebc002800919d2063467690fb032a34040c483d305290626002800919d20634676818921f5050e002800919d2063467690fb01ae02ac0a1400782ce33d40048ce9000a035c06180ab18be017c3e18f571e6e47843708737000e136403c8229084e10042c2842319f507060048ce9000a035c0558c5f0112021c0568cf319d632bc39d4167801233a400280d70156317c07d8ced031a1cec67b83470792053c0448087272d053e0048ce9000a03ec676818d027b035c055937718bd02ce67c80ab18be010400280d70156317c013801303e201c487d80b2823b04f47948f90816b152429a40098012113c002800901f633b407f8cff045e13640558c5f09ee13cc67d8d0108ee063c0a784f919ed002611781e500121b8467a811d19e20ad411784d9276e13cc05a8d008013009c009814719ea0474678822f09b20d1c00484f31a01002615a80ab18be0014241814f031e33b487d93a301721b2c00490430e79053e00280d704d104760138013273a051a05ac4830f22001406b80ab18be017c206840f0862004487d82a30f85001605a8cfb000a) (q (ReplayFast.packedGroup 6 0x18160e981e30492246c6528373123e19bc34a88010eba228c3b883b111c109260e982490c0a48841b78ca48c0b0774281824903a60174295836f10fd0926124912103c61a0c8ca8605122e140c4914605844601ac03685a70bf6181428189288c0b16ec34b88070db220f2111c1e3121a088c660890e8493078c036806b00ce3a4440386d90b4e17ec30291210d0624748ca85a9122e153c90285bb05a60922302c06b00da169c2fd81d31d22202c3c188070db220043ae91210d0646542d4854f0c0a0ec442081f9112620f447883651efa22da449c8eb06ca3df4458484190aa01ac0338840907b01b403385bb271218da302c8551d22202c3c188070db201ac0338605107a21067828254907b074c347837310aa083c41e8955254e224a41ec1f910aa339c2dd887911ae20960da90fc8c0b074c347837310aa01ac0338841107a481416c82d3220a2092288c60504a9042e347850a8033042c288801899d719bc2fe860a99d317ec9644cbb8242432a053c0a700e525361cc8d8483a7074c31fc82103b9074e0e9863f1227140c02e41d3819602f40e9863f233a215403480672336140c0ee81bf1ae2244c495813909c223744a686b3232d244e0ee81bf21fa244c8cb866d212918fe8ce885503c648848d68831036a18fc87e88c298e314ac8d6463f8c7e078c036806b07821dfc4018c710d2a19bc48d4caf8a0e0172652c50500b918ee24e863a994317cc9bc4c8b8bfa18da42ac1dd0a562152644c3c90cca4282642c5510b5e15ca49ec4c51d1d0e2e335838b127923163388673118931e6295886a98eb30042de8c50936b124c24a921491fb26d467188fd1ced26d64da91a519b131a6186830915d9317e30f8d968ed71dac1a4481d8bea207262ecc4104be2e82002c00502fa05e46a84005800a05dc68f4c559fae1b52607c08f23c5069e90a83ba802347bc00881a6890b02140458d12881b12142064c0b88ea12947ad809898133fe43c944a988f618cc2544c058d2620043ed860b050e173a0fdc66f03f50ae60928c6c84cf2f0452981b917fd077e0ef82b904cd29ce1cc9148936f03ac21a9344934f021c7c749a583420e1c8ee499b817e034425c4901a2661a4247dc1ff10e523d603380511e8901c601e80e102ae01c2471c0ff097111360fe844c86171aec18548df84e60c3a463cd830a89226e13885691c69206613881f6872f0e5c94341e182be07821cbc393098a29dc1cc8a1114660c241cb8a4509ae04848668974902f14a458e48138a562c823f2c8130fca141494348138fca334440c8813102e14ac7868529045d205e40c8cd110261dc43b2880b1136231c40b8696918f206466888130ee21d94405889b0fca1a7c34b8f0f10d217042938a670e0229aa44dc7e5113614ac28188a78a4e2922450ca6f0a52309a44dc7e50a0620ee525852917e520663f2839924cd205e2df85b914de02cc53841e183c20f02409c7e5072641f2408c02b025d203e1038211006d1fee5d285b517451fa65d3852b14651f9e6ca8d7d0ae2363a3f2c39707260fb634e853b1c7a1a141f687e48f0f35544748d788bab4774776816c8b2b2c842958a0a87e336d46d38db11ace1fa464543ed89961a7429d8fa31c7a1e1c1db83b90a3a125482c83f10baa05b4859803107da16542b591190c551f960d08ff28faf1a7c39d917f08e1195632a8bd714e606d44e647bb939e269c0dc89728f6325943d1ca35037e292a3cec21325851e1e2658e3d246a06848ee4777a2be1d66279905921891d5e08b814a8dd3199c3318669224a464463c85a489cb19c425e852f0d224bdc272460783161ba22cfc5610b3d03f607e86068547085c15144db8316136a22bc483277d0b7622b90b881bb037416e468988fa3b6a2e2c0ff0b89081623b8204846b1a2411a41678732059a3a8c0d911f51d0601d8c848e7f1a2440b43fb82ee0fea052c5e701491cee22191d08e731a1441d47258bce3432391c08511e905d60cf81748e3f0c749a3471b8ce249a2389c0dd1e951c0689093068dff0c6c94646fb813a47aa10dc51b04351be602c8efc8dd3036c7e146cd8322266a365c47f0a923674993880c8d530b2c2ec90808cbb10ac8ff46558caa06dc0df8a408cab48ac4d24621896a194a30ec66b1da6135a134c13904d11866400877306f1140626185008c2714f481c4239847207da306c30d1de5182e88086928baf10a42eb4607891e02aa302c2d31edd0bae10582ea8bcb131c11684d68baf15442d985908ba719bc3a39244865b15d489d832c8b8b123c9f445c388b61a6c2f185e10cca1aa428e45ab8a7e068429045a181aa14f431185210a3a414c33283a1076243442f2459f8c3e41842f285ed1d351676343934e8b3304e41e5458184f207da196c309065915fe92f906c8a9b37446c081551955151e166823a8a6f0c343fc45358a764862299c477094d14c602383f7118e025a292c1fd0f8e1d747a085748a33062433290a689ff3f7c80444f989e622f217ac2370b3a0bd4788832289bb00d494c44db82ae1372269c22d0ad63ba4010812e890f154433a865c8903131422d81d19c22135a0a1c55b031217d40e8915b03ce015c14d8142889f189c35b444d8b6219bc7b0443fa08a107220fc2cd203d105e23f90f8817302e423b91b88817044c90d43d58b9e) (ReplayFast.packedGroup 6 0x292c2f8890922dd1b1e09087f684cf1b1c2958bff0d8e14ac1338bf1179621e43e08b0b11260c1c55b81fd2302230a363c26717e22f2c43c87c114a62804183889313d61b1c8c0914d149d1f061a386bd07420db41ca8505106635cc9bd87c11e4229442958bef135a2adc6028bfc94a3259452389eb14a2301609c8d888b3306dc2cc4bf197e230066038a5297e321e41338bcb180a36142958c01116e2fc26c2ca5523ae280433983070d263c2c40089eb0eba3b1c2f68a511aab154c9754c05979621e413386bd215e22dc2f58d550a5614a46008ab717fa2fcc2dd86730aa6301474c4d5594aa475c52589eb14a219cc293855325f62924602cc050bf63e8c2854bcb9796099a5f8cb0b00ba2ada5e5c3a71ae92d2e09588d7898633b2133c2671aa91ec626a812b1795099e133887911ae073c28287b1180e19ec35c852b135a06d4294908d17e62adc2628bf116160e441898fa5224622f41d8836f16951ec646b86b910f2099c5298a4b0f62149c8468a4913d613145f892d91401360e0da849e9afb1a0c5e5ccef0cd5099e5e5826723392d2e4d68bef169206d498d48d791ae21e46be8b4b11af293451a91d711ad099e133836917972f2c43c91d71afb2ef42dd8c078a562ffa5e5cd5511ae2d2e5a58bbd8a5630025a5c52b053226b246bca55149645bc4b24879949a14ac5fc426784ce141443c8a3513322eec59f8bcb036e0f2c96c8afe90f335cc6ba88710a5626b446e836f161521c652589651a0a291a133c8d704ce301c5de8a4d17f2488c5a5426790f221c41338c0e91af142c60788d71aab28d42958bba91af35d46b9869710021dcc6aa88d706f135d650b852b169135ce514852b1719355634b88010ee641f427183791aaa45b26b6c25f20f535a60d48d67a5420eea607cc0f18011dde29d87769aab05ec3d84267a1fa16ec1334d5385ca0bc406a4d51a43a11a26a6c199029935162a080d49a6f0acc70c4d3190d231e2227c6850a82113a689d2df02b1343622888e29a0f4a6c84c4bf183fa2e3e24f87430efd26be5c78bbd17f22d2c5f889af1a0b06fc77c860c90ff116c43f4d0396163c2c55b4d018466462a67fc25704a633f607b808099f743d421f4cf98e7231e267bc1b50b3133d61c8901699e71aec85f4c0f8a56295200dc01b181d1be600d86f8901f006c40740fd803603f2678c01b1f9113fe00d84fe844f006c113440b8036102a677c01b1b8133b600d93228553006c1544ceb80363d1a031c01b00c502ae00d80aa9983006c98c4caf8036487a652c01b269124fe00d893e9943006c6c94c7d803635b263cc01b26d531c600d9096859f006c1674bc380364d0a5e0c01b26812b0600d8ac096a3006c98a495580364ab2495c01b1f7924a600d9114924f006c881492380364382173c01b05cd247e00d9074923b006c833491b80363aba48bc01b2031244e00d8fcc81ab006c06a4037803600da487c01b1d1524363808bfa921316c43808a4e8fa31f6c3e848f18bce1c02475c1391af123862b392cc8b8709cc2e145a19dee49421afd25925b22d247f48b0a83c7006c2f886bb0c22408c22d835f03c623842d5826d05ce3bc42d048e18be2184422d835f05920f9a0f1c01b01a6030c06881e28eef1a143bb48dd836a049449348d782be38f2462c55307ab097c1ea48c3a29a2fea45bc5f91d8d121e3b284869163199c18a8ee50149228e35d8ca0912717e491445ad9d6e16b243fc5eb23a91c0e2958bf28c731b64381863890f32d3c2dd8b5090e32f042dd8bc290d713bc2d34845829e211432448598036179c30886bb0c92053c811901912312156179814e908b006c34390190d6d21067388e6b0a2a36fa236c6670d6a177a04ec09d08d920c64188389214d20c62f5845b0d6a1782290d0a10cca1482412c1210071148622d818912121482363ca0103fa29322bbc5ed04e6170c845452d861619aa27dc321062604ba185c01b1fbd0bae30f8d448447006c99541e388ba16820eec49f25a64b220b8c5eb22d5053e2f3830a823b187c8b340e38bda1a82065c01b05d502f62b0861f0bbe1a6c8b3406d81c60472035c38902e101a60868148804b13ec0a4401b80360094111401b80364b646574025829e0e8400d81dd0d8e14bc284801b0d8e14b4065802502da078c715890e80cf155c6b9401b803607742818c7080bb16ec785401b80ba15dc00d814f06d602f441282ef014601b4034806703c601ac422892b11ba04e46c88c7d1a0e00ec3a086e30f12363c31fc3df07ed01ae4628695100e1b64035863e85470f7c4a3406b829e0dac05e80cb00d601a403381dd039a15348cd82a30a5620940a782fd05a621e443592050bf6163c6a98870904b20944188912907b1b0c85d4831829e01ac033836b04b12096412922103c6053c1b388c30ce620c41b588a3126e2162412c06b00ce0962099c133068520862f890b68c0b17f496445118bea3a921e1c5b519d5092601d917c83a7022c0438d68829f09240ee91c903a614240a7866f03a6244c0ee83c303f2085c9328c7887870774410885503ba01ac03381bf0a21074e0e981e310aa20c41e1836506de230c48f882523590f0e12481d303c6246c4518ca506e6181409081e3123e19bc34a87ff10021d741d888e11efa0c240fc90cb0cde078c48b85510785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331c21a8cd4965f0dcc53dd17f04b526c65558bdf04be2e12484c52b17a515e650f852b16d10f4e2958a7a8427097c89640098012476400488691212082c10c890f0426135a1d1c241049a0d82109c009136221a4484820b04322cbc1d383b10a222fe449f839b0af2084c1dc83b70d421ab46a183a30daa0f4a5fcd0ef00112cbe2ac9313096d26ce08693ba9363084c085473f8aba43ba1d1c5f5074515ee4d889b2874721a45fc42138a060e8c00486870af6084c2888b0c8af7130c2ac933f0e7d084e2818212858f096c1a88254842700242bd8865064a1a1c4848213058d1d1629d915e858f17d48e39361207e0b1c280853b1d6a1d149164909a52a002239fd2c7121208dc39f457b8012156499f82370e7e17d42bd4b0f8a562c92586cb0f0b6a2c32587cb0f0b722cba4f5d29513d620724e5c52b13952ff62638bfb89922fb25fccac1088a2fc6456846897db086410580368af721a42bd91d28abf15742af89ae921321a448443cd878e0f325ded36110d215ee2bd86650cbe24225dbc8c1036a06e44e54aa58a562f52163c10d025e01642c140fda71e03f41634a5b896a12b406a483d85fa20f2422cee9267508f62df91de801308f40048aa50d76296c61f85b9019a2114260c4b10be23f542608a9b915a4a442384845847a2a9452d8845187d296e11e80090c422a942958a7914f616e42ab80cd1536296c74888010fb628d651a913e953708f4552852b14f221162dc8bec8c431aec43485e70c2221121d1c5f105be1aec43483b90e7233c431080d4847b0e8c55280090b6216fc06684af176e311c5ea8a711396073c0da823d16420d941328ad307623c8454d8ba2847b16c455283a3176e2f5453885bf019a00244e5850318323a4411e8bbc976f00242df80cd0b621aec1d18aa5176e2fc429588c114ba19c49968f6e895f179c2574bf18b7e2fb628180cc976f16c41d18aa5176d12be35d88690c2212bc3244bcb8a56296a5dfc52b14112ef60da812502ba12c47ea806f115a11125dbc52b147d16b60fe8dc6874b01f422243a3801216b417e86c3176e21a41d283a3091e12d406a4bb78be2194a2d6c5ad00112506269894087cf0f9c2f04b91898a38425c4c90f0cd512be1dc83b7095d2dfe262866a96931a7c9b244b7921e3292257c4af096e035259fc1a9166b0edc06a4aff8d3e4cd21d6c3ad075e035257ac7e50559245e48b8648935f04b44d74ab78b4e169424b937e954b002448ac86912292a6e12f8ddc94a314a46084a4b8a56259a51ac5fb0b9a111c7ea498f898a263a514cbd30a5628f2363c1a901a9002636385bf019a140c0044a178a5230e2004c6c70b7616c40048a171891049e24d82c501a9002636385bf019a1b1c2dd81270d1621a411b9313142e306c4e7867114520d9c1ce8009174a4dc45924a298b76273c5ec8e91036a424a50bc52b024f1b1c1d385bb14ea25cc52f8127148527ae0fc9280935f04ac01b49ad8a5230ca4d5ca3d0a522f3a4ccc6290c4e03524c7d27703d5242637c84d6905f14ac53e46c7876220bc4848a7d145e29bc53d85c1149a0e9c51e86c706ca09944f98f2104be073c4b681bf1bb91b1e5378a090a4e299428184c514b61b1c26b49098e12170406683a7105e14ac5d08bd312122c7c1b2826515a23c8462e81cf139206d46ee49098612140c60b867126de2722384c52b1885002618880090e12229e08683608e3f1c7c9a7487197f21704621482f905e29bc2948481184d1c265a88708905f14ac293848114c9102e1b5935706263b3c1048215081604ac67647c188b205022d6c5f12161138e30790b084cf05ec6bb40cd819a19ec360826686bf44941404267819a099c92c826706be03342d6867b0c260ed44a884e28b5b033496c85050b5a1d8c5f78b49135a292c67b8b0a879706d41e547638a56229a2d6cb3f10e228d21afc5ad04ce033433d92590a0a26bc1af89510c261c0c271ccf1090f17c43e0435fa4b24b6416d85050ec620bc1af8bb717722bfc5df8b3f154a12f4184848724a10d7e282925906be149c2718bed1a0a26aa1afcab717f62fcc5f78551097a0d7a417cd691ff91d8e5bf8af5171a2cd45c48b91131e2a6c2a981bf027249447f48763097620ba2d6c267019a16b44a8867b0c261c0c43cc2e70be61f0633d86bb05be294432947038a7e068471545ada4b24b6428285ad0f8214a43814871976e2bfc5dd859913311f0651a8871142d16b65148af5171a2cd45c48599131d11362a28ff286030c0477840cd981e1f04066926104cd03363e083a7179621e43e08267019a2ef45ff8d730a562adc5f98c6916162fc40fe84c502be1d0c2268e3d0a461f742d684471ada2ff2066c2670f8221a443c8bff019a280448489ea97ff1f044108266979714a45e54bf1956e2c2c0fe8f68889b2adc5fd844d16152f2e2938a4a8b5b179c30886830ac216b43924bbd819a099a484cf0b0be2242252ac52b1615294625a8cae918f3ff40d488c692cb0e6c80b49158be21c022e9c5510ba5230e48a89648f83230c3e089158a5626b2486c21504123302461c9650f831f045de88c30f82099c35d8a51122a14ac9258bf90be2340c2d8890c94a3230c13386bb19e9230e3e082670d7614ac2948bf30be21a841f6850a9127184432447c184ce245452a8a4d146a) (ReplayFast.packedGroup 6 0x8dc3418361028a24ec04680930176032425c846a92772d4442848a18a5225e23f6c8a10a4e14ac532473195aa14ac4fa40c7818e084c085444f90161e0c95340c7818e0dac1ca86bd089e34c417d83db01ea1cc23e4c9af16a20d12398c8690c520c5c261836b0d06096c5a883ed88321fb411a40c78986031c65a83130e61060e4f2852b152d031e10980cd03821e340c1801d0176031c06484b90606020472c825b094607e449d92f91289060e0c18b231c7a0fb458641838d06130c1af81c10306199c4c4855309d2106411a84cd0bf6111c36e87c908523952274c31509d126260e781c112fa289471d8df31362097c0df8ad08307073c2618e67218e21442a7856303f226bc19f83ed20fa38ec6ae8df319ce097c0c189f2919b288c5b648518986399c86383410ac626ba3c6c4c310d21e343d8c33109ad1e3626187319cce431c2b184e9935e135a268c13909d23bca1cfc3b50766249a109c21306d60e54434873106263ae49ab82091db20e7c4d784d1016d18a634186288e63084c43480298446135c0968683005218a437ec2dd1785088e1b583950cd21324263822280531a0c1d583a9158218a43348667062a135c4d7841307e6168c222807f005118a61b58ecf21560dde10a87b08427084c1bb8391196a4c4c1b28f031a8204ac5a8437784260c4c2818cb506ee131485a84d10b2b431c4d7437783822c8c34b88010f8e1f6c1bb92490d0608ca1bbc6830ce61a4c40088090f8e1f6c36d837704670c4c1c88cb52262154c0fc803922ae04b4677866b121e08cc0fb92fd0b49084e109868b062208dc1b283610a06069401281490cca0f4e09584d684ff257c29589888427084c34f827f12a242d416e812d025626bc5e18b5119de08cc0fb82bf0dfa095422085a684ff140c0e0869710121b6c3ff876710021f6c3b987c7064a402c591907d07a605ec924913103f2455c099812d0e6233bc2ca8315046607dc314827e8b2b243c2ca473190a214ac4664595809a109c6778731006d084e0e085030d2e202436d88010f8e4da42ca8213098a42d416e812d135e2f0c86342138382140c34b87ff0ece20043b987c720162c8c83e817b249244c40fc8213006a0c542b2823303ee48b415f86d504a9084e0e0869710021f1c898804d26d2201c36c87db084e0c94109812d025613544d78cef0e630f7420983f307ee111c3c6907b0e62097c131820084274da426b8cc100fa084c2228ed108d1084e3328661093a10f4926863682f7084c1bc90fd02f627b4306895a8b2b4da472983d3098a42d416e89af0662431a1e9cb2322c249241bbca2f047b0f4c4be41c18b2a070411e85bb001215e211ec23d0a0607042dd8595145e25f43398e8d10021ffc40487730ece1b6c1bb83d2945f2f2c60b497d939214ac4b643d3827225f45378a3d0a4e06fc1e98a6492fb14ac2948bd3184e48c41e9d2f121690dde45b83a1144a0c341bb834b12fa317412f83d2944b28bc2958ba0911f1d9c77944d18ac6104c2688cac8fdb0eac35a888e8c531a0c31447e7861a1fb20e0c1c10b2b14442ca41c1969a07043f38a43169a0024512897314ea06fc87e49db97c216c45f347e7969a0024543867303822d3411e850317f21a5440486db0a562f6460d81b5027205642948121216a30b20e0cb4d0012300c5128973150629f42ca836b047a21a453a85270a0629ac52f90b5098a04e40968835025607043f349d593b62752601cb4d0012300c2958b6e98072fe474687ff0ece08f42138b4d074214ac5d2860d1fed2fe65a68bdf8a56273a0e0cb5119de0702543cb6f0a562892518ca25150e27dc8f28a3095072a0c2da8d6e97572eac48746298c5216924f5c30d06f516565ef8b4d047a00245fc85b50b76287c4f592970b2927ae2818009252e294c4f54bf997f2300c5928ad703f207f494a8c4295072a0c2d88a7c96f300245ba85b116f1300e6018bf9246e2c92601cbf916dd069e246848f034d2f7e8ec823d0012300c2dd8a1f8a06287c58f8b6914de4a8c49b89c8943f149c2958a6514122f7c50f4c03969a08f4281800916b6300a602ca750a5230b2601cb4d00121a54400875d105e2fe45b78c4d164a2ffe1838d5497f3149c2958a6b144a283c5efd0b502421efa417c82f18852ef6338867316ad2d6e338867316b52eae1378d00969b2d342f982f317561aec3294bab896208f25acc5431f6526ee2d889ba969f17bc25890fe94a719bc5294b4d847a245454dc5f10962140c54d8fd4859b0bf412d8259059a32f2586c9a50342430c19f4a4f836a2622438c059006d15ee20a8544847b08f4438868f000e14442bd423d8af6293c11e80cc95730e642f984fd041e0bcc7428a55970a0aba529c6710ce62d6211ec5b90b7e15ec438823d149f17c440e92c302562ef22bdca5310e229545278b0d169e19cc34789370af5295655c8a53140329545004ab995721e745a64ab9969a2ae433789ea969b294c0664ab9801221c45298ab917be2d3255ccab9169a496c6014a5390e2294c2dc859494a7294c4388bab17bf19cc4f54bab8b720024510852b16d5294e43885bf0b7208f653c852b0479293e52785b514a52d3e0048b4d0b6a2d3a438d29710e2033256ecc5716ea2b741098baa90e34a5c48a85c10b7e20bc4384b85a2fe095219bc3371962)) (q (ReplayFast.packedGroup 6 0x5ec0d7ca150a562d0a0d6c55724c505ee08586e9038205ec0d681af039e1a3c80590b50bea048475287bf06e609a20d7ca530d2206bc0d88557039e1a3c49d851106e613746f941b1839e1a3c5db8df306e6085c4ac829c835f476434888070db220043ed88510aae06bc295893b0a222c420d7c55713da181451a8a5e835b07040bd868f039e19546f9851106e505ee08586e914a6070434888090db605ec2aa81af102608f434888070fa618042eb842710121b6c3ff87b310021f6c3e3913122c241fc02681b1037a1a4440387d30c02175c40486db035a048485a900a836306c44b141af8aaa06cc0bd810b0dd2294c0e0869110121b6c301823d14a61a4440387d30c02175c21388090db61ffc3b386d910021f6c3ae87c72262458483f81f9009a15bc0d784c10a5625ec3028a9b139d06be0d781bb024242d493344c192b618144b986bb0981180e34888070db2180c2958abf0c0a2a6c60d460393da181454d8a5e8aab104c06441b38c060704374810b02f615540d98a1e8c071a3c0e086e9021605ec2aa81b306e6294c34888010eba1f1c8b0856f039e09a63148df28367180c4098a29041e0e642138a530d2220043ed87c72262458483f804d0366258c0dec52b133d06ce34888070fa618042eb88090db61ffc3d981b110fa06b609c826902b606b40d984e6836304e451d8ee7147242d4090826902b606f40d884e6902728dc2958bc68c07083c1cc8603102625f48ab814b0272073c3c68d789027294c34888070fa6180410785d70aae109c405878310121b6c3ff876710021f6c3e3913122c241fc02681bb102614ac2fc894d04ba4acc51a89ce9027083c2ab8a3512e607ec1e1825d05a63f620ddc60d102606be09c826902b606bc0dd84e68c03155c30084050b21180e107842714a628bc1cc8691100e1f4c2eb828510161e0c40486db10021f6c3e3913122c20134301852b026626e409085f9036a05744a683c504ba4acc413460392ce45bc52c45d78aae180c63d45558aaa07043478373039e19546f9455583820e6410791570296104c5a281cf0caa35e2209c65521f905ee3748a5303821a443ff876710021d742eb8413111e05ec5528a3e82f715540bd8a790a5630fa0bdc6910ffe1d9c40087730f8e44c40fc817b1296204e0908039216a41f22aacbc914ba0a644de441394a61a443ff89890aaa24dc20988129313297458987b11379223e3748a5303821a443ff8399041e21444c48a3f1346272c0908343060a223a4e5c269136306dc5ea498983821ba4428820f073204cc4acc12112972edc13489cb12dd214652e852b1831175e0e08a8117ca256461089d9129644e40da8a0d04d2175c0908209042a21449ab4987a49e251477a455593a61554594494b984227643068bae928b07e465d493b90021d743ff929b24c5157e9c391b70abe432a2ebc1c1184227645f2860d036a175c5d749379416104c53c4907948606fc53a4825837e28e22fbc5f70b0515be91b856f1a0d1e363c6923123762f4a2ebc82504d107b62fe85d703d921f6090813289d319a427443018be20c02205ccb5081512a607584a8816b11e405a41c781d2071a035c1a100d5121604384848eaf0d6c3ab484380be439232dc6790cb502e621880b88f6319cc49b400f831e003a05ac18f0169071e0c781c680cf19d403345738992135a2aac307111d0fd61fa85550ae51e3651e896d037e29ba374c0290382042c3478373039e37cc94b8655038218a450f84130d5718ec4c38a15036e2d0a31dc63b0a56293a31dca1d037e257a314d27909bb495c8d38a0688271a5c400875d0aa6341a1f6ce531caa10a472c435d9986095c216835d1ca90dde2fc809f23110d8601180a1245908d62fc80a1055e11c4169863a805300a4107823500720c4c65a839922ae04b45d58d7c85cb0abc15682e505050afe33487b0846b00a410782bf01661a3c06681c10bf224c41b08a73219204b43748bc319fe3f64122850b083208d42e288fc86c317e44988399041e455c1b08683026604b41988cef11ae13741704361841e46441218fd885c31a0c3c642bf80520e64107937b026646a409682bf1786104c3558da8857f0e64107915726f646a4099812d19de1a0c9c64029a28200a2119c6690992131c5a883408427185c7fe83a9123a1932014c9150051031e15f8252805300a41d3802906221a2c1b2823706c20694063821304470524018802b003e043466042138d160c441b2823706c21dec2b181c1028a24ec421890722de252a014c68304260dac434839507421a3c1118629062a0c5c3e4802907da142a109c0c704262d6c34181c10d2220043ff87730ece08cc1708cb506264d5c1bb8eb88f1b33bc5c4423384261a0c0e080c716b61a4440087db0f8e1e3465a8391062621f401c9157025a33bc5bf87ed04662c8a43ec209042a214619c8cc08f1b07045ad86910ffe1d9c400877305c30b842958a3085c3273c60d8b6f0c1a2e92109c78d0a06031c26182e11d7221440e086971dde07041098a3109d214ac29482dd1859214619e88510d3e449a170c4c30f1a031c0e081f9042a0b8456e887d066a135a46dcb650a4e2dba43ece670a9e339a170ccb506262d2c9ab42139086241c43e82e111b50326520852b17ad031e109810b018e084c188930d06ca) (ReplayFast.packedGroup 6 0x275c5bb8bad1a0a307a4e5c25d02be1462228c451139606fc53b49d593a207d494189ad016d274e1858b7e93a30e3447480b6939726a42288a44936b17c42588470935b033c13e88e8934742d494349898a5631424bac56121d63a6c2d248e983420e32153c5ed054d0d161a289e086d70dac4ba47878f0e23a463b4233a6d208ca49bc441126d04f609e9072846708cc26b4985975a097c56f476f8ede48224a6d23308dd102e36a91d108e10d8e2d7863884b7159c1b1840a8363096c0d8825691fb40a447e85dc904f298409c8a268f8317ac2384451836e06d45ed44118b5e27821cac5bb13a90dae4e881b913510d165be813918490cfe4ba852b13a10cd63e086a0862f00cc20842fb819e02fc18142e9976e268a14fc3a710d20e541b5834504120854413836b066a0e54331833f0d060d141078209042a21a418b8985129a0ba417d8c7901a2114414f433586d60d14104821510d20e54413834526420c5c1b5839510d20eac1d48215041e0cd4328829e930b01fc125898918f123e62948acc9043199c2058bc28ac7159c205441188be23e2205c45920510a7e0a08ac1053e11aa1a2c36b072a0d1476686630cce0c54434841111ea0c5c03f86690815133616e928688230dac208825a8833149c4bc441186d60e541a2812d05f60dac76686670cc619a443483171786102e63c8411136a0fca18bc36b062d0db66ed81511ab50c5e18b836d0496014c1ca8ebf13090db618b8395068a3d7c4c28317072a0d140288cfc862f0db428283a708160db4261836b072a21a427a86d102560c5c20c86f9066a411220cc36b1d9a0c544a682e913590c5e20c8316881720841b5836d10d21b44095840b0ac6085c1048b51129a0ba417d893b13363aac0a38ceb0a02197c266456386d621a41b684c31d9a157c333831509d203341f9894d1a1a0cda205c36b10d20e541b684c308160c5c2b182dd07e611640149286935b3b3412b831504750c5e2b18e67062e0c543e449899d86261635e83da9307145466f47878f0e055c0aa8d4692b3256464349678bce194a4aec5611ccd23a64748c8692b3368c21b8d9a929b151c12c494b8bd611ba07ec0fd213524ee19b80cc853f0a7c7bc436d86da142a413cbc3104d24de1228e5e8b1749bc27380d91a65162649b85890b16395a49bce1f0b0e38a247ec2cb04f5177e2ef85e101260c2a07ed12f01f9233606080cf0399228624588e2911f45548984337866e23f243ec23f2531172e73d8e750b9638fa437c1d91a923a0a2b1c6670ac61594413c9af067d205e869911124a91f1e4e8876982722dc2162c2c50c551ba65448c4e86db0db48ce469989aa19aa1b7c67d06de1a62106d26b0d25015e86591b70bea4c8491680571982083405180c301e6118477046c98fb64b2c99846ab92a221ba301c5f30c0518ee33786711791180e179823714a9180634382370bef3ff430b8ab68baf07e4149456f943a14a45af455583f2432a2a1c52b141d0ab6048808d055914e622789f30a522b1a29bc9ad14f9130640b8a0e827704ec1a5441386f205dc6bb43f599e2193a1f6c69110021d744c3426f863e09bc1c68ec9016d0f160fc929486bb22844ad434d94a22962134c1b7155108f64a4852b10f506be0da890682f73ad40ff40198032233411e85110382006413481af0d2e202c3c186ab02f6060c24f8a8682f708f4134801902f607040d786971002202c3e387db0d561e0c2bc81830be244c426183c5050e135c83d812d088e11bc23484b501450b0610785f684d308f4107802902f61f9400c81c1035e1a5c40587830c7617e41e282d3054e0abc7428503170908f60e080190d1e0dcc0e781af0c7637ca0ddc121103903262958ad48033006420980c881730f7c05c40c980320322099cee92469006600c8511003205ec94b81c10ce61a44400875d0a0606f49338cd11de900660bd81bb005204cc00c8503037a1fb2026c52b13cd00660e08673220e130c26b812b0a064bec0268e8d10021f6c83f85530f8e13640668685037a0fd400c907d07220c4c89183b502dd006674687ff0ece20043b98673061a0de489682630a6e0d3400c41bd8d0a1d149aa8e3c826706f40e086730d22202c3c188010ee6083c1cc817b098600a42818133025a17e41bb8081047a1da43bb907c847b17e41078313129a3a14137923504aa490c14b9056837b05ec0148503037a1ddc80541bd80520704281820f07320c4c0b381bd019a402c1bb8539010212e436490bd11f906f60148ab8837706ec0de823d0f1a43f211ec1c10ce61a44400875d0f8e45842b784dd22d908d64c2852b12b906f60e086730d2220043ae8235037a268211ac1c10ce61a44400875d24f2494477a8977024a27a20ddc1c10d1e0dcc0dd82350382073c3c68df2846b19cc34888010eba1f1c347837322c215bc26e81cf1be506ee0e086730d2220043ae817b0a0606ec4c18bff134106ee26187e50ce61a44400875d0f8e1a3c1b981bd22c244c40fc823d037603348e3837704d208d4097808102220d7214ec5431a8909a652187b1160d08f640087c722c21a3c1b985f9238e08b4066903f07da39548e8842d198506f65829139147906ee17985f3165e0aba0d8c2c1047505ee0d8817b0dd20704529869110161e0c31d83c0836727ec2958aec8363))) (q (q (ReplayFast.packedGroup 6 0x2d3a095c865038100e64f8852713dd00a601c8029196a0c4c0a0812d02560b8426a90c68283059c014c03900521ae41b740298052133c4a88141041e0e648649157062a0b743e44141899e42d426784c500721a0c0ac835f12a204ac09686fd0281056626783170071050601c8cef0d060b8433582091a0100a601481410662268a0a0c039099e0b7426290b512a2165205ec0bd07c504f6602852b0a4e29aa01cd2d9027a0ec409e8391203a00e2099ca5b0ca500e60a08511027a0c4c1c88cb50266083c1bb80391f5e0564342850309861d1491a826f13a215ac1359045053a14020acc53504e62742099c1410d0a144409e83130722140c261923502b204cc89193550e8a27540b78039041226b20acc0290a6a4a1a0a0c141099e04f41c8820f06ee0c4c1c88e95076a0ecc356892708a621ca0a0c29f005214440a090db027a059c090833f036227b41e0877f0f021c6436c8159068a1ba410a852b150a09c430242158f8e30720d8c9f90a562b620a0c13d07220c4c7d28167028209cc2e189d082cf32d4486803882830e447d28313025a0cd40a0827908b6274209ec167036217c409e820f0732432427e82f30cce0c549a88215055d08ce2f886bb0c22408c52d83f4827b06c411986850be21aec80b8a1509860994095812d066604f491a83d3005d09968e382338abe06c60b381b114e6432418a80290bf224c426689ae842f0ee406a41b18466085c10481b10d0e0c442678481126508ce01481b102ce24d443a41b1836200a434c41b1853e00a4288823282cf0b2445181670d0a0b042678535099638f40d085d482cf0b24160829f00520d940d8816704ca17e41cc820f057e0d0c94384c51c22116c86d833f054e14ac6258c1d174e2dc462785fd0c1a18e43b642c185820b26014833b0672268a085cf210592042a19dc02906761a6650a928687a7408c2b483d286770cec2afca9b0a150cee2af829f06ca00a4119c1b104ca4a1c240823321b60cec4f682a703ba14ac62785fd1895177e7f3862a8a9f02ec040410b8d7618440854539930a3162267c029250d04ce267813289ff2d64678434d93122a2a19ecff11fe50cee54c89e715b10a9e5138a611466341453b4271950a16bc53f426582ce16bc5d98be91896308c5bd8d0513b908ce4cb89e1130226344d491c113bd059e0b38be2842b184435d864f08ca17720d8cbb513c22fac5be8c251a0a31420b3c9d9188900a614f802904ca083c1cc80190bda24c40d8861f02ce0d3419e41b180520e641078167067a0c54333866314e60a7c13280190bda24c410a81b100a223d44108459052e11ba10ac21502cf00a414f8265003217b41cc8931041e455c15f8167061609c41218819046509c6014829f04ca00642f68931057e059c10782a704e208ce1cc8e9522ae0afc18580370d464e3210ac29f0052099400c820f04a63a14153410ba03e1ada017d22d00aa04d405184690186485a014c511046600bc014860f0bce45dc380402f842a0ec419d8215062208cc08584ff005a00bc2b5916289ff1a3418883b70d761ce41dc8a15202e45cc52d9072821708cc54d810a88bf25ac8e64341806e117c27f433b8466179c10a83b70c221aec81183b914b6192210ac29f003208cc35d8341042a0824811890f202e0cec26b434184660a7c00c85e70c22238475c88b1068204b409585df1d3644fc67f43d3861600dc32888fc846708cc18888e107a61a2c11b80290ac21dea29bc1bf145d0f4e11983b104661a1c0048311053e0f4c34c81f90412085449986ab121e19ac2a78ce7135614dc29c86968d5700243554933898a2dfc85a92431c211a66119868711c20c441e990ad126600b4017856b0d3124ce470823310eb42b4095812d1a821a1c188813d135e08c42ce850319fd04f634f865102790f4e4e98a1d03f208cc00483d30d571aac64b88750a5224ca1e9c233143a085410488e10622276c48783d293a7287410a82330d0e0c444e9812b2169287611988e1062242b46a0812d02561a7c9b489db8d0e0c2c335877b0462243a4e9c95113a5272e6458f15212125d624e8ede92d719949b340bd9d36107c05e44e996ea16d45b9440b86f2272c743427f93b616ec2da8bdc84670a7c00c827f12ea08ca1a6ccdb09d108ce14f80190d1e09fc4b588e1039e0d3434284c30a06001c6f9878d053e073c6f980190bd6402c5db926503f208cc20581b11e22095a4b5c29f003209fc2404317898a0c5c4a886830ac22dfc18a89af2169238614f8365003225ac811868f143a130c4704a1d8c2244fc2854a158a061dda4b5c36512d60a7c13f801892d70a7c1b28019142a25d4240834d94a61a5440587830ffe1d9c40386d9201641f44b5852b0a520d344e0860d16bd25ae541896b0a4e27bc98f8a6a92d70d3450e860d12d5285600c85eb0a06130c89388e1857e238491a8569135e471a4bac6830c3e25d213fc39119e609fa19ac391196a04b44d785eb06691a8e3518cda84ff0a7c50a827f144628c40d783c10efe200c7468a86946316ec8b78a31143a060c294930916be14d49514a318b7645bc3398d77261228be0da89f094471e3487e857884ff25f413f8673143e4c245ef8972943f25ec295895a942b0a7c1c8900b0a421ab47d249ed837e06d453b49e7954626046828ac293b3) (ReplayFast.packedGroup 6 0x14b6116812f1782229a290c9610a56264227fd19d0a15031e9ac80c689e335248f343498cc20d22268ce1f09063892260c447111d12f62ef9254800b00146d680051a2a352a209c80f05490f6e45687b508d10f2634888070db2272a1e0c7d10b9d0a2e1458e36873f156c1e44399836a296210fd275043d0c4e3458312872b08b4909435d8d361a7c1ed42078636081a1a4c6650cd21c7a1a1cb330b5e2cc2196c5510659081e103889a862b016410f4313a4ba04349a742e386320c52155c091011a0aaa16ec3b914b509fe35d861112ce1adc0d48a5a846300c418d8231269d099e133850a84df1aec44940799f3601e2133c6bb12ce184439c902309fd099622c803684673e0c3a041b3898a06ca0f2c90f0a5906ce29e936c8277035456092b88197336c8758279006d032674b9164807300a401c856d036603242dd80cb0b620064119813b05d6079209dc265027600e40d985bb24b627dc3d8897e84cb032400c8039019606cc11985bb098108ce2f5856d08b615dc8ea839883cb285c54141df866a0332065c0cb027619cc01c85bb019200642f581b303be06148ea83e304ba116c11083131d0e44ac1a441df8b6216ec2b6827f15062ec446e83948367032401c85bf0ada03340b3c335003104ee01c85bf0ada03342dd80c900320cd45bc861f0ac20f2446d40cb807216fc2b680cd0b6216ec0648019019604ec339833526662bec0b383e30eea08843b5413b80322bc4577860f0ac20f2493340cb80320cd450740398192006401c80cb027606cc0f286730d2613c47858f49024a07e40c1823306ba201c36c81de8467032400c81b30276032c7a481f9030613c40908f0b0072079485a88f883cb19cc3498f0b1e92201c0fc86d9030627dc0ef84cc836704ec0658673019200642e486931e9220043ff87730ece12040d9907d06923a1c2e987df0dad06ce064900a8277032c33980c900721a4c00c813b0366499c40386d9161e077e22d85eb1dbe456c9b4849d01e618dc2fd8c890b56178429e826e836704ec0658673019200e434988070db200644ff9267141e15dc4f189751d1104ee06480cb003204ec339869310021dcc0d9852915ee2c041338378836719cc34988010ee614ac2058af882cf2bec20582dd06f104ee0658673019200644fe869310021dcc2059266819703240d98f0b0032032c09d882903f2059c0c185291529060e2f5839304e60b8c050809f0ac602344aa88e9073e099422a85e082cf3c2c06480190aee060a09dc0c9003227942bb84148197105406481b3019600642f5845b23aa14ac59c85d316d5032e5098415019200642f5845b23aa174c51040398192006401c80cb04e640941da83b308aa08ca065c0c90032032c01c82850b9213a41a18a5302ce0f0434988010eba104c1838ef50a561a4c3ff876710021dcc2938a2b14ae3a1c1bc83490276077c08381e48827032400c80cb0686294c1e086930ffe14ac5098a191436288425e84d08783294c064933920161a4c78488010ffe1dcc290857b08262e5c5ca83c1174515ee5318a7107822962290cb3916d62d54268c5510b19059e0648019019600e4274834314a6134434988010a56059a274c7e519e5134658b8aed140e2be433981610c321a4a19dcf490829078e2a8871a8073032400c85eb0d76032c7d2839b0676078c2b7803909a21a4a01cc0c9003214842b787ff0192006406584e90a5600e22b7c6bb0c221ce45ac83b3046514864f1852b151d078e06480190196078a19dc6bb023a0d0c19d895c83c73c2c93340cb8c22078c1e48665019513462688ae889431af474a40c9819207042f585bf0b7615b435e80cd066a45ac240813c842b187c2b08214866b184489f40c9805222dc1d083351e16032433981828193032419a8f0b094201360268a9e866b0e8419a867303650cd606483350d26499c40084c50fb6135c83d84471c210cd6288852b066a2a3a288c9fd04be278a268c6710ce6134454944cfa2860332064c8b70a22148478580c9099d148678586bd0bd645ac24084cc8a2328342f586bd22d613f6240926682cf27f44fd8a051416280c186816689d32b4c54b8abf07822b12268c1fd1059133e5068f0b13e910562b7852b0829133626585270a5227c2265cac50a5627ba236cad70a5627da20ac52714350dbe35d8966863f0c7c1b743f5846e15aa1e9cf0519050f062a88ca6873316c42dd8b2b16f2496c5714391801213a21bbc5e709c50dbe2b48580805b008401642398aca08e2180c6c306010d965bf8d5086bf19e426842f580520bd20f5c02903d50d5607487d4868b0ef45db43438bce231a19dc38508d9032e4188520805b00b4065433983160d5219ac25f15f10cce87a86508663037c6054317942a14ec47d43158462160211cc31b04710c4e5ce852717490b8607b82ae85bb058458e42c983460352160ce5103810afe19b844501990a9e52d8b4883ef19ac0fb890e853f187c187429d9f620992148c3b9166909de05f92ae84e342f48bc85e084df09dc06a42658c4a188c06a4209823a082414842158d06459c96285a3035215ea107d12526a1082630f8561082a124c2cf921082cf12f4979415982b22d7433a8b7a82b319dc33c8c2280af42d402b41419b9e35fc0aa8ca8821718442f390250bba197c085412d8d76)) (q (ReplayFast.packedGroup 6 0x1292077c0d7017e31cc04b8689112501ae001888f01da03bc6558dd1012a3e4c4188e230016387c23b888f01ae1bac3d784a701e2386c418806b1c4500fe0788e1b01da32ac4188e231c3e223c06b804100e61b8437586e50f5e00fc3198100807f20c47118791040a13640778dd101e2386c23b8065111e035c40f8e21043636cc043818b007e040635a8e28812b37444168caa801702540058d26812b030c0018e2709de223c4188e2301ae040470d80fb01ee32ac0f881e71c52025435792d483cf11ec392409590620254001904b03ce11aa0f8cdd10f521e9c37286ef03e220320f3c7c107dd04060018e1d1062388c04a80c31c4e13bc44782d30c6a08cc2208cab0202079c3db822b08f6388471488ad0a2e412a119d0d3087e30042cd864c800720c471180c3017e03047128479000615246e880f5123e03ec6558d271c36079e44788311c46035c71387410c6a43c200bce25002e388405f80c1018620c471185491ba2247c69380f5195603ec70d847903ce0a1414682891c06386435490811c52172415b86331e5618243d641e7817e030406188311c4615246e8891f1a4e03d465581d5911e08cc3f140179062388c2a48dd101f6386c05f80c10186247c69380f5195611e444783e5002e1f8c37886ed1eaa1e14201852f0891005e44780c1050a0a341448e031c3242042e4844b114e1e82001ce250006387c0058d27002e37440bac0f51135005e04280651062388c23c888f01ae0d540ea88311c4611e44478017195603dc70d82b31c3209243d487a71eaa1e7c37781e71c420f942018417089213846d9850d1b020e240ba41e781ae03042ec8f631c06079c8408425050a0e24451809a802f20c47118479111e035c00b806f0356223c4188e23017e3d5437287510a9a055c6ac806909b2081470e41d59c520cc470d80f7195603ec6e88065111e20c471180bf0952103440287a90f4a1b940ea8751016a15340ab84d9103110361988e1b01f6374407b8cab1062388c23c888f01ae17fc00b888f017e3d54372840d08ae1d4426c8d8102ae2062254cdd1010a20c47118479111e035c1aac00f1f6d0cc604280651062388c23c888f01ae0adc31984a906aa1e9c3d28dd10dde1f0c4d380f5032a36cc6558d8100762082035c6351c4d002e07880ed04b1000e4188e231c4a11e40018d2701da32ac12487a90dca002a001ce251062388c23c80030dea1ebc12440039c4a000c0358e2107d202ec1988cab01ee03d470d8dd1056e0acc7148e190bb23b447b18c731c0635646a181e710e1229e3728740914705e46d941f180de223c05f81f10ea101ae4188e2308f2223c05f82490f521e9c372879f0dde01ac70d80f101f603dc6938dd1195631cc3a88d5903e3153427b806880d720c471182b31c3238746ce850d0a2a01ac6d9400b83e23872001c8311c46389423c800b1a4e03b407782491956017c6e888311c4611e444780d70f4a000c4d3854d20ee36ca124c88f1062388c06b84a48007017c3d487a50dca003c0018072801720c47118e2508f2223c06b80850016360403081951d4d002e4188e231c4a11e4447800b1ba203d41248caa913732ac198c03b1062388c23c888f22f9002e04288311c46389423c888f0182226c26c88a30f0a003c02f8001001632ac07b8e1b114e3884198844b050a0a3414485c91c06420470c48a780be32ac03f8eb69147223c4188e2301ae3eda44dce25031e02144188e2308f2223c06b8ea7111e017c655807f09ee242a449cd5910ea3882447c8311c46389c21a8e1c90fb10e4713487582f236cc0878cb2906303fc07c8258905b15340ab84f313663562410c11501320a2488d8e18903301a46ac480f9b6613e46c0480d98e635623efcdd1195615340ab8f2d1ab11d2e80f92548d331a6491b428f851e44d43a547d580123c2a382ce4b0a961c123ddc1f905810d1639f8bed25290a9e67882a6835f06bc3dd42e9868a0ba23e8c0f909710a7614e862a8f931dc44a28f7c868305ac1a0430199f21844180438f871e3f8a3e3ca850a56312a3d1c3e1082e4c0c04b477b891a1b1a3b6c3470b1b04e4210c4270eda163421087b50066052c4ac476d9b3e353441a88b51bfe358c0ab8cd88ed72c0c59282d9151d0d0e1a18b2c8e8b008463745879afe362c1438d8c848b0ffc2c38245049616247078e27128e39722c3ccc50b0e330a39cc5c908951c9631784a68e3f24fc877471b9396283237ec5590cfa21f236bc5050d57291c2958bee8d470ec400c469983f24b1a33cc5610e4a3adc8fe46778ada03322a7c01d0a9d0d3e1a783728ca3443c325463980ca022c23e8f56868b23041a289b0835f241c0db81af17b118de2958972867b19ec35c833c8c4b002401c45ab8b5610ac21c8c9c86c717f41b1421d8aee156c46f8273043a158c4aa90a31d923a3c99b45df83fa177a30cccfb0839177e0148af28bbb1f94157864511c50eee06080bf07750cf60d2833c8bab11d44064533885214ca1c3c38721cd173e3c28d9c89071c2c3c884e1090647a464045c3808201cc6ec80e11bad16be42e89b8883f107c92a45ab9bea10cc64d45a38c8631f22cfc99b023e3fca2cac7a3036e06d45dd400598c2001421888c88b1b108c21080c318d516061ca842089e30ad42784251862a09422bdc5c518f9) (q (ReplayFast.packedGroup 6 0x2e61ef87931eaa1e243d48d3b1c06092c70d80eb0c6a14ca04dc09b106e275a05bc5f523b249ea04dc5b1082101d603a800301ca01046ec86e30dd61e243d7863f07ee0ff470f83dd07c238847138093115a079c2b88e291c0641342cd86f88133003c7118e1d00ea000c000937d195601046ec86e30f1219dc1fe4075800210a421b8e1f004e32aa007c00100ea387439d8cab001e374200ac9bd137626fa007c87d01c2003c020800300e61b84371870b0f1218fc1fb8e1f07ba0054245841d09b213dc3f58d80801f01040018427087a01cc70f800f0dc5025e6e8800108861cec8848095839a073c4cd92730da1000e0018dd1000201d60cd81cc80d7248c12c4025833200040e6400b8f1e002a00bd0891b01000e00080031956005c6c081511ab2009c028873b1c3e387471183df085200a407492271b66009400b8d8102a235640018cab00a2000470e873b1c46009c70f84290052489c6d9808708ee0634030807500d61b5203ac0171b0205446ac80031956000470e873b1c46009c70f83df085203a471384770496380c69d878b0f52152c252406b9c4e386c12986350dee0a6c69b40179c4e005c45e84d926aa067c047800319560004004907709f201ac70f8e1d09a2388c215901508861e64884932f0f72380c03185710b12171a035c0e9117a136483b84f91c3e387471284d1085608142a48ea8802f000c6558017007f00fc08c84d6807f00fc281934c807f3e247128d59000238740258db302ee44248bf80811a4e008c06d87a31c42389c7018f891c3a15c401f814902963adc06883491c3e32fc2158e51149900fe02584d909ee387c26883df0856302480a4017800632ac0008051021a020400b85032775005e712810d000632ac02880010052020409081310a06052c2848e27088600240ad8e230e2e15242ce875d213e2c9a001c1ab00de055c2a68d59021a02547128003002e13dc8198149117a0c4c0688db3115a108c70e8e21087a14543658e22804b07c4693401780de38748a88e1f0082038400786e300e9003e3c4863e800701bc0d5854d06b6000c693806f035602540ab8d590a9a043441a903309b2387c26891511c3a0f7c7e3840680171bac3a040038cce01bc0d581571ab215340868003106a40cc76a93870a064544066400380aa0434188812e800302ec05f80030cc6005c6e880011a4e03b4655800b02ae1f7c6ac831100aa14b2005c0011a4e03b4655805f01e2386c0128e25002e37440c788311c46152403584790006223c06b80bf1f261b8437386eb0e5a1ebc1c381c9100a36cc16b89a68003009471280171ba220c4711854908f2223c06b8085094a1e9c3d287ab0dde1cb400581c7012e0004022803b001e380c655824b1c360b5404d400b807e356400b8dd100d602fc0bc800a807f20c471180251c4a005c6e8854908f2223c06b804303024c2c04b4017804a389400180c3017e030448f80fb1a4e386c05b8d59002e1c8401f8285051203bc70c8db3032607cc13d817d020e058a01fc0170de202fc06080c3123e349c07a8cab0076035c04c4017816e356405f80c10186247c69380f5195600947128003111e1b943a881531b0200fc70f801702e902de03580251c4a0f446d98193000602dc0f480bf0182030c48f8d27010a03d4655803b01f6386c4188e23004a389423c888f0e82162c37182b30dde38641c2827b050a1f8a05bc0bf0182030c48f8d2701ea32ac01d80fb1c36223c06b8e0307ae1d02035c025000619a428f89a5000500fe08b84f721110096001888f106201ac0ea8dd106aa387407b8cab004a170c370871d017236cc084806b04ee02dc69381d51ba202e46d981771ab2015400181111c3a03dc012803f111e20c465585c30dc21e1471180bb0a1a367471083e9178604ba05cce1d111e20c40ea80f7004a32ac2e186e10f0a000c71180bf023605bc85480b8816f3874447883103aa03dc0128cab0b861b843c28dd10006388c05f8179016e36cc710811b02de04062868d9c81ef07546e88003017e03b469380f702f206046d98d5923ba014427d40f79c3a20c471180ed1a4e03dc70d888f21ee1bd43d78d4f0201042613b850d0eae05940848d8086ab06343ab8d80816f060405b433189b636ca012c1d500d6000c3338663017e00942a641d59c3a02ec06180c11252386c05f891f1a4e03d465580030cc619a444788311c46035c1988db303aa40ac871817d050a0a346ac8e030222016437c81eb07ba15b48de41d5817e0304061891f1a4e03d465580bb1252386c03580030cce198c0128d8102a635640ea828d1daa380a198c0bf0182030c48f8d271062388c05d89291c3603d4655806b01de1f8c376878504ee086c05cc50d017103be00186670cc619a40608285051203ba05ccd9d1c4101ae05c806b09de387a035ce1d01da349c02388311c46136410287930f3e1bbc03540b989b238744188e23195613bc70f8041017103be1c58e18816f21d46ac406b81da349c07a8dd118e6356406b80bf012e03bc0bc850d001702dc6d94003800620c471180d70016387c03580f71c36387471386350a661ea47aa82c304931ad42c442338cee0fe20f8c1790a6101ae0358d270016387c65588311c4611dc44780d703e21d02115c4d9040907c601d86e30dd61bbc3d780970a56) (ReplayFast.packedGroup 6 0x405421e8e1e80d7110c02f8d8100c2386c0358e1905761714714406b80be36040308e1b056238740078d590122171471481a50fe6387c7178d271c4e31cc838865c80c3000415982b71c3238a4048901280bf02c415880111c4238741f0800f1ab2012c00b847f031e022c0018105270a1b3c386879f00be32ac0808d2700c2386c1598e1904a60a6c36a406183ae0044710824b1c06076c70c82970e7209f202fcebb0dce01c200bc05f1c4a005c70f80991c39017e02f8e248087003c6ac81810085017e02f80111c42005c70f83e508fa3874035840900ea018407080e71c361714122406180ea004471080171c3e11f41f2805f1c3a0184032808b000201e47c382b1012a02343bd4095800201d4246801100be4bfc25c40758022388400b8e1f08fa0f9402f8e1d00c21e9c035840900ca022c71180e9103e01d47c380798316063440740758c5a16140078d590096004471082b10bfe38a424d862b0b9203342b68d6a80d7017c0088e21002e387c1f2879300c31e240078d59009608ca02fc0171c3e0044710800f1ab2109c02f84d909e6100c0358d8080bf004471080171c3e11f470e805f088632ac04d8e2680bf005c70e80111c42388c07484271c3e389c02f8db30346018429987a90f4e3d543cf82c31b3a162428692d080c321a400086350c5e386c0938e2880bf21a471180e9001e3564001800100be079c48d8e2880bf05dc0c580e90f561cb42a581c4802f0044710808b001e356400184ef1c3a012c1f080171c4603a423a805f084e11046558e271bb246f437086eb0ae21c743c287af1c06112c03a89b70b9236cc70d83cf020e062c7f08f8d1086098470c405f89de125c029c41d07d6003c26b401789de125c21e93dc8023003c6ac80171ba2004469381810086017c21e80530f9e389202fc0111a4e005c6e8800f1ab206040218e1d0096000c07d80611955014e00b8dd10022349c0078d590302010c9f381110e1a1bbc07b401188ca388c00b8dd100be38940088e1f00a6136408887150f7a02d2029c4651c46005c6e8805f1c4a152423c80111c3e03a40298eb7094a110403c8caa80bf004470f80171ba2003c6ac87cf09de017c2138441115a36cc65584db0a1a0f8c768405f89de035a008c0171ba21194711800f1ab2000c0088db3010e062c0bb80b700be0254049800105621b1a05bc47700ca03a42a58f2e8023017c04a84651c4638742148477002e37440748093000600040d180d50562086c26c84f31b020634008405f88ca388c70e842908ee005c6e880e9001e35640018e2500be063c2a481c5094a05dc3d48db31eaa03d4102409588ca388c70e842908ee005c6e880e9001e3564001849308a6389402f818f0a92071425281770f4a36cc241920b1b0101ae75e938480bf3874001872b0e521b9405b8dd91956017c70f84411d6d017e39480b700a6000c70e872b0dca37646558f551c4a005c6e8800f040a03d4241803f807e3602029ce1d084e10a475b8e1e802f014c6938465002d013e2868460802f024c711804f002e387c248806a802f000c70e804f1956376437587af0dc21e4437280e500be025400082c3002e360408a8199029a36cc04380b9032638941db8226817311dc70e809300023d5c15880d5092a38a42ff8532802f11dc04a8017000638740278cab1bb21b8438586e501ca017c0008c811c4a086c1138db30562021c0c88f56802f003c6ac8103020a005a027c0531a4e38740498001009e020421384411c3e389c1ef8477017210242c484950155025670e8003016e1b846ec8095195502de26c8e1d0f221c2c1028e1f09de0444712409589b2014c6938e1d22fe110470f8e2701720812029c00f238e014a030d151016d014e0078d59000201846d9817d0086014c04a84271d6e454204ac001001e35640308db302fa010c0298cab1c3a012c08b40539d62110c029809480c338740078d59000604546c0810505da389403093e71c3e134464084e10e2a1e6c80a80998856389a030c1151b020bb47128195001e35640828061010a387402580030002388c06f813108f2387c2488eb70036109c22082b11e320262098c42908ee047e64084e10e2a1e6c80a4115822a422208dc00f1ab206640cf83311ba1046677d80728087388c0078d590086000c70e90f70de23d543838129001e356408281071b0236cc83b88bd0456387a08bc003016d04460078d590006136427b8f7f1b01042635f91448203003c6ac93851bee1c3207dc00f1ab2119407b8e1d1a4e1bc437986ef010a036c387872d020236cc07d90772786360426c93848203003c6ac8003020e181c293833881f7003c6ac80fb0346146c08f84d909e64e146c040fb9c3e01940078d590006000471284d1031e03d47c39353056236040cf8cea80e3003c0388d5881ef003c6ac846518e6349a07ac4d909c222f46c040ef9bb23e6c2ea40d7915a0f8c9c540bb805204ba05bc75101b23d4204dce1f00060384124905e813332ac001807680f303a4001807880eb125c10d81a31c4204042a2402798aa11aa007c00f1c46000c00084d51c3a0264281850900ea32ac0138e1f1c4e02dc05c82c30b12026c98880bb04a640f432040bb8002003c71184d51c3a026428180751956009c7138e1f01720b0c0018509016e026c2f886bb25ad))))) (q (q (q (ReplayFast.packedGroup 6 0xee01d80411a71035e6ff8df9085a328a067c509250d03263b48c1c80eb01d454c40b18fb235b2055c0150a120cfa00ac015015618dc05880b78256070421381de816302c496181f9237e00a411a8f0702422052058c97d007202ac2578fd5005208d42f280b9016e42d40908c6d016102e6032817a816f149c05440ab802a273c055812d139102ae0bf803900520ec411a85d313210056281801513723a4440386d9015607044e6817f005242446458235093a02dc4e480390ba60ec44c840b7888e3b82055c0150a0621944e4817f0b7626e47488801019207e401482350a4a174c4bd8183132100562818509015602e405b886500520054400875d1f0208d47be882913263d241d8898a816f142405c80ab0a0607e472880b7002b1a5c7488014816f07e405b80ab1ca200a404c922e816f07e401480ab046a02e428180cf01ae26f44ca87f70a4e02da06bc0ab0052033c11a85d3013241f2067c5bb005208d44008525012e033c0c18976819f16ec01482351002149406780990831033e2dd8c8305a61c1205cc0290156219406780b90ac2187c34180db01ae169206dc6830156158430f85a5046e00e206bc221046a19c434887ff0ece4af411b898a819f02e405580090b7604ac4c5802907c608d41108e910ffe1d9c95e40b98156140c43f8224816b127422191ab1c9502ae0558503149502ae05581c10ce21a4440386d9005208d4293852b12e220043ae87ff016a4a6c05c80cf016225bc1ce895b0c0a258a067c96f035a257a05cc30925361fdc8e580b7824242d44e240b58bf20f244b740aba52e02ac2958970815700a411a81c10ce21a443ff8801015602c43fb850f0a4e04842a990b5138502c62958960815700a411a81c10d2220040558a1f0a5614944b640ab916e1a8a054c52b12d1029e262851f216a49dc913409d8c1e19e204dc581039e13746ff4099a2b6131485a8043214d025e1d38038812b10cc6af40798aae0f042c8407780ca0e6a039c5e70ca20c3a00dc0d1017e033c0ce801b197d019635d806500e617c422d845f0a320d642f0834102d218541548a5b013901ce2f8807305be0ed403b895114b501de2f8846880eb177c5bb40738be2467c0ff845301261a84038c5f10a7e0b7c15340658be24e84032845b00d609d40fa81f3012201c41f785f10a7e296c3fe864880e3467c0ff406b84fa4a948d140658be21a841c1904880bf0bf484e835d16922bfc1d582d10d6203e4657405385fa1c04109835c807b0ea401e404b8a862c92021c055244d00fe1db86bb0be20b74327403d8ab217a414f910d0af90096337820d0b25005e59583428023183489591e4801f4d5447b92cf0a3d000e7f687408003003c213803f1956009400b8dd10006000421e8e231c4e38740728dd910d21bac3d781e71c521264055400f807e32ac70e887d00863894008800f1ab200fc655803d004a000c1ec8110808700442778024802300940298e1d007e32ac01280111c42000c24584971c46389421b8dd901de1aac370852f0b9d00fe01f8025002211048bf846a807f005c04b4025802e37440128e1f002e37440008d81007e13847518e24807f00fc6c080111c42387c021840300961c343cf86890a1a017c71285151b66005c6e88197084e4ecc0b7405f8d6a387c0088e2107ca11f46c0804300e2103a025c0111c42387c6c0804307ca11f4207800f1ab20414001800119021b347128db3011e246c0384043801e356408280111c420f9423e800300021e4c3cb879f1d76112c64086cd0b9238946d9808f1236453c17b83890d66083a01fc00f1ab232ac01e8d81020a00447108e1f08fa005c6e880031c3a454408f803f1c4a13640218e231d5a143434487a10dca01da021c0171ba206740088e2108fa000c6ec80e50dc21bac82f87850f5e49b46ce881f0bfa14349688e28807f012c80a87970f363aec37580a726a5005e70e805f007e010c69380171c4615240088e21000603bc8bf8caa80bf005c01f8e230a9203a40088e2108fe003c6ac84271c3a012c1f08c7e807f005c0c780111c42003c6ac80031c3a012c01f805f084e110c21e8cab1c3e038403986e50c71017e0078d591c3a012c00b80111c42000c0328db3020e05dc28a805f0251019601f80111c4238741f0800f1ab2012c00b847f031e022c000806b0972122c70f806500ea3d5c7c3878b0dde0fdc63991511c5e349a03ac0db01c2349c7178caa80d7003c6ac800300d6067c6c08105107e349c03a80e101ce32ac70d82f30da901d60078d59020a00fc0088e21002e11fc0c7808b00061e5426c84e100f101ae0078061927a135a02fc90307f500fe0308cab00be110c00084d9007e387c6359000807f005c00780f509c200fa030c0a9001e356470e804b0022388400b847f000601d421380730dc210f470f905f09063604030806b1c4e386c43480630b1101d670e887d00be13640078e1d002e01d403cce1f2642400203ac003001e356402580a900e61b8415880111c4211fc00083ff20be120c2c28d8100c2386c0358071091e190c14e80cc80e31624713406b802238840cf86c50235017e054800f1ab2387402580111c42000c02f8d8100d632ac03880751c3e454408c407589ee21f43554071801e356470e804b0022388400b847f0006109c03986e10f22) (ReplayFast.packedGroup 6 0x5d478883f482eb05e40bb91630fca05d48ec809102f605f42b5860302ee458c04891d90ad6106c3f282ad006e043c0bf84c308d213bc65f417f914209520bec17b02ee458c0bc8565207d05ee05d868d0fca3fd42804179805208b205dc14501220ec43ac8361017505de18e831b06320c44048805901c704bc8e340598fca130c2fc80a109ae016417240918052038c333831b063a471c0bb85ed02f2178c048822d006d05e6049826482ef471c2f6805900aa140c237847108aa17720bad17f05c20202071d1c722c600a4071816f8bda04bc02c805515ea176c82b40e38fca140c07186ad22c6159c4ae85ed23ee09c48b185db0bda11bc8b1856712ba17b40b791f70a0640fa0b7d1630ab605bc07680f30a0613bc49d416fa2c6176c13680910bda1dec234416988a20daa0b2c53b0052029a0b1c0c11f150586295801082bf0ad4389415b872a10720acc77101b505460148010829b2aec2d98ade8263066c45d40e581ca04c20a5c67b0d721132098c95b12ee06e44bd40e58a6e09a44f440df8262039406f8c628263327c06c8d1e82531afc2f9923e824f3df406d411f90ca006208dc92102ee1dc208cc02906e5045e32b811580121a4a088c0090d2d041e7758803249e1eec349410580ca040e2f28057017200bc8b8813e82030ec43bb40fb90ca033206bc5ab01ad03e6811830081ef15a4171407381a201ca059c5e704dd026e5298158805b00c4016407381a6069a038c0731ca1004603388b70021019e038809b164a019c590801101662c7c2de8b0b0b7603da038c07101f2234c59340f99606281c14c823480e301c458f80f900722c9a07cc0110bf21ae48458b0315da1414588823509ba073c19e88ea813700442f98067164222bc380407181f6019e033801100e22c9c2da81c110aa2c92038c0670022476458f85b325e9019e04d8067164a01c4933409b964e019c59286bb16060044457809b163e154401c92450d0e0edc400880b0fb61e0c80b839301c2283493381b3216a2e4422385cd0bf600fc1dc82e681c33c1413f409b8f3a0042033c01101f204040708b0b01361f143e58f670ef2201c0339165164d019e06d850524ce2c44469806715da102c506409b820203845858b030b0a040c2828b110802026a081cc85164e19bc92288070fa61b640f684fd14190406008839302063a5435c8100820700442bb926682031a8c59340e18022038407cd1d9163d038600880e10a122c9c9229265100e07e41c985f903060d8c50640e18a122c9c00880e1248a201c36c85f924ce120438d40e1963e4764008c077164e4bd407c8077164e19ec35c87f101c22c845888401046a004459285b70eda2bb207bc509164d004603b8b2705b60042070c01100ee2c9c16d8077164e004430f86b9023a15848a688d323fa2c0c3b58aed07fe13bc11a8b1102720efc32d877e802300445928a8f00ee2c9c0808b1f01c22bb407b867d233a08d408185fb24aa3fc4284850516162c4455b85bd027208fc6bd82430b0d040e03b8b2701ee2a3c0088b2502022c7c8a68b0309ba07742de92f481c301dc593850900ee03845934101a52e03da07cc0770a0a2c9a07bc077164e2c8407b867f0d822c0c0088b25141a17f403b8b27151e141c26e8b0b0b6e077207bcb2100ee2c9c0088b25162203dc1b48aed046a04e407a92f481ef01dc8ce8b268023004408180da8023283403b8b27151e49645768235002214145884077951e04145908077163e03dc506810102062c940fd83c3050e499207bc077163e2a3c0828b210b6219bc34780f7164a03e4349844f160503de03b8b1f00721a1c45786bb0c22179c1d883b707ce1adc1dc849301aa03dc933407780ee050c9334077820a2c843378a8f141a07040838b030d26499c40386d90c0a2c9403b929e820f07045068a07020a2c843378a8f0742473c3ed87730aae19bc06d83a718d2097c1bd87f90ba2057c0b084bb088e148c58b4105a52e2c7c01c92970da60ec4080410380ca499a01ec3a1007904069338b1f141a154c54780db04be131408087dd0ba2111c0e841018382480207dd297164103e604b8b2681ef17ac76e80f322b501c635c867b115e4304032861324b246d403887031fe503d62db8401084103a60fe825f1efa1d6c7b3900281b703bc074886501b62e82074c0e901ee03d45d040f781de036e01c80db174d03d607a80ef167200a457c867303820fb207ac509174d03be0778ba70a1203a2077c009074e2e0c5168299132103a60748ba701de2e340148af901ea2ce433980f7174616e41f640f780521a6457c40f581de4a5c0778ba301d22e9c004866f0d2220043ae929503f200a457c81bb065d03be4c88ba101d22e9c5c685bf01de2e0c14c8a2c81df03a45d38b8d00522e8401c85bf15f23c2c54f85f906ce0bbc41481f914f647b2074c0db01c30da428284fe81b7038406d40e78fca3a5206dc99101b6039c284850501d1036e4c880db17422e8c2828509171a16cc074cb9517462ce45c684010b19036e28280db1321039e5d18ba50ff616dc5d38509171903868a6899116722e0c2828b95005204e457c83cb1459036e5ca8509171a17bc35f925926c22ce406d8ba3080200a457c80e10eb644e451640e1972a2ce43b387b306bd036e8a286fd23a50106646842b191d)) (q (ReplayFast.packedGroup 6 0xcbc0518f770daa4a240658dab03a632446dd815500d9032e07e85db270e4cec34380ca8147020c07e8279006e043c01e83bd01c61a3c0438085090a343c2ec85db0232345c25b933b24fa0be41ab88ad02ee342a012c3070cb203f4041817301da028c391810f061600dc9c38025019503b607e8083010e022c0448db92052043c18540a381fa020c22a8e510196009401b810f01463c5c06080ec8197032c0714173860e196407180832196330401280cb8072233a012c0e3001203f40418031063e15a411c80cb04420be42fd802481ef01843ae874901fa020c1958121219605cc332890f04f203dc07e803d01c602140448039112a423c052895682e71d7478041718cd20c147804061807a202c3c1875d01fa0f4c07e839304e607e4197832902420c1485188e900c103f607e80e3038205f4901907e81fb038c01e83bd0032022c044802901fa20043b987db02e20be41d8818d0aae17420b8c0fd10021dcc071803d077a00640148171076206420b8c0e3007a0ef400c868700520704347808907620edc0b890dd27d60d3c71d41718ab2020c5fe938682df0a0c018817282a302140448150812f00a444e403d807a0e840bf406b9d22249201ec029030e038c0c78039012e00f474688ce807b01ac0c780e323b205bc339803d11e63d740838774807b025c0bf80e30d2607042da803d05f105be0438089117e05d44a2908280d7063c0bf816f0bde1b0c04580850112476441e908702e2062c0358d2d08ca39020c5c17f05fa053a0b8c12b01c505be071817f007205c404b80cd119e19cc0b781c10b72179c27182f882e3450c0bf416f8d26038a04bc17f100205bc0b8809700521dcc0c5926103210656467924f116506467d688b2812f038c04b895682e300a40b888010eba0e9c63388b9130e23620b8c801074e1dcc3ae8087011200a40b88f5d13d622720b8c029113e261c45f416f900205fc071818f007205c40b786bd050a39e4762416f8fb6022c04485d10cb21dcc043808907420df40b780da82e3038c01c88010ee6021c0b88191119e22543f383a111d906463ed8089256606420c9c08501120a4a0b8c0e3007220043ae8749010a02240b888d512a6225c0148a0d1dea2514149417181c600e40c988950ab64e1c0b88189911a149c44841718ab60e7c0c482cb221a1af40b84193832a00a40c9419581c600e44008749010a022414981f9032a065c40087490112021414981f901c600e43ae8e51119e12fc77a41979ca224ba0cac5271ca224e20c9c0e3007220043a48085011222cc2eb8e50831f0e9c0bf418d941a3d74477418b812e038a0bdc03901c503f607181c10d2d038e0c6817b01c603f4295889082f703f40c5817b0a5620e20bdc02902f6061e0ac801082f703f40da817b010e021409281870e4e3bac89c852b12924964465418b81fa0214044908f0e9a1e042958d83107105467ee924e81fb062c0bd86b9031e218407e885710ce0c940718849010a02240a886a10a120e6c42d806510f60b6484784a30e9e1fd495593290b6e21b40c8d29705f1063e293886681c7063c295817b0d72038c84680da831f038c0bd88530d724232071c18d031e219c0bd80e310be208c68288d3109d063e2958029002205d40148011024a20e20c6c0fd02ff05fc47f418b8052212a0bfc52b10ad05f643b852b128505ee440852b129d05de2c78d1081e30214044817681db020c06a8347010e02243918db7123e03b4078835306a20fc20bcc379113905de847930f093d05d68528f5c82df14ac42940fd81fa46d4295888082a317d42f587e081fb46d44a740c781fa189407c869710161e0c40386d9012e00a406389ff24ce0a14014931f009601940a6c39b203903f63128f0a81f300e401487d50021031e01c80091e1614ac0a84001a4c20e9c063800081bb03e428540c7a36a0ddc17e86c312ce0b34221873b0da1017e8e884d680a700744084001800221a4029400180020e9c1664001a28603f406391b505fa0ef42a7917f000203747ca805e81bb45fc07e80c7236a0bf41de929501ba07040a68d290a7216cc5c9825f181903767228d351c7603743a986ef02dd00063e381c11c8a34d471d9147056603745508ae10eaa1d4c13187370dde08a4000824102df3d8c70740c79af6031a0acc52b1095051e11a87710a41039e0ac801080b302ec281805901c6051c274816f01ce1a1401484c30c3905be2ad8561000e059608c81cf1be605a401c878c81cf039c02c80290176130c010801f064648d40b784d6828f4f4402c40e780b209cc17585ed0d0a140c05d87e51f4a14d42b182710d5a140490590a306420ed40a3405980b2038e35c80e680b302ec3f280590942006202cc16500b200a4071810f238d016628184c3004205d42fc8059014211c493a9085129905d63f285f32035059671e92868177140c05d91d902ee024426191630052134c26b40bb817608440ba8165083615048fb416582ee130c01590df0bf202ec0488165076e48b404f821682eb1f942fc817711ae3f041558645224d02ee28184c309ae17e48ec80910fca0ab40ba80210046015415782e524fa15ac05d841b05e20eb205dc175004202448ec87e500aa0b941578af504d6014405d82ad0d1a14041d78913057d05d68ec817701221a34261916302f2) (ReplayFast.packedGroup 6 0xda45e68b5f02720f2c531407786d201ac02e85bd084e0dc403b917f0262093412782470a0a20cc0438089011604e45af81bf1681022e6bf8d871a123634437858501e902266bc8d211b9e376c6f5813909e1021e35c85050cf601742138c11178a128c0df8fc51c020b642cf908d157901de1b8805d00d616f421385051066321c0438139182201dc5e24087884e2d7c5a08077894606fc671876f194501ae46989c70a0a30545b28029163a30b42cc8a6a80bb01740358077187a1424600407780ba01ac03b80cf019901ae0358087011200a458484cf122232845fa866f1492022c1d38b4681170c1c9b788c28113021c035812d099d01ae04480290116033403585f1096201c44558b0116321c040b38b1b0d0e0edc922880110161e0c0708a0d0d9217ec89f4071816e12c42818fd500e22f3c5cc8c13184e3a44048880b05a61e0c96080aa80e317c42588fc1018e1c0435d86a11faa26d405b905b01220a8403840918be21aec1b7924108c231b4090932080d700a40358029163a2e741848059182a19c4535936f0155022e044802900ee2c745ce8309252e30e4095866f1e121a4c09088010eba15547be408981124764066808b027902260148089019a01ac045c3350d4501ae619862500d5022603b808794d614ac6164077825a01da035cb1d159a3c2c619405d80ba4764035407797e614ac524406b80ba01ac3f6807700720ec483e4077807216ec0368077045e1a4c40087ff0ba630a43698c2b010b154c287407780da0334042869b0b7620a40fc80390d0e31b429581210ba6299c26b82370da601da042c5bb105207e41ba80390d0e17e4636852b024201642e98a6709ae08dc10480778cca19a42d280b506c901ae03580cf17ed0176035805d250a30ba02ec077010a01b4265805d0112022c2fd8091179e025c0048086812f01745e7801916c2187c32385b5186102461d8811e81170ec402e8019023e2f3c5b082d90c8e16d46188e73182613ac12e808b211e49c4748408b8ce61efc7b7818114c9022603680cd17720b64044800905822d1c0fc8ffe81132ee416c870517e5021e16c80870c150216035806d010a02245678c35173e2f440fe830905b23ffc147918116ce30ec36987c6810b01ac03680850112022c02e8bcf05b202445e78705184d024600481c10b6a02f4618408b958e2a7404580390ba61b4c564408b8b762b2c2a98503157a1a5c338874681134a540fc8089159e2e7c5e882d9051e219461d408983f2022c0448a9c8117022c4328b8105b2070438280da811707e4044cf7d0eca202c0958696810b2ad45dc80851715021e382822e810b01b416c8a49052a230a03bc06d00d600a403b8bf7019a02145c5808703f24e1c2fa90cb0bca156c01740878612292419487650a56202c117812b0d25021694780cc80ef033c03b929503f204ac1d3833a80ef01dc041ca650a56309a03bc3a700722d9c1838acf03fa49448c0875b0f8e3d9c03b8c3b26ba0e845cf40778c3e0f8c27583a11d3501c62e98ac880db00a4933406b80d614240148b090d7229243408b47118616645f9406b8a121b5a033c289051a381a018c03103ea07cc276814880c3142c03e8cc0807b00f472386351cb500f631786311c8500de24682c8806b184435d80708067233448e40258bea160c87788650e7e029c017400d81c600344008111004a038c019800d100219cc34985b505f217042dd80fd006a0334739806a806b219407e403381fa05ec4678327110a232c012803d01e206fc4154025804a003446c80fd007a1df41df82d3029d0096071800d100219cc34980fd004a0be42dc803503be03f419380fd006e00cc19a8888806f03f401480b309622292019c0e3001a2004339869300660b0201ac0e3001a200401282f9248a03f4014895700960c9c7288899006707e40a84025847a03f404188f0801b00a401981f9004a00340c180fc801b1dcc0438035001a05e444f400d806a00cc0fc800d0ee6038c7ae88bf0ce61a4c1608039032100d6012800d0ee6038c08a8671006a3d7402c88e4806b03f404888a8806700cc1d880250eba03f40718083043a00e40ca4033801a038c01987730eba021c01a403380660452012c02900c2009400687730e9203f4071803700ce220c44c88951eba16ec92288870d260be433986710ac2221493e888a80cf00f40428089211e22e40fe8956806f1d2401b40618e9203f42ad938703f200a401bc193001a1d740718883249e0ca408b8884806b00d41bc8f5d012d00d644f924f117d00ce3b9875d010e022432b837b0652227a012c0fd001a00a40718035018e00dc2ad938703f21d743a4803300c20be4337924f022a0092030c0e3006a031c7168037927214ac4364035912214ac424403381c6056403b400d801a00f41de802902b2019a006c00d01fa1dcc7ae84812062239a012c193110900363ae800d03f20cbc09093210106018426b90b509922fb4012400d81fa01840068e510066116c012c749010a0224012403381fa1d2404280891296015485a8025804a3b8c0c44025925e14a4436400d81061d740b880fd0bd6003401a8033098e336c22c856707e60794234859b09ea10f41ed400d81061d7403080fd01ee009413c8cc1010603f40128279006e0c1c00680ad010e022c090810f021a))) (q (q (ReplayFast.packedGroup 6 0x21204bc36d1b0d02160048347010a393c73d8da51b8a03ac15a910a810b044440087db0ee600241a382bd23ce1cd439e872f0f5e080c1008d4f20f6400c65c8b86810735846ad8d631aae0a8c6b24071805201bc08888090db620043ae8009084e048412380710762051c02e8443088200fa038c07f00a200a494a8687128200a440883b9133101ae29380e680bb46cc073403f9cee38cc7378e810546385201ac03f005200d434780e30bca46dc2ad821904162fb46609317267500fe01a8e5101c500d601c8579005a001a017d27503d500762db80a8800b00bc00e80a7000a1fb200ec0b3201600746178035005e029c059801902221ffc4008c2b045e00a4008802f184e00542a9850f01b500d600e8c2f045e298c0148011016600bc07880a910ca309c04180150b7e044406d88010eba1dcc052401da50e00d400e803f20f900764328035005200bc02e85ef209e0074081405d806a413c01fc0b3002a00ba01ac02924a600bc01f81f9250e3df43b2880b06ea02cc0888019006a020a01fd28700d614ac0418375005e02cc4318a65018e27bc05d82f314ae01740388601007e299c2fd81e2805f00bc09e406b8582144c865402f8166402c0149267005e01ac2958a2b06120174251809714da170434b8c6d240e200440387ff024207e436c8e89219627bc53280590072174c52b8a670ce21b4c0428a68812f00bc035852b14561ae43408969143634142828a5680d700bc014801114c6036c04b8c27017a01ac61780090572270205ec097184e00e40358c2e812f00bc61689c101662f34014801114c6036c14a82d923b22b12017c0b3005200bc05e80ed179a004404b89c10ebe44e2076c52b005d02f61d88414805f0ec40598029140a28e450d8a6314d600bc5368019000e19cc08387ef064e27bc02e85c1255500be05e802900d61ae4532908d103a43bc2f285f5005d02f60598a3914d6298c02e806b0946299462f832712d2299c4f781bf0b6e4b92041c039010502ce8da802d250d00561d880070072006407d803900ca2d842f388d10ade1c0419a8b5716e602a420084e516d1001e0148007068e00e451e8b050f622682003c68f068e006400381650052161434785b90152077c00b80151505029608d9372800f0d1c00c85eb01fa0d1c00c80070ac20614052805925620e1405e40a5a3aa0d1c6fe80391d6e109c0528a6f0a4e116c02e40a59d6e00a429580150021001e43483470072001c07685e70c2202dc0a780b30cbe0b4c07f8489014a24ac12e86df076a2ea2003c347007200a45948a790d1e001c00ac7b1002903f61a3868f02c903ee2f588d101f61c040ef85b916e503ee5ba83910b8221fc02e80f78a4e2da207acc3f018e2b4a066c1ab02b902a605491b50152234c0148d75118602a4066859501ee141440e81430d56048407a81391a2503de3b1883a815303ec0668c0f01ee0444400875d01fa02a402b40fd8052280207bc0fb01c6303a07aca01244a015a078c42700b903b642c81c081c700b400c40e18aa2155c62c40cb96ba309456192db183d012e62d804b176a2b9c196402d8196476407180cb005a0e9c070855d0bea00bc02b40e181960e8407180e100524e1c02b820b2676135499e40e3874e032c35e838f0196156c9c380cb0416096c0658fb117f6032c2ad80e1005219ac191933b09ad0386065865f1036070432f80cb005a00a40709387024207e4783926681c3198426b40cb805a0e9c01c87ec818b00a41998460805b12fc062853b074200b401483a700722ef434a88010eba039c59d8bbe818b13141d083ab0a3e430c2b9816c805b17d41e691d900524a54432812b074200b485a81f905021a5c71d812110021d74073832f0a56144450640b78d76192c48b86b6815b049c00840a982420f1419740a7a3b20232048c43308563332046c08d10ca1aec2f78029202e04141cd408d90ca0234014812d1c5a0c5c877850b0cbe1b02046c865109a186c90783a910d20eac52d8ee0811717d4238400d801a139a044c169010f0394063878c80574a5c3ce855e803b0e4c94f40058a0a19ec03580290116017421391b5010e3bfc12782ff24b2205c04892550112190c638808f003a00ac046812f03960014431409180ba109c035808b010e205c33d8eff049e03142d18336810f042412186171ffa21ac043408b80d621a4243806b24b2022603582db0116022402e802903520ed492a85fb012216cc2a880a7151a25e454e80a9024a27ba054c08900522a348da8aa702462b12053c0a715d62d8c0748b36814f028c5068af7061a0f52051c1fd227a493a048cb1b173630dc56483091189022e0d48ffc811319ec360806b01160224048861103524952048c06b011602240cd85f30e020174213809114ce298c51c85b300b2205c52b84011bfe06fc4b4409181220284035808b0112066c05f85f30e0201742138059102e020406b8097812e06dc0da8bcc812f26740dc89c0812301ac045808901a217cc0148f7b08dd022e496852b10c502260358879095a04a2043c67b0bed01de2f8813280c7018c63e406b80d602a44e0406b80da46741b8850506d201dc035805d0b7a021c6088bc516a60c1c04481532199021e02e836900d616f4043808902721052044c05d094620cc2138da30ede35e40db8824810f) (ReplayFast.packedGroup 6 0x3633d80290d021862005c0a900071424001850300160014007800d0052005c94b812b01361a44400875d0036029402b401b90ca005e055800f001600140018503001a00e45de86950ffe1d9c29380db182e18345b4400f80160014001800d005a00e407185eb26d2003c10e800701ed003e001800d01c617ac00b86bb003611c400180e3007200b421e886502ca37f4007401b802e1a74001800d01c617ac9b4802d0052140c36a80ab1066179408c81cf0e22135402a804312aa04fc1c685db0d4e19aa00bc003001a038c01680290016140c05588330232073c00b86d50e221d1479d9289018209dc08e823b10ca094200bc00301c600e4016800b136a21940b28215001f001c1c8400da50e002e005801700b64a5c00180e3015600a43418503001e0e8408c8169039e35c400680c90a56263c4fc8a7f0b5a284200bc05b0006038c0059297005242d40908b91088e00348c187e900621dc2006c05b0006038c0558503001e17e4763811902d2073c6b880c90a56209a005c00b23b2003436a803e801b002c2fa805b23b242d44a88029004a000c07181b3011612cc0198c790006046400b400b80b6000c07184c5007a002c2fc90571f963b1c2388119001a005e0b48082801b006c7b2400b80b6000c071803d136a1f1c05580290a06026c85a8121009200dc09c800b002e0c1c77a875b0ece0d2a005c0ab0a06000c02d802901c61f1c01e89b5009242d409080370272003c213800d088e11ac221843d1a12367c6cd8c870076002a01bc07516fa2ddc2bf8af2801b140c001805b005202ac07187c7007a26d402490b50242003c2628951084e012c23588730a46368469f8e6b0966110c21e8037026e011c66f8e7505620364202800c8097038c3e388ad00960e840b2404b81c2012c02e8a0d18b22b940fe857e80bb17f48a986dd0fba12747758719057e01bc02e404981962c5201ec4c500b600a485a80430a46119c28188ad1c5614fc024800312a20afc03f813b05be038c26280290086148c2338e2b0a7e01540d9895112823cec35786a51d8e354c74a811902ca0e5c01e898880b700a404c4049898a42d423285230052010a01fd0b500aa13144a885f50e3e0214087844508ca148a018c76103621ba40588846800700fc0908031022220043ae8029000600141d8806a8007000c03880608007000c238805b095612cc01485e5245a01849b483ad0091018601f80290bca016c001936900c201f4238922d096612ac59f8d4280fb00a4030801f007e044c3a280030daa4a2409a8445058e021494b821e80c300a401f8745010e000c9b483a7059e04bc18a807d0df6411c163403f89ae1324281803100120e9c0e780ab007e110c9a68786807f135c330850300064da402d83a7039e42d428484691da2111401f823100c1021e02d800326d2140c2588fd5011242d40438ed10749022601484b10e8a0224894901c8113140c284802b136a00a454d86d525120c5411b8254810f42d426b8cc11da219843348231088a48747ce405b80620444400875d00064da42848029011212cc2558099010e001410383ad0a4e00a428180e7015a04840fc8cc100c2028402d4087806221940148099010d0226044800326d211c42348edf000a1154018811110021d740148097040e027c1d68cc1014b048403540979dbe219404380308113000c23888650062028476f8087800a149c3f680f909990216281843d17e1020e6f6842708e23464221843d008e32646f7800b801618fa018c3b10a1200a41d38169019e01241cd901d0a1200a40184049a16a012471583b921850126001807108e212cc9b4804880e342d400193690052010c04f8e2b009314fc1db813a8063460c28490b5024213140d8834d0a120124018877d093e436a018c5090eba0cbc1e28846800700a428485f50bf217c40018031108e460c1d384c501120d340d8804983fa2e3c86d4031819e000e2fa85eb0be2070408888070db201243458237074e020c0638003216a135c00286650a4e16946218ce917a5000e04180c70bea1fb409083a7009208dc345811110121b6c2f581c10bf217c42fa8029068e109c262898f00e202ac37f803104aa0bec9529035010e4a240ae8de31bb6000c69040838bf2133485a812100e2140c2fa85f90bd617c40248111074e08dc345858510121b6c0e08347084e02ac26a802f0062095417d903504460504043846d251205746ed80b501be07ba018c11110121b6c2f5806f019a00c2038c049046e1a2c28185f90bea00a41188349043e135c12b8253126e0c4a024c5f90bd607040148049005a01c2024c5eb038217e42f885f5005a0122038c731084e140c2fa85f90bd617c408888070db201c43ff88010106214456d8a910ce2154c28783b11541020e0418ad10a5627ca041c0830022174c35180da810745bc0554071955a18ec5578aab15522ac42a8910719ce149c84892ef191501260638a29018e04444058783100e1b64024807101ea4c7c62940718c0a20ba024c0c70222202c3c188070db2315c98f8c40807f0934067803186ce0024213868700e242d426b80ab2642110c22086650cd201f41278247004e111c0498461121e07dc06980d108e6075c0188097092a0974004803f07623c840b78285010601247068e170c660ad426f40498092)) (q (ReplayFast.packedGroup 6 0x20c001801f01360f8c045917f011e01cc2c28001041e00346e98ddf1b92379468d802d9e7a0acc0ed8024803f019c0018097003e00b48bf806b0052020c2358471066602342f5804f006600f4028884523e1007e03580010106021c033806d1336058c00f862b013d01de75980768137091c03b408f849e01da045c24d00ed0206222802c80130024009407f8c4e125c045402d807600b203ec08b091e004203ac48f011501c6040809b011e0e6200fc0590002021c2f58021003d00fe07f807c8073058403f402d807200b401f4039999639bc01c8e60806300c403a4059806201c2006c03100b1001e0068006814700c4174406380c6001a050c03101c9027e018874b000d027604e800680230044003409b806216ba04cc031083e001a04bc817000d02560188654812700c43c64091806206ba047c03110b9023695a800681174954003408980620e6a043c6b9000d021633e8006810719ec00340818062204a03fc03113fd01f6018830280e700c40e740458062267a012c045051a1cd439b872f0eaa080c0128732808f034406180d3091a011a036c0070cf601ca00fc01f255101ae469800680bb15ec003404799d600d2020d37d09ad00c68da8006805b00b40188cd48077010401d80370092331a020c041199e012c66c403f9cee011c671400f807e0174007806d005a01ac649406d9cd214546de400f807600dc007405d80ba00ec01b8ccc80bb33840168e6c807f0174420803f00d9010601f80411cc901de8ce800680eb0e4c07240719fe63f4465b4065811e0192037c021006901b66e18e7f0a2a39f2035ccdd0a2a3382033c505000d0196049800480c3043c482405d99ca260c64a405b80b637ec7008039193d016e02d80410092328a02dcc9d007637fa004cc650072002202cc78d004a06ba02bc66509864c92026c48d196d00d60198034803f188c00f801b1231012e21480a8809310bc0544047885a02a2020c431015100fe21b80a8807710ec0544039886602a201bc435015100c621580a8805b10e4054402b880202a2012c5bd0151001629180048047114c002402188b6001200fc45d0009006e29e8004802f05ac0024011800212f2004c04d001234ac1438d2e8013019c1454007800600fc003850b020206f2003d297000e00dc023803f10fe004401480490002154c0fe80090aea1f343b284bf065d002600180a9008216f4295803a800300240009259002d006606b80a8802f005c00280092062006400880a7000e015c00d8017000a03a429380308037005c036401980121884000401780120004343861312a2005c05f8cf10d7600240008951002e02fc1db8076802f1a1c3098290801300242f886bb0ca60bfc3248869076a31c2004c3b5076621a452d40018002141400c8009000219ec35d80170336359c7f94017800219ec77f800105b600a400c83bb0a121aec00b824f0a9e45fc0408021003e008c9a8841312c9005e00082db00320cf448a867b0a12205c0548009000a029c01482bf01ae01cc0a580c50be24da423781a1035202dc2fd801b09ae005c25d8521046a0c243c6865505d216bc2a984010b6619d47a1401b80aa250200cd1b50001002e78885468013254400484b500161c0c638400b8be2000433d80b6801317c435d8653000217c47e0867b0c261c0c67840018002004419a80dd0002004419a826700120004008810b0d7600a41cd84628013000442a80108003002435d85f10d420f1c0004009801200ac29580188013002c012801b00ae00e40188009005900e600385a123c9009601480488037015c046400b80ae00a448a804b00720094005808d000d002e00d8557014616cc00540578d760bcc02b8fa90151015e02c9198809b381c69182891c15001e00388468097001c3e34049800e460a023c007036101060038c74807f001c943403b800e2a2a01cc00715f900c60038ad8805b001c559402b800e2dc2012c0071545006e0038b3c8033001c51340158b6602a2008c0070dd1002600d80070a4e001419f8e3d037e0782003c007252a00b4008803900520052003c02d006200640038579006200640fc8011007200a4004811110021d743f68065131e02b4512866d0a5624045044019804a0444400875d002217bc9b0935f03f200b4014868f000646dc94b802b068a207481f80a917821a340a281cf02420e8c06b832f0c51004600c802507620042012c02d023d0066012802d006200e400c8a3d13e600fc53e4019805a00c401d890900620064384403b807200c42958ad0803300fc0124011804a1a3c0018019252e004450a850a802300142938019022220043ae802901de1f24008401980621fb400180a900821a3c01d8018808300e401680310a5628f44f9929314f900ce2628004803300b400c811110021d740148032807f113c088403da16a0012018c03100731a3c01bc059003500d628e80048063031c01a8031009900d601c8009005200d401b80050a5642d40908c6d13c500ee00185350a1500de293803580720444400875d0ffe00a4018801101ce174c0908ad30da62b542a9850f238e19c455f4033897e039a018c3b1007100960018034802b00540a6401b8006142a00bc78701ae005c21c81570129005e00b801b0a2a010200dc09119ad005e664842b19a5003e64685151991) (q (ReplayFast.packedGroup 5 0x6001800f0fae0014042800300ce00a4005815b001e1a7c8ac800700260e4c01780730102006401d8093006200440fe87430fde0004954899b001a02442328069195205046d78e8903863492008c029003d002e007869f000e0e4c00180c326fa3cec005848908dd003e0438005010a004c003800f06424cec2b08e952245003e04380070d42019c00180290e8a01cc03b812f00a20154007815b01020064008816311c642342f580a104fa0022008c087000e1a8400280850026492c31e85e71b52448a007c067005204bc02880d1001600f4023400b800a01fc040400580060014007808f0015003e009805e80170014001808b22fe019c0058423000e021c0088071014619d4007802b1c2634f4726828d014200c405782a52496025412e80910bfa01e2008c0050006022c8bf80670016108c0398015002e37346f48dfb1a3e026c0084017800a000c045917f00ce002c2118073009234746e58de70c6a026c0af8dd4802b000c033800b084601cc7008dff009637e2008cdd7056a076401293a6801f007400a8091014e024a005c003000a004c0618040800b001c03380050006020c005837f0f6a3adc86a84230642003c0688904801702040418001000600140098007010e019c4cd8163009a423401f806b001601f412a8865005d001600b800500de004200bc005004600d2002c01b00ce004c00b8005115a01cc00080030042006403880910146025435a802b003a17f473d4017800e0e040038087004e005c854800321aa3e940018013010e020c035800b0002001c00b806500e6019c8468fe3005e095402e82c500b6446c00680710146025401585ca804f019c0098005115a021c7f18463057d004e0398012803f137401c40138066019c00f8013006e00b40468027007b013403a4037876a001a016c6650cc2007c04d85a9011621a4019800700ce32dc1d9801101aa0c7c03d890e803f1984001866900ce025c03f843e8027021c033806b1066000426a80030066001c00c803b103a0034048908d0f0e028497185270089001e0148007010e004c0448fe280274764003c01f000601ac0008083010e019c0098007057e266c02c802d006600f404c82f50b2e4cea016c0010006004c00f8007057e01cc00c808307c6015c2d385fb0c4e171425c825501e607e40179057001a024c2608094800f021c033807f000d004e00f806b00e6161400180010106023c8bf808b01360f8c02b820f002600b403687d080270a9400980a11a42376c6f5886f1b9d00b6041801f01360f8c0018057041e022c8bf808f00e61614000804f001a00dc6eb8d1f1bd237340168de0809f) (ReplayFast.packedGroup 2 0x4c26b800d00e6021c002800300520004913805100160064040801324ea010c029800700c637f412a908d1af60024050400d80ce001400180290002489c028800b0102010c1168007133617c404e80b908dd002e0008067000600a41168eb7083a401401a80d100c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32251 : (runProg 6 (evenMask 217) (s32251,get4 s32251 0) p32251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h95 h98 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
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
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R Z4940 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R Z5691 u112 112),Z1773,Z1773⟩,⟨Z2837,(R Z7481 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R Z189 u76 76),(R Z4115 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1074,(R Z5047 u78 78),Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z6757,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z7848 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z386,Z4446,Z386,Z386⟩,⟨Z1228,Z5344,Z1228,Z1228⟩,⟨Z2241,Z6898,Z2241,Z2241⟩,Z3390⟩,⟨⟨Z663,(R Z4782 u76 76),Z663,Z663⟩,⟨(R u95 Z1476 95),Z5513,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7217 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3974 u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z4961 u78 78),Z917,Z917⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u102 Z292 102),Z4262,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1116,Z5230,Z1116,Z1116⟩,⟨Z2036,Z6790,Z2036,Z2036⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z440,(R Z4594 u112 112),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5398 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6944 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4832 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5566 u112 112),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2659,(R Z7281 u116 116),Z2659,Z2659⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4038 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z4987 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1853 108),(R Z5839 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2913,(R Z7676 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z321 71),Z4318,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5279,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2105 u42 42),(R Z6845 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u126 Z3303 126)⟩,⟨⟨Z518,(R Z4658 u112 112),Z518,Z518⟩,⟨(R Z1338 u122 122),Z5435,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u127 Z2444 127),Z7038,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3519⟩,⟨⟨Z778,(R (R Z4876 u76 76) u112 112),Z778,Z778⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5595,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2683,Z7378,Z2683,Z2683⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R Z5027 u78 78),Z1034,Z1034⟩,⟨Z1923,Z6715,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z7798 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4374,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u20 20),Z5303,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6875,Z2207,Z2207⟩,Z3351⟩,⟨⟨Z609,(R (R Z4737 u76 76) u78 78),Z609,Z609⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R u121 Z2544 121),(R (R Z7150 u98 98) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩,⟨⟨(R u1 Z825 1),(R Z4901 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),Z5640,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u125 125),Z7429,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z4946 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨(R Z2849 u63 63),(R Z7510 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4207,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5052 u78 78),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6764,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z398 1),Z4462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),Z5355,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6915 u116 116),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3417⟩,⟨⟨Z705,(R (R Z4806 u76 76) u112 112),Z705,Z705⟩,⟨(R u95 Z1487 95),Z5523,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2620,(R Z7228 u28 28),Z2620,Z2620⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3990 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R Z4967 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R Z5818 u112 112),Z1819,Z1819⟩,⟨(R u127 Z2869 127),(R Z7596 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4279,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z5240 u112 112),Z1125,Z1125⟩,⟨Z2055,(R Z6804 u116 116),Z2055,Z2055⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z462 u42 42),Z4610,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6972 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3469⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4836 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5572,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2663 u116 116),Z7300,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4055 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),(R Z4994 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1893 u38 38),(R Z5844 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2925 u116 116),(R (R Z7710 u98 98) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4342 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5287,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6857 u98 98),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3319⟩,⟨⟨(R Z541 u76 76),(R Z4663 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5447 u112 112),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2463,Z7061,Z2463,Z2463⟩,Z3528⟩,⟨⟨Z783,(R (R Z4883 u76 76) u112 112),Z783,Z783⟩,⟨(R u95 Z1637 95),Z5620,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2719,(R Z7403 u98 98),Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4096 u78 78) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5032 u78 78),Z1049,Z1049⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6720,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u121 Z2963 121),(R Z7803 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4394 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),Z5318,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u44 44),Z6884,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3357⟩,⟨⟨Z641,(R (R Z4743 u76 76) u78 78),Z641,Z641⟩,⟨(R u84 Z1429 84),(R Z5488 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2551 121),Z7182,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩,⟨⟨(R u65 Z845 65),(R Z4924 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5645,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),Z7439,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z4950 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1792,(R Z5789 u112 112),Z1792,Z1792⟩,⟨(R u127 Z2853 127),Z7547,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4227 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5203,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6773,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4484,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5383 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2302 46),Z6925,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R (R Z4819 u76 76) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1533 126),Z5528,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2634,(R Z7250 u28 28),Z2634,Z2634⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4002 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z4976 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,Z5823,Z1825,Z1825⟩,⟨Z2885,(R Z7616 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z312 7),Z4290,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨(R u102 Z2068 102),Z6813,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z493,Z4628,Z493,Z493⟩,⟨Z1317,Z5410,Z1317,Z1317⟩,⟨Z2423,(R Z6990 u116 116),Z2423,Z2423⟩,Z3495⟩,⟨⟨Z765,(R Z4844 u76 76),Z765,Z765⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5578,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2668,Z7320,Z2668,Z2668⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4064 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z4998 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1898 102),(R Z5850 u112 112),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2929 u116 116),(R (R Z7741 u28 28) u98 98),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4348,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5292 u112 112),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2126 121),(R Z6862 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z547,(R Z4668 u112 112),Z547,Z547⟩,⟨(R u95 Z1372 95),Z5452,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u57 Z2509 57),Z7077,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z4887 u76 76) u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1643,Z5630,Z1643,Z1643⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4102 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1056,(R (R Z5037 u78 78) u112 112),Z1056,Z1056⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R Z6738 u28 28),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z7815 u98 98) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4410,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z5324,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2221 108),Z6888,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3375⟩,⟨⟨(R Z649 u78 78),(R (R Z4747 u76 76) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1438 84),(R Z5492 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2576,(R Z7192 u28 28),Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u65 Z853 65),(R (R Z4930 u78 78) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5674,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7450 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3919,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z4957 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1805,(R Z5797 u112 112),Z1805,Z1805⟩,⟨Z2858,(R Z7568 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z270 u38 38),Z4243,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1107,Z5220,Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z6783 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u65 Z428 65),Z4491,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5391,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R Z6936 u28 28),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u71 Z736 71),(R Z4826 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),Z5560,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2655,(R Z7265 u98 98),Z2655,Z2655⟩,Z3649⟩⟩,⟨⟨⟨Z35,(R (R Z4023 u76 76) u112 112),Z35,Z35⟩,⟨Z958,(R Z4983 u78 78),Z958,Z958⟩,⟨Z1834,Z5829,Z1834,Z1834⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7641 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4303,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),Z5253,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u112 112),(R Z6831 u98 98),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z503,(R Z4651 u112 112),Z503,Z503⟩,⟨Z1328,(R Z5424 u112 112),Z1328,Z1328⟩,⟨Z2438,(R (R Z7014 u98 98) u116 116),Z2438,Z2438⟩,Z3503⟩,⟨⟨Z774,(R (R Z4869 u76 76) u112 112),Z774,Z774⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5590,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2674,Z7337,Z2674,Z2674⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4074 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5022 u78 78) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1903 102),Z5858,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2946 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4359,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5296 u112 112),Z1197,Z1197⟩,⟨Z2189,(R Z6867 u116 116),Z2189,Z2189⟩,Z3335⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4696,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1378 95),Z5476,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3551⟩,⟨⟨(R u1 Z814 1),(R Z4894 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1651,(R Z5635 u112 112),Z1651,Z1651⟩,⟨Z2761,Z7420,Z2761,Z2761⟩,Z3801⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4110 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1067,(R Z5042 u78 78),Z1067,Z1067⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R Z7830 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4434,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5333 u112 112),Z1224,Z1224⟩,⟨(R u108 Z2225 108),(R Z6893 u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3384⟩,⟨⟨Z654,(R Z4776 u76 76),Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5500,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2593,(R Z7200 u116 116),Z2593,Z2593⟩,Z3613⟩,⟨⟨Z864,(R Z4935 u78 78),Z864,Z864⟩,⟨(R Z1735 u38 38),(R Z5687 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7466 u98 98) u116 116),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z4943 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,Z5693,Z1779,Z1779⟩,⟨Z2838,(R Z7491 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z194,Z4191,Z194,Z194⟩,⟨Z1075,(R Z5048 u78 78),Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z6759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨Z1232,(R Z5345 u112 112),Z1232,Z1232⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6899 u116 116),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3412⟩,⟨⟨(R u46 Z665 46),(R Z4786 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1481,(R Z5514 u112 112),Z1481,Z1481⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),(R Z7219 u98 98),(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3975 u76 76) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z4962 u78 78),Z932,Z932⟩,⟨Z1816,Z5809,Z1816,Z1816⟩,⟨(R u127 Z2865 127),(R Z7592 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z294 u78 78),Z4266,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨Z2047,(R Z6791 u116 116),Z2047,Z2047⟩,(R u127 Z3242 127)⟩,⟨⟨Z443,Z4598,Z443,Z443⟩,⟨Z1282,(R Z5399 u112 112),Z1282,Z1282⟩,⟨(R (R Z2346 u110 110) u125 125),Z6952,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3446⟩,⟨⟨(R u71 Z746 71),(R Z4833 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1584 95),(R Z5567 u112 112),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2660 u116 116),(R Z7285 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4040 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z4988 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1862 108),(R Z5840 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2914,(R Z7692 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5283,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u126 Z3305 126)⟩,⟨⟨Z519,(R Z4659 u112 112),Z519,Z519⟩,⟨(R Z1339 u122 122),(R Z5436 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u127 Z2446 127),(R Z7043 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3521⟩,⟨⟨Z779,(R Z4877 u76 76),Z779,Z779⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5596,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2688 u20 20),(R Z7390 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R (R Z5029 u78 78) u112 112),Z1041,Z1041⟩,⟨(R u102 Z1953 102),Z6716,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2957 121),(R Z7800 u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4386,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u20 20),Z5304,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2209,(R Z6876 u116 116),Z2209,Z2209⟩,Z3352⟩,⟨⟨Z620,(R (R Z4738 u76 76) u78 78),Z620,Z620⟩,⟨Z1421,Z5484,Z1421,Z1421⟩,⟨(R u121 Z2547 121),(R Z7156 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3569⟩,⟨⟨(R u1 Z827 1),(R Z4921 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),Z5641,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2770 u125 125),(R Z7432 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z894 84),(R Z4947 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨(R Z2850 u63 63),Z7515,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4219,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5054 u78 78),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z6767,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z405 1),Z4477,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1245 57),(R Z5356 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6919,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R Z4807 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,Z5524,Z1490,Z1490⟩,⟨Z2623,(R Z7236 u116 116),Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3991 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z4971 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1821,(R Z5819 u112 112),Z1821,Z1821⟩,⟨Z2874,(R Z7605 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z306 7),Z4284,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,Z5241,Z1126,Z1126⟩,⟨(R u102 Z2057 102),(R Z6808 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u127 (R u95 Z3246 95) 127)⟩,⟨⟨(R u106 Z476 106),Z4614,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5405,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6975,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3471⟩,⟨⟨Z758,(R Z4841 u76 76),Z758,Z758⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5574,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2664 u116 116),Z7301,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4059 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R (R Z4995 u78 78) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1894 u38 38),(R Z5845 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2926 u116 116),Z7713,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4343 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z6858 u98 98),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3321⟩,⟨⟨(R Z543 u76 76),(R Z4664 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5448,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2469 46),Z7063,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3530⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4884 u76 76) u112 112),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u95 Z1638 95),Z5621,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2735,Z7404,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4098 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5033 u78 78),Z1051,Z1051⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z6724,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7806 u98 98) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4398,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5319,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2217 108),Z6885,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3359⟩,⟨⟨Z644,(R (R (R Z4744 u76 76) u78 78) u112 112),Z644,Z644⟩,⟨(R u84 Z1431 84),(R Z5489 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2556,Z7188,Z2556,Z2556⟩,Z3575⟩,⟨⟨(R u65 Z847 65),(R Z4925 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5650,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7442 u116 116),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R Z4952 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1794,Z5790,Z1794,Z1794⟩,⟨Z2854,(R Z7550 u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4230,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5213,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6774,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4486 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2304 46),Z6926,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3428⟩,⟨⟨(R u7 Z720 7),(R Z4820 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1535 126),Z5530,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2635,(R Z7254 u28 28),Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z4977 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,Z5825,Z1828,Z1828⟩,⟨Z2888,(R Z7625 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z314 7),Z4291,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2069 102),(R Z6816 u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z497,Z4632,Z497,Z497⟩,⟨Z1320,Z5415,Z1320,Z1320⟩,⟨(R Z2425 u63 63),(R Z6996 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3498⟩,⟨⟨Z769,(R Z4846 u76 76),Z769,Z769⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5579,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2669,(R Z7322 u28 28),Z2669,Z2669⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4067 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4999 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1899 102),Z5854,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2930 u116 116),(R (R (R Z7746 u28 28) u98 98) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4350,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5293 u112 112),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327⟩,⟨⟨Z548,Z4679,Z548,Z548⟩,⟨(R u95 Z1373 95),Z5473,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u57 Z2512 57),Z7079,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4889 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1644,(R Z5632 u112 112),Z1644,Z1644⟩,⟨Z2748,(R Z7415 u98 98),Z2748,Z2748⟩,Z3789⟩⟩,⟨⟨⟨Z163,(R Z4103 u78 78),Z163,Z163⟩,⟨Z1058,(R (R Z5038 u78 78) u112 112),Z1058,Z1058⟩,⟨Z1977,Z6741,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R Z7817 u98 98) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4411,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),Z5325,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2222 108),Z6889,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3376⟩,⟨⟨(R Z650 u78 78),(R (R Z4748 u76 76) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1443 u76 76),Z5494,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7195,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3591⟩,⟨⟨(R u65 Z854 65),(R Z4931 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1706 u98 98),(R Z5680 u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u126 Z2813 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3947 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R Z4958 u78 78),Z907,Z907⟩,⟨Z1808,(R Z5799 u112 112),Z1808,Z1808⟩,⟨(R u127 Z2859 127),(R Z7578 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4254,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6785 u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z430 65),Z4494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5392,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z6938 u98 98),Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4829 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1547 u78 78),Z5561,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2656,(R (R Z7270 u98 98) u116 116),Z2656,Z2656⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4024 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R Z4984 u78 78) u112 112),Z969,Z969⟩,⟨Z1837,Z5833,Z1837,Z1837⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7650 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6832,Z2083,Z2083⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z512,(R Z4652 u112 112),Z512,Z512⟩,⟨Z1331,Z5425,Z1331,Z1331⟩,⟨(R u127 Z2439 127),Z7017,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3505⟩,⟨⟨Z775,(R Z4870 u76 76),Z775,Z775⟩,⟨(R u95 Z1600 95),(R Z5591 u112 112),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2677,Z7347,Z2677,Z2677⟩,Z3756⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4075 u78 78),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5023 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5860,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2947 57),(R Z7762 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4360,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1202,Z5298,Z1202,Z1202⟩,⟨Z2200,Z6868,Z2200,Z2200⟩,Z3337⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4734 u76 76) u78 78),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u95 Z1379 95),Z5478,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u121 Z2538 121),(R Z7105 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩,⟨⟨(R u1 Z817 1),(R Z4895 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,(R Z5636 u112 112),Z1658,Z1658⟩,⟨Z2764,(R Z7421 u116 116),Z2764,Z2764⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4111 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1070,(R Z5043 u78 78),Z1070,Z1070⟩,⟨(R u7 Z1987 7),Z6751,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7832 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4438,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),Z5337,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2226,Z6894,Z2226,Z2226⟩,Z3385⟩,⟨⟨(R u46 Z656 46),(R (R Z4777 u76 76) u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5501,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),Z7201,(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩,Z3614⟩,⟨⟨Z873,(R Z4937 u78 78),Z873,Z873⟩,⟨(R Z1736 u42 42),(R Z5688 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2825,Z7469,Z2825,Z2825⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),(R Z4944 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1782,Z5695,Z1782,Z1782⟩,⟨(R Z2847 u63 63),(R Z7502 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4195,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5049 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u1 Z389 1),Z4458,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6900,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3413⟩,⟨⟨(R u46 Z667 46),(R (R Z4792 u76 76) u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u95 Z1484 95),Z5515,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2613,Z7220,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3982 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z4963 u78 78),Z935,Z935⟩,⟨Z1817,Z5814,Z1817,Z1817⟩,⟨(R u127 Z2866 127),(R Z7594 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4267,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1123,Z5235,Z1123,Z1123⟩,⟨(R Z2052 u38 38),Z6794,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u127 Z3243 127)⟩,⟨⟨Z452,Z4599,Z452,Z452⟩,⟨Z1288,(R Z5400 u112 112),Z1288,Z1288⟩,⟨(R Z2347 u125 125),(R Z6957 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3449⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4834 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1585 95),(R Z5569 u112 112),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R Z2661 u116 116),(R Z7292 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z4989 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5841 u112 112),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2920,(R (R Z7695 u28 28) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z324 71),Z4334,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5285 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6847 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3317⟩,⟨⟨Z535,(R Z4660 u112 112),Z535,Z535⟩,⟨(R Z1340 u122 122),Z5439,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2449 u112 112),Z7050,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3522⟩,⟨⟨Z780,(R Z4878 u76 76),Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5617,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2689 u20 20),(R Z7397 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4094 u78 78) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5030 u78 78),Z1044,Z1044⟩,⟨(R u102 Z1954 102),Z6717,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2961 121),(R (R Z7801 u98 98) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4387,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5308,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2210 u44 44),(R Z6881 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3353⟩,⟨⟨Z621,(R (R Z4739 u76 76) u78 78),Z621,Z621⟩,⟨(R u84 Z1422 84),Z5485,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),(R Z7172 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩,⟨⟨(R u65 Z840 65),(R Z4922 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5643,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),(R Z7436 u98 98),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z4948 u78 78),Z897,Z897⟩,⟨Z1790,Z5703,Z1790,Z1790⟩,⟨(R Z2851 u63 63),(R Z7520 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4223,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5200,Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z6771 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z415 65),Z4478,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5358,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z4811 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1498 u125 125),(R Z5525 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2629,(R Z7246 u116 116),Z2629,Z2629⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3994 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z4972 u78 78) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,(R Z5820 u112 112),Z1822,Z1822⟩,⟨Z2878,(R (R Z7610 u98 98) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z308 7),(R Z4286 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨(R u102 Z2059 102),(R Z6810 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 (R u95 Z3247 95) 127)⟩,⟨⟨(R u106 Z486 106),(R Z4624 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5406,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z6980 u116 116),Z2401,Z2401⟩,Z3472⟩,⟨⟨Z759,(R (R Z4842 u76 76) u112 112),Z759,Z759⟩,⟨(R u95 Z1590 95),Z5575,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2665,Z7302,Z2665,Z2665⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4062 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R Z4996 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1895 u38 38),(R Z5847 u112 112),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2927 u116 116),(R Z7716 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4344 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5289,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2123 121),(R Z6860 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨(R Z544 u76 76),(R Z4666 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1365 u28 28),Z5449,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7072 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3531⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z4885 u76 76) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u95 Z1639 95),(R Z5625 u112 112),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7406,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4099 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z5034 u78 78),Z1053,Z1053⟩,⟨(R (R u102 Z1974 102) u110 110),Z6732,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3018,(R Z7809 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,(R Z5320 u112 112),Z1217,Z1217⟩,⟨(R u108 Z2219 108),Z6886,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3372⟩,⟨⟨(R Z646 u78 78),(R (R Z4745 u76 76) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1433,(R Z5490 u112 112),Z1433,Z1433⟩,⟨Z2560,Z7189,Z2560,Z2560⟩,Z3577⟩,⟨⟨(R u65 Z849 65),(R Z4928 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5672,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),(R (R Z7445 u28 28) u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3895 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R Z4953 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1797,Z5793,Z1797,Z1797⟩,⟨Z2855,(R Z7559 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨Z1103,Z5214,Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z6777 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4488 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z6927,Z2310,Z2310⟩,Z3430⟩,⟨⟨(R u7 Z723 7),(R Z4821 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),(R Z5552 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2651,(R (R Z7255 u28 28) u116 116),Z2651,Z2651⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4018 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R Z4979 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z5826,Z1830,Z1830⟩,⟨Z2897,(R Z7633 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z315 7),Z4294,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5250,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2072 102),Z6818,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z499,Z4644,Z499,Z499⟩,⟨Z1322,Z5419,Z1322,Z1322⟩,⟨(R Z2426 u63 63),(R (R Z6999 u28 28) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3500⟩,⟨⟨Z770,(R Z4847 u76 76),Z770,Z770⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5584,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2671,Z7332,Z2671,Z2671⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4070 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5000 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1900 102),Z5855,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2939 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4355,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,(R Z5294 u112 112),Z1184,Z1184⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6864,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3328⟩,⟨⟨Z551,Z4682,Z551,Z551⟩,⟨Z1375,(R Z5474 u112 112),Z1375,Z1375⟩,⟨(R u57 Z2515 57),(R Z7080 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3547⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z4891 u76 76),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1649,(R Z5633 u112 112),Z1649,Z1649⟩,⟨Z2757,Z7416,Z2757,Z2757⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4104 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1060,(R (R Z5039 u78 78) u112 112),Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z6745,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7821 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4414,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,Z5328,Z1222,Z1222⟩,⟨(R u108 Z2223 108),Z6890,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3380⟩,⟨⟨Z651,(R (R Z4749 u76 76) u78 78),Z651,Z651⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨(R (R Z2582 u54 54) u58 58),Z7197,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3593⟩,⟨⟨(R u65 Z856 65),(R Z4933 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,Z5682,Z1715,Z1715⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7461 u98 98),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3955,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z4959 u78 78) u112 112),Z909,Z909⟩,⟨Z1813,(R Z5800 u112 112),Z1813,Z1813⟩,⟨(R u127 Z2860 127),(R (R Z7589 u28 28) u98 98),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4255,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1109,Z5227,Z1109,Z1109⟩,⟨Z2030,Z6786,Z2030,Z2030⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z431 65),Z4502,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5394,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6939,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3441⟩,⟨⟨(R u71 Z740 71),(R Z4830 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1580 95),Z5563,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2657,Z7273,Z2657,Z2657⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4026 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z4985 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1849 108),Z5835,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2907,Z7668,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z319 71),Z4314,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5277,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R Z6840 u28 28) u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z514,(R Z4654 u112 112),Z514,Z514⟩,⟨(R Z1336 u122 122),Z5429,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u127 Z2441 127),(R Z7020 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3506⟩,⟨⟨Z776,(R Z4871 u76 76),Z776,Z776⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2678,(R Z7372 u98 98),Z2678,Z2678⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4086 u78 78),Z88,Z88⟩,⟨Z1023,(R Z5024 u78 78),Z1023,Z1023⟩,⟨Z1911,Z5866,Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7768 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1203 u20 20),Z5300,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,Z6869,Z2204,Z2204⟩,Z3339⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4735 u76 76) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u95 Z1384 95),Z5479,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u121 Z2541 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩,⟨⟨(R u1 Z819 1),(R Z4896 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5638,Z1659,Z1659⟩,⟨(R Z2766 u125 125),(R Z7424 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4112 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1072,(R Z5044 u78 78),Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R Z6754 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7835 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4442 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),Z5338,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2232,Z6895,Z2232,Z2232⟩,Z3386⟩,⟨⟨Z657,(R Z4778 u76 76),Z657,Z657⟩,⟨(R (R Z1473 u31 31) u61 61),Z5506,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7205 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3615⟩,⟨⟨Z882,(R Z4938 u78 78),Z882,Z882⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5689 u112 112),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2826,Z7471,Z2826,Z2826⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R Z4945 u78 78) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,Z5696,Z1787,Z1787⟩,⟨Z2848,Z7505,Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z5051 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6762 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u1 Z392 1),Z4460,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5349,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2276 108),(R Z6907 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3415⟩,⟨⟨(R Z673 u30 30),(R Z4800 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 Z1485 95),Z5517,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2619,(R Z7225 u116 116),Z2619,Z2619⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3986 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z4964 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R Z5817 u112 112),Z1818,Z1818⟩,⟨(R u127 Z2868 127),(R (R Z7595 u28 28) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4278,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,Z5239,Z1124,Z1124⟩,⟨(R Z2053 u38 38),Z6795,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u127 (R u95 Z3244 95) 127)⟩,⟨⟨Z454,Z4602,Z454,Z454⟩,⟨Z1296,(R Z5401 u112 112),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6961 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3454⟩,⟨⟨(R u71 Z749 71),(R Z4835 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5570 u112 112),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2662 u116 116),Z7295,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4053 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z4993 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨Z2924,(R Z7696 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z325 71),Z4338,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6856 u98 98),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3318⟩,⟨⟨(R Z540 u76 76),(R Z4662 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1341,Z5446,Z1341,Z1341⟩,⟨(R u46 Z2458 46),(R Z7051 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3527⟩,⟨⟨Z782,(R Z4880 u76 76),Z782,Z782⟩,⟨(R u95 Z1633 95),(R Z5618 u112 112),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2690 u20 20),(R Z7401 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4095 u78 78) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5031 u78 78),Z1046,Z1046⟩,⟨(R u102 Z1960 102),Z6719,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2962 121),(R Z7802 u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4391,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨(R Z2212 u44 44),(R Z6883 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3355⟩,⟨⟨Z625,(R (R Z4742 u76 76) u78 78),Z625,Z625⟩,⟨(R u84 Z1425 84),Z5486,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),Z7176,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩,⟨⟨(R u65 Z843 65),(R Z4923 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1675 1),Z5644,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2800 126),Z7437,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z4949 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5705,Z1791,Z1791⟩,⟨Z2852,(R (R Z7529 u28 28) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4225 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5201 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z6772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨(R u65 Z418 65),Z4482,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z5360,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2300 46),(R Z6922 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3425⟩,⟨⟨(R u7 Z714 7),(R Z4814 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1530 126),Z5526,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2632,(R (R Z7249 u28 28) u98 98),Z2632,Z2632⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3998 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z4973 u78 78),Z943,Z943⟩,⟨Z1824,(R Z5821 u112 112),Z1824,Z1824⟩,⟨Z2884,Z7613,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z309 7),(R Z4288 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨Z2062,Z6811,Z2062,Z2062⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4627,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5409,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6985,Z2402,Z2402⟩,Z3489⟩,⟨⟨Z764,(R Z4843 u76 76),Z764,Z764⟩,⟨(R u95 Z1591 95),Z5577,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2667,(R Z7318 u116 116),Z2667,Z2667⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4063 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z4997 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z5848 u112 112),Z1897,Z1897⟩,⟨Z2928,(R Z7732 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z330 71),Z4347,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R (R Z6861 u98 98) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3323⟩,⟨⟨Z545,(R Z4667 u112 112),Z545,Z545⟩,⟨(R u95 Z1368 95),Z5451,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2507,Z7075,Z2507,Z2507⟩,Z3534⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z4886 u76 76) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u95 Z1640 95),Z5626,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7409 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨Z141,(R Z4100 u78 78),Z141,Z141⟩,⟨Z1054,(R (R Z5036 u78 78) u112 112),Z1054,Z1054⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6733,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u57 Z3020 57),(R (R Z7810 u98 98) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4407,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),Z5322,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),Z6887,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3373⟩,⟨⟨(R Z647 u78 78),(R (R Z4746 u76 76) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 Z1435 84),(R Z5491 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2570,Z7191,Z2570,Z2570⟩,Z3579⟩,⟨⟨(R u65 Z851 65),(R Z4929 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5673 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z7446 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R Z4954 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1799,(R Z5796 u112 112),Z1799,Z1799⟩,⟨(R u127 Z2856 127),(R Z7566 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4239,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1105,(R Z5215 u112 112),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5390 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2332,Z6931,Z2332,Z2332⟩,Z3433⟩,⟨⟨(R u71 Z733 71),(R Z4824 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),(R Z5559 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,(R Z7256 u28 28),Z2652,Z2652⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4022 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R Z4982 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z5828,Z1831,Z1831⟩,⟨(R (R Z2899 u54 54) u64 64),Z7636,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4302,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5251 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,Z6822,Z2075,Z2075⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z500,(R Z4650 u112 112),Z500,Z500⟩,⟨Z1326,Z5423,Z1326,Z1326⟩,⟨(R Z2427 u63 63),(R Z7009 u98 98),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3501⟩,⟨⟨Z771,(R Z4868 u76 76),Z771,Z771⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5589,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2672,(R Z7333 u28 28),Z2672,Z2672⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4071 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5021 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1902 102),Z5857,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),(R Z7753 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4358,Z334,Z334⟩,⟨Z1191,(R Z5295 u112 112),Z1191,Z1191⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z6866,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,Z3333⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨Z1376,Z5475,Z1376,Z1376⟩,⟨(R u57 Z2518 57),(R Z7093 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨Z811,(R Z4892 u76 76),Z811,Z811⟩,⟨Z1650,(R Z5634 u112 112),Z1650,Z1650⟩,⟨Z2758,Z7418,Z2758,Z2758⟩,Z3800⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4107 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1064,(R (R Z5040 u78 78) u112 112),Z1064,Z1064⟩,⟨(R u7 Z1984 7),(R Z6746 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R Z7825 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4422,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,Z5332,Z1223,Z1223⟩,⟨(R u108 Z2224 108),(R Z6891 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3382⟩,⟨⟨Z653,(R Z4771 u76 76),Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5497,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2584 u58 58),Z7199,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3594⟩,⟨⟨Z859,(R Z4934 u78 78),Z859,Z859⟩,⟨(R (R Z1734 u38 38) u42 42),Z5685,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 Z2816 126),(R Z7465 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z4960 u78 78),Z915,Z915⟩,⟨Z1814,Z5805,Z1814,Z1814⟩,⟨(R u127 Z2862 127),(R Z7590 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4259,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R Z5228 u112 112),Z1114,Z1114⟩,⟨Z2035,Z6788,Z2035,Z2035⟩,(R u126 Z3208 126)⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5397 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6941,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z742 71),(R (R Z4831 u76 76) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1582 95),Z5564,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2658,(R Z7276 u116 116),Z2658,Z2658⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),(R Z4986 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1851,(R Z5838 u112 112),Z1851,Z1851⟩,⟨Z2912,(R Z7671 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5278 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z6841 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3301 126)⟩,⟨⟨Z515,(R Z4655 u112 112),Z515,Z515⟩,⟨(R Z1337 u122 122),Z5431,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u127 Z2443 127),(R Z7025 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3517⟩,⟨⟨Z777,(R Z4874 u76 76),Z777,Z777⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5593,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2680,(R (R Z7375 u98 98) u116 116),Z2680,Z2680⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5026 u78 78),Z1032,Z1032⟩,⟨Z1914,Z6713,Z1914,Z1914⟩,⟨(R u121 Z2955 121),(R Z7797 u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4370,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5301,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2206,(R Z6872 u116 116),Z2206,Z2206⟩,Z3341⟩,⟨⟨Z599,(R (R Z4736 u76 76) u78 78),Z599,Z599⟩,⟨(R u95 Z1385 95),(R Z5481 u112 112),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u121 Z2542 121),(R Z7145 u98 98),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩,⟨⟨(R u1 Z823 1),(R Z4899 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5639,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u125 125),(R Z7426 u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4114 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1073,(R Z5045 u78 78),Z1073,Z1073⟩,⟨(R u7 Z1992 7),(R Z6756 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z7846 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4443 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5340,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,Z6896,Z2233,Z2233⟩,Z3388⟩,⟨⟨(R u46 Z659 46),(R Z4781 u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u95 Z1475 95),Z5509,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),(R Z7213 u116 116),(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,Z3616⟩,⟨⟨Z884,(R Z4939 u78 78),Z884,Z884⟩,⟨Z1765,(R Z5690 u112 112),Z1765,Z1765⟩,⟨Z2832,(R Z7472 u116 116),Z2832,Z2832⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32251 ok32251)
