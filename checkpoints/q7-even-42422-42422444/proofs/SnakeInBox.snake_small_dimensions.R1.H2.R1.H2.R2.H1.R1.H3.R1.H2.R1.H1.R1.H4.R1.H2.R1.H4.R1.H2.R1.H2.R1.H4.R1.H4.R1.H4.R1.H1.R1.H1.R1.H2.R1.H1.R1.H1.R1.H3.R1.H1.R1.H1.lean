import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s42663 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 95669055742114) (lf 1884262) (lf 95669055742114) (lf 95669055742114)) (node (lf 13490512069) (lf 138000118751274) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 6051225687487578062860) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 132503030833297) (lf 7896107283534492270646) (lf 132503030833297) (lf 132503030833297)) (node (lf 131955087179920) (lf 1130534358420930582) (lf 131955087179920) (lf 131955087179920)) (node (lf 7584194661) (lf 972885277557686292) (lf 7584194661) (lf 7584194661))) (node (node (lf 10404224882845128286226) (lf 8412580074508629049372) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015911211163) (lf 8412634137495366893632) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 1130522265537675312) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 999900283084193824) (lf 16712130791) (lf 16712130791))) (node (node (lf 4362346513) (lf 125356540198966) (lf 4362346513) (lf 4362346513)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 6241820701) (lf 8781325793804024987656) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7527136367765052981292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175256455500821782594) (lf 1130511267736879112) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 65427989127207) (lf 7969759128750899150860) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1187981) (lf 105563585773596) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 8486484158687564480566) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 1130494776672829472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210991) (lf 7969714098252183502870) (lf 7584210991) (lf 7584210991))) (node (node (lf 981886983952629915) (lf 9150503880653881835548) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11732417495893667069982) (lf 125357211287616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8120967257) (lf 1130512371275055172) (lf 8120967257) (lf 8120967257)) (node (lf 140754200477912) (lf 891800694129475616) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1335331) (lf 123158187999296) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 8486511196778003169364) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034719) (lf 7231889363602151653384) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 104465953521726) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1140924421) (lf 3514795) (lf 1140924421) (lf 1140924421)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 14832738507) (lf 1130511268005314572) (lf 14832738507) (lf 14832738507)) (node (lf 1108012517094375590) (lf 972859988789870612) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161240211) (lf 7527046286976412385308) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8486367067296275890234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106488855) (lf 1130496975964553252) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194349) (lf 7969876227838769135638) (lf 16175194349) (lf 16175194349))) (node (node (lf 120957017759898) (lf 9150566931048665137180) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738356260913) (lf 8265123239698251857992) (lf 35738356260913) (lf 35738356260913)) (node (lf 1117015867454570696) (lf 138003608305758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1941725) (lf 7969876235535350530084) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 117661435084876) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8855464093750886432854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018337) (lf 7453367386077380771848) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 8781532989073698357310) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 138003608223764) (lf 7449731147) (lf 7449731147)) (node (lf 7449976907) (lf 891800691847462932) (lf 7449976907) (lf 7449976907))) (node (node (lf 1543675913) (lf 100066027552796) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 137999850209318) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 828753601236353050) (lf 2056403) (lf 2056403))) (node (node (lf 10805829783) (lf 117659287601196) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 8265096220299510841420) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245001371) (lf 855758700151996424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912193109418018) (lf 131955757547606) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126457260597442) (lf 9150666047623862812768) (lf 126457260597442) (lf 126457260597442)) (node (lf 17248821409) (lf 693631310173995020) (lf 17248821409) (lf 17248821409)) (node (lf 3391803) (lf 1071964470836527172) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 6863008545114027376684) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 138003608412254) (lf 13490512009) (lf 13490512009)) (node (lf 130307497681061) (lf 7305604284502109274124) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 7822338321638029361206) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 1130496975293464602) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 1071965570347876372) (lf 7315693613) (lf 7315693613))) (node (node (lf 87421711769747) (lf 7527172387765978988572) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126002723126591642) (lf 116561118134336) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288983) (lf 138001461477438) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 7305766425083811184672) (lf 16577781943) (lf 16577781943))) (node (node (lf 123705863954589) (lf 1490998) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 131955086458956) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 828750301493461000) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 8781505959779352690736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14631403723) (lf 1130525561388253192) (lf 14631403723) (lf 14631403723)) (node (lf 61029808136231) (lf 855785093665898508) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 117658213859356) (lf 11879587985) (lf 11879587985)) (node (lf 1507506) (lf 9150611981338590085174) (lf 1507506) (lf 1507506)) (node (lf 102762974726248130400518164) (lf 138001058627616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16108085478) (lf 7969741119849947774998) (lf 16108085478) (lf 16108085478))) (node (node (lf 18143888236565) (lf 8265096193911231774748) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 8265060189303468556360) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762043093) (lf 138001863475268) (lf 136903762043093) (lf 136903762043093)) (node (lf 140754200232120) (lf 972865487422292000) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3422871587) (lf 1572928) (lf 3422871587) (lf 3422871587)) (node (lf 117111747322053) (lf 9150611997831264501844) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913148743045081579550) (lf 792708308187611144) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244321) (lf 999907981276201030) (lf 3244321) (lf 3244321)))) (node (node (node (lf 109960827576452) (lf 3506533) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 855768595756695572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838921751) (lf 8264916049926136627228) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 8486403096093294919738) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1130514568150859812) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952497) (lf 8781541974282720559126) (lf 17248952497) (lf 17248952497))) (node (node (lf 1302559) (lf 9150593952646429409308) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 123158724870216) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52233044189211) (lf 5534653800828964536328) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 828755801064947750) (lf 17249018049) (lf 17249018049))) (node (node (lf 125905692565667) (lf 136353133035596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098144) (lf 7453376393276635529224) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440941) (lf 8781541996272953114686) (lf 3440941) (lf 3440941)))) (node (node (node (lf 112710479093893) (lf 3441009) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 131952938975276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101173961) (lf 1130493676490096662) (lf 15101173961) (lf 15101173961)) (node (lf 7449894955) (lf 855774093314916372) (lf 7449894955) (lf 7449894955))) (node (node (lf 5972877321) (lf 7822257242551085383708) (lf 5972877321) (lf 5972877321)) (node (lf 9076653868811560468630) (lf 125356808634426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1130507971483648042) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 7969876230037792391194) (lf 1728691) (lf 1728691))) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231053472) (lf 116561923440716) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9224371956933029609626) (lf 74773770174472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 972868785957175334) (lf 3547567) (lf 3547567))) (node (node (lf 126455515504802) (lf 136354072559706) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 765688905285664780) (lf 827491) (lf 827491)) (node (lf 3309887) (lf 999907975907491910) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 59926672416811) (lf 7084387488397454164012) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 1130488177992351752) (lf 119310502109321) (lf 119310502109321)) (node (lf 129757741858980) (lf 7010483400919983849484) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 2214731789) (lf 3441021) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8265096208204882935862) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1130511268944838682) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 118754235842580) (lf 16175177901) (lf 16175177901))) (node (node (lf 120407060603027) (lf 8412616103305648078876) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124061) (lf 8855401031261475225664) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 138004682702958) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 855771897110446112) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454621) (lf 126456320278586) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 8855401042256591503444) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 7969714090555602108424) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 972874283515314224) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3293535) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1130485979237498892) (lf 42336231399437) (lf 42336231399437)) (node (lf 127008828350631) (lf 972854492306014220) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 1130512368859136032) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16040902830) (lf 882806692101259286) (lf 16040902830) (lf 16040902830))) (node (node (lf 33537051025421) (lf 116558702215196) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911309471) (lf 112163608428616) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622493385) (lf 138001997692998) (lf 123709622493385) (lf 123709622493385)) (node (lf 892989) (lf 828753601907441700) (lf 892989) (lf 892989))) (node (node (lf 12013838499) (lf 119860189937736) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 136353669906516) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245099679) (lf 999900281473581064) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 118759604682840) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8412679162496524402732) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 137999715434516) (lf 13758931085) (lf 13758931085)) (node (lf 66527500755017) (lf 84669374873620) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 8043735281518988918842) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1130500274633703462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974899) (lf 8781623039076013375510) (lf 974899) (lf 974899))) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 125357748158536) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157561459784024256) (lf 891813892429758502) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 125905692565637) (lf 125358553464916) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858498) (lf 123159932829786) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 17248821471) (lf 7969903241739952013320) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 999903577860980798) (lf 3178801) (lf 3178801)))) (node (node (node (lf 918820095555379332) (lf 3359091) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11216124826914795126800) (lf 8486340043499488362550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101173905) (lf 138001058545686) (lf 15101173905) (lf 15101173905)) (node (lf 1630363545496207402) (lf 118759604551700) (lf 1630363545496207402) (lf 1630363545496207402))) (node (node (lf 5972959241) (lf 8412553052910864777244) (lf 5972959241) (lf 5972959241)) (node (lf 16711688377) (lf 7822320312737077985344) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 1130522265135022122) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 747685506053357600) (lf 958549) (lf 958549))) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 8265123241897275113548) (lf 5033730115) (lf 5033730115)) (node (lf 6510321755) (lf 6493929528659879837704) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 792726999885283370) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 9150666050922397696102) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369789603) (lf 882782497342128140) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 999917871512141912) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8486340038001930223660) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1130496974085505032) (lf 50032947060803) (lf 50032947060803)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 8412679167994082541622) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 1130525562596212762) (lf 14430134467) (lf 14430134467)) (node (lf 1080994217999302828) (lf 7010456384819777716246) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 120409073901723) (lf 8043699236229295472668) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 1130522266477199422) (lf 5973385289) (lf 5973385289)) (node (lf 141303956299993) (lf 882793494874718240) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1008911880453079196) (lf 109964048269376) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681079912863791333380) (lf 8412697198885266473044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8265136760400524181660) (lf 6493992579054663139336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 109962706092076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249124504285601153036) (lf 1130494775330652172) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 135805189808295) (lf 855766396733407252) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 6715389547731715719196) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7822284280641524072506) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960776315076) (lf 1130525562998865952) (lf 120960776315076) (lf 120960776315076)) (node (lf 1657386792662171752) (lf 1071957876451164182) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85837127663780156267462668) (lf 117658213859356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864796144299262110) (lf 116561655005256) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9150593986187843240136) (lf 138002266128458) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056429) (lf 792723701350400036) (lf 2056429) (lf 2056429))) (node (node (lf 15235080355) (lf 131954818023496) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8412724221582542372950) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269340830) (lf 8191210127429340741640) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309863) (lf 130854232637544) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9887652997286160605188) (lf 3441003) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 16845832212) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642313) (lf 792721498568917012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117659959222418) (lf 8043600157037493141532) (lf 117659959222418) (lf 117659959222418)) (node (lf 100617327796375) (lf 8265105217603160948794) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 1130512369261789222) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 7231844337501482516506) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 105564659515436) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 9150666034429723279432) (lf 141300197744801) (lf 141300197744801)) (node (lf 12765570287955624935450) (lf 720650709317615624) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227907) (lf 101166210678822) (lf 3227907) (lf 3227907))) (node (node (lf 1324087980348203042) (lf 1736788) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007083520195) (lf 131956025983066) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101304993) (lf 8781623031379431981064) (lf 15101304993) (lf 15101304993)) (node (lf 3309873) (lf 909834883848290372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 253969) (lf 3375481) (lf 253969) (lf 253969)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174882961) (lf 1130514567211335702) (lf 16174882961) (lf 16174882961)) (node (lf 925805) (lf 999903577189629972) (lf 925805) (lf 925805))) (node (node (lf 50029725442067) (lf 7822284264148849655836) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115739) (lf 109964048269376) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798001593970114710) (lf 1130507971886301232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346525) (lf 116560447045686) (lf 4362346525) (lf 4362346525)) (node (lf 13356277955) (lf 119860458373196) (lf 13356277955) (lf 13356277955)) (node (lf 6510321749) (lf 7305586267904576503816) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 7969876238833885413418) (lf 3244301) (lf 3244301))) (node (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 137998105485324) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 999876089398591500) (lf 1876069) (lf 1876069)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 102266259734699) (lf 136355548954736) (lf 102266259734699) (lf 102266259734699)) (node (lf 119310502125765) (lf 138000521404464) (lf 119310502125765) (lf 119310502125765)) (node (lf 107598678058756990325784612) (lf 6125012663782550487052) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1216014783430770704) (lf 3506553) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 132504104607889) (lf 8265042165009354391606) (lf 132504104607889) (lf 132504104607889)) (node (lf 131956429389968) (lf 1130491477735243802) (lf 131956429389968) (lf 131956429389968)) (node (lf 7584194637) (lf 107759119400980) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404368998033204142098) (lf 8855301932278463594524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078634) (lf 112163071557696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973401685) (lf 1130525564072607792) (lf 5973401685) (lf 5973401685)) (node (lf 16712130775) (lf 101165808025632) (lf 16712130775) (lf 16712130775))) (node (node (lf 6510092321) (lf 126456051843126) (lf 6510092321) (lf 6510092321)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 6241755165) (lf 5903651732698609958920) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 972878686393663536) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 7822284272944942678060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410282221763) (lf 1130512367248523272) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 765688909446594572) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715081) (lf 109961632350236) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 119858981978166) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 1130496975696117792) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449927759) (lf 720658410730946582) (lf 7449927759) (lf 7449927759))) (node (node (lf 981886983818403986) (lf 112160655638556) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732412989545260630046) (lf 126456722931776) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8120901705) (lf 1130514570298343492) (lf 8120901705) (lf 8120901705)) (node (lf 140754200477880) (lf 7969903254934091546656) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2617548835) (lf 125357211287616) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 8855446078252865290324) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 7305676339897124077576) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 1071961177267748926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899086345) (lf 3391845) (lf 4899086345) (lf 4899086345)) (node (lf 3288719399) (lf 8855355984270085161004) (lf 3288719399) (lf 3288719399)) (node (lf 15906480331) (lf 1130512367516958732) (lf 15906480331) (lf 15906480331)) (node (lf 1108016365720617126) (lf 82470351585300) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 945853788618670227) (lf 7822194192156302082076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11437512784544503578646) (lf 8855301948771138011194) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1130500274499485732) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248952559) (lf 882787997316579350) (lf 17248952559) (lf 17248952559))) (node (node (lf 990879889489084556) (lf 119857237147676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356260897) (lf 9150566955237920948296) (lf 35738356260897) (lf 35738356260897)) (node (lf 1117015867454554312) (lf 1130534363252768862) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140754267504860) (lf 882795693897973796) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1315075282931302404) (lf 119860458373196) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8412670170696942895236) (lf 125358687682646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 7969876220142187741192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260715) (lf 7969885257028256448574) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 125355869110316) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 138004682096660) (lf 6375989319) (lf 6375989319)) (node (lf 7449976875) (lf 972865486348091412) (lf 7449976875) (lf 7449976875))) (node (node (lf 5972877333) (lf 7084387479601361141788) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 1130534359494672422) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 7453250302382673575962) (lf 2056371) (lf 2056371))) (node (node (lf 12819112095) (lf 119858310889516) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 8412670172889455689804) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120410684874907) (lf 882780298318872584) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298467) (lf 136353804124246) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575462789314) (lf 131956428636256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9445746397716005191840) (lf 720652908340871180) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440955) (lf 909835983359918150) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125705) (lf 1130480481410842632) (lf 119310502125705) (lf 119310502125705)) (node (lf 125909316706469) (lf 7969687071156861091852) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11678236816) (lf 3375485) (lf 11678236816) (lf 11678236816)) (node (lf 1080969475564880016) (lf 7896125297933001785398) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (node (lf 7315497005) (lf 972888576092618772) (lf 7315497005) (lf 7315497005))) (node (node (lf 102815008792731) (lf 7822320292945868685340) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 8043744292016778559552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66526426882121) (lf 138001998348358) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 7453340377673756033056) (lf 16577650871) (lf 16577650871))) (node (node (lf 123708011454623) (lf 105565599039546) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853149) (lf 7231844327605877866504) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 7969876242132420296752) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 8486367059599694495788) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860459299010) (lf 137997836943368) (lf 119860459299010) (lf 119860459299010)) (node (lf 108203214782563847118798918) (lf 7969849200743446724620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1319057) (lf 119857237147676) (lf 1319057) (lf 1319057)) (node (lf 12349489316) (lf 125356540198966) (lf 12349489316) (lf 12349489316)) (node (lf 121510599237843) (lf 855771897982861344) (lf 121510599237843) (lf 121510599237843)) (node (lf 131957436235950) (lf 7969786155846221561878) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 8412634141893413404744) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622509769) (lf 1130534361507938372) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056411) (lf 8781623044573571514400) (lf 2056411) (lf 2056411))) (node (node (lf 6644097059) (lf 112163608428616) (lf 6644097059) (lf 6644097059)) (node (lf 125907840344261) (lf 125358553464916) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025195735) (lf 855785093397463048) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277089) (lf 108864000032838) (lf 3277089) (lf 3277089)))) (node (node (node (lf 109960827576452) (lf 3359079) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 137998775795732) (lf 130305886871693) (lf 130305886871693)) (node (lf 57731273498697) (lf 882790193923571732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10256777044239291965458) (lf 8412490002516081475612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015777091751) (lf 109963645616186) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907479) (lf 1130525563267301412) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153054011731837104) (lf 7969903249436533407766) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047702560) (lf 8486529204579442917448) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 51133398212635) (lf 5682227753418909384712) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952545) (lf 828759099599880230) (lf 17248952545) (lf 17248952545))) (node (node (lf 15369281699) (lf 1671244) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 136353804124246) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321437) (lf 7969885227341442498568) (lf 15101321437) (lf 15101321437)) (node (lf 3457325) (lf 7969903271426765963326) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 16174915785) (lf 1130494776001740822) (lf 16174915785) (lf 16174915785)) (node (lf 7449698347) (lf 101166210138132) (lf 7449698347) (lf 7449698347))) (node (node (lf 2214764553) (lf 7896044218846057807900) (lf 2214764553) (lf 2214764553)) (node (lf 12953526455) (lf 126456320278586) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 1130511270018580522) (lf 135804653068487) (lf 135804653068487)) (node (lf 1126035161941164210) (lf 972862188887408666) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14966579355) (lf 131952938975276) (lf 14966579355) (lf 14966579355)) (node (lf 1153027619828400288) (lf 8265105227498765598796) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9224362949183415074970) (lf 1071931485487005704) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 999890383721447462) (lf 3178761) (lf 3178761))) (node (node (lf 126456052375714) (lf 1785946) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166964805) (lf 9150666049822886068324) (lf 48933166964805) (lf 48933166964805)) (node (lf 843875) (lf 792710503452540940) (lf 843875) (lf 843875)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 33538124898341) (lf 7379535393577343860780) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564270217) (lf 1130491476527284232) (lf 14564270217) (lf 14564270217)) (node (lf 125909249589412) (lf 7231844329804901122060) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3288473613) (lf 3473789) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 116560447045686) (lf 1499315) (lf 1499315)) (node (lf 14295916739) (lf 1130512368456482842) (lf 14295916739) (lf 14295916739)) (node (lf 15906676941) (lf 1071975465952673812) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073885339) (lf 9150485866255372320796) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769429) (lf 1130511271360757822) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 8781505950983259668512) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 123708011454609) (lf 131953878499386) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 8191075019440519381000) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688525) (lf 1130488178260787212) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805726941383) (lf 720658405899026452) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 136351656640566) (lf 34638307680295) (lf 34638307680295)) (node (lf 120960776315090) (lf 909815093511405600) (lf 120960776315090) (lf 120960776315090)) (node (lf 1974385) (lf 891813891356016662) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 8043744272225569259548) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 7896161336625625464904) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904298930389) (lf 1130534361642156102) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 7969759141945038684196) (lf 761917) (lf 761917))) (node (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8265123247394833252438) (lf 125907571875973) (lf 125907571875973)) (node (lf 123160269373654) (lf 7231979435594699227144) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211559) (lf 1071975470918910040) (lf 3211559) (lf 3211559)))) (node (node (node (lf 24740152582149) (lf 3342697) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449600047) (lf 117659287601196) (lf 7449600047) (lf 7449600047)) (node (lf 14832738445) (lf 137999849668628) (lf 14832738445) (lf 14832738445)) (node (lf 66528037642341) (lf 1071941381091704852) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782210711) (lf 6863008536317934354460) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8265096210403906191418) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110882003) (lf 138001058676774) (lf 122610110882003) (lf 122610110882003)) (node (lf 811091) (lf 6051252716781923729434) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 8855473093253559795784) (lf 106115691389089) (lf 106115691389089)) (node (lf 50033349713947) (lf 6493884492663606050824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 15369281669) (lf 126458065109076) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504854519879) (lf 9150612001129799385178) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15101321377) (lf 909801898499457032) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 1071961172301643838) (lf 3211569) (lf 3211569)))) (node (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494649641645491191824) (lf 8855274924974350483510) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16174915729) (lf 1130507970141470742) (lf 16174915729) (lf 16174915729)) (node (lf 1630363545496010794) (lf 12348882964) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 1261056276323024916) (lf 102265050841116) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 136352328261814) (lf 7896107289032050409536) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571222) (lf 1130525563669954602) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 7969759139746015428640) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 105565330604086) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 8412697194487219961932) (lf 5033746499) (lf 5033746499)) (node (lf 6241869909) (lf 828744803935240200) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 972878685991010346) (lf 3326217) (lf 3326217))) (node (node (lf 3959791659) (lf 1835104) (lf 3959791659) (lf 3959791659)) (node (lf 48933166964745) (lf 131956831289446) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 891789696731086860) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 1071975465952804952) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 106663500726404) (lf 3490133) (lf 106663500726404) (lf 106663500726404)) (node (lf 59926672416805) (lf 8855274919476792344620) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107537483) (lf 1130500272620437512) (lf 6107537483) (lf 6107537483)) (node (lf 57731273482279) (lf 7969732107153134878732) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8486466144289054965814) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 137999044902938) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999))) (node (node (lf 120409073868947) (lf 8265060165114212745244) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 1130525565012131902) (lf 8120901717) (lf 8120901717)) (node (lf 141303956299961) (lf 7453376406470775062560) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8265006124671624773776) (lf 112163071557696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115941660810297348) (lf 8855419056655101018196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 909831590682116158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 7822338316140471222316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 1130496974353940492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108016365720846534) (lf 882787994900283412) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013723795) (lf 6862963500321660567580) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 7896071256936496496698) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 137999447556128) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 7969849206241004863510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88521223397517) (lf 8265123215508996046876) (lf 88521223397517) (lf 88521223397517)) (node (lf 864796144030826654) (lf 8265105225299742343240) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008925627905638600) (lf 1130534361910591562) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056413) (lf 855785095276511268) (lf 2056413) (lf 2056413))) (node (node (lf 12013887651) (lf 136352864600136) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8855446079352376918102) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177982622) (lf 855758702970912776) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326247) (lf 7305793463174249873470) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9887797112474236461060) (lf 3457387) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040468655) (lf 119858310889516) (lf 16040468655) (lf 16040468655)) (node (lf 8707854107422429315212) (lf 138001460477972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040712) (lf 101165807435796) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117659959279767) (lf 8264961085922410414108) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015642742935) (lf 8412679170193105797178) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653084887) (lf 1130514568285077542) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 109962706092076) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 131954818023496) (lf 106115288670369) (lf 106115288670369)) (node (lf 12765561280206010400794) (lf 747672307484491784) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 1324114368627269666) (lf 119861129461846) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 127008023060679) (lf 136354072559706) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248821465) (lf 999873891047030792) (lf 17248821465) (lf 17248821465)) (node (lf 3359031) (lf 8191327254005001420868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 132504104607919) (lf 7896071254737473241142) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079569) (lf 1130522263792844822) (lf 16175079569) (lf 16175079569)) (node (lf 893029) (lf 104460584468500) (lf 893029) (lf 893029))) (node (node (lf 50031738724379) (lf 7896071240443822080028) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 1130511270421233712) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 882806692772347936) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830173) (lf 117659958689846) (lf 6509830173) (lf 6509830173)) (node (lf 13624713411) (lf 8412724216084984234060) (lf 13624713411) (lf 13624713411)) (node (lf 6510321741) (lf 7969669054559328321544) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 882798992432857130) (lf 3260685) (lf 3260685))) (node (node (lf 102815948431523) (lf 1867876) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 137998776573974) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930430971973) (lf 76972793430028) (lf 59930430971973) (lf 59930430971973)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 102266125508770) (lf 1966192) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514274869385) (lf 138001460928574) (lf 110514274869385) (lf 110514274869385)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 9150485880549023481910) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 131956429357200) (lf 1130493676758532122) (lf 131956429357200) (lf 131956429357200)) (node (lf 7584194605) (lf 972886377069330452) (lf 7584194605) (lf 7584194605))) (node (node (lf 10404369013426501156891) (lf 9150449837458353291292) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 7896161332227578953792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287348809) (lf 138000521297968) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 1071957877122252832) (lf 16712130743) (lf 16712130743))) (node (node (lf 87046201075363972919820304) (lf 131953610063926) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235342531) (lf 125358016593996) (lf 15235342531) (lf 15235342531)) (node (lf 15101305051) (lf 693629116385280008) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 101166881767472) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 7896071249239915102252) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860459299010) (lf 1130514566271811592) (lf 119860459299010) (lf 119860459299010)) (node (lf 61029808365607) (lf 7969786150348663422988) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 11879456905) (lf 112160655638556) (lf 11879456905) (lf 11879456905)) (node (lf 12416606373) (lf 8412724203990356328502) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632900) (lf 792721503199559712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143398363182) (lf 7969732112650693017622) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 981886983952621714) (lf 7896161312436369653788) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691405495) (lf 131954281152576) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709622509781) (lf 1130522266879852612) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153058410315055288) (lf 909815092638990368) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2885984291) (lf 131954281152576) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9150593983432754987092) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913153249393756454942) (lf 7969759126551875895304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490077) (lf 107764488405060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885118226436) (lf 3424613) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 1130514566540247052) (lf 13758980237) (lf 13758980237)) (node (lf 9076870067985174806694) (lf 738675003700232212) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5704491029) (lf 7895981168451274506268) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091763) (lf 105565599039546) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470487) (lf 138001058660388) (lf 52232641470487) (lf 52232641470487)) (node (lf 16175194289) (lf 7969885235038023893014) (lf 16175194289) (lf 16175194289))) (node (node (lf 120956816408716) (lf 8412724189696705167388) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738356162593) (lf 119860189937736) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794139) (lf 138004682096744) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 8191327236412815376420) (lf 17249018097) (lf 17249018097))) (node (node (lf 10773348923200854310916) (lf 125358016593996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 126458199326806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517664) (lf 882780300735184904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309867) (lf 8191246185913173721150) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 8855473077860397006892) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1130488178931875862) (lf 7449731143) (lf 7449731143)) (node (lf 7315480619) (lf 87967909806100) (lf 7315480619) (lf 7315480619))) (node (node (lf 2214780937) (lf 7379535384781250838556) (lf 2214780937) (lf 2214780937)) (node (lf 9076626847213796245654) (lf 8486529196882861523002) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 1130500274902138922) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 855785094605422618) (lf 1859795) (lf 1859795))) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231119024) (lf 8855392030659290234956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224371956933029675210) (lf 891787497707831304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 1753174) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129735) (lf 136354475212896) (lf 126458200129735) (lf 126458200129735)) (node (lf 1859683) (lf 738667307118788620) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 8191327255104513048646) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1161964990027153412) (lf 3440973) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 33538393350187) (lf 8855256905078282829868) (lf 33538393350187) (lf 33538393350187)) (node (lf 14564270277) (lf 137997836255240) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 6051252709085342334988) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 8265060179407863906358) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6107619411) (lf 138001058578458) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 111057654333460) (lf 16175177957) (lf 16175177957))) (node (node (lf 120407194837147) (lf 7896107269240841109532) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575931) (lf 8265105220901695832128) (lf 4362575931) (lf 4362575931)) (node (lf 5973401673) (lf 138003206307928) (lf 5973401673) (lf 5973401673)) (node (lf 1117028512710705334) (lf 7969849211738563002400) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 106113677893777) (lf 109963645616186) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 8265105231896812109908) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 7305631303900850290696) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 882802290967740464) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 8855301941074556616748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14631395522) (lf 1130534357481406472) (lf 14631395522) (lf 14631395522)) (node (lf 131407143526599) (lf 8191210129628363997196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1450129) (lf 123155772080156) (lf 1450129) (lf 1450129)) (node (lf 1458340) (lf 126456051843126) (lf 1458340) (lf 1458340)) (node (lf 119311307530437) (lf 1130507970812559392) (lf 119311307530437) (lf 119311307530437)) (node (lf 16108085422) (lf 792716004769005590) (lf 16108085422) (lf 16108085422))) (node (node (lf 33537319477275) (lf 8855392004271011168284) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115691372703) (lf 8486421118188385828936) (lf 106115691372703) (lf 106115691372703)) (node (lf 136904298930391) (lf 1130514570432561222) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056379) (lf 999887085186564128) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 126458065109076) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025195679) (lf 882806691161735176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178789) (lf 1071965575314260038) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13422895236) (lf 3457383) (lf 13422895236) (lf 13422895236)) (node (lf 7449468971) (lf 116559775957036) (lf 7449468971) (lf 7449468971)) (node (lf 14832738501) (lf 137999044263956) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642343) (lf 891797393312530452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 100615985488019) (lf 8855211860285916020764) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8486421110491804434490) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1130534359360454692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 8191327228716233981974) (lf 974947) (lf 974947))) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 11806208975238779502624) (lf 8855464086054305038408) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 52232909905995) (lf 5903588682303826657288) (lf 52232909905995) (lf 52232909905995)) (node (lf 17248952513) (lf 855785095410728998) (lf 17248952513) (lf 17248952513))) (node (node (lf 11611185285) (lf 117661971955796) (lf 11611185285) (lf 11611185285)) (node (lf 12027664488512367419458) (lf 8412724223781565628506) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15101321433) (lf 891787499989942280) (lf 15101321433) (lf 15101321433)) (node (lf 3506477) (lf 972881980096708670) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 7084387493895012302902) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758963857) (lf 1130496975025029142) (lf 13758963857) (lf 13758963857)) (node (lf 6644391979) (lf 96764002959380) (lf 6644391979) (lf 6644391979))) (node (node (lf 5972959253) (lf 8043618171436002656284) (lf 5972959253) (lf 5972959253)) (node (lf 16711622839) (lf 131953878499386) (lf 16711622839) (lf 16711622839)) (node (lf 122609976533143) (lf 1130512369530224682) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 828753601639006240) (lf 991349) (lf 991349))) (node (node (lf 12819095703) (lf 136350985551916) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8412679180088710447180) (lf 1597507) (lf 1597507)) (node (lf 9224371956382669815962) (lf 5903633718300100444168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 8781650069469870669862) (lf 3211529) (lf 3211529))) (node (node (lf 126456052433063) (lf 125359358771296) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259987013) (lf 131956697071716) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504023779) (lf 101164465160204) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 1071965570348154950) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8043618180232095678508) (lf 24741897609229) (lf 24741897609229)) (node (lf 972888033719779464) (lf 1130493675550572552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1062975421309026468) (lf 7305631306099873546252) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 2214731785) (lf 3506557) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 8043744286519220420662) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 1130514567479771162) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 122052770775060) (lf 15906676909) (lf 15906676909))) (node (node (lf 102815008776339) (lf 109961632350236) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362575901) (lf 8265123235300205346880) (lf 4362575901) (lf 4362575901)) (node (lf 6510288981) (lf 1130512370872401982) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988264583256) (lf 7305793446681575456800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 864779649745649808) (lf 136351925076026) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 720650714149552136) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 1071953475720249392) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 792728653582860428) (lf 8265042159511796252716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551710733) (lf 1130491476795719692) (lf 59928551710733) (lf 59928551710733)) (node (lf 135805726941351) (lf 792716001010696212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 7379562422871689527354) (lf 34638307680279) (lf 34638307680279)) (node (lf 118761551708356) (lf 1130514567882424352) (lf 118761551708356) (lf 118761551708356)) (node (lf 62129856946225) (lf 972878684648833046) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537319477261) (lf 8265105201110486532124) (lf 33537319477261) (lf 33537319477261)) (node (lf 864796144299327662) (lf 8265096218100487585864) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 136903762026697) (lf 1130522267282505802) (lf 136903762026697) (lf 136903762026697)) (node (lf 1711431637323710524) (lf 765702103586127908) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 9150566962934502342742) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926708973726) (lf 7305766411889671651336) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 122058139566174) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42333143965709) (lf 3359083) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 15906480269) (lf 138000118136852) (lf 15906480269) (lf 15906480269)) (node (lf 62129454227529) (lf 738678302235164692) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 100066162565266) (lf 7527091322972686172188) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802102669463) (lf 116560715481146) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1130507971215212582) (lf 119311441748167) (lf 119311441748167)) (node (lf 13651122103079349665842) (lf 6125039693076896153626) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 9150620998433449492552) (lf 141300197744825) (lf 141300197744825)) (node (lf 12765570287955625001034) (lf 675614712372822024) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 972878685722574886) (lf 3195139) (lf 3195139))) (node (node (lf 1026915284114751620) (lf 131955623329876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504854511682) (lf 125358956118106) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15101305049) (lf 8191327221019652587528) (lf 15101305049) (lf 15101305049)) (node (lf 3244337) (lf 7969885260326791331908) (lf 3244337) (lf 3244337)))) (node (node (node (lf 918828892453732493) (lf 3506547) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124835161333678096) (lf 9150422830154240180278) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16175079625) (lf 1130511268676403222) (lf 16175079625) (lf 16175079625)) (node (lf 1630362445313294378) (lf 882809985133166612) (lf 1630362445313294378) (lf 1630362445313294378))) (node (node (lf 1269787) (lf 7379562406379015110684) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8265042170506912530496) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 138000118644778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 765699904562872352) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 109963377180726) (lf 1318945) (lf 1318945)) (node (lf 5570650179) (lf 8855419052257054507084) (lf 5570650179) (lf 5570650179)) (node (lf 6241869901) (lf 7010438362724686807048) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 101166479114282) (lf 3178765) (lf 3178765))) (node (node (lf 32438747488291) (lf 126459138850916) (lf 32438747488291) (lf 32438747488291)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 909804095509004300) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1071978764487688286) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 102266124582956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 138001058430984) (lf 6107553867) (lf 6107553867)) (node (lf 61029942616135) (lf 738667311682322444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130534358689366042) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 828750302432985110) (lf 7584211047) (lf 7584211047))) (node (node (lf 837756402579759250) (lf 8412634117704157593628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96111964126363120197550110) (lf 8855446067257749012544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769417) (lf 138001460822078) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 7969885240535582031904) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1008911880453079184) (lf 117660629778496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342723) (lf 9150566961834990714964) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690034775) (lf 7231871349203642138632) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 972881985465417790) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696314450053) (lf 3473761) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1062946280693858444) (lf 8043699245025388494892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249124504285601103884) (lf 1130500272888872972) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1108016365720846502) (lf 891795194289242132) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161207443) (lf 7084324429206577840156) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 8043645209526441345082) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232775721031) (lf 1130534359092019232) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792662171696) (lf 8781505945485701529622) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 121506840682637) (lf 8412697168098940895260) (lf 121506840682637) (lf 121506840682637)) (node (lf 860289795624386718) (lf 9150548940839411433544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1117015867454570708) (lf 138003205652568) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2105581) (lf 7969849213937586257956) (lf 2105581) (lf 2105581))) (node (node (lf 15235113123) (lf 1638472) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 9150593984532266614870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 8781505937789120135176) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7969876249829001691198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 138001997414420) (lf 5302214727) (lf 5302214727)) (node (lf 13282196222757368004680) (lf 855771894291628052) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 963870386419851410) (lf 8486322014807327686684) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968320663) (lf 117660227125306) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610110881943) (lf 1130522264866586662) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7969714100451206758426) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 141300197695665) (lf 136352864600136) (lf 141300197695665) (lf 141300197695665)) (node (lf 121510733439131) (lf 792708304429285384) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 7305766428382346068006) (lf 3260675) (lf 3260675))) (node (node (lf 1324114369164140578) (lf 123159664394326) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 127008023044291) (lf 125359358771296) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272225) (lf 1071931485487693832) (lf 15101272225) (lf 15101272225)) (node (lf 3522871) (lf 972885278631592004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 8265006136212335362102) (lf 106114751766673) (lf 106114751766673)) (node (lf 131956429390024) (lf 1130525562327777302) (lf 131956429390024) (lf 131956429390024)) (node (lf 893005) (lf 1071961172301299732) (lf 893005) (lf 893005))) (node (node (lf 50031738740763) (lf 8043645193033766928412) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051498) (lf 7896125303430559924288) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348821) (lf 1130512369932877872) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777233) (lf 119858981978166) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 8855446073854818779212) (lf 14161584323) (lf 14161584323)) (node (lf 6510321693) (lf 8191029983444245594120) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 891806191687614506) (lf 3293453) (lf 3293453))) (node (node (lf 102816082649251) (lf 131956831289446) (lf 102816082649251) (lf 102816082649251)) (node (lf 57730333745161) (lf 137999045009434) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139018789) (lf 1071933684510261260) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))))) (node (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 102266259726498) (lf 2031736) (lf 102266259726498) (lf 102266259726498)) (node (lf 14564270279) (lf 138002266234954) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304034852) (lf 7231817308207136849932) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880044) (lf 109963377180726) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 108858631045140) (lf 7315693645) (lf 7315693645))) (node (node (lf 10404369013426501148690) (lf 105563585773596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998013082) (lf 8043735284817523802176) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526963769431) (lf 1130534360165761072) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 7231979448788838760480) (lf 16577781975) (lf 16577781975))) (node (node (lf 106113677910173) (lf 136351656640566) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 126457528238156) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 6493974564656153624584) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 7969849220534656024624) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 8265006130714777223212) (lf 97318390292621) (lf 97318390292621)) (node (lf 13691871426) (lf 1130522262853320712) (lf 13691871426) (lf 13691871426)) (node (lf 65428391780391) (lf 792710507210866700) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1187977) (lf 116558702215196) (lf 1187977) (lf 1187977)) (node (lf 12349489316) (lf 123157516910646) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726248130400632852) (lf 1130500274231050272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058031) (lf 828753600967917590) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 136352327729216) (lf 106115691405487) (lf 106115691405487)) (node (lf 119311441764553) (lf 1130525565414785092) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905708208312) (lf 8191327234213792120864) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2886000675) (lf 136352327729216) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 123159530176596) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393488019486) (lf 765686710423339016) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178785) (lf 972886383511928902) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9664798852) (lf 3457381) (lf 9664798852) (lf 9664798852)) (node (lf 7449485359) (lf 112161729380396) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871749) (lf 1130525561656688652) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243941) (lf 747682203089190932) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 8043555121041219354652) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8265042167208377647162) (lf 101717107957927) (lf 101717107957927)) (node (lf 65427317907527) (lf 1130507971080994852) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175177905) (lf 891795196571336726) (lf 16175177905) (lf 16175177905))) (node (node (lf 120957017759884) (lf 8855446047466539712540) (lf 120957017759884) (lf 120957017759884)) (node (lf 11806208975238779502624) (lf 9150593976835685220424) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 52233044189259) (lf 630578715964833800) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249018081) (lf 972867686445547556) (lf 17249018081) (lf 17249018081))) (node (node (lf 11611185315) (lf 131955086458956) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172896167501956) (lf 9150666042126304673878) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401457315872) (lf 8781532959386884407304) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375405) (lf 891817186803892286) (lf 3375405) (lf 3375405)))) (node (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 126455380754476) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1130491477466808342) (lf 7449862223) (lf 7449862223)) (node (lf 7449894987) (lf 1071944679626637332) (lf 7449894987) (lf 7449894987))) (node (node (lf 5972959255) (lf 7527109337371195686940) (lf 5972959255) (lf 5972959255)) (node (lf 9076653869361651826838) (lf 9150611983537613340730) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 138001058709546) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 7969849208440028119066) (lf 1859763) (lf 1859763))) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119008) (lf 9150539935839179931724) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224371956933029675162) (lf 972852292208459784) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 8191327237512327004198) (lf 3514795) (lf 3514795))) (node (node (lf 100067236438178) (lf 131956025983066) (lf 100067236438178) (lf 100067236438178)) (node (lf 126458200121538) (lf 8855473108646722584676) (lf 126458200121538) (lf 126458200121538)) (node (lf 6913040483) (lf 747674506507747340) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 972886378143219782) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490495625) (lf 1130485978969063432) (lf 13490495625) (lf 13490495625)) (node (lf 129757741859012) (lf 6125039685380314759180) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1130507970409906202) (lf 14430150867) (lf 14430150867)) (node (lf 16175177933) (lf 999917870841004052) (lf 16175177933) (lf 16175177933))) (node (node (lf 102814874558611) (lf 8265042150715703230492) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124077) (lf 8412679173491640680512) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 138003608961118) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 8191210140623480274976) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938193) (lf 119859250413626) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 8412679184486756958292) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 7453205256490795139080) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7969903263730184568880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 9150449846254446313516) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 137998104690700) (lf 1679437) (lf 1679437)) (node (lf 131407143526567) (lf 7969876222341210996748) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 1507492) (lf 9150666024534118629430) (lf 1507492) (lf 1507492)) (node (lf 121510599237829) (lf 1130511269347491872) (lf 121510599237829) (lf 121510599237829)) (node (lf 131957436235950) (lf 855785094336987158) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 9150503904843137646664) (lf 105015911309487) (lf 105015911309487)) (node (lf 136903762043081) (lf 1130525565549002822) (lf 136903762043081) (lf 136903762043081)) (node (lf 893021) (lf 1071944679627227168) (lf 893021) (lf 893021))) (node (node (lf 11476967587) (lf 117661166649416) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 131955623329876) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025162911) (lf 972878683709308936) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195173) (lf 111063023288394) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13422952585) (lf 3228009) (lf 13422952585) (lf 13422952585)) (node (lf 4228243495) (lf 8265105209906579554348) (lf 4228243495) (lf 4228243495)) (node (lf 15906480325) (lf 137999446966292) (lf 15906480325) (lf 15906480325)) (node (lf 62129454243913) (lf 972862187813158932) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 118208171532435) (lf 9150359765465805717532) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 112162668904506) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1130496976098770982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 972859989864153110) (lf 974931) (lf 974931))) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 1441187618913386528) (lf 9150611991234194735176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 52232909905947) (lf 6051162634893771505672) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 882806693175001126) (lf 17248821441) (lf 17248821441))) (node (node (lf 15369347237) (lf 123159530176596) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106405347394) (lf 9150593986731289870426) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123710025179297) (lf 8781541966586139164680) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 8781623061066245931070) (lf 3522861) (lf 3522861)))) (node (node (node (lf 774704907479523460) (lf 3539313) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11215908654132681342992) (lf 8043618185729653817398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16175079629) (lf 1130500273559961622) (lf 16175079629) (lf 16175079629)) (node (lf 1630363545496207434) (lf 104465953177620) (lf 1630363545496207434) (lf 1630363545496207434))) (node (node (lf 5972860937) (lf 8264979100320919928860) (lf 5972860937) (lf 5972860937)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571270) (lf 1130514568553513002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 7969741125347505913888) (lf 958565) (lf 958565))) (node (node (lf 14966579351) (lf 1409068) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 1810525) (lf 6124994647185017716744) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7969786166841337839658) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981531652258) (lf 126458870415456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789635) (lf 855760899175251980) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 972888577166475338) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 8412553061706957799468) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 129757741613220) (lf 7453205258689818394636) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 8265105215404137693238) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 1130522264061280282) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 5903651740395191353366) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407194820755) (lf 7822338307344378200092) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094009373) (lf 9150566950839874437184) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 1130514569895690302) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988130267224) (lf 7969876233336327274528) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1008894837821505680) (lf 1523770) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926090784102505085681668) (lf 8265123246295321624660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 6272631650169745866760) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 882809992917844030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 9150485875051465343020) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285601153092) (lf 1130493675819008012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131407143297191) (lf 101165136265236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570256915) (lf 1277980) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 7527136375461634375738) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960574963908) (lf 1130522264463933472) (lf 120960574963908) (lf 120960574963908)) (node (lf 62129856913457) (lf 999900282413105174) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663781805736280084) (lf 8412679153700431380508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 864796144299327646) (lf 9150539933640156676168) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136904298930377) (lf 1130525565817438282) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 7969786163542802956324) (lf 2105595) (lf 2105595))) (node (node (lf 12013854883) (lf 126457259802696) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 119861129461846) (lf 117111747289221) (lf 117111747289221)) (node (lf 123160269373598) (lf 7969849198544423469064) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260711) (lf 1071978769453793374) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42334217805837) (lf 3391851) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 8855419034664868462636) (lf 11879702695) (lf 11879702695)) (node (lf 121509793800333) (lf 138000520839188) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 747685501624123412) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117658348609682) (lf 7896026204447548293148) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015642841255) (lf 8043744288718243676218) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 1130511269750145062) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 7010483408616565243930) (lf 2056439) (lf 2056439))) (node (node (lf 6375596059) (lf 102266124582956) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 126457259802696) (lf 106115691323553) (lf 106115691323553)) (node (lf 12765570287955625000986) (lf 693629111150739464) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3219847) (lf 999900283486847014) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 126458467762266) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890961569) (lf 972852293282758664) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260721) (lf 891820485338775620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 918828892453707908) (lf 3252619) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 102266795671606) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101141137) (lf 1130512368188047382) (lf 15101141137) (lf 15101141137)) (node (lf 1941613) (lf 972881979022753812) (lf 1941613) (lf 1941613))) (node (node (lf 32437539397651) (lf 7527136358968959959068) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638710399003) (lf 9150485886046581620800) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798002144061472918) (lf 1130534359763107882) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 792721502327144480) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528793629) (lf 112162400469046) (lf 53328528793629) (lf 53328528793629)) (node (lf 6644392003) (lf 9150566957436944203852) (lf 6644392003) (lf 6644392003)) (node (lf 6241869853) (lf 7231799291609604079624) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 8781505956480817807402) (lf 3195149) (lf 3195149))) (node (node (lf 10994520702001000833058) (lf 131956697071716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 57730333745221) (lf 136355548954736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1035953273856082082) (lf 972854491231715340) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3547567)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 7379562415175108132908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107521091) (lf 1130507969201946632) (lf 6107521091) (lf 6107521091)) (node (lf 61029942616103) (lf 828753600296828940) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1130493677161185312) (lf 14698569875) (lf 14698569875)) (node (lf 7584211023) (lf 7010483406417541988374) (lf 7584211023) (lf 7584211023))) (node (node (lf 981871590655615122) (lf 8855355975473992138780) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732417495893935505438) (lf 123158187999296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288969) (lf 1130534361105285182) (lf 6510288969) (lf 6510288969)) (node (lf 141303956054201) (lf 8191246169420499304480) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1008911880453062800) (lf 119859653066816) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111478853827) (lf 119860995244116) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690034767) (lf 6494019600652427411464) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 999903583229689918) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1130507969470382092) (lf 13758980293) (lf 13758980293)) (node (lf 1071983720075411622) (lf 909809593067159572) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 7379472334386467536924) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 8265006138411358617658) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 1130494776941264932) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792527921200) (lf 7305793441184017317910) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 87971467575436) (lf 8486484144393913319452) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 117661166649416) (lf 1581121) (lf 1581121)) (node (lf 1117012018962530504) (lf 1130534362850115672) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2105565) (lf 8781505953182282924068) (lf 2105565) (lf 2105565))) (node (node (lf 8338730055520019054755) (lf 116561923440716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 123159664394326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690051105) (lf 7305793433487435923464) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 882809987549134910) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9887797121271134814221) (lf 3285391) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12819226795) (lf 8855464070661142249516) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 138002265882644) (lf 6375989323) (lf 6375989323)) (node (lf 13282196226605860028488) (lf 882793492458504212) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2214780949) (lf 9150404801462079504412) (lf 2214780949) (lf 2214780949)) (node (lf 7010591510958326464662) (lf 8486484160886587736122) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1130525563401519142) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 720660609754202138) (lf 2056419) (lf 2056419))) (node (node (lf 10805829787) (lf 116559775957036) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695649) (lf 8043735291414593568844) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245066907) (lf 101164196724744) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 855775195645329446) (lf 3293443) (lf 3293443))) (node (node (lf 1324114369164197927) (lf 125358687682646) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117661167575234) (lf 126458870415456) (lf 117661167575234) (lf 117661167575234)) (node (lf 141302345441441) (lf 675616911396077580) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359035) (lf 999906876395864132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 132504104607917) (lf 105565330604086) (lf 132504104607917) (lf 132504104607917)) (node (lf 123158994157712) (lf 137998776467478) (lf 123158994157712) (lf 123158994157712)) (node (lf 892973) (lf 909834881834975252) (lf 892973) (lf 892973))) (node (node (lf 50031738707987) (lf 8265006121918684200988) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584834534455804051482) (lf 8265060184905422045248) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48934106603593) (lf 1130514568956166192) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 972878685319921696) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293661) (lf 123157516910646) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 123158993305676) (lf 15235326147) (lf 15235326147)) (node (lf 6241820749) (lf 675614717875765256) (lf 6241820749) (lf 6241820749)) (node (lf 3162383) (lf 972870984980430890) (lf 3162383) (lf 3162383))) (node (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12101532535098123534404) (lf 137999850315814) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 107598678076773038304280644) (lf 5903633720499123699724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p42663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42fc8a2816d02c6451c01b8046a2971e348a4c8770f05451e6388c1d01ca32a28a2c263217e022a8a1c66b184945063c38273227f1d843ec513da27632640ad8c64a277054c0ab8c7ca27300141e75137848e436a89ac66b18f1448e644815318d943e687c82630dc6448c0f351338992032a898c263225f0b2c0f3479d90be1e7287cd0e10dc643e4891c2cb054d42fe39b872d010a027485f50fb8e5a07cc4cb50f9802a441400c80110e72098c87c82370e5a1cac19a90cd067a0cfc037814902e205b40b18127085a43ec6378c6d18ce31f46348247224543ee87d912d8cd6093467f8cc9196a34dc891c20b0132119c86d50fb994633946448cf319de026412380b508ce448a87cc72d225d438639c872d21f643e48708263225a08dc897c1b5040d44b687091251a2144a630c83d4a24b1cb41a890f785960cd2870d0f9199a338c0d190fb04121ce439690f700f201f40a490e1197a443c683823704be0cf419c911d85620cfc89450f799c644748968d0704b244bc04590fb224a089c67b82490e5a05c46a190d301061e0c3ad87b521be0ac487b512fa24a44b4683910f197a447404a90ef185943de87b8334a25b43e46668ce3034643ec104873904d608dc12f912d2256026465e91091a2144b612f911d21a6022c0b88d42a257090c396808321b61e0c19f875b066a1ed415881d8a1cb1cac86d90d321c943e687c912b185a318c68880e1059a3202881c13b221943e68818cbd0e5a43e419a5103a20630b4895d125006e4474023512984de418c0ec5127910e1ec2892d0fb223e443c65e912502da320406f8c62a24b43ec88f82590e5a43dc19c51238aa24452890c8890f31447e39c872d047208f412f9118a23b43ec39c872d010a021c19c827d014208e488dc23d223306bc10347fd910e1ff288bc8890f01445608191138f321d5c888c7810105443e0b1872d04b20d5c19c50fba1f63442860c7370e5a4302886c72d0e560482885c08505094426396816306a60ce2883c0e5190144160b48336a20703ac63151018f1e43f642f87b6a1f743f487d82eb12de43d467b873b0e5a0ce4042816902c60a14683820b041e3334624803721ff050403750fda1f60b34640896f21ea33dc04382591a0e082c1078ccd189200dc631804701c230b287dc96f21ea33dc3968335219a0d4c1a88cbd1a0e082c1078ccd189200dc631804701d630b287cc3531a2143de1a88d10a1eb1cb487350f3888a10a2878c7610f7143be018804690af223c42b50ed859a0352875c7b901061d843c350e98e5a1cac86e50e784be080a872d0371a85438e39682cd06a60cd2208c411009943860a4872d0e56052c0a68c9d21ba320286fc1a703b1437605c8124a1b709bc86cc08321af1f44443877ea1ab04a463150d38e56118c22f90d19a6641a469d50cfa18a3332866c72d21970214864c0870679431e13190c5835a079a861c1ad03d121ae35d87658eca21aa860c087014a42fe1b58338a17b00d481950bb8136012a19bc72d0e56049219ac33701120cd285cc2670d6142de1d487dd8b2612c23b4c7690fb942d60db81b90dd51c56253881b0e2a1d9e3b38882a16703ec09b5095a12a1f7a858c0ab033542be14982a8a15b1c14176872485df1c143a482ef0e4942ae41f87670fe60d2a854c7450e41429e0d7803703a9429624785290965428e24790a18b2a12ca3f6c7ed0fb722643ed509f82e20cea84ec6ed0e29426e2c48742a133032416147a38f46205e43f8816a12f02ac1b548139026209644c8824a12b226443c481f9132207a849c72d060a0c1c1508200a1230da4847c28304f6022a846c0152117005c2fb418f8b2e018c0c78142a11306f41308200a10f1bfc28480c9099d421612f81fea107097410050818a661d1c390507f8e2241f62e1887d10fe20ea83dc60f0e8212c283cc00f002e0efa0d8c1b1035e0c2283bc305061241d60d7907384be0802838c4ed09ca030a837c0a5008d41b639f858f0332065c0b18364a0d70e042125069870210b2833c7470e51419613890638f62221c3e843098e5a0c22830c295054d417e39a884510fe224282ec1b103661baa82dc0ab20b3104c0245057814641560b08194a0a71b6437284f2a0a31d24394504f8e021c9a826c0a3209705840cb419f8146011a0ccc19f010a0662824c6970e85411e2e98484a08b029402544f786b60a2a278c4f70db613c2821c5e10bb21d0a2e8c5d10b961d0a820c485207f02142db503d984a1544614503b89e613c43839038a0630dec818503988020de41f0503782ca174c2db503588120f82819c0a7081e0122818c43f084940be20483dea05b126424d86e920520a9a815c7350692223444787eea053074c0e5801aa04f1be42908714a04b1b84811c5970e8540862ba841b0cfa155480fc735104a407644c888a8ce719f420d8672a0371bb43898601203321ec421c88f10851f2e39a87cb10da224a80bc697202b163c3a150138dd21b6c0b3816905c540462ba841b0ab5403e37482a8a01b15c42ab500b81820502804c4770115401e37686f70a1e1c52802c0c1023d400e37286db0c8218ec800c26503cd3ffe37686f90e293ff6249849500351a8634f86a101053fee13686be9ff30a4418d830d05f93fde2b8859d091a155210ec26d0d0a0872388c6ed0e21) (q (ReplayFast.packedGroup 6 0x48a908c85f0f0932de65b8c6701e2303a65bc0e901ce304a63dcc7b196e0394613520f8d8a1ab238ac6ed0916146c2b987148ecf1d9c40d520d84ae4312905c72d06a20cd2904c6e30559467e8cf8cd0904f223c41352078306172243ec87f10f948163c38082a407323c8748c72a403443c88f51ff98e247f68748c8c902b223c40a51fb840e33a28fcc72d21be07648b28c88a3ef0d4464651f583220da28f9d19d1a2d47c668b84611a3d47b639691eca3df05a419e51ed840a080c00a8089066d47ae1fd8025008947a60af9102a3cf192480d50e982ce43a28f2c0e501c2313c8818c2ea3c7005400791e183aa0ab28efcc890cd63252860c085014643028eec033236d40f681e8c10a3b71cac81b51d98482090c667513382b644ca8ebc0e5183146a6231845f23514756396816d059a0cf28e9d1d323aa30bc0948c32a3ab04cc0958c4ca3a7313c641812f1869474604c8c34a1db05b487651cf82d2030a8e6ccb5029a31e28ccd19918ca052c63351178292328c0a5814d191243a4636475384d61d4a660c083222e1efa3a9c753239a00c4019911f21ea25bc61bccc1186e30ea8e6c7530e5a011c0428087219a0bac19c51cb8b7616dc8e4c5cd09e9471e05391c58812013a8cdc46508c246748b88c45081242ee01890ba8ea71d4c870919f21c6466c8e2846108ca46b28e2d0e1233e438c3a9919b01321d5c8958c18a3370264396919b04be080c103911f00321d5c395846108ce10b469b80a102e2022a8cdd19b08c211948e091c381ca31e28e0c72b20d246e60728c76a3631cac677906919d9466e04c912b22870394636512b834e43ec8954753a33e4384463872b0dbe1b5c8a187532246466c65a90690c8a32c48d0c6291401466e230866b19461d5e12f872d0406081c10481a122551d4e8a190e3048e1cb4395816322120d4c043825f066a065415881270ea61d5c88f806d220610a48cd91b9012e19ac60c519b984a025c8dc47538e5601ec230846708ca451c8d691b10ea61dd43ad90371a6d1d6e3958429233a10bc00f805a8eaf1cb41a983350562442412f82470e561d5c83491a101061e0c3ad87b5233546fe0d3862903c1466e86f81df0c5233b23abc72d06a60cd4158910904be091c3ab8c2519de025c041914921bd451643b87b48eaf049c3968353066a0ac4884825f02c6438c12391bf220619ac636914523361d5a8dfc2472376020c3c1875b0f6a46f412390dea37b31b462a80e1183146ee04b8093181546e604187830eb61ed486f8c6d228a1d5c6774cc18432083c6605143a286058c1a980a3032a011c8b9800f066d450e8a191b7814e011a8a1c73b001e00c40199105223e30d40a18c9f189e320c09782191135438e396816d059a438c866833d04be450c65180d5001e011c62a80eb183146d643b876ea2871cac06a800f002e011c21691b3228619ac62f51b38cd632d28a1c0eb228546c6123877f0f62020c3519160a35b1cac61290691845467e87088c70e5a467c0b682cd067a097c66780d50e56005c21691aca35f026c023519f918e31ac87091ab048e1cb48cf8ccf04be080c8cb8209194202640a690d90d6e33828cfc8c718d6467c65080df18a546ae395846108ca46a666d906919b1467e463919f21c2091c396872b02c644241a98087066a0ac48d591a9235e452c233903719bd46be395815b19be16dc2e78c5301c633728a5c0832296032a8d4c72b2352336483491ad8cd6336a8d5c0970126305c8778c38a33f02bc05a919ea3531cac25d84c90b76337a3efc8990fbd469e30f86291a61469605591a38bba06728d0c097012643cc605519fa20a321a8cec72b20d210a42228c42a247026404b8c128eaf1cac8918c8901061e043c187570eb61e643c681030196154425d85bb19e5466e87a808d0132025c0498ca3183230ec0b18353006201240398469033946660a68153190530de1058c36a32f1cb437186d702c64424172833ca32b336c3148d2ca1f343e402e519391121dda86cd0d904e1464615890dea31f1cac6438c950c5241a4649501d8daa1cd480e8870a31b310c8a98c46a31702848c4c03700dd461e2049174a30b22243df5183881201228a4d1490f6946060c8836aa2ff336c6129161012e41928bec14b0256020c02d917b8efe221c3ba5179806201ba8bbc72d15d545d602491738e7600c40a2517188c211946964763900a020c3b187888ec31ec43dc87530ec21dac4019138a2df1d6c8b6c783010545ae041877f0f061d4c3ad876b100244e689c8044a2d321dc40051678f7220cc40151658342081a8b1ccb921c6343a8b0c1a703b5457e67e915d8c520dcc1ea50f38e5643ca8adc37309920f528a9c72b22a5456600a8206a2af097c1035155a206329a8a9c4ed0b754546395846108ca33fc8348cfca29f083c0499136a29b41a469751478e56119c81b8cf2a28b02bc05a9105191142fe64990691929231e87090bf118e44b28a0c1f3132544be8a0808298a3011c0198c50a25b1b8c15450f98eee22243e948c7a23e43d4131873b0e5a1cac1659109066a0cf40f3833f029205c40b48019035a050c21690f9194e322c61e8cc319ca340c67f812b0aa2085446350f9a25a1cec0a1872b187633046448ca319de33cc10c812b0aa2231a85fc26321f206b489790f904c6) (ReplayFast.packedGroup 6 0x47e462781490112010495e90e508ce49e2872c72d21ca498c1048202a4a7022435886ad0c321acc602cc0503bd47e61278c4f029202248fc90fd8f6a21dc3f28320998b0bec53b437781124af417d926706ee0d6c53f437799ce495c6624375989e0dd464780e5195a4ae406386e30dae0ba40448347258e0adc9298d0921fa0ddc68f80890d621cac36f86d724fe19021bbcc4f191e47ec063814901120944233914f24da4a0c0ed87b910661e1c401808306ee023c68b8c3f24be19ac67452838e5618a468a927fa0d2345c8c4c551133d453e128809701061dfc3c1888710ee1f443da82750d3a076a87ed1fb02920214044872d030e0d6c93680970486418c68f846721b608241018ce9229e082c61f9189198d418e12180890d621ab430c86b303b63016831827486eb022406380e5068e4b1c15b92b9189e465c64190fd06ea090c1248251194e328c65e90f504fe1ab21bac14901121cb46548351194e025c1ba8cbd0d621ab430c86b304ea1f5443b87b503b64584941475f840e328a1bacca708ce1d5c8958ca2856f03940638c4f011249fc1a382b7191e465c641434782ca05c465642b78112031c072927f258e0cfc95c86e30dae43f41749253056e090c12892a324d90afe1f083e900890ade92982bf056e47ec05a837503b61ee4419880306ee345c22f8551068d0dde3959069085a34541b684c908c60f521bac0890c321ac468f861f1a390d1e60281490f0e1d7c3cf80830206025c0938315255a0d1c00687ef06ea0ddc439c88f10e61b52929d1fb016a0524395925303b21ee441987910196132468a90691a2e154455152538112090c12892a319f143f695c80e5018e02243969197066a0ac4020824304a24a5c6534041816a43f465a855108be031c0a4803f250a1ee441987870ebe1e443cf80830196040c891804118f612ec26481271962494c20381a307be0db400650fd82920224395872d20d210b465880190992081c0658ca30f1e092487e90dea58f346c8cb8cb8a4ff4ae406386e30dae0c6415c927ea58b0ae412780c7007e059463d8165016a052439585cd0b6612ec065878f10be1edc94252c39932059464152c190ee1ed40ec52bd8e5a29da95cc0e5018e313c044872b0dc61b5c39686e1190e32848cb816505d2335466f92b924fa154466d9069085a336427c80190992081c66782fb15b949f6395872d24fa0c6c57052b981ca32840b28cdf23520224063919719aa313c64381490e561cb495c8ce30d5a1acc95e8ccf040e080c00c8209085a336c2a892bf04fe334404b8245225d4afe3958b18a57b03946508089018e465c66a8c4f190e1cb417d8ac50112031c0728ca1232e335412592b919c61ab4359816519be46a40c392bd19a20d6c66952bd8292021404b912f0412083c1058c39231232fa95cc0e51942059466f8089018e465c66a86e30dae0ba46278c870e561cb437092b9199e0bec53b8ae10aa2336c06492bba0d213e456e52b981ca32840b28cdf0112031c8cb8cd504a646a46278c8702921cac396820704060064104842d19b6154458c8cd306b6334404b90daa56f154445552b585f60c72959c12918a54ac68da87d4a55b021400e801f004a30fc9568d12a3f7022439681a1034e47ea957c12918b54ab62288070a553007c95452ab8c321ac2954c12b00b14a9e8798ceea46f483c6724c4f989e48da952c24b048233e2951d20f1a3d4a860728cb8a53f022422e84611a5e350c94ec6370d614a6e3628cd0a3531cac8d4529984a633da94bd20f19794a561a28274a25302243958d1720d210b468a801906da132489481eea527039465a529189922b72947c0892189433e1588089219d4a360728cbca51702243959069085a31dc00c836d06f607bc63a861925130fbc1e752878c3207a289cc0890d6218dc30c8c7718fe0fd489c52358292021404486a506421acc19f828aa2cb022439690df03b245946364c4f82be43a491a80e5189d4a16044872d21be0764941d16519454a0623390d2a4ff0ba44c45149a292077a93ec72b154549ee65a9069196149e604183210f0a49de42f87e6a4eb483c6405237a1d2057c91b5273a4be30c2938c72b08be118c63c906918ed49be0728caca4db33e415c8c6ea4d71cb412c91eea4d31e1c0fb87c590661f12933c72d19864464672520b859a482a931d2631939495e0d79256a4cb05bc26e80d6a4c70bec67b52618f120f4c402c7eb1009497e396822704054976419879ea2f745ec041525b99ca0bec67c50f78e5a43da92cc3a12051495e3968225040948d60709234a2630b2c1b44cb7835a44c263dccb718f5495617d810098b3038462c5253812a023c6538c9f245a30d2928d1b50ef1493e17d81f68aaf15c4246859d0aad49362ce8bdca48b02a4922524b8e5a49260b4924784b20ce2922c15f21d21b8c36b910f05d2490e12b808aa4834844041523f8e721cb491ec23d047648ee12a8206a4731cb491247e1911e1f828f2c72b0e5a048439d814700a243a48f29237989648d60758c66a46703ac918c0e5189548be3e288330ef948b604f822d231148ae8878c8aa45321f43f8522783820ab2912c1b504ba081a911c3ef19214886371921f85d60aa290ec25703cd486e38992198e6a21ec447888ca42f011c01982aca42b003c0189213828e))) (q (ReplayFast.packedGroup 6 0x42fe395845f08c642fa3afc7ad01120afc35886190d5a01040b081490e564a143af929721d6117c231927aa52f025c3628ca68ebf022439681a1034e1d7a942d14f0f5a022415f86b10c321ab40a4872b0dbe1b5c39680950c820f2483492850342001c0d382072362117c2a880830f021e14444885f0f3220bc081928982f61692942c6b321d6076c22f87b1110e1b143e8929519fd4a0e041834521af435c13a52798112483a8a7c7ad01120afc3588619008205840b682b7029232b48fd8d1b012a43ac8a6c72b08be118c68b90691a291eb604482bf0d5a01040b687ad049e090c3628cf88f5b022415f86ad008205b466a824525350afe020816d057e0dd61ba825104a633521bacce3049e347a15fc375008205840b682b70292022439682bf197a347c6a190d301061dfc44387ad229a33dc1038203034206bc1048ccd0046070a8a6cc4f193a052486980830f0222243cc872b05f6435408081050002154469d8429085e45f4261d0f318910afe1ba82b70e56130c66f82bf08c21194621d14d1a6d0afe15f8cf302921cac041878310ee20043358d3720d210b4697836d06f618a4350d2891a4d0afe0a480890e561cb41038019034206bc2168ccb1a6e008c23090eb01061864314877f1a5e221c15f44c386ea01040b0816d02921cac39b846709860da4350927901061e0c43b88011886453c6508cd519b64a0c6685267868a2c628a7d14f0e6e05b40b0836901121cac39681a1034647ec1039267194633bc941c3452311453e233814901061e1442f882f0f0621dc3da873702da05841b490eb03b218a415892852506453c65a855124f94a1630c8467029202243968d171a2a33a42a8820700320f9c25d85a8a507453c1a2927f24f9453e233872b1632453c93fc55119fd49e6020816d02c2119c627814901121cb46438c8f1906322c6448345040e06848a746a1808205b40b084c308ce313c0a486a1190e323c6418c8b034e0d148a744c388ce0dd462781490e56130c64392791912477c041866b20d210b43c1918f19260db41bd8877192220049445279989e0524044872d040e497c00c81a11866007c04190eb0efe1864314888719260afe3b582be8987119c1ba804102c20524044872d01061e0c3c2887710be20043da882f0d42310c2618ca1196a328c2a882070b52005494284bb05620362261c46706ea0524041878310ee20043508c430f0a217c417877f110e1dd4044872d098649e42a88cef0406497c10492a9188949e6020816102921b7c36b85a90b4a12ec2e0927919da33c4203863d07c949e662780890e761cac92f814317ff05ec4a144c388ce0dd40a480830f0621dc40086a118861e1442f882f008205b439586df0dae1cb41e4864524f22ffc66a8cdb0aa22b842d485a517ae17ac33082f905ee131c26185bf203949e6233814901061e0c43b87b501121cb4314927124e7081c0d081daa4e31cac677855117ad310e044872b0e5a105c216801906da0dec1038ceb199e47e48d846a188ce0dd40a480830f0a217c3f3878310ee1ed4400877f110e1dd4020816102da1cac3509069085210b4217836d06f643cc938927524e6310c095875aa4eb335c61c80250256016a939c62922c149c66508cb1195e47e631492888d4305248d986a1238319ac68b46a18e561cb417d831f15c20c8c1a185510a9e1524334866319b6301c1bbc2bb056640721bac04102c2022404a8097011e32f46538c3524be43cc8d98ca280830adc0208149011231ac63e837724e20dd463686a1190209448e090eb012e023c9398c6ea383187c63f46a180820adc63e808918d649c41bb81490d621ab430c916521d6090c35050eba1d6076a1bac041056e31f49388c6b06ee0524044824906ea320435886ad0c32076c3dc88330f0e020c8b2c0970d431b146374375808231ac15b8c7d24e244d41bb8c4f18ca1cac834842d18ee0db41bd862918ea00941f783cf0ffe22243aa800d0166312a15bc04102de31ac0b88c7302ca319c37186d705d2022415b834524fa31bc93a8377049e02540a483750f7220cc3c38083083a11948e08c7886eb093c39681d90636265a15bc04102de31ac1bb817118e6093c0b28c67012a0524044872b056e076c30c86a10d6231bc640862918ee41a463c846101061dfc443877506ea1df63358c6c8d430ddc63380950292418c64086a3229d0dde044872d0342069c1038c6c856f01040b7817118e6313c6328c6b02ca319c04a82b7049e052404487b90f6220cc44387870fa20ddc93682750d661a843568c8086ef05bc0208c4f18ca31ac0b88c73049e05243dc88330f6a21dc3f2877d06ea31b417d831e86eb313c0b78c6502ca319c04a80890e5a080c92f8209255230c215bc24f02920224395872d22ca1ee43d887b51066221c43b87870fa21f94041831d05f631b4103820300320824216826f18f231bc230927480831b8c36b80c701ca4ae415b837506320ba40208376a1fb052487e4377857247e41278319018e313c0a4927902e60ddc0d190fd03b14396395846108ca49ea020c0e525720adc1ba82b9018e1b8c36b831905d247e4127809724a6010493c90e51a8549e615c92c523f14396127872d21ca331467950e582920224395872d040e080c00c8209085a436c2308d368083093c15c809724a6) (q (ReplayFast.packedGroup 6 0x48e41398ce504960524041878510be1f9c62782731916010491c8ce505f6052404482bd194e284c681816f18ff03946374a13a472339412582fb0e561cb457083230aa20ac467f842d099700640f342bd87921b5c39686e102c2059463784f92522340a139c041029202243958273057a1ac435686190c6e1acc2658245197605840b28a1301061e0c43b88011a1234446a08c7f22b6132469c83d506da10b2688c3f522d534266278041247209140a480830f0222243cc8c931a5e33b463b82fb016a041c86c8551041e46746964a138e72010491c8c4f0e561cb46848c931a5e33b4698845f05f634b4214919d21e640c4235820f047234841fd8a129a131ce40209239189e1cac396846308ba4b0c6798d411a6e0bec1fa842921e611ac62382391a1132ee265824501120af4356873900821ac431b861904e6313c91c81490e561cb46418ca3197632c417d83f522d6117465a842921e611ac11c8c351a13083c50944cb857a010404486b10c6e1864139923902920d1c2658ca3195a32ec6588cb9048205b41fa846318ce020c2649260899709cc1a382bd0082022435886370c3248e40a4816102c631cc3af8d1d1a2a346c1fa84c908c61d8c1e942bd84e6313c0209239118e1d7c68482bd008248e4463875f04e6313c39b872d0996327c6888c8319460da4869c2fb1589327e2308c9e9a23313c0209239118e1d7c0a480830f0a217c3f38161057a0c7c6888c6d05f63192688c0412472231c3af814901061e1442f87e7057a0c7c13984cb1a22433e0708c549a2305240f991368997313c0209239029232f467b926302ca350c86980830efe1e14443885f0fa21f9c18e90cf041609ba15ec0412472231c3af8273189e05243958d11057a327465e926302c205946408d43016a434c04187810f06222443b87991002041c2a88d3b20d210b4699836d06f613241e683ef1a550af6627804104e6231c91c875f1a220d040a4872b0996198c3358669193e020c3c1887710020af464192c3192a0584834842d18ca324c1b6837b0992488c1e646a18e5634dc834842d1a5e0db41bd86a0993f1cac872846723e50af617d872d0e562b84139804102921b5c37080830f021e0c3c2888910ee217c3cc88010fce0c8c1589233193e05840b282bd016a04042bb82b50a9e123495d8d36993f48e439c872d251e327c11b928b8416287215ec041251631e215ac2bd056a4072919c72b0dbe1ce439686ef180e2ba49478429085a451e1d286148997052439586d70e5a1b846518c891802451c0b08165010631b467987810f061e1405a888910ee217c3cc878d105e131467791b120d2132427c80cb06362b72262c0b50aa2199c3308107020616942d482f90afa132c262901ca3e711940b28c42a25341a469b4d11a47234261a38cad191e347c6748d1b02c231cc05a88cd8cd605248a680830f0621dc400872b1a2e44a483482b11a2a13248a54273808248e4044872b04e61ab446388cd068a347c6748d091a2200648b8c42d23813446020808903ce0b4489c48cd84e6010404486ad118e1cdc0ba8369119a450491c875f189e1ce439691f322e2327467b90d7046e06b4020808903ce34441689106a2e305248b851f38292347c8b8c69f21b5450613689a8919b1cdc0ba8041011209cc35688c706d2233459292390e5a0d148a08ce8919b010491c808904e61ab4463875f0e6e05d41b48c4f0e761ce4592834522e2323c028812b028608e44665171868a347c8b8846108ca47ca8b8c14921b109ce39b873904e61b2a3d6d1711a66117469d476f9a3605bc63942b7868a241a139c2b704e61dbc10587aca3af1dfc04147ad808248cc0b78ccb0f5a343a8d4d0f31a2d1dbe02082b7247200fc679816f23ae31b2139c739008202243588637056e1acc91c814912de08e4879827319e633b4677817108ba1d7c86c42738e72010491c896f047243cc04486b10c6e0adc3598c4f029209043b78171229e09cc1a28c93192a1174897476f808202243588637029234bc69b845d21b109ce12087370e72010491c896f047243cc04486b10c6e0adc359817502921cac3968369229e0d1417d912f04e62af43ea87d3083a21dc4448d391a5a1dbc3df83f503ee000c022514f9a3605bc89cc0e518e5435e1a282fb14210ade0ba80412472313c044873b0e561ce415b846708be118c85f90d323621ac431b8d2d1a6210a48799031233a11ac0a182391a4204ac10783fb117d0ade2cd86b302ea313c02092390292022415b88c702e61d7c041877f110e1f4491c82bf252a06b40f382d11a110ade2cd8175189e010491c8149056e05cc3af8083057e1dfc44387d1252a34243d6c2d1251d1d7e952824519d10afe04190d90efe221c3e8929519d2082c66342b78082052415b90f7067e0afc12090d701050afe020816d2472450a15bc04102da48e415b824119cd0ade020814901061dfc3c1888710ee1dac40080e5227101060a48089056e01040b68161057e1ab435987ad0ebe328466a8cdf23520254041877f110e1f448a7929519a1453e044920f057d1d7e04482bf0082058415b872d229e1d7c65c809524f2340c1a290630342069c1038cf28ebf1eb404482bf0d6218640208161189e0524396875f1906025485f9285040e4a6e0d090eaa50b322493dc1a721d5) (ReplayFast.packedGroup 6 0x1cac62a9069098a233489a80b5020e0bec8e048cd9902233468f44c5980233a48d88c6d19e633dc05a81070622131262acc7719da3454466c0b505f6041a330c5bf016e01040a480890e561cb4330817102de44a465d88cd195e41a48d981050f3222243c090d1010504160818105016a0bec63948cd997619840b885bf016e1cac3968c5519ce233483490d1a38647c2466ccb1119a1eb2673cc551976022402080b70cc205c4894816f0b7e052439580830f0222243cc90d521a241a489a80b5020e0bec9374c55a366198602092390cc232ec04480b7225243841268273224a339a330ccbb008209cc05b86a10b7e48e40a480830cc244940b68c548cc31e1442f882f0f0222243cc8149010a1cac33081050206002491882fb1a2a347c83491c0a4631e1442f882f0f0222244048ced2362328c6798421085e16942de85c119e2101c23f46618292327c33091f38e561cb48e1c2fb15c1435686a8cbc993f328c9448cf28f131e2404145bf816e09cc02092390292022439585bf02c2058c0b282bd225203dc35082fb01061e043c2888910be1e643f38cbb193e41a465491b9238602d408051c385f615dc3358d37180e153c18f83230cc619a418a82b4a37331f42a88c789953350c2a88346993f48e407b82fb0e5634bc2a88d2d064610b415884ca8b7f02dc02080890e5616fc0b8816f225232a46579069253a453c0728c9ea29f32042308c78995f05bc6575129a252092c1268d15253a347a894d23919d233b494e8c40995332a42df816f02e202dc02092390292022439580830f0222243cc912920d24a748d9914f020202d489a8c80a29f16fc8d981710b360bec8a78caca367010491c91f3194544a663b8ced1a2a02d492a4c9f993e32f2684c8770eb132a62df816f195202dc3958d0921a241a48949139a36632f2894c16f025248c2868ccb102523172684c0412472450a654c0b70082022494e8ca88b7f16fc68492a118f934262df872b0aa232bc83491c3196932be05b8ca9a37232c2466c12b233916fe0208273016e1a8491c80f7029205b415e82fb0496020c2df878111121e643df8101000e07dc104814901061e1442f87e704e602140449261063d1a86044872b241e4a04697929f225116fe0209239016e03dc0b682bd04960524041878510be1f9c65d85bf197204a463045bf857a092c17d872b0aa20d1c18f8179196241a48d943478e56434215ec72b1a2a346c83485511a2d03de8d8855119e502de62780412472052465d8d09016e327464485bf049a020a05bc72b057a03dc3968ae1119a02dc350817122720d1a350c2bd119a342465d81490d4249e40414c75816a31b2350cc75057b02dc65d80412472058c35040f781ee233405b8d091976313c0209239029232a415e8083250e0f2439586d70dc213e40b98caf21c10af646680b704e601040a4878111121e6408180b5057a31ca654c8cd016e342465d804124720524654808324f24a1e0b88ce9049a347a93cc0412472313c0b990e1049a450e8a18ca2995302dc63a859b02e2453c1a34c75919a09cc0208c4f02e6449465480e5119a342402080890e5631f42a88c79085a441c1bd8c74919b02dc65d8041247205b4350cce91a3e470402092391a12052405b8cbb1a3e33a4126808301121cac216910706f6344a07bc0b71976010491c80f70d4205d40b0816318fe31cc6748d1f049a2332657c24d18e331b467984c9176d1a86350816d04e601048928c559952039463846a1816e19869578cac8b7f342465d8041189e02243959223085a441c1bd8c90898f10bc21440b7808248e4684814919763104041878510be20bc3c088890f321cac39686a1244649e467b8c0119de32bc6518c5523e633cc2a885a515c2040c2d486670cc216fc17c82f7016e131c80e4c55808248e40948c54a4f332ec3509223008248e468481491882020c3c088890f7e0bec94381f7041249e2943ccbb00820f2404481a10dbe1b5c31d81e8a4f332ec350922305f6010491c8d0902923104041878510be1f9c1e48273010a022436f86d70c7607b414282b1067e0c72930c33f050948ce370859b0dae0f2427c872b0e5a2b8456e8551099231e2911c0412472313c8efd1df193947ce020923902de450a89bc72b256d32be0a4816102ca31b467984c90aa216a2620c24b25311a866848cbb008248e40a480890e56105c214842d087e43cc21786a119ee33ac129910701051a8600c8d09189e01040a480890496020c35091071922310417d801f226e45f40b08caea26f166c1e486d70e5a1b8427c929118e9441e3c1887710020db400c83ef250e0f3a350c0411a12052412580830f0621dc4008089220e059494386a0a20f313c68481490496020c3bf88870eea441c6578c35004a474c02d510784963424627913702de32646939107188d44de1258d09189e039463a8c3118ca441e012917c9a1332ec23284631a8605940b79107197932ee93c827298ff0d1c68d8163197123968928d0e857b4494638427384e60af467c816302da31fc65342bd808248e41398ce5189e322c044873b0e561cb417d82bd22a2341c356929d1a0a33f41fa846308ba340c67f8165085243cc653846b028630f409588e4857b010491c827319ca022439582bd19fa41a467f929d142719ac68342bd8082)))) (q (q (ReplayFast.packedGroup 6 0xbdc0d5861f1a7106ae0418787106621843c188770f6a43ac0ef86a503560aec35a901c842303fc2a88d3b0a92153c940815700821cb41088cef049a339c68b833d21a2020c3c087830f0a222443b885f0f7e1ed43f390d51a21434604a809721a232d2673c08b015a339a86ad0d5118d44a669d86df0dae1cb489442118aa2084404b808f19fe497c622514d99b644ac67f51298c8a465457550d585b6443c94991b89a230934020872d19b6344468b8d41a3220cf2688ccdb034e0934603815705f607dc18f83230cfe0c4c3348376842303fc2a88d3b2502055c020872d2472081c66d801503420944041878310ee1ed40ec82b101aa0cf48dc82b91a2d03fe020872b01fe08446889069180210b46978cf306f6349c01283ef21e6311c0478d31047e096c1328d0319be083c0d381f7008a46d43e04d31989e1ab2688c2111a6e344411f825b04ca099c1308d0319be346c6798097034e05546988d2f083a020c875877f0c32221c81c876b1a4e47ac6a04d3188ba43ac3118d409a23084469b80410d5a1b146818c051a8233cc688814b197234a6055808a9a23090404b86b10c321f64697929d19be069c20e90ea8fb3025c22e8d108423055c3ec823f04b609941338211057a33e466a91351a3908463ec826104ca096c11f85490a9e15440ab80ff0e560844834842921e610fc216836d0c361ef4894846b21aa34a469083fb1a6134a61fa83ef1a5144a63548619221233648948cfca213118c8b786208f7b025c0478c3c8c4320043da83cf07de458466b461b8aa2055c35091b119d6023c00f846322110846130826504b608fc6038cef19fe336c04b81a722521a9c69c91351a5a40e4691802507f601143b588870f621ef48b081d903ee188430d82b30422083480e5135812e118c3118d10a253069c39686a90c32076c3da887715da1f043f281f704da0c7a884c3ef016f02dc0414d0f87de45aa3ecc55102ae01043968d0f0d5a1ac435986c50c3230146278d1719de33fc19c809704820cfc13a87d50fb221dc41987b50f0e45840418cdb08c64a7469650d58e5a2b2a868d10f19fd343e2a880410d5a313c02086ad0d8a30140458ce799fe33bc18c87370e721cb405580a1196a0da4622823918e3083c86b4c4f8e5631c2602c7390e5a080c103808b035e313a330c3cd03eb12ec06b40ff81fe1984602826703ea346a602cc7d03ea346c0728cb92212343a330c0fb01fa1984602823f04b6099c1308ad719d2453467c808f003e083c8bd8058980b010439586ad180a31c665d8428980b1ac430c86ad0d8a19842a880ff01fa46e468b8cff1a72025c0728cb5232e48e494e8cef1a5a09042318d108eb3082c4b740ff81fe07d468d826723aa343a0fac0410e721cb417d8c7119e503fe020872b0e5a154433080ff057a099c19e833905620b6c19f8cf50d5a1ac483486b30d8a186466d8cff012e090c60240ff8cc2154407f80fb01fa010439583c908c6339c67a8ad71a2e023c00f8429085a10bc1b6805b0ef21ddc43b88890eb21e0400681f5010533d636f86d70e5a099c19e86b105b61902673c0410e5616fc6778ce90852099c3568cbb88e6022a330c0410e721cb417d866101ee31c61308203040e06bc356808b0d8a313e050823c98031cb4130820700322336395842c8cc30bec2a880fb01fa010439583c908c6198405585bf19de1a84214808f003e022c217805b047e45ea330c4630792154439585bf19de328c3508429012a007c217917d047e091491b45bf8dbe1b5c91c8261020b190435840b78f0646d402240418112313c05b8097011e01046458c3321e6483c91140418b7e1cac3968ae11802022402080b7012e1984466808f233a04140b182fb18ab470468f4c01808219842df810502ca058491c872b19da31b46798c01176e12fc6788407168a0f7c1bc8ceb07f633d2600c041016e198491c810502ca058467685bf0e561b5c37084f3080e010c5a248cd8d5a4a743628cfc8b7f02dc0478661233a04140b2816302c2010491c86d70e5a1b8415e80f7119a0bec2df8d37180213cc69a84bf15b93006330810502ca010405b808f02c60af48ce85bf188a34b491c80f705f6021439684070bba2b2c23f84511a460fec69c45bf8cc204140b28089008202dc04b808f0b7e32a491c866b01ed16fe2df86ac8cc304140b2816302c202dc047804124721cac3968661180231548e18c7098eb350c2648c8098e3347c61f90f32381315637086d7079213e43958c7098031b8408281650dae05841e484f902c602dc047804124721a844668ad705f631d46008c5498eb31d4657d0f3188d31d6396929098ab48cc69b4c01808248e405b808f020a059435086610aa219ac6a14ad79a3630fc2a891a8919b46e48798c308d4333cc61d8551254d1986370810502ca1b5c0b083c909f2058c05b8097008248e4044872b0e5a1ab48b286610d8a496c68184c915ad198605b809701121ab40828165011e16fe3628c3d1a0643cc93f44c58d8a3392082c0b7012a023c61a90f3196a010491c8ca3020a09ce3358cbc820b02dc04a8089252e1ab205bc041189e022439580b7020a324c834929d2445041605b8273008248e40a480890b7e19840b0816302ca44a435080830f021e14444885f0f3220bc62a929d098a040c0828c74898b) (q (ReplayFast.packedGroup 6 0x1cac6778ccf0d6a33b48a9866718d91ad6020872b06e61a86314831f07a9131602f82f700821cac69d84c50f5a454c64090372519131667b923919c60c641ba815500821cac041878310ee20042628d3322a63204333c5bb016a0ae4313c4bb22951316020872b06e613141f98d3f0b9a16da262c0410e560f3418fc4bb0b750bde0aa831f2472099494e86ad19da0aec17b880110ee1e0c041824509890c7e39580410b76086c263831f0576454c26c841919e203a463642bb857616fc67642bb8792117415d44c7848a093c668431f8082086c0aa80830f0621dc40087b505ee131c676831f0c4b098495544c78e5616ec25d815522a6106466780ff18d910661308c04863f1cb466c8ced04c249ca17bc72b008216ec25d85b705ee0dcc1ea83cd0c320fcc358826105f3173467842f787920aee2df8cee8437096c90740ff816a03e615c914a80bf1cac07f805f01f241a4697821b05f20bdc68d82bb2276052c8b142bb9a860aec1268465034e18a487542f785f2055417b42f9811e32ba17bcd43049a1cac8348d2f08ca020c3bf88870eea0bdc68190f3098e311a17bc72b20d20bdc6a18d2f08ca0934041878310ee20043da86631a86093469784650082337c0d3862903c20f4c15882b90976036c63e421b81fe017c6a1872b01f241a4697846519e648e466f82510c520c7c10d8d1b02aa0be218fc05f19e6025c86882551a050be617b872b20d245ac69742f78e5641a469783ef2062349a07cc0ff00be350c69b80f9012e023c6818c4704220af612a925e81f303fc02f8d431a6e118407c8d1b0436084215dccdf11ca231a10dc0410e5a48e412f90f519be081c19e8339041209440d082b1067e07643dc87b11066221c3c387d1010609bc0a58d03221e32e207cc0ff00be350c07c9239042103e607f805f1a8603e4108c66b19e503e602f8cdf01fe350c230815504a6020c3c2885f0fce152c2a98c0901f2340c10886b504360c8c18f82bb05660d04333901c84371ad40aa825305f20bdc0d586270c4a4072108c25301061e0c43b87b50efe221c3e88c090e5a09d486c8341041208140d081af21d6076466586270c4a0acc10d901c81f31e0444487550efe221c3ba805f0e5a095492f8203040e311c10481a1003e1efc02c841901f2003202fc0ff0082017c15e82b50422023c56b82630c36231a108c05f01fe084415e82b50732093494081570e56020c3bf88870eea1a844638cf9098e2b5a350c2bd0cc70104310c2570c35131e10784c70f7d15260118044857b017c1088621056a0af40478ad704b2152215ec0ff0422017c31082b507321cac216837b06da08fc834928102ae020c3c1887710020af412c8aed221218a45fc42bd81fe0e6415e8cd523f2344a310c2110082188430d85488c43017c07f866307320934395821120d24a040ab804101061dfc3c1888710ee1dd43508aed21e640c4214842d085e0db40458621015618a493a8ca097f3467c6694aed9a2a33648958cfc8d43010430d466380be0ad617d82b48c3702b404542b58e5a265a02fc0ff00821cb402f82b5247233a4131833d118e0b6c8879142856b03fc02f839904224a040ab872b056a186c11f825f04aa10b415e8cd519f20dec31480971a1e344a30dc2b504221cac3968c068733438468f42b581fe33dc667825104221cac216837b0c35017e10880ff2502055c3958739056a08fc214842d085e0064009836d06f6017c91c825701ee33ac672802507de025c350808300a21dfc11c88870eea1fe402e8399186e153e2fc81d480bf084439582b5085a006411f872d0cc60954102805f0a9343cc3de405f841203fc36b872b042241a436f8645085a0dec00b84290a92153c940815700821cb437080830efe1e14443885f0ed61f9c86a90f300be0c8c57582b10d3a2bb42378ae30b3a2b743adc0d509f1017e041877f110e1dd43958429085e03ec17c82f700be1d6c61c8bf9187a18a40d550d59a6634ac01283ef0089198e07f8cf70cc6023c35042b5842203fc94081570e56434415a923901ee3104041903119d6441c21650d18082339e046808a856b03fc18c83750e56084494081570e5a020c3bf88870eea0ad43318c07840e006421647bf803e0172334c69d12a1198e07f928102ae0c641ba80830efe221c3ba86d70e56084483486df0c8a1cb407b8ccf0c522bac07d86a1003e131c02d42b58e561cb467b8203040e082400c81af0856333421784450046017462442118aa203fc94081570422339c67782b51a2e098c12c90d122990ad62a88ce719de084411f808701fe34ec60385490a9e4a040ab804105f6198c33487bf04ae33fc04b80830f0a217c3f3882f06460c7c158833f068a0d0465a82b52372036c0ce84bb0b7a169a3dfc0ff0aa2339c67782fb042208fc0ab804119b644a40d387bf05620ae48dc80db09c234d40778c5e8f7f0c8c96087e486ef154466d81a705f619a43318c070a92153c0ab87810f0a222442f87bf0fce07dc191831f06260dda688c4bb01b5339e108823f010e03fc2a8928102ae010412f923904aa345c66d8cff012e020c3c087851112217c3cc87e719ce0c8c18f82b105720cfc1a291b9196a065406a8127015e0402673c0ff2502055c108823f0aa2095467f80972472336c69d825f1a2e301c2a4854f05f2) (ReplayFast.packedGroup 6 0x321440181a310661ee40ed513b84360dd402f80410e5634bc89d8417085a005c1b6837b066e324464e918f07de11941e7880110ee1e0c041808f21e630ca89dc6d704361b7c1e4864506ea010437186e10f5a456487490e305d213e412a910918ea19ac8ca8d37229e31e263ac72b0e5a010409280af21d2017c6978c8118ea338c15c914b012a023c89d515980821efc8a850e38e76438a8a8c05f23bd453e2648bc4a2131b5c36f83c90c8a44e48844c5f98f2038462f514d9902318e0708c62a29300fc8de5107a20e31e289dccbd2206312289cccf70c52333a884cccf18da441e15c8aaca1f3093c66750e3a21a022c04f80a9028d43561e690d18ffa1daa698c05f00821cac3968c8f19d245640924d2f82b2057463e90e9193134ae133808a90df21bc3fb87f5069d349e89087fe9a4b0d1455e4d21841e285268fd27d257d34661a292be98871cac6214d0f8e561cdc1cc8d43206e0da49338cbc9a1745446834cfda1be1ec444387d104ea1acc3564cf5814201d2675c2050412436266ec2fb057229ba66bc20319d1332e68184c918dd31ee8ec824919a131060aa81571a3530268a4808297f3092486f4aed85722a8a4c8c12b226d06a639586df0dae0f240d448098ffe222440448e584aa022a45fc0830efe221c3b58045000643aa35ac2810115017e02f86a18e5627aa15acccf057a30e20d4c645020b18a45eb40fd987e0af4674405f8082017c0d480fd011a025404b82b50d42096404540fd81fa1cac02f80410b6e16ec01f86b5020a40dc2e688bf22a631ea45fc6d70dc213d48718d0a8d6b017c0d4839904360414333c39904ce010439683390e5616dc01f8737206e17341b591d518f5041607e805f0e5601042dd81a91a2a454c26c8c7301d2346207ec05f0e5601042db81a911ca03f408288c7195e03c415a410587921cac02f80410b6e16ec0d486d70dc209943588aed0c32476c69885cd17f213d467a8cf9254a34743ec8d1681fb23941e481a900be1cac36f86d70e5a04141cc864508ca1ad4333880110ee1e0c041814b01fa40dc650862913210ad63958c08820b0f24395805f008216dc0d481051882117445f83f3056a32bc1338d30917f0f2447281051882117402f872b008216dc0d480f50e761ce4602826704c233e468b8ce921e640dc2148c3f0472050c65684690256083c45f4c0587923012082c6df0dae08fc0824c418792017c39580410b6e06a436f86d718820fcc6578267020932be2e68d1898830f2402f872b008216ec25d8c4101061dfc3c1888710ee1dac40083cd000a0112620c1a900be1cac0a58c0504ce302681b8cac980b1b7c36b810491cb198c4724bf981ea1cb40a59199195a0b6c19e4aeda4721cac2db85bb0dae1cb43708ce90b9a0cf416d84f491cb0f240d4805f008206ac1cc846511ca1ad440088770f06020c0a591db195a2b5e12c861a8d6b11941e4872b008216ec25d85b70d6a0db41b988cd232a0ad41e948e5847e186a35ac4650e5601042dd84bb0b6e0f341ea83f30c522b5a333c24704a233420d4c05f00821cac0d48095012e023c35086670d6a467481b8cb5068209ca35ac05f0352025404788e5012e1a84333808d0082490c87986b491cb1cac81b8c348d6b0f2439581ab206e44e2350c72b206e329a333c72b206e328c15e8c3483571b7c36b81aa8a970994698454987e60fbc69244c584ca4a72261c2b914ed0d1e81b83688683096c30d42f98c3243aa17bcd3322a6320207fc15501fd0ad61f985cd1a6906a615a81a88357096c08241a982aa017c395872d0352105c8348429085a10bc00c837b03560bdc6008207040a095410482f9068e33f46908025233a43e457642f98e5641a42328d2b09864354012925100b90bde395842d06f601042db8429082e0c6407a873b0e6e46c4675846507de33dc8798d31206e11a461d814304b6328c1b4812b19ca0d1447a41ab8e5601042dd84bb085a0dec1b6801920d20c6439681ab24723004103837504aa020c3bf8783110e21dc3b5880121aa0bdc5fc8cd885ef0f341ea83ef0c52335a0d5c72b008210b41b68417236206ac40088770f06020c11f8d31188106a602f80410e560bdc26281a90f5a11848a9914f206e4a4a0d4c4c504a6055402f80410e56020c3c18877100206a491c8cef05f233b48a98c6d0b7613640748cf085f348e41b981ab80821cac2dd85b709760f341f982f883531314129815500be010439586b511ca1a840d581a91a5a454c3338c788353017c0aa81ab0aa6152c0d441ab80821cac66c915318d616ec26c80e919b906a612980830f0621dc3da877f110e1f44020872b0e5a16ec5fc915309b230142a48205041209bc13883410d3a43ac0ef81a905722fec0d545498f0621dc3da877f110e1dac00c81a1035e076c0ec861905720f8463483e90a91301668080e918dd2fe63c188770f6a1dfc44387d104a601043968cfd15da082410280150342076415882b901aa31da576c2530e5609bc1a2903719611a86129815501061e0c43b87b5100201041e486a119b646540ed81df00160ac415c83d51a2231e2350c0830f0621dc40080410e560dcc35085bb0b6e12ec1e683f315af173466e46a186e6020c3c188771002010439586a091cb01043dfc2550c351ad6129815501061e0c43b88010082))) (q (ReplayFast.packedGroup 6 0x1ef217cc03f00821cac396866d007e0db439590690566017c6438c931916090c17c90e108ca18a43ab9284807f00fc159869f80821cb4131833d0596316415980410e5a098c19e82cb00be47fa331c0410566443c8f246618e5a098c19e82cb00be323201fc2b30dc61b5c01f854721d21ef42a4d24b24d60d441724547812e0254159805f2456320a01fc2b300821cac37186d70e5a00fc11f8339067a151c8748125232e0b9400a8351040e31ec8a145478e5a0acc020823f0672017c643824323ee322a01fc2b300821cac3968549024a00548ab866106da0acc01f872d0a8e43842a6846508c21a8c34f91b1132e07cc8bf45478a92010488682b304ce151a330c36d05661524330825f04ce153487090e30cd644ac66d4661808243a4159919723c915261b682b30632017c6458c95190e152422f84610cce32622a4c05f0566010439680830eae1e0c8a88c8910ee099c3da8d4086db0acc02f80410dc61b5c396825906720cf41a891fd05c90ace02f82b32406038462d434788ba131468a42b38cc6017c020872b056641a41a392390ebe152c2a4872b20d2017c020872d22b21cac020872d0cc219b402f80410e56322c6328c9d012e1194041878310ee2004466836d06f632441f783cd097613242dd8c988cc3017c02090e91916327404b846501061e0c43b8801119a005c1b6837b19220fbc33043478e560acc834805f00820d1c2a4c07900fe34bc2dd88cd22e212ec1b6837b21d213746488c930a92009486a8044868f1cac159906900be0d1c64990e90df90d1e33182b30e56010439683470cdb04942d3c01708590d1e26382f9082e017c64e8c8b190e463c2328097119a0dec64883ef117d0be6395906900be010460088cd002e0dec19b8c911916324c6438c89004a0fbc04b80450ed6221c3d891610c46326a159c2b305f248e48a890e918be0acc17c923922a243a491c877c85f30be4159866300be1cac1ba85a721d20d1c33182b305f20dd42d390e918be0acc1ba866305f2169c87486e30dae0ba4509866d1a16117c230841d1a1d19b68f687bd21d245343368c5301061e0c43b87b50efe221c3e88775041209c486d869d24fa43ac0ef841b0006068c15c805d18d208a46184a13a2ca458a2d3c05f008232748a88c8b192a324c64384610b4e0564697915318c9169e04b805f0e5a020c3bf87830f0a221c43b885f0ed61f443da882f0b4e319415c8c0903b21a740d08cea8b4f025c02f80410e5a169c00a8205040e3134104808704de03ac077833f1906468c64b45a780be01048a98c9901aa035c15884bb09c207642d38c970006147c02242f985660be491c916f22a11df633290cf0cd6318a332c77d1901153667f8a1319c90be61e482b305f243a48b882b305f21cac02086d721d20f2437091cb05660be48748c530566198c1ba82f921d21cac3968041024a02bc37186d705d21ef41e487ad0a9a19948f6820907921b5c36f864518ea436c314917706363022332d26d18de332c8a5454d85f243a43de83c90f5a312c8849163034e465487542f987921b5c36f864500be32748d08c868567017c0208c05056609942628c930a8e4432159cc050cc6017c39582b321d20be41a3c159029e34bc81b8c6685f3198c60282b321d2314c39580410cca16dc3318c05056643a43968125002e0be435486fd08ea0f8217cc72b008219942dd84bb0cc6301415990e9221a1ef439681250a9a098405784c70c3245248b081a70f720be44198791068e31e45fec2b901950d1e37186d705d2198c3958737083a0d1c68f466d98de038462b46658cc6301415990e918a6198c60282b321d2010488687bd0e561cb4092854d04c2005c26391490dfa19b43328c5e8dfb31dc0708c5c8cdb1b5c37083e107ce101c2794665834e0be422f8c7d01c231822a6c0410a8f022c39d919c8567131c02f80410e5632546498c87056616ec27684d918ca03a464b42b380be010420c8c89034e19943368c8b012e2ff4395872d1a5e326485f90eb01060be43c186a910ee1acc3da90d921be08340f986fd05662b842a6854720393016020873b1a62443460282650116467605591918142051a602c3c91a6243a48b886630f7a30141308c4b18bd45c602f80410e561b5c3708159029e34bc63385bb0b6e45562e784f48f7b010404a809722aa1ef2625c37308ba131c87480830f021e0c44488770eaa1ed48718c4b18a731ac0708c5298971cac3968041024a02bc87481a7001a0084625913b8572437a871d0e9229134c6331805f0e56322c64a82451a620994358861919361f640a78d2f206e320a698c66300be322c020872b1a6216dc87185cd192d438e395805f206e03c46414d3180be321c1228d2f193244d464d475fa54a1d7c672466380be0104395872d0436198c6478399024a005c8b886631a62095467446638cc6017c020872b0e5a44ec871906922b310b464980170249438e10d804122b2438c12a916fa1d2458c62f9165a1d219ac8a45163a1d245328a7c69d140944ee10d837500be0104395872d227616ec25d914f082e10b400c801706da0cdc64e8c87231e11941ea880310661ee491d805f22c232228a7c72b008244ec2dd84bb0b6e0f2410d83750dae1b848a790e92391453e1e487ad00be32746438c9522a218a41b9925707aa) (q (ReplayFast.packedGroup 6 0x67a333c73904721cac3968c3d188e154450a8661986e0036019819e801300fc37186d70e5a1b840048089029200346478c951822321c127821b23be327492b82bd0406081c2308c851866082400880290cc2014c04892c31906166c0b0905b05d2319464b84f3057212fc54f4661807e3044218903319210036004800d007e307c04286e3242d0dde019906e81ef00c4837400d81ee003401f91c7184903de10d8375001a0024044873b0dc61b7c36b872d06ee0ba407b81650cce495c15e820702860064330803f0e56305c6078c2d1826305460582b908c200a4095809122fa106c46c4667801203dc0b2837704360034042854b0812102c37186d705d21cec0a1866705f619ac3968ce3197a312464082b90d3f04ac4694667999e30ec6368ca3057204ac47040f78dc61b5c1bb82e9043600341e4800901121b7c39680f7040e006420f86618c7a40d220fc03f0e56305c607903d15d903de07b82fb083e198207bcccf18da0ae407b4377843600341e48009010a0224396816102de0ad4204917506ee0044018820705f10dde042804a85f30be41bb91f28cc31cac3968a6f06ef19ac65442f99876328c4c88cf2856b00fc39d903d1852304c8f98c19057a050c4c88c0a85670ae43968cc4820b021401f90ef183103f601f903d23e63062006c009029206ac3d68375020a345c66a83991a2a47ec1b98629056631cc05a866b19d203f492b8cc7005200343aa88890f021ffc041915b012231fa159ccd503560e6468a86290dae1b7c322873b0e56031c0b0876f195a15443358ce901fa0af40958143127d041636b800903561b7c32286e3020a336c69d91950d4606ac69d91950dae1b7c322873b0e5605848948bd705f603ec6778951057a050a082c00903560dd436b86df0c8a1eb40a480890e761b8c396866705d204140b282b305f207c492b82bd0406081c0a1820903420ddc34f8cd918d6328415a8cbf06e602d409580290122003433080588d3f0ae463b8c67186218a404890ea86ef0ddc34f8cd90c3a338234fd1a706ef1cac3968a71154203ec46e42f986ee1a7c3358cce85671b5c36f86450e761cac3968ce3190234cc15c8d450c4629c4550926301f60af40a188dc820b00240d5808501121cb417c81050566017410346a385d2441a1bbc66b06ed152e01f854b1831199e00481ab01121cb40b7810505f2199c159c2b319e5199e333820680131efc0044667814a0172082c6d70dbe191401f872b182e30b4611903d02091986684877880bb00440234053a2f60172004c00900a6477c0aa84c39a2e198c67440538986323c0ac8d2f00a63192261c15502a631046398053a2a606aa004c0090436477c3308c550dc61b5c174872d05f6014c66d84c318f1014e37186d705d201042a580a500a6199c15c866b1901107e8f9855123720ae466f405385f61cac3968a6f083a1544332866b083e02d46718d43034e16ec25d80ff01961e3c3c6885f10ee1d743e1879b001a07dc080801d00a60824093806f18911a7e15c86648ccf19ac671454b807e152a330c21b23be1b8c36b800905d2010401f872b183233a46778ccf18da33dc05282b908c20ddc1e480f70b7612ec07f90370812328c0488c3b081700c402540f78e5603dc55143778dbe1b5c676864522722ab20d4c6e30dae0ba401f872b0e5a305c6078c1f207a3372004c0090436477c33080a50cce06a4205918720ad06a6004821b23be199c330804118aa454c1e491df0d3e19ac65a8c43250247cc1bb8409010606a40488c448d3f454c1e48ca923e519b62a3905688171b8c36b840a8ccf315417d912905f61cac17c85b70b76137433586d70dbe1914395872d19c634cc69f8d4507e2188c56f8ac9083611a456642f98cd60be46a146638cd60e62330c03f184a152e3358c2c88170d6c170840b01a9151e8b9819e8817003c0cf436d8aa200fc395872d2386307a17cc55123e50026395821b001240dc01f8c19014a322467991c5056501f66778cf708c21cac3c1878510ee217c400882f05f201f467942f9807e30646778cf708c232242a882b30b4a16a42de8509209a33c4205917485671b7c36b8ced0c8a44e4938400999de086c67b8461007e30640528c890082328c0048083012243bc61d41a980624112004ccf708c21cac3c188771002002403ed1530b7633b425d837322720f52004c78510be20bc3c088890f3233dc230803f183202946678cf30aa2327c08181a9001248c202fc031235d0106020824b04923352020d0f919d100fe159869f00821cac39685470cda151c159805f0e561cb401f8c8904be301a01fc36d00be322c643872b0a8e41a420b82b30dbe1b5c01f90e10c8a463c87d896921e6447a01fc03f00f201f415980410e5a0be22a3c2b300821cac3968547024a00548ab8547008243a41b682b30a9643842a686612206447c4b790e30cd6083c6224661807e445c33591cc8a970acc874836d06321a6c13391970cce43a401f854b01ca056c65c454b98ce054463e454786da00fc03c807d0566017c020872d190e322c2a390f504be081c1048339067a068488e454780be00fc03c807d05660104396915119120be61338339067a0cfc1588cfc807f0acc020803f0a8e0be4330854b118d198633180410566151c33082f88a8f0acc020854715ae) (ReplayFast.packedGroup 6 0x6163bc8ce48303041400484c70dc61b5c39b836905ee060466d8cff196a0d1404c81851a6e05bc174869f18f1060617b80890e6e00241b481050dc61b5c39681810b3605bc174827304060db41a18ca118ce0ae44c4434384121b8c36b82e91a3e131c0aa8343068a026420e90da86871b8c36b82e91a3e154c3968cd1180649b453f8343204229dc68f80fb11c201b454742738dc61b5c174873706d2131c2a6841904e6328a20ccd1f02aa0d1404c841d0cca020c3c2885f0fce10643358ccf0d3f0ae453f441982aa338c67b82b92569060639b800906d2041434f8ca71a16060468142f78e6e00241b48105098e055401f872b05ee309467f8d3b196a0d1404c81851a6e106402885b70eba1eac42f87852336020a20cccb50e7631140a181a8830b00fc6128cb502aa1cec395872d2502020c58c8ac50efe03ec44389070f4e45cc0a181850136170482c8d3485ef1cdc0048369020a106434f875505ee00fc02f8c1285ef131c0aa803f0e560d1404c82f719c6305c8d585b70eba49043d542f781320d140aa872b05ee1184041877f110e1e9c3b7875d0b6d1dbe0aa809908c2020c3c18877100200fc39585bb097603fc607915322ba308a17bc099068a055401f872b185a16dc2dd84bb0eba1ea43d5887710be1e343c2808308ba0bdc05a8bfc8ebb16f404d8031030a049c3e180708eab166c26381550e761cac0a185b70b7616f425d8755194232f48728c350126020c07f878318ce21dc8a9880122ba32c23aac155068a02643ae8c3902561d523aec1550eaa04ac624846101fe020c6188783231a21dc1b9862910020f523aac72b0eb91a7e39b800906d2041434f805f007e1cac609903d24cd1a7e39b83690e76050c34f873b028632e48e991368d3f0d1434f8461030206a4623469f8e56350c6248551025623f220cc73706d2131c6688ca71a16341c0c08d030efa05543958c3d0122020c3c18877100216ec25d80ff18de454c8af436d8e721cb488d82028303131c0aa872b0aa22c640c181810b4a020c908882e835304ac483410586da002408282610e5a081c0d481a10032004426386e30dbe1b5c370816102ca1ac417486190832190482d84f3205d10660b28161007e305c81e8c0f24fa076c15c90fc86db1ce4004810504c21cb41018207035e08f40d482b3813a022a0d4c009020a098439682070342004436f86d70832021435881a90f0e00fc60b8c1322460d1483141a9802200fc36f86d70f0e306a082c0090dc61b5c1b6810519b633bc0d4816105d20acc63c41a999de069c67f8cb5068a0264831410586da0224358808500121b8c36f86d7020a05840b282e90cc21a7c3c781a88d3f05940b08619098e333c6798c6d0aa20ae493e90fd03bd198600486610cce1de2330c73904721b8c36b82e9007e1cac60c8ce5199e33cc636855105721984505410586da0224358808500121b8c36f86d70e6e0da43aa816f05d21a7c08282fb0ede1e3e0188787a30619023b7c03f0e5a305c60d8c13181e0d1415c8a6c8d3f1cdc00483690dc61b5c1b680890d621d540b782e91a3e186426381550e761ce4396823902861dbc17d869f0f0e32846388c388f0f45840d387b90f6a20cc43b87870f8207dc20e820f23a2020a34fc6e30dae0ba43968cd1194e49b434f8c3c8edf131c6728ccf194631b41a280990572494a2a3c739047200fc60c878f18350db6004803f06da309467782fb0a8e1a8c6778cff0e721cb411c8c45041e28722a3ccef05f633fc39b8369196a0d142a346fd8dbe1b5c20484750df9151e3968ac486db0024395876f206e151c3bc86670d461cac81b803f06da30a2333c2fb0012131c0aa872b0e721cb411c87ad0cce083c0498a150aa2107466f8083034e49a23d6c03f0e561cb481e8d2118151de617d80ab0e5640dc01f87390e5a1b8460d8d030aa2003411b8cc3142a085461e803100e60124819905b216e315c67d8d0109462b422a3c72b206e131c0aa803f18323394679845f0aa21a8c01f8c190e5640dc67980ab1876024c041878510be20bc2a381970b7a17742d18cf1097612fc25e8c6d19da035c00b902e8edf002426381550e561cdc39683690ede333c6688ca105f60d1404c8abd083a15440418cdf0efe16dc44385bd0f4e4acc0c2476f8e6e00241b484c70e561d542db85bb0b7a12ec3b7877905f61eb402f87bc8f8711a402547bd8b9a00fc395872d1826309c8918345157a106c20e8ab701fe11442348c0f18422ad48a983eb18451eb60048755098e1cdc1b4872b0b6e16f43b7877d807e017c60d4779807e017c60c476f82aa1cec39c823902861de417d81a70efa1dbc3d68c35041e024c0fb841d19811eb63c782fb0ede1cec39c872d068a435c61b841b00662adc3ccd03308b51e3e01f872d182631c4605477d85f600fc395872d1836329c61e80a7012204ac45d88ed042a106c20e917d004e31423bcc1550e56339461d8ca30256024c1a2875d830a23f43d5841d24811d5e3c280828eab1cdc00483690eaa017c39d87390e5a08e40a1875705f61d743b78551197231c4623476f8e561cb455e8a15068a083c61a475d8e561cb46538c3d1a0604ac2a888ec8eaf1cac6728c3b194633cc09583450aa223f23aac03f0e561cb460c8c1b182640f417d8d248dfb190435446a38062))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec395872d242901f60a3910c8093002487486e30dae0ba4024805d814a014e39d872b0e5a011c877800f24250126874803f0e56305c6128c13181e093c0a782b9043630b4230866b183247b492b82bd0412305460580910052014c20d8aa28013002491c8049192a477c2628c9308ba017403e8c8b191e323401f8c11014648e4644824b001a011c642800f003a00c401a820b030a30cc6488c65012610c40ac805280fb323c6418c8b068a1cdc1b4803f18224774645923919121ce464282370416256202ec049001248e410d91de809303f4004805d009233e401f8c1f014648e46748d170e761ce40068047198e08dc0189173006a082c62d8c3f00fa344a024c03f183e028c91c8739009103f602e80fd0dc60034156418582c20b4406a40fd80ba002491c872b206e03f203ec45b025e10c44604049801a012405482570dc61b5c142807d06b6004490e82e302c2490a07bc161011501f6054804680bb002491c805d00fa345c674866319f232b404c814b007e307c91c875f04ca13141a38d1506e6020c3c1887710021ac430c8d1d079e0fb485e8d1280fb1cdc02e8369001248e4396807d19fe32d4677834521a501f6004805d0e6e0da403e80f7030a06a2101c1ad03a906a6053873706d248e43af8ce519ee328c1a282030812102c0d48ca2840748e46728ca3068a080c679809908c2029c0aa872b0dae1b84041877f110e1e9c10880310eba16cc2db816f20b213d2108cce519460d140d4c73b028606a461d42038e56462207bc00900ba1cdc1b4807d02aa48e43af8265098a1ab435980f7030b0bec8db873b0e561ce4396803122e600d48e9845b11da106c47340f799ca328c15d8099250501f691c803f0e561cb460c8c1b1826151c17d854b068a09942628abd0d5a308c20d8ab7185611ac2288ab507da308202ec0092472086c261821b00ba002412b9239007e1b7c36b87390e5a01f46128cef1a760bec0c28d2d0c7634e40f4861d002206b48198cc90c22348c2fe8ae480fb086c02e800904ae1cac36f86d70dc203dc052818500fa18ec0f480110096186c209847504050616052873b0e7210240258013006200d430d902f08b616bc23f410587b613d207bd2390a950176004923900ba345c674821b0cc5017602e8009247233bc65a803f184a1cec39c80f706ee31140a1823b199204ac10a88d080bb002410d82b5014a095c91c873b0dbe1b5c07b814305f20f2431d805d03d101f61bb80a504ae48e439c8289009343bc11d400980fa01240048c8b007e304439c800d04e6321464482370eb101f60248c87192a002464784c719161cdc39683691906053c1a2809900fa477c64e846101061dfc44387d121b64a54104869d2536081203ecc8f190e01f420e8d1880fb02640a781050d6601f2082c099029e4a0a03ec6ad0d52098430c928480930024395807d1a2e012481b8d1b0aa200fc60f800d04e633e4663872b0e7233a411b820b12c5012603e80091a2e01241cc8cf919aa1b7c36b87370e721b2c31e8d1d0d6e187c5f9404999f232b404c8cd5048600fc60f872d0092029c1088181198e068c082845d1a2a0afc359818501121ac430c81db0f62221c3e882710412082c66b4105807e307c0538181198e068c04c814b048643ac312810485ef098435841858e5606142db42bf8e561ab48208089030b32bc8a980e718e50416674803f183e029c04c814b0486020c082818484231cac36b86e10dfa102420985b7040716cc0b784f4830b0264121803f183e0afc0c0c033009504163c188770f6a0412024ccad029600fc60f872d1a36117c053818104c216fc1038409002201220c0c03f183e029c67c80990486020c3c188770f6a33a40828d1d22c20afc311803323063452082c2430d661aa430c916080fb1cac0c090370302002401f807d184a09cc01f8c25001a0c8203ec20303020414004803f0686061403e8211185209ce051872d001a0bdc023421188c2131c0aa86e30dae154468f82e902c219b401f8211013a06540ce81270b7a30342d280b3106a040c3f587a084230db48dd8087010606743c285bd10be20bc2d2407d801204140c08203068608440c082030dc61b5c2a88d1f00fa0584174418584e606121a1c4c702aa00fc37186d7185a338c6a180a32502154468f800d05620ba4666816120ae068c0ce812703b216f43dc88330f3e20c408185a3015e07d2101c181020a00242638155007e0cfc1018c2519fe34dc006928119920d0c02f8c448643332467f87390e5a33bc11b82fb2515080e39b800906ca0604082820308320cfc19086a305d6107c0b086e30e5a035400a820504520ab2190c46104e6131c0aa87390e5a0db404380890642003411e805d04090c8601f903d185246ec041878510be1f9c41783210b520ac425d80db083d1066139833f098e055401f8c2d1a860034940841900be312220ccccd0687024c10c90da84e700fc3968c1b0146003413982f7802200c491f820484e700fc0238c1a840701f400481810dc61b5c39c808502c2061c1748661083e003411b917880fb00240828181030a080c0c0846100fa0274082800904d2022a03ec0090302061408284c702aa00fc33086671876306404980a300fa020a101c03f0e561ce43968c2d19ee498c6a1800d0aa208dc666820b1429) (q (ReplayFast.packedGroup 6 0xefa632c48f09651f1e3d087c698c70ed430a48178e961d0a3f1c8170fc531863a7819106cd317e18c830498bb1e943bf4c5b9072170a62cc1130acd315e1d7907a98ab17c400d4c5391064272628c817094d313612f833898971d343a14c49876a12da623c5f10bde006a622c7a10ef1310e289814702ea1722620c4910ac91ad613c86b4984f15cc6134c3fa4520d2a61ed2190e2130ee14a8302987314d48544c37835e080261ac87d10b130ce2ab8829186321f484e4c2d88f6022a615c5e90ce930a63a78742984f122c2ad4c258b1215aa611c37908060f7a610c03900e1307e1b983f5183b0f3c8688044983705946944c19804a025c1fd8044982f09141a2920501fa0c7260ac591028d304e12d86c50d5530460b380b90239157e2af9004981f02fc14a811c981b059c06a4c0b892e16142d58564980b075414b82a898070de427683de97fb047409080c10ac92fee209804e95a3138420380d915a20f7a576c1710b712b9612d88dc8c6718b431986ea95bf17dc37542f995be038417c4adf9c7e03a47454ad78b2a1d0a568c2c905aa2b361c283830dd52b26229813d00e12af68218198956f20ac1df4aa186c21d0a53bc48f096129c620383e490ef0d743a141dd90ee0772537c293054d29b6144874d06cd285617a833c94270de427083de941705b40454991a4a2016a4b1c5d3033925460b780d4927f003c02348fd84b60a12476c0890329239e36486c70e852376362828a91b3151408348c78d1e1d0a460c5930e85226617d81550201225e194808a912b1b9c154489384b205c430d48918d1e408a447c1711a552236293848f216d222e01d83be911305b4695488781ae005c1ef487f90560f0a43bd16707a521d62c984b290e30a94375486d810e021419c486384661d0a430c2eb0679217e1bc83be90b700641e04855a0ba0752429c2430c3e1adc83281da8cbb076c3d987bb0f0620143c7839b07a2140432e485189ba036a41fc83f01a9213e0198046909b1f3c39a484b82c60652423c409030121160398597028121061338338907f02ec154483586f20f02419c0a108a201ca418c0ab032d20be39a87cf069520ae1bf837d0dd5208e01b823308b201ca410c7450e51206e3bf87c10b850b9e055847e85bf0b7c36e82e69023077c407d167079d201e2339234812302448be4801848644d23fdc245252916a623385a881ff093c07f47f788be456a3fac59720d91fae3969076807f00fc81e46038dde180a302c6ef0c0912a637884a8894f1bc425347138dda1c4a38bc6ed0e2d129637884a4843b0c4c10e46078dde181a2ffc6ef0bfd180637786008fd321fc41047e790fe21123bec88f0ef91f9643b884e8fa3221c8eb47cf8fee1fd23e1c7f70f9d1e563fb87948f83210441f47bd908220aa3dcc84110451ed6420881a8f63210440847a590821e923d7c86d10b51eb6436884c8f5721b440747a990da201a3d3c86d108d1dbe44c876e8f43226442a47999132212a3cbc7eb10c51e3e3f588528f1b20cc4304787906621423c2c85f105d1e0e44487fa8f0322243d74735912e1cd23bfc8950e691df644687348ef3222c39a477791261cd23bac8910e691b5643a86d48edf21c436a475f85f60554125831c8ebb165485247558156411a182c72d0609159e39585668ad31cac2b4456b8e5615aa2b2c72b0ac90c2e396830a860f1cb418343038e5a0c0a2b6c72b0ad9009e20b80268dfb055469746a3807e46b234fc701215119b61c083de8ccf00fc6164665807e30a2331c03f184d198601f8c248c4b00fc61145d7807e30822d2c03f1835154e01f8c188a9b00fc60b454b807e30522a4c03f1825151e01f8c0e898f00fc60644c5807e302a261c03f182110d601f8c1e886700fc615441f8ea21d0a20ec455208510661af87430d260752205c74f20290e660b080d4868f1a5c11b43438a5e1c0c3904321848a02641a2826e85f303bc76542bf8bba121215ec5d70bbe1d0a15dc1650b9e065a15ac5d3033106a62e78198820702ac24040fd90661fa2041d25d0f7101f639f836480bb093c0aa82fb21be0c8c024c7b510ee1f92013c0090dc61b5c01390e90a91009e896802700121cb412c8351067205c4042910f241646640249257057a43d415a82090022011c01f8c11182640f460a8c0b016a00a4095809100b2040c3ba8053910e1e5a024c72d001209641a88339010a012414290ef0e720ddc11d4049807e0172013c0092416012401f80092416303c396825906a20ce40b88c6523722fec8878c6704d60c6439d872b057a0ad40a18c31002204ac01388fd11da24641868435086640aa024c21b0cc9009e39d87390f3100260248009007e1cac396805302be0494007819f184a307c0af910d024e440c874803f0e56306c60791bb181630341228159004e01f402c877711121e04041845f206e30a203ec03f0412083c8f68c1880a7002402980fd0e76011c8d7808500f9014e874803f181e304c06f8c0c80930124004872b0e5a014c0af8125002a491490e40538352029402980088423005c1e241a9809248e40d4404980121cac396804902be049400a8211056b1cb491d421180120124395872d02be0494007821084e700fc60e42118152011c0d4c03f184a017660c866b043630b2024c009009200fc02e8c1e81fb) (ReplayFast.packedGroup 6 0x47663c087b2a3af00e403751d58a0614242878ba4a3a7013400983dea3a31a1c2ff511d8dea179c88e8712a39b1a1c80d47c58c521f128e5c597028d470e14982aca383164c25b51bd8ae6122c2524cdb99b617222dac5cd0a8a16d28dcc5cd0b7146ce1a8833aa36312843754e0b826604a470551af869e17243e087f2a35b1a4c81151ab8db61ba417451a98bb617543a14c5384da0c4c1a744cd8dee13343dc8c52a34f1c2c17451a38c1e468637284b6a33f150c2a0919d8b26123c25b519b8486024c3c45199a04a165c25b519591021c5a8c7c1f31ff1463637b909ca3130fc41fb8dbe9fab46247ea83fd1fad46261fc83fb1fcd461e1f783f507e63f728b0c24922c11f4e3c087d2a30737341f58dc4a2ff1a443a147598eb2154a8bec0270cc11dbe388876f10f145ee2f4867b0c0145e62f68610a2ef1b9436c84f49df71d3488d46438d861d0a31fc6430db218fa758c59318c9385675880e51df538267048edb025e3852704c1330252382275fcebf01ca3c528bac60b10e145ce2478593189145c62b085b688432024210516f8b2a12da8b3c3730841355e2c387429a9b352c6ac8d470256355a6a5cd4b1a9a04bc6c14d4b826604a46a54c1d8d1e109a001c00b000630728b2c68d0c1d458e13f836aa2bf1a543a1515d891212927fad2b104e13fae6d780e71ae53db606f8d729cb7396c07280eb1c6d396e72d80e11d393c060728f009ed71a3c23f4f639fd63dac7b1861d1ed93fae7fa8fe90c3e3faa7fac6230c523fd27d4cfa90c523eda8a8d151210d456e2268742a2b308941424c878d2a073c64382a6a2a717b43205151903e20da8a6c0470022079a3f6c24321d51d863b081da86971fb41a551498b16051a8a1c36f07d60f3289cc1a30f8b09440ed4411806a10423cfc01300321dee7fe84b483ef021c358410186f6109202cd0b503cd000617d820f00b20404000800703ed01663cf879d0f8a1dec927800300b144de2a8810686470574129832283ef09040fb40b582a602d4065513587121baa895c24903c144a661f8716a247035c174511d90f6210c2ff511b8e5a1d0a88bc48f221b1c2c37550fb8d0e43ea884c3e70829441e24983c0a2070e4c87ec5e90bfd43ee1c886570bfd43e60b18cd8887b0c5c21e50ef8e820502872c5ed0c1d438e21b87b11091322e308860f0076322a21ec68b00ae1ddc3d5843ca1bf1c2c27750db85320ab286bc69d0bd619ba86ac69700da08e2869c3a10766006a108c00f0421434601c8076a19f1c0485fc7490e4542de376851d0afa40aa72ec581018a397284cc6110dce0a9a702c52f1c0941ee3808722a0ef336c2e2506f8a5a381236ac6d520db1ed425250658d1a1d0a831c41b1fed41663e085c8a0af14c4258504782f614842e450458e8208e2082c707020933ce2c68cf2a083118481ec6a50f1a4812819ce5502563792815cc310ee9408637482aca03b17a43004ecb867a0da2745c6ff213139762448503094d21ae43587769c931e9c2ff4c1f88ba307a622c1f3188a19c217ec30f05f91af63bb87650d79369637382ac9a8b35146d24e198df2386271fce77025e38aa6a2cd451cba04bc7084da59b4a3b5a70cc2c3213a1da63b488849c0b1c0c3924c5198a21dd26e8cc85094930f63768c3c9b4b39240998e049a8b04a40958dee9a8704bc70c4d4184ba06d40f44d3f87f617f44da4d3b807201ca69cc9d1137e34de1c889ac85fb19fc0f987790fbe0bf20ddc1bb037a1baa69ac6eb037a0c22698cff70a0e1674697c82710721712696c241240934962dc80850905348e2e785b89a4302b42414d1d81520d6c1424d1b88c2457268cc62907a5345e213842d0b12329a68ac24f02ba45b2689c09301323532687c1a30385342e0b1808a9a1302a40b2808a9a0f177429d4d0384aa08022a7c2090a9d34060d781fe96a7195c3298b52969b19343288649169933fe329860719fb40643894cfb86260d2a67cc49909d60e143754c59892e316267bc59119e714946324cf18bd21812677c03b10fd339667282f299db1bb47ff8313243133ae189826d205533960b18ce499d337dc0748dde99cb0674671c7470e0614b43904ce19bb236943358dd083ef083c02c922f03ed337e12c828499bb096419d4cdb8f821dfa66cc25f0115335e13181e6816302c405a8de099ab02fc0924cd18076006a667c5f3199b1c243754ccb810e1ab2664c4650c3a0f3a663c16701720372662c301210914ae292852b077d08c6118828d813e01ca143c28d010e0a1a661c32505360c0a660c597197f01b40a34cbd84b20cf265cc89306d52ae64748315157132d63a48742996316343a14caf8b1a30a2656c58d096132a63a28722994f125c2b34ca3875212e2650c6d70e85327e2588c9d8dca183a64dc491216d326612f833a992f12442584c958a6631f2649c38107c121663f38858878f1d143a143bd877a004c1e34c918eee1d9435f4c8f814201ca646c0390892322e1bd83be99131c8436c8610990f1b9c30a4c858f6a1dfa641c7470e85320636c872098ff15c42e24c7d8b0e124425946d3902a210c2ff86d3094931ee24884b698f3073c1564c77852a0ab263ac113028931ce38584f898e31c2c1714c6f875e31b624784b498d70ebc25c4c698eee1ebc33a4c678dca1844307803b06fa))) (q (ReplayFast.packedGroup 6 0x4d541dd83a7052a0ab40e59346a6bb155c2ce8c5aa6b71bb481545598ae2170c41b8558a6b315042585357892a40a29aac595096e1ba4249849520520ab29a9d30902820514008818d00e54d468148612a69f4cf4182934d82c605029a5c09f05114d2699f8304a68f4cfc00d9345821e4c229a1c50f0a462cea9a0c10f00354cfe15082a300354cf60a08145013a067299dc42d08b50d261368348a1130c0c84486eaa6731de44129010a66f15ec40d533586f6109a999c67d266319fc523532f8cfe19e4534532d8b3a316c7fb532b8cfa19fc33c8a42a4a3147c9284a458cfa19fc52253298e7a1c82993c18d06d14c9636d84ad0e4137463078dd10c2d4c8e1ef8640a64302240b89092a63f1a4c94a531d8d264b7298dc2650d594c66366866ea2471c1414d87f186060c14841810b021e448a3e4c7c90fe20d241a7831902ea0c0c0a381f100a2087a98bc26d0f921fc410e822303e201441818147069b0c640ba834ca62b05d40a053138712183a94cc48f253104de2be8136a6231a2488e53038e5a4c0a94cc52925314c3e3a286a70c7e095c3654bcf8e1217d43754949a61e2f3c2bb8948a61f15c42be8940a61b420c181530b86264942984c30920e60c12982d3050ae215ec5bc53078d1e164c77d530596fe15d45e852fd8cae147497e8600a6070a6c88b5301871a12da97fc38d19f94bf680c8710a5f71be48e652f98d1a439297bc1fb04754bd637a8bdea5e71bd45c352f18e0e1baa977c67b0cfe232a966c67b25994bb614d832f06052dee5bd857b0afa247247bc8f715fe160c47f48f78af615f447b4b7b96f6160c4a251f38e1247ca975d2eb16fe160c4a552eb8af615f449152e98b0e1244973c03b096d317e07a8c5ea5cb2e7c2ba8b6892534b942b8857712514b965cb857d124d33f633d8cfd21f94b8e344877ca5c3212487e506d8726440c424d06d10914b7e2c085730af224ea96ec72d20454b6e2b9857f16f14b6601d83c2a5af122c3ca52d5872a1b4a969c3130efd4b462b9857f0af22dc2967c46f08514b3633f8a28a29b02948a652cb83e230aa964c78710054ade95b8848a58f18fc2fa921ca3cf179c37a91e698ab185c30883b918a949460c18cda9ba31b9c3f5481d8e0642a23cac6f11ba103ce064881d0f2a03ca3d8c03700ed10ee1ca867d0de21dfc3ba92510f621f9c21d8215230d44d61c391348f9719ec3e552c5815a0a12961c7e7230d4b0614d832506091f2e33f867d148108863e58220922f4b0496189170af624a2961c57d0b062d82960c57f0af2160448d52bf806e01c295ec17f105d4aee33e867b16f54ae633e867b12394ade3da84a8a56b0e242fb4e539ca6399c0958dfca567127c08d8566990b321425452b18e0e18ea957c72d0536333a956c381084d4aae58c8ff716254aa62f4867b254f417c30052a58ca227d2951cffd09654a860bd8900a53f164c1db84b6a41f1bdc9074c078112301a94ec1690671316e4138c5aa5131a04944529b88da022a615c67b1855310e2cb88830f82310a94cc70309dd435e3da8848837b06f40d78610986b1bd461a90d6a52f1b9436c84eea52b0eac8725293871a183a948c1670172047a946c0ab09094a2632992878efa4a1643d8716a50717b493e528190ae219c35c527f815a0a2a93ec7010c7549e6283851d166549d600d82a324e7126c37548138916309c40984a4a4e3126c0688c72a4df1b4c43d45c78b8e20de41288368e2b031438a526d811206725d6c69d175949a61e5862a9d130f2c74452678772074430a526382be022a930c17f19b5216642c8600a4bf0954145525d90f61c4292dc655220504de0bf8136a4af09843655255880e18fa929c5110a2613f459e52518cf617a4634524f84c21ab2907c507205500061228000887b160c21e511d8c9244728c3c67b241d3b7637b8edca1670c44859514d84ae45327ead1871fa944de0ab9136a20719ec8814d0f8046343a68cc4651a312d4e3248b529a470594691524b8496493a3fdc0990ff516a60ae85a8a37f09348df50578b1a415a91bc58b246d488e0db9222a2e305ac8b851638e9a458a922c16101ad33c633d8cf0a1af19e486b4d13812e344a62cc58b18b1303605c8c0c9593027456452418e561cb40918017024210b40b48008a04f1bb4813506f8e8e41ba2afc16b0abd48fe214842709220dec25b523b8c52000a91bc1130ad148d626c8c22a4670c041b452318ece401a917c29b05c148ae29384b0a453095c0f65223858e07aa90cc1ad03d530d661a909ca42f1b9c3204ce586a6339290ac29506091d861b783d08643082c190400380061d82909c1710b6d44ae0d3912a95732ae4186831111f1484649c831115b938fe2b98e3e9f5f3ebc7dc866b1ee9483e1ca8cf09dcf19e433e867b17013b76280848909a138fe2c0857f1231382e71f8ee69a87382c6a18edca41716342594b4f8caa2d3a901c70b0e120f8a5f4c6550c9e19645f451ff8d3a2d5a8fec7090bda18ea8fdc9bb0c9a26da5aac9b5169f19644fc49ab872a0e4c4d54b4d8c8e19543298b5496972d3c5a68b4aa3f306bc0ea51f78922159a859c577216547ce375882b23e317d400d51ed86f20f7a8f5c3090679420e0da9082a3cb164416ec74b22fd037631f863b05ba1c1c06e51df82da0cea8edc25703d1) (q (ReplayFast.packedGroup 6 0x1fbc4128bc92617060c1a74bc997b2155c5e4501f96322c4c2b8901f0aad4b4e399831316322c4c284935ca5830a54960509382824cf4044816321254b2e22a8742a5871a3c1e352c18b2e4d3a338c5e90ce134d63968d352611417e82f90fc90df162c0898295269d112e2c58113052a485464c932102c615a422581428d7f21bc35f4ead81923ab294ac39325ad49e60518146a4a71f9c98b521f8b2e328e29a8ca2a2a3106c21b5089a5861dd283bc31320ed204e20d8395237a204c40c80f50f5e4b2c184502d8b2a12e4156803b1f1f20ac1e04b47872a2d1a648c72d26120c2400a8c909ba32b341f34c91803212840dd4c5b872a4b8261ac5b709e530ce1328058984f1cb48444b338a3e14245994b3b8a32140c59d4b978cfe4b4a150c2a102260a545334b158b16044c1aa835321de446a51ec6f10af24a1a51dc6f7186521a624c90288d7b45442e142a193e628ec35e846b0d7a28ec98e82a10e1e4d7c3a889eb13b24cbc3499295075628f42898a010c9a1bd434e8c3110d21ae251ec29527364d9c51e861510521fac0e580f5268e155c6138bc9082e12641eb838a8d7b28ec64889eb26be2d7c1508a3b13b21af458a89cb0a26106c61a932d2582144c14a939b0e5a279450092790e0e0f6c81386eb0c82262424c925320592c5614a8b89147a20a45cb80f514cf1fac1564a3d90fa409c90f8ab08d7b144c99582950dda1af44e5851308364cb49608513186a1c3c3768a3d2616294c533818307b61724958883910761a6c42b9319186128f614a939b0e5a2c8c589870707b61bac3208499205a494c17946bda6562e245348b2506261de496b8825071a28f45cb42a1854227aa2aac26d06261af2150c9f30542281a1a4c57118b61552150d38514760a841d586931ba2183c30b810f0bde40a2150c57114764d7c9998b15164e29ac5d883130de21de439a88250f9e4dcc07a921505420c641a48bf6962b4d7c4ec8a3b19220a544e58a3b0e5a0a1c50292c126662c542ce841b0a2a3e3a960c29527364d9a7c7c96f1352279413687030a5e1bac7c7849908552c56378857125822c0c52383130a2a2c52960c48b0ae2106c2aa8827107214542e152598e060bb43934c91852a4e6c9b3868d05424594308810f24b128ee4f58c91147549e614a939b26ce15c439688830f82170c2ce82ad13ca072c383934714ab12643754a3b94aa28ec503935f24f22dfc5a48ba708360e3c28b91bd10261ed407a888325824a4e7ff8aa6a4f34ccc9af8b5f137a272c9bc89d8947728ec648c2950d264dc4087939b26ce183c30883a5205128ee9af8a3b174e28ec51f8a5517ca297458f831326dd28f607a937694774d7c5af8a55147a28ec5d88a4d16722c243769278947b1bc49af8b5f192228f458c8b4514b649e6189925099234d7c52a8295273649e4648868d01ea2d7c999938b0a224e845818a4706264d9c94992d699234cac378829524f203d45af939517b62c645a28a5b19222f629cad32b0de24e2c9d08b0317162e245238c918cb232429c5c6f1274a4e8c5985385852a4db617882a890d709b44354c91862632429b4c2ed215d4d4683082ed2709295652a936d27160e943499369052a0c240878b41a052315252aca5516fe4d7c52a8b6914aa2de49ca8a5526be2d7c59885110de24d449998a4716062dbc189859d162b060c83b4a55a72a4d7c217829524f203d49cc8ba7085e28fc9af8b5f273a2d0452a8b15071e14641899396a73b2d241c78519273d4e66217935f26a20a5493c80f516be4e649d393a916714d4614a939b26be49e40879367273a4d429d4c51f26ba2e529d3c67d272a4d7c2178b5f052a49e407a939927421bc49d293a2a6a30efc9a853a595f20c4c51c539d89324e729d1c779104a2e5a9d0c38f0a224e7e20d8812a7334d7c5cf939916894e76396870326ce1baa9cdc1d305594e662178a3d26be4e545af838f0a224e5c58c831314b54e5e14a872d0f2a121c24482ad03a64d9c3758703176d4e569af874905e24e4e39187290e0614ea9c8d375007205129c7c48d0b3a421a9c6c38f0f2949e693c93090fd6004400c83bf0c254e2e9b6869326ce183a9c4c38f25ad4e1e1658302a70b32640b190ee99330c2464c8304a70709b435d48658766184a3ccc79910c92df62bf8b7ca70306b4320537d8bda4df298ac0f526290a8634693711ba20a8415190d2a6ff17b4309537d87b64ac29bdc68d22f14b46346861696bf4b445af53798916106c288838f094a10dc3d58818869f09b41a7507da0fa427251dc67d0cfe28ea9bbd2790fd64c2430a80110e824dd60a08145013a01ca9b9cc2708362e2a5cbc48b20212d860088019077d2d7e5b0857b0ae22d7a5b0cb610aea2e5a9b8d2790fd61842666c5ed19994dbe9688b4917a24dbc28b92d6947b19f433f8a3c947f19f433f8a3ea6df2dfc1c78b48a6db165c349801300d20ee499d536b974e147459c431d8a422e9a024c04906394d9e2f885ef268d49e637385f12611494e1659366992309b46484b4789121e52282cb4724a649e428248138ae6204a9b4c1bd268d4d9e8418ba5a67e0c0a5a3cba526ce2d1a5d2cb8d174a142c59a53678a02145c59d536587be18fa5a3cb4709fe2ef2282cb930a0a2cda9b1c6f90dea2ab29b0d2c1064a042c06b82dea6bf) (ReplayFast.packedGroup 6 0x83402887c7160e0a8451e89b0960f08343e38bb0947b16ac62c4051841a1f1c02882a10b221cb43a78743043b064410e4051854228f40284a499a5e46f2028cbb1263a2f6c2458050947b1d2c83b47c799c60a822d6cecd1baa0384747421d88aa472a106c20d043a1f1c2d689b193622f6a2d6c2a1041a1f2c10e85ad0b22044c9a947c7841a08745d845ad976216b45da87c71363204c5c547c7947a2d1a2d6c11305421644984801126e9087610e82a10b221cb4641869903221d1c17888e706d5087610e811313d6276440989ca843b0a842c8872d19061fac9a88304841b083410e8ffb043a26c4150867b17962ec45ed8bf7091215cc5cd846916b90d36150818f8e96063a10fc2f3054d0876150872d17962ec424480510e9622420c7c591223501465358b27062619ec37782a10b222fdc136805117b615cc5cb877d0f7a1fbc1a680f504390146150859102260c1418481f104be063c2d68189246e050c20b805118561f1c10f420da6da0832225c2f106cd0836106844b0ae627623e4d2532039112e15085910e5a083439992c3105a0a842c8872d1906112c9618a5b173e2c645ec826d08d22d1492d87e70f9120a63808a488897044c2258305065e0cc40c7420da70a1cb41508591258620b4414820d13b229a62348b2514d22d6c1899294841b276424582a117362c1c380820d16af11a451c420d841a11a45ab4b0793b215141508c9101ea11a42458b9b1472122c5cd8469160d2e6e1c9865525c12c1e24586ef15f22e5c3de821d8ab6489c10e4a498e8e14dc3904829a70a20a24d8c113060a0c9c194818e90531cb41508591258620b44d8912306320cbc198818f1632296c4148bd893631cb415085912586320c22589b10e02296c5eb820d17b126c615085910e5a4b0c41682a10e5a1644641844b14922c644d88489176d26c652d83130f2a0e4c15087470e4214dc4d84a49854216443968c8325861bbc996912306320cbc198818f173629246758b06831f0a84089818f01154cb62258b9e976b2ed42b9857516cd2ed65ce857f16ed2d1e5da8b4716ed0d36182834d02810836323869d04194c86238808a9773143c5dc473589f20f6c2a142a185421cd298ec72d0226125c1a4930906121c2c0dd520f8dda483a150c29505414c663a6908f06d54c5e2ba9338a61b1b942499322a6171c1c37591f18be647c2960cbcf00354aa61d184b685430a844f9511d891e319425b85270d7f00ec1e086bb80320752300c6bb0c010d260898c590b623262150c6bf05420ab43f580f502264b041a489eb147607042ca872d0cf627942478c650a4e12dc1c6803b223a075400c905d07821bcc3838ffb19fe2fca1a4c2a9055a1fac07a92c1261628ec2ca834905421cb417989e5091e4aa251dc50714754c2e15687eb022627aa969c52718c94aa625b870b162f00ec42a4a3d962e0c4c52c46bf8cf6276435f92c1147a144c95485130ca627ac4098bed93963fec5024a3da5a61afe9608bed13b21afc98585130cf628f432986570426272c502846b13794c2e4d4831312dd424e19d826704c618fa5f6c1130b16424a42cc29510b22fb2969c295162b044c90a87eb162a4182960c349140d330e24c8cce97db330c19282eb21062fb438593609ff71d3483b486786261a24377877d10ce194c7fd52a998ee46560e0921e8d771e9c8ca46718382407a109d2272111083634486ef041a1df43bc92a910ce1e8435d820b0ce1083610688671086215c80e82130ce1487e90f8716a55719244f750898dde422290fd0192039461e388887b21af210c913901ca0ef1a3c96e5063903e21e267dc2f305512136189884d19f5407e17990609a5f435c67845a38eae1e142d14bed85364c349174349869227ca42cc015268920a63778cea8f870bb415446bf8af215c45cf443b85464c221a7c59725850d269c282a113f60d2415086bf0f960d3c42c882913961d7414a87c30eba15c43778313140a15549288b39083610ea5e4c7450e0a0bb43914a638ae214246978ff690531bbc4148571030627942ce85090b8a20e44139062905315c45b78a470b3a20a2437d227230d216643789ea9053060c2849076869f0a5435f886f10b20d3a2aac7030a5e42a21a7c34f0d7e21bc14a8b031626106c246859d25560aa441482ed0fd2421c53f434f90de2c621a4c6ef05421afc3e5886f069215543ae8b5f0eba0a54377834f17da291c3e1c7c31499155615086bf0f9621bc9828a630aaa291c529841b0a124cb22aac6b306262f2407a85552429298e5db8a5b0626060c2848cda86930a541a488598eba2c0c58c8b090f871454409434996062c4c58c848d0836167428483488d7f1afc39ac2a113f51afe2cb872d25861afc5024555863233aa10bc52f0e4d08362f486bb041a085c42c8670843b0c4c37787350f86087433585548d7f21bc2cb82a10e5a4b0c41686bf1352298c4b785710dde2fb6189877d0fde4c2a531c6ef069f296c0c183130eba2e7c2bc877d0fde0d3a416c6790cfe19ec52f46bfa58203d43968597258621bc15086bf16422fb45318bc317aa0c4c2ab882d0f9e4c2a35fd2c101ea21bc35f8a5314b628c428485710aae16740c18d2e8d7f1bbc396859725864b4c80f8bc90af215c45cf8bd9243e060c1368b450caa1afa5e4c77d0ef2)))) (q (q (ReplayFast.packedGroup 6 0x3fee3469344991b4ea47318d6701ca3902430c27f0479136e26d874d1ff640944308591191a00dc0e79370a443099c19e50258d1a16543a186e10dc612dc9cd82ad076a4eaa430cffb09b61d3485d868d275a00dc0e78861031a061c09e854300e61d0c33190250dae1b8c39592210a0a0aa461a83530732169c0044861839e00dc3a6868d10c21d0c2a485430cc61d34346874301da131a430c74d0b2e01cc0438085013e4c644308368a75b3fec26d868d191a04f415686e7052e18549d088329ff7136c14a8ffb27360ab49d5c1cf191d4ea69d38d7b01d63a829d3c0df01c236429d2cf171b8603ac74053a3a1721b2a9d0c74d04fe08dc8ab8368991b1a343a690bb0e861b7c139854b0c2a3234004835106a616949d081408eb3439c3ac53a1991a0024882939f20f201b41028758a73f006400a9105273323340044bf1a6e621a69a3886889b71a345f884db102e1b8c9cd9370a6f302142dd537188de323a26dd37926e2136c34693770b1600dc814933926d6044424f938b0282018c0ce53979e52375c0728ecea71704249cc8140a6f34de49c580630b2e00dc9b884db25f21a3481493390c1e1b9436c83e1272d4e760b0819ca72f4e5c09d819d273305840615397828203d405c81090b6e13e496d534fa69e29aa9cacaef06362aca9c5d379006e2fc4647538582de030a9bcc68d09b64dde6d28614a50f1bb49435373852644329b8c68d09b617bc3074bf197e24dbe3738c78a6db0fb46e5536b8b164daa5f8c68d09b62fc29b5c49f0222109c2b55367821a159a83bd0771ced2b16187831315894d8699c82a894170b8450582e4a6bf1c2497286ea84471a2c111535d86f24ce29a9c989132e0c6c4d453438a424d0a9a8c0bd0dd54d3e0f98aee89b74b8441944d389a6136c82e53478e1649ca9a2cda50c214ce614b829900354cb61d39288a0571bb49b1902aa5cb0a749724833807220ca98ec4971a5d14465198510a60f297452d859d14a54b9614f801aa5c3073c89152db93e627945038a3b13d54b2e13281e8a52b1b3c2524f018af617226d8cdb11e023ada944d0db055a0a5c00d526996fe106c5e8525b8af215ec5b44f679fca188c7b35253821204fa90fc70b09360a7c37551fb8b2a4a8a40bc591102d469e288851b26d5461e90985b70b6605bc8d35123855e0ab414982f2a1f7073c11e451196ba2ec42888be4a0ef41dc75d4f839f3a3e0c1a28efea0ef03846db4b338a2a2cca816c13d0e8531ce0698c72a03b1644641433982c60ce2766c125027d3a3e8fd89b89a5f162c2b24cf1817613d2675c6f51645324637b89e498b3127c2b34c2b8b5e034c27c4bf1839e185244bc327112d2f662c88c28960b2c1428c8bd8960b2c142868af097db4b6c9724bd98a062bca5dac3c508292dd628d89d89467146c2918a3296af148c28d8b38968f14645ae4b158e0e18f2583c295055129a65838a6895632ac4583c5190a062cfa558cb390a1a2e52534cb930a1a2cda4d8cc371875219e27a895109dd1fc62f490fa8f8f1be455847c38db612c23d3c087010a0cea109c37907c5014602882a10b221cb414a82ad042606443a78743028e1e9c0c8930710cd1e9e3e386988bb7192c5f84213852a0144150872d04261d2c83b89b1052a014415682a104261d2c83b87a70bb61f2c2c885310f860a84298829505520ab40e08cf70db61b9424987f10596487c3248657264626da3d3c0510542084c3a590770e5a0a543d389b1a4161b6c23a902c8f4f0a5402882130bb60a843a590770f960ab42c885310f4e1f0e35f84b68f4f0a8467b8295055a1fac089874b20ee219c3e186db0fe20c643d38b2690cf16440a3803710b31644426cc8f028d1e9e377817517b629ac5c585751099176e39682a10e9641dc14a82a910ce482c36d902d18720bca109c29500a20ab40e082a119ee164441682130bb612e41c685e919e218043d386531102401c4f047c98cae194c4dc421384260a840288cf7052a0ab43f5810b13621cb442c87c924161b6c3f8902d065e40223e4c295055a26c43e182a119ee20b40e085910a62177c0a3803700e6080c0ea808700320f7c356863f14d62c9c18987c890b30a840288cf713620a5415687eb0216176c90586db0fe20cbc99045db8542176c109c72d0542164402887430d3221641098295055a1fac08591a48f9329ac5fb8b27169a1f224d8c2a113621d1c52bc29519f526c615085910e5a1d0c34c8859052a0aa415088678a660bca42cc44f0971204e3a781910b22084e3e3814680a30a54150821310ce01444ec89eb10261d3c83b89ca80a3219c10982a10b221cb43a7874300a21a644ec8859054226c4551857309162ac433d8b9b08d22a1a4d8c42f0cf61be45838bec90cf2c54109c29510ce2764150874b20ee26a44d88b570cf60c4c1098a570ae64b5c1c984751661295e1898b79042719ec2bf821290df210c4374a3d8e1218f2433c82d00a226c45348a3d25b62d1c4338a5710262e2252bcb7514ae0c4c109486790ce2d5e52d8813148d2d1e58c8813160528f653492e5147929a64ec8a690ae627aa534c9a9168e0a845348bd8968f0a844338a5b09162e6c5ab4b258382087a583c653230d28f65268b09175e0c4c37792889363044c5334051852a01423e3c5912595083634e926880a3) (q (ReplayFast.packedGroup 6 0x26aa3cc037191d51de9cc837b001151d63d98781038551ce3498616a457123c915547184c234a2701c1330252380aa37cf990c463d32a36c42307152046311824f102148ee232923a95cb0d6c572546b811e0112a34c261040d519e2c984b8a8cb0e448e854638156178a76cc6f10b021df2709c16f0b75381e703812f0252384a703ce0702663b62726ce4d1be5391e7238de69cc7004c0254e4f9bee393c0958e629caf392c0958e5e9c9b39840958e4c9c8f391c0958e56901f37c46f38df308ca068c1b783eb101d5186a3089f91406191c4ff5461a8c227dc32689f4a8c3192432989fc9fd7099c3564eb59fd603c40728eb4a8bf07b40f482d3216951760dd81fea8b705a41808bfca8b3039c6aa545799e616342e6816f0966125406b54558a8a047aa29c37f07813a660a78e98a8a31d0c22788e7289f02b4240544d880247b2a25c0850901512600794489c6b0a4417f4d7182d604726aece351ae23572a24c0170781511e06f8dec97f7029c5fd539d81464e72a22c16f0b6d089e9168227037d510e0da825d03cd510699e816102814ece05c93b2a87f036c06c8085001e012aa1ec38107cd44e630f91390f761e3c32d47638ec60f3ca1dc00b21d550e6a1c8b1f02f6241aa1cc18302f2252aa1bc4670b8550d639e8236a8671a4411b543182da036aa17c51b0b024d6aa16c0971fea011263fc59d18fd1d9e3b3918c842f1c0c10b542b8be60f7432054298dde30f436692a687131b942b58389084d509e395858b078d509637486dd09e5508e24d84f4a8430bac857541f8aee5076188877ca8370bac537541984fe505e3a68368a1371cac84d5281a50219baa0ac03b2049504e9a480b900353eae314861f1f55504633c867d138d503e0fc82a0a81b057c08e540b8d1e1a5c1435409a16a07aa8a1c4632285501e12e808aa80b11741b983cc98071004601435986b21d0a1cbc36f07d6128c1cb4e3581d6039471a51f78b0e47da315c7990c55500e04b8044a803023c60f53ff8af61df29fecfa30c523e629fdc3af22c94fe607093f781be36529fac58118790b06148831b05814fce348874d04fe1b2a9ebc68d25bf0ebc87252678c6e4b2a09bc315026d34c62b88d3092534b7c49450fd8d2e499a64bc67b21f9318e3498c62968316145a04c598b163162600c69527ad0dd62c38c9680830c64004804118020dd2699c72b1a66438460bd0690011201e12988068737053c60b402d805a0fc41b785fd09460e6a407c629101e1f129f8c46f084d4b8e37792e2a7df15d43ba53ed82f21e8a9f5c299055142ce0e08606987f30fc38947a38aee122c06284a70f4642ca9f4c23d047609dc10353e7807204fa9f2c0890d594db67ea8dc326da375a9f1c0d122ed4f8606882e49fcb3fc47f283f51ba94d1e9729346a7bf0b3c37553dd8db61b74061409b813601ca049c5ef074e183a000c09300014f6e2b992d69ae303ac06f8d70a21f443c00446358c6a1baa996c7090c8107461dd932c831f063c0e781d12245483e2bd920ea7b3124424a8124a7af17c40e48610837b06f410353d58d4e081a936c08724d94f4e0af8124a72b4e5459353d182c604fa9e7c01b021e4d2252ac70b14a94f3611d823d04f2081a9e5c1d326c14f0e90a816319313db61498cce9cb70b543754b418b56329a26dce5b1b123db46af418f968211bc3468b41031e074426d88170e5610a49e1800910da31240c090f58b4a43d426253c9885200229e1c68d102e1b7c3084ecd87962f2a5a0cb4103a23b3426d868d028a051c0af91a307764cb40e591a523f54b6e1d38493096d49ce3839272a4b7058c436819ca0771a343084b419d9a136c3468ffb03a6072c5a08145028e496c07a845b074a40a42a193c3018202e481b903b25b5496e26d8ecd1e6f0b9c0a34b418d1a2d0464585ef1e6d3dbe92d8ba70afe2dfa79bc42b2786006a799c1710609389608781449c4315e44ec4e1b9c363dbc71282151e6d386e70d820b0432388270dce1b041e3cca9e3c5a500121d642a553c5815206725a0cb410bde0e943074b41885a2d049e1c11102894f0631f8b150cd94efe4de8651140131660888c58a21b125c8865365962a4d929dec25503fd3b3676693bb8b2e164417353b18d1a4eda897c03500993b36346912f0b2e4ec42c885950b161cfc26d847f276e021497c90791d994ee6042847ea76f11fc0fbc1f70d954ed60fb847ea767059c06b53b18b220a828f7c03b0c1d46ee14c8ecca25f165c2c88c06a21702248854cdf8626313e1868a1c989321b466f4c07815a11fa37ec1f711f9074626d81d10a2316440c8814683a31d3419f84db0d1a1acc288859522361d0c3958c49041209fc430911f047207440e48009040e30040268417180e08fc33385a5086a1a8c2db846523761bf48974c498e9a1a342ca87430e561b840a3818d030e013c2628c4f0b4a43d40048c49085143d687a896f041e154a627c27b221e313c00445118e9a136c3468ffb23de446c3a181cf028e061c2a1908f001a198c2d284c50a22083c2a993af835e08128f7d1ef031a165c23f4daf9b5e39c40708eb4a7530d4c90a51efa34e4ea47fd874d09b6074c02693af06ce0dac13d813f215e47ba9d7c54305d604fc6068c8ca75b021c23f53ab82d204929d4cffb039e0a82812c37b0035) (ReplayFast.packedGroup 6 0x6840d681b51bca37a49258209041634746f543d383d2499c30c8df31bf6118c1fa83d28d4b37dc67480f102c2378a27bc58d096d06e66fd84f71bc6058467481b91bd913de0788ded1bee06e63cb869b01121a946f384f71bbe0b440f381ed1a5a06e427092b08f2f119423384611be637e46fa840729091a9630f81490d4a377c0b08de3012a52fc1f483f507f637cc5098df08d4b09440a480e51bc605940b18df91bde0ae40ef8c090f6e1eec04b92770f2e201c6f544f781ca378c0b28df908ce37b40638ce90d4a010c6fd8dd109ee21748b483d3137a101c6f943d389920f4a352c1631bde094c0b28df908ce05243c487971bf613de0b18def04a605946fc8467010a02246e886a50d661adc27b8dea9ba3022461786190c3a07a4911945f1be606e426f8dd0a593022460fd4db03cd214e15881e68fdb022c66c826304b237a46f38deb034e307c04b88530fd94716a2194d5229b377c0cf8de317f6039c6fb4d2d83ce005406c465d85b21bac41580bd1ffa12820cfd1c51be619746fd8bfb1bee42f46f8836f1bda00340cf8d970022003c0c28ddf0982453496481e92596095c6fe8d2d1bd54b260f2937f183613c44ef514d833e00446fd90bd001a365c32e9443229a07ac9bf94d8a38b028c8e24e638812398c81a48dd85722fe43dd880509821d8232ecde7014623746fe865d1bd60ddc02780471bca00d45fd8df70812203a32ec65d1be637ec35b80a3009e00341f48405227337946cb913891bb379c05188dd1bd619748e28df28cbb37ec5fd8df7217a37c41b783f10c46090c0518047001a00746f28d970346197246ec25b0146535c46e4d2d8d6e4b22695c3e907f60f841bc8df0983f187c6958dfc8f1b186412e8de904ae37ac1328dfd047e34b43c686a50f031adc6fd41e182b20ae48b6914b228a001c0f042db847e095c12c8de71bde069c15c80b583c2440405a41c5829a053c6ef82db1bdd06960d280a71a8d06960d281c10c6e37cc6fd8619011a008c1fa8045183e1db46fa80ad0f0237ac10581c521d6365a9a8c0bb26a1349e69385baa9c337b465b8de4a9bf029404554dd87e617346fb47bf849645b2124c243049237ac3df8de8a05f0e048174cd190563342a6dc1ad036e0ab2a6ccde91bca37ac11a820b12cd535e1ad8deca9ab0b446f652c98c3a37c46cb83ed19924b2432d4dd18dd21b6c61786190c3a37446f954d1859637b2a66c0a7299a0fa40c054cd9bf61adc12884650c52533499ac62908ca45a48a283cf00161f12875c43f2669436621f8df090a701e43358df510a641a2839c6b70c3e090c87590d90342069c10490731bd152fe30f94be90a7052442980ab1bc6052c0a894d090a7187c66c8de9034e4584429912704161dac6f292ad087e37c460c88471a8d534e0ae815529a337e42b08de08eab306c353875502ca0f6ca67c5d30b7133966728deca99b217435254cb82da036c26e8df707e237ea672c1492996378c1cc80b901b637840aa8def06a61e9c67254cb829630346f054c98c520dbc23283d4a2ab455427c406180c2051a591cb2315d60c6c5564ae995562c8418d8ae889bf137c26a86ea946328c4507831b14393a7677f8d8901d23a72a63cfff155538ce07480ef01e238caa62c0d326cf1c2c2794e158b164d9a6d6ce151b590f1600c81b920760f12a61c36f19915306933863700320f9aa5fc251117d46be18a857d235d52f608c9214a42f0c5490b54bb861205a418154b98bb20b9aa5bc0c5116d024632589bc805700ac04854b58dce0a9414b8299071600f400d490da96a249428c890ca96b1434281890a9a9703bc6a554b395262b5418d8b0895bb2b7454f831b162552c6052804ea95f322c1de54ad802200641e154ab891e4bc2a54c4010c1d529e2bd8cda894f122428084a6a94b122c84ac0c5094d3fe67ff90951ff1393e3468cb18e9632c26a1cd431c9d528e1d7922a98d716342988c6aa94314c490545fb8bf64d6a930c72b0b0a1d0a819c69720453b4e36e86e70c75395600f865f28d61e3c3b94e4d9df203947574e4581c239ba706d0331c8938267068ed3025e39526ccc12f1c1d354ea1082849aa338247264d4f9aa236646a7820b1aa5366610782151b31485e2be92609b3f1b7490b4d979bca17f46f84d278b7216142b5442186e611741f6843108420f3a3fbc7f71a4e44da6a8cd511b2e08646cf549f892e15b262ac69318a95276349860ea3431a441e34c638b260ed48d08c62a93719f42c1877c9ae3005c24e8c251ae21592a4cc9430afa2f42a4bd49503f62e92a4ac01b02364d22919d233047117c604f8070839317c40e48c62a9270c5c2be877ca0330ddc1b54603a032180aa48c1f9060533fe3408cfea91f06442f1548d8486076aa45c0a108a2308282fc67b20bd30fe37c8c3e974314845d043978d4e1b2a017c02f072d012612782b90092077aa44c70905d11ae634e86b899e333c4433548784c6431c0f381b7054d521626c866ca907098c02c46d38da64972a40c1fb061151fe34d86b890b7004442d547d8d2a073c8bc547b8d2a18429e3c593076a12c29a3d34700353cce0b58f32841b193c10647d3878a14c41e0426f8e7208dc9e341c3812e09040d28023041609bc3e981c29aaf1cac6ab507f8dee167483f409b8b0a164408f40318062))) (q (q (ReplayFast.packedGroup 6 0x1e2c902913f24f637a412f87d71bdd196e3ab81a522da45a490290f1000e196c6f986290f8a302400582b11a220f5232dc757000e153c1f488871bf613841fe8df68a9f52fc6fd44618f16069400b800f002a1d8c232846110ba37cc6fa861909da0f7c601902f07d237c46a38dfb0d6e306489c8771227e1e1c138854f0cb51d8e3c58757034a481489f87631bde1e746a3819f1bc61f5e3c087fa8f3b1d5c0d2916d002e001c3ce8df30c524cd460483f3056221446fb479d89da0f9c1ef861907d222fa3b1c78b20e637ea3abc249010e02e46f080bd034a01e403f8157029605546fc8de31bde223c0cf82631bfa351c6f386271be648ec1f483f307de53746fb8df108fe137421f8c251c25189e00387ed1bf50926003808b100e1d8c6f98d171bfa001c04580170492119c6fc84ed07be402494d84791a49092605c8de102961f5c3138df5000e022c04682491bce06940578017002a1d5c3ce927b11b237a23ebcd171bfa092450a8de68ec7189c6fa8d171bfa001c045808d0fae37bc1248de70172378405e81a5002e18a423280ab1bc6052c3b18d148c4f345c6fe8461000e022c04687d71bde02e46f080bb034a02bc4088df30c4e0344838833d1bf20bd40ab9113226d189e4088df31a2e37f42308417000e022c04687d71bde09246f380b91bc202f40d280af002e0f9c30c86271a4e37e2408cd171bfa09246f386291021345e003808b0fae37bc05e80bb002e30bc85c86ad0c3218cc6f988111bea11cc2134811800e022c04687d71bde09246f380b91bc20694057845d0c4e37e43b1814b100f02ac6f1476398121d8c15894ca8c4f055c604875705621e7431347d78fae1e744088a130172378418c82491bce02f405d8015185e345c30c86331be6201c6e8c155034a02bc00b82fb24f634b6083845d1a3b15142168df49a2f1ac44084d15885a109c2c4856699cf345c1f34ae589da0f9a3ebc0bb102202e40d282491bce284c003808b0fae1edc18c80150156186c6f18deb068a09d435986af0c3245844034a13800e339a408c00719ce2042403c8071bd120466fe80b91bc205541248de7034a204442e875722da1e148b48a1309762b946f9862919cb50ec1ea4ae5897602e46f08017000e13b46fc85a90a8a15446fa83e1253641aa509c0b91bc206940aa82491bce217490290f11426285630f8dfa94270c641248de7017602e400a8007100e37a489582b101b5217605d80b908ce11942308df91be637d4838943c902318646fe80b91bc2055418c82491bce02ec0d28015100e37a43358df524f602ec05c8017000e119c23284271bf237cc94d907107bd201e18282068493535412446398c6218e437547f7985e18d46fe84650c3237ec1fa8ce522d51e4e05580a70d4b378c1e9c0e51a8d07a600a81e8849300540f341a5849208fc00a81e7049206946fe825307a50696124823f002a001c04586a5040e37a41258def03d20694a7046a5847e092400b800f002a30bc99f86a503d218d631786348d4b005c17a8249047e02bc00380bd093e030424d8ddf085a37846fa86b10c3218dc6f987f70b7637e2124cde7000e0922313ca15226d14ae00380d6849f094426486290169077e0788de283b30a7c05e8e5a8373001c12d94de8163099c00391b28133096c0454081814e013a029d0f12255001e0038d47033e378c04c8df700a6039c6ef4053810237ac0038d4700a637ec0588de7010a05b41bb8def1bca011c12781a3002607640ed4099810237ac0038d47082652c2029c7bb100a014c6fd80071a8e02c46f383e9082610242078df71be637c43118761097a13040dc8df8810337ec0038d47033e378c0588de70292090c04c805307d2104c204840f1bee37cc6f8862306de1d8c04084630f7637e4402816f07a213046ef41d98c32188c81a8df280a7001c0298d46837305bc6ef4053810a013a003cdfb0162379c0298007012a378c0b08ddf02ca37e40b18def03b237cc04b8deb010a06e43528dfd080e17740eec6c50909076615c862307ea1324408800b03b9001e02980b11bce05240038df30c460fd43b1824f10ba37ba003c0b11bce1e4c6fc8053029230bc0ef86a510ba37bc68a9145000e377c27083df002e2b446f64007849e0ae460481d90c32001c31383e483bf101c352407b8376081a029c0850f2637e4231845f1be637d41c0805307d20fec6f8843f27724fc4240405380f61e4c6fc84631be6014c3b5845f1bea0e0402286a5003a00942038df10cda10fc29593b8810302040588de70c46118c0ef8df902de05c46ef82b91bdd014e8938053010202c46f388070c3245840ed81df1bd206840038ae51bbe0ae46f7816314252b960a4808902ce05bc6f08df908be37d41c088d9840e10b417a88d8900f201c6fc879382de05943c94a1381ca378a42ec16302da1e4e3c98de2900f166c22f8df519260e04a1e840719d2059c68b478b8132025c6f1819f1a8d02c605894d5259102c68a680b087a753446f740b1816237f40dc8d468163377c044878b03ce499c1588df3229a351c0728de31bda057c0b281631bc202c46fc8def07a644ca3c5c0850022011c3c58d470f2703946ef478b835a06d46f481b7010a378c0af81631bc20c2c6f78ded05f62b946f48de51bd608d494543d38f161e4c8c2880507a6) (ReplayFast.packedGroup 6 0x3f44078de481fb471c6f984651bf642f46f883ed06de0f3c40190f101ba379c0538007299a37ac47291611bd1037606e91c71be611946fd90bd1be20fb41b783cf100a029c0cf8de3000e35046f4824d01fa07143c4878b248637aa07ecd411bd248a490c8deb046a3794105896881bb471c6f984651bf642f46f883ed06de0f3c8b4869b033e378c02980070c7e03f401981ad003617cc31d80dd0e12377c9069443218e05346f58de91bde1e2c3df40fd8d36471c31f90bd26fe47146fd90bd1b2e029c003924329b103e6029852a819705446f140b1800e1882057c023011a0112041c4810b1e121203ccd47012a378c3c58deb011a014c003825b04ae09546fe8de71bd2187c8b087bb100a020c6f983f500f234641b9836f097637d46f880d7087e33a42ee840d08fd020e6a3878b1bd6095c6f3825b1bfa187c12a8de922c21edc3c2927704b237bc057805d80a6001c06b80d5097613b41588df9064616a402e82f50a8a020a057c0951bc61e2c6f580071bda0d6c8d28ce8810704946f0407987ea3322029c0170106377c1858df301fa3784029846308ba37e46fa8561084a40dc8b88de308d202041e940538106377c003881105f609246f3830b1be6020c6ef81a505b6014c07c8dfd0c5207846f7825f1bd245843dd88051a3653246fa90311be1014e17d82491bce02c46fc830b1be6020c6ef80af00f21e2c6f5879b04b609540658dfd1bd21e44314805281f30bec1248de70106377c0d280af01f10b6e17d82491bce020c6ef81a5015e0b6c18f8dfd01f3099c6f7815901f10c7e16d80fd1bc202c46fc85611bea0bec1248de7061637cc0418ddf034a18a40f08def0cd6097c6f442db816237e43c58deb04b609546fe82db1bd10bee1858df30106377c2608df7097602c46fc80072371092612482fb04ae37ac3c580831bbe098c6f781590f190bee0588df9049209746f482651bfa069412b8deb0f16020c6ef82631bde056416d80af002a001c18f875685b703f46f08561049f19ac6fa4249816237e40418ddf000e306c6f1808b014e0f4a058c0b11bce09243c58deb04ae284a124c30b1be602bc0418ddf0492056c26481a5229509260588de70ec637ac3c582b10106377c0ad801503d61e340f340b18106377c05882b905b637ba058c2491bd60c2c6f980b11bfa18a412780831bbe056c26481a5015e284c8a542db849237ac1858df3016237f4314824f000e0ac48d98dec849f0c2c6f980831bbe02bc12a82591bd237bc15c8787226502c61248deb0106377c0ad830b1be6132407e8de1034a02bc003825b1426452c05882b10572378c6f7835701520ccc0878194816309246f5825b1426020c6ef815b061637cc26481a5015e452ca2382b1057202c46f741a98c5206a2124c78b0106377c0ad830b1be613240d281e98cb606a63c4880519c903f60d480fd1bd506a60f48dfd020f001c1a040fd81fa020c6ef8007102103f63c581e91bfa06a46f3808301ea4f746ef8153061637cc0d280af000e099c1308def1bd20ae417d824901fa041c23185451bf216ec2db849b239107a60d48de70106377c0a9830b1be6069431484650736093c6f5878b03d20ae43ce8dee849f0e6c1858df30352379c31480831bbe054c057800704aa09646f48def034e0b6c17d82b9049e12ec26091bf1bf237dc3d991210b6a041a1cdca13061637cc23281a91bce18a40418ddf02a60694902878921e220140f487c5001603241ea41e9861637cc23280831bbe054c0d281a91bce18a460441a9802a1fdc0d4878b23b637aa0d4c0f50fee06a400a81e904ba098c12b8de91bde37ac23080fc83d31fdc0f441a9861637cc0418015000e11942318dfd1bf209940f7808b053e030c24f849b26f103f61858df30106377c0a980af034a452c2608df7099237e490280fd2222448444c82fb0ebe049c1cd833f0352378a3fbc0f50616020c6ef80070fee0994408c79301151fde9ee8ed30c761b9406147d7817e030431c479d84b2097c6f58de90f1649ea3cdc0831bbe001c44980ad1bde490c15c8de68617003c185879b009a351a3cdc30b0106377c0038c2f0f3603946f68de3015617748d2848508fe065c1af88908f37020c674430b8106101c204830a8f0f4404895476384ae00544294757a296118615881ea861733a46a342498f36451489d4083834a02bc00b80b91bc209243ab830b1bfa096c13382611bd637bc6f4878b05f6020c2308df315ca37e46738df5226e117c889446184920c2c6fe82651bce11841308de9034e06940ed865b8c4637ea230c249061637f405c8de104ce37bc1308de905f6096c6f5878b0eae069405780170f6645148908d2d22d9020e124830b1bfa09946f382611bd2069c12d8deb0f16099c6f780b91bc202f405d81a5185e18643198df31ba2020c0ed430b849211846f5825504ae37a46f3865b0f660c2c30c9160861709242308deb04ae379c05c8de104b237bc12a8de905f602ec1858dfb0c3e2baa32dc0b91bc209242308deb04b237bc12a8de905f61d5c05780172242041c3358d1c88c302f405d8017002a30bc2308de70cb637cc31c83e701a207aa32dc4611bce1e2c32d8d471bda02ec05e81a5002a0b443fb81ea8cb70924043893e88c31e2c3ab8249034a11846fc84670cb6351c50a819f1bc6)) (q (ReplayFast.packedGroup 6 0x127481446a5a872066477f465ba6724e6437546278c4e191c32789b48c4f26dc32a89f48bb7192c4fb4005800a2fa42ed86570ca22f9a2edcbe917d617e45f485da8c43005400781d48b6b00cc02645a986224d6a2a7c593258514ae347874b202913060e98c7688c30c6c0bc8c3e884b369430943d5872a47421e9c6e927350f462f68864879f05e4894439b8a4618021b9c5f307ba18ea199c3db22a50c8e0e68c7686431a0c9c6431f8b02031462842c9a3aa0b2428d852117190c2e28d8ba085f71674531405380a6389c70e820b1c450b6e39e8364859347545de91d50a2a2e4a15fcdaf057e38dc0778d72857f03a40718d5e856b09fc1b242718d221a5c24042559fd64382128ceb51d39093e24793c684430c5c34580570b060882124c3a928cd09061d784b50dca459211ac6950c290856087830903eb08a409f41e98a0206120f0c6dd0db645bc156838d2165077e2ca9358838b150425941a98b2a12cc206916e834b211409f418589120e542bf84a4829f0ea42a0410786264b8a07ec00f26e903e60e392f681bb073415640cb80363ff41d1916e815f1a5c150408d8e7e1cf422d806f814201ba03fc59500d20edc22d405d84ce342a029c0531ee2085479c40538432083c79a40258e7e051a00ec16927a1002e12b8d53241900165a58b53169a2d62001c0051bbe1e4c0014007835a3342002c003015a03e40028df309c237dc06e8d47000602ac0ef40059bd600746f3824301f212ec003876b0ffa449c002865b03b6002c1e84005800e1dac6f5801d1bce090c07c80dd1a8e0fcc6fb84dd000a37e2003c053000e035406e8d471bd600746f380f90976000c0468053185e1c2c02e8df909ce13746fb83f3015e01146f2802500fe41746688df080bb090c001846300ba0544403405d800602340f4401d80a6001ca6a80d4800b118c001808d0156032c3e84003800a000c6f9805d01fa379c12180dd1a8e1e2c003801d1bf6022c1308de9020e45b493d91b50c32306481c8df0820f00740018df3000e022c1338106803b37ec00e8df51bfa000c6f9800500ba03f46f3824301ba351c3c580070d6e187c3f69041020f37bc003815902ba053c6ef8df91bc613b4a67401d9bfa00140018df300ba03f46f380dd1a8e1e2c00e8def020e50f464983e9080e37ec67494bf09da05746fc410781fa000c6f9805d1bfa00746f780051bce03746a3878b0c32041c1f4854f29a641a2083c0fd000637cc02e8dfd003a37bc0028de7048603746a3878b0cda12ec0f08ddf09c213b46fb8df902ba37ec1fe94be80ff014c00380d5059237b200ec0031be6001406e86271a8d001606e8d47000a33a40028ddf000637cc06e8d47000e1e5c6fe801d1bf2117c6fa84070116324c07286a7057e378a00ec7971bfa00146ef80031be6037426c84070d4a1d541f24005800637cc06e8d4700ba03f46f38053000e30bc06a80d7056213a427084ed1bee37e4233845f1bfa37d46fd838101160ff41308de917f2449c3b59403183200746f892e523e640e2001c053000e000c03f8004800703746a3805d0f1603f46f382430cb6000c6fd4005820e07d40c2845d08c637d40028df8830b017407e8de704861e2c0f4400581ba351c003808b000a0fa41f794dd21b211fa002c05d01fa379c12180dd1a8e1e2c91d8dfd1bf609843118de922c21eec89388050ed60f440029402820f377c02e80fd1bce090c3c581071bfa18a423281a901923022083cddf00ba03f46f3824301ba351c0038dfb0c461f644008df51bf21a942e994711bd24584893876b183233a46f8840d087e11fa07ec10700ba03f411f82651bfa09746f482631bde03746a3878b07d2014c3358df521d637c401280450ed61dc489f878104e21fec13a820903e637b46f1833f030a377c0ac87d108ca119c6f98df9255a174c15a846b0542264a07ec10704ba37a41328dfd00ba1e2c06e8d471bf61adc0d28de501fa19ac3ea8df5236a43ac60c8df0834b017408382651bfa37ec35b80dd1a8e098c12e8de9047e1e2c02981ad034a50546f883fb18321dc489f827103e630ec4c641a5820e09746f48265049e37f20cfc2a519a1041e003808a81fb09040d2405d9bd601746fd40b18902020c24286971851026612a915880f3510c906823a80bb02c402e80070c3e02646fe405d820e37f406e8d47000e03f40cf8de70c7e0944472808b1bd201e412c91611bde1edc93b878500ba377c674815905721e5c604419f800e490a07ec0fd016302c46f340fd820e37f406e8d47000e0944472808b1bd201e412c91611bde1edc89392770f0a1dac07e8df308ca000a07ec0dd1a8e34ac06e8d47008a009402e8df119d20de420183e080070fd400140dd814e067c30c80fd1be603746fe8dfb00a6001c85e808b1be20994130826707da0dbc6f38de91bde2fec8b08df70f7623744028ddf03ea0f420cfc0a701fa37cc6fd819f1bce188c06e8dfd00a6001c85e808b1be2098413383ed1bd237bc5fd91611bee1eec46e88051bbe07d43b041b9806a011a0cfc0dd1bfa4b2c00891b681fb029c06e8dfd037237ac0cf8de3000e022c11f826504c2099c6f38de91bde069c07e861903b645143ea8321108e379206ecdfb01ba186430e80fd1be50696105827081fb029c73140dda38e42f45fd8df701ba) (ReplayFast.packedGroup 6 0x4adc1ea4d2d8dba1b9c31e4d2b8cf619fc53047a382f614543d14d278dde1a04a0e4d2582464a44060801707c213e268ec6ef20bd346e0b581209a3316bca624d179ac203a471c4d119262145c48a4d0b8d061a045c24ce981a2030a673c3e122ed33962f181610329168e2a8845f0b450006097800098ff31fc4834cc98cd63c8a65cc48f19590656a3181950bc532ce2be92bc99470c6c4174c85818647c263fc31b11c1316e73293f91d452f8e5d7857917c531460238414988339bc77c80df1d5d30f6a1c85c491eb23d40c1890e858b0b1419a407b8dba1b8c374807a985f1b9c36e86e30dd206ec91294690c7930ae33a856a817f02fc0914c098df22a7a559c593118d1bfe37f8ab29807520c31e4bf98d0a4e0a408c587102120ee343883a97e315cca5245db8c9e176a02ac59500a92fae2118d7084df1cb4137496382ca258a028c5f900a100060aa800097d311748b34be7880e1efa0eec0ad03b920963a78824886f1d3421b4bcf8d2e426a1b9c70706e52ede11490a691fb02b447e4ba182c246925cdc59325512e5688f90f49727164c6514b8d84fe50ca5c5c01f28d52de6383942a96b312f48a14b538a4e31ba430c69110c12d362c38c4082cf059c86e4b4b8dae1b7c35486410e5641a47f58008967702ac02e4b358dbe1b5c31d84090c7a0f243518d3324722cce335855290d30a4c4344ae58d224e8236ac6f10da92b5e34893cc94d319ec5cd4a638cf6316a52dc6872111291e07193a6942b1cac88647598e5a1d62509c70b185527165ab8a6893570a745e749698cae4a9249fc379070612da476c40108fd112601c837b08920f02471c561085923761f694c282bb057481e46d38af60e5428986d291b349bc38b48bf82fe46ba44cc7030a521c82448c69115ad221e15088718d2e4b72432c44d10ed21762ca922a90af1c04941915322f209948624853810a16e2428c74d1aad06fe0f181be908f0a3c439484585223a2a41ec74f1972318241dc57f25a90c7e378831e906f0f6c383848f09dd20962c8948e90230dd48758c40901f0c5c3428774901b16040629231094d202e395849125d2215215ac74d0569201e5fa869d17ed200e7268daa8053068c10c802928e91fee38384f48fef16c470a47ed8bea081a3f4c53d08ea14fa3ecc3ab22c91f4628d8b948f8b2ccc59d8b350a1a2e323dfc5dd05cd1ef62f692f08f770cd47ce47b784b20a240428cbc83df098c0f747b3a88630ec184826302d20cea3d7c2ed14dd1e7615386dd0e491e6e29990668f2f0a4c5f847938e920bc470247918a0e463227ec16f0b71061627e81848f1b2d745a48507167d1e2e84794168f131b9c14f829d0f0f434c8b2444b8e92112a3c2c3ab28e51e063c088bd061a22ea3c0c313061e238a3bbc317062a289a3b8c6f1190919d608e812302d61592337c66f0cea27123b5cacd07bd1d8e04388ec8ec3005400c8b6118aa0f0a33acd390cde0e3c4da466f935634e204ec09d00e9171e3a7911a8b430c6c57c459f806e05122adc2f721720c0a2acc29308733db496044378d22355a126cc47039e08d2096c1cf251101562c3859300aa04b4126843708362f6c2948bb6886f0154503859300aa04b4126867d116e161c2c6852909f610dc39f82f105521b743914437977e05ec0cc8b13242e10a4659424d971614a45b7412d80aa22dc2c985870b1a13ec0968b7917162dfc246859d02f64da454790870fd220ec63f417d853203620bbc59d13e504d656683e2825b22dc2c3858d09f627cc0bd89eb083616742e38ff680ab1bb445b84af0b2615bc3a084fb00aa05dc12686f716de149c598812d0e2e21f409a8b850cf605f2126c4fb213a16342c3859324d205dc0bd8b790dda13ec43d888310fa1f0463f8b6f0a4e2cc409a8b850bd219ec97e941f0382093209ac5930ade04d43ba8131266504b632b812d170905de20d867d0b1a161c2c992690dda15bc27d81771546508458c831524a2483c21b41778b0e15bc2c6859324d205ec81390591105015602a858d13e5015645b805502ee26f429389e4886f2d142938bb682ef05ec2c38d3113d501562c9805502ee19ec9998131170905de2c6859316fe12bc2b784fb02ee2e142f4865702fa4bf461e81c10622093663b8ace82fb13ec37c8a8f250e0c54a108b0282ef164c2c38b790dda15bc3a0812d026a1dfc61e87bd0d9e1be437b92f30ab62a3c5b785ed01f64c0c56741358b260c5c0988a46825b194430785ed170d015637685870ade13ec33e812d00aa04d45ea817702f6336a0bbc587062e04c452d412d8cfa04b209ac67d0ec104b62c6856f025a10dc21c839100ae2f7452e8131839e1d7a096c6ed101a1eac43e8777062a2c7ca10929280ab12bc2b7874109f604b402a86570bca183c4fd4055825a194432c867d0dda015421c880b0f561e8441e866f0cea1724a1b824d02ee05f481e40558cfa01540988cdb0eee31a40bb812b0f5e1564337859f0ec504c609a81310b92156441c85a10b3e215c33786750ec7093481e412d8cfa1bb409684390ec61b3c3888c3d110604d482c47638cfa1d8c66d812b262d1d8e09a81310b9220dc808412d8cfa1bb4406880b0f5621f4412883d0eee1c442e4812d0d9e40423b0c657072217a487194648ebf1d040e893768eaf21c43914755893e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac23c83ad0be6109c37282930e120ba406393b30ada2d7c06b808902c203348f880dd10f2207c43d86ed0f960a143be91db028237b455c8edd1339035e9d988150e1e14f416480d70116067400791e304f24a248ed8269176e051c6a189e5129e252c498818512450eb6384832f187648548d99083280e045419191f0865f0cbc1d64331853604641988304875b0cc4045434588560eb4035933a85ff42bc92182cb03ca195c8df847901161c241ed925f249618bc50a923908d62d7c36281e324ba104c6618c730dc2295426b84fb0e1e448c0e081cd16fe05d40b980f513520d1417f8ac5189d0bfe3e58b5f0dda4d6c3bc81830da21f7c17f8ae2868b0d146ae4b7f8f961bb45bf9267958a25ba5bfccdb16fe2e9c52d8bdca4bf1ba416c84f8a4bb0f6c27880d32475490e8df92430cad330e14d872d07b649c4661924303c6006c85782cb18760c8c841524387b618fc99686a72485494601d8c76a49707941ed92b124871b94639cc73247711e404552398cae48c623a91bea4534ecc90a44cd899a27928e3c293059a0aa20f4c9e5238e463443d89d9139620540f4522580120b2c13952238b7205ac2b5521b8b2a481637284b2a2d70c543c046578cae26f271fce3f253a3124642800f00ce351a71fc3310d6a0a8232bc65713f537b63e586ed10f621f46f689bf1572526c9f789269bdb38fc8b58deca3eb1b9431884f8965719ec33e8b2a8ff718dc31787fb01a60b6450a85b6a3b71d0439f86caa3a316bc2d89186a393148c59f47d18a1e1f428e3cbab101a253a8e2c50f0a422efa2fdc30d0ae617ec8de51bf93f646e63298a04977714842878bba9bfb03446fe44d18e12121c37286e9265a0ba41e480c709a146d62c08573127946ce14d830527660ba28d7c1e32659377e0888ddea30b1cac24889ab22de0ec41d4839f26d6006a8c0c59525a545b638486ad0c7945ae18a8ed8893312649855169871a07047595167839a006a8b0c38d1973149465c51598e561614614514d862e4b8a8a5c5ab1ae1452618792e2a28b13ec8a1d0ab241544fe0368597028544ee85584b295971d448114ab58e9e47d241ec191107a20922d0cacb14f22b2c2d08ab495972b2c18d8a86837706ec1025139853605ac1825137a89237ca870d0e100a144ce29085a8a257224415051298afa378a893c03b1ff944862c3917ea233123c985511382f2314a888c0c3253e006a886c4b71d6a12542499107839a071c00d5101a892334287ac59518fa12cc24a8ff6a1e315444044ff79fee0512871c4b71c12123c2a050e189f6165474f8e09241600ec883434b8636060c1a58844a0ff15c483f50dda1664cf286cd3b32881435e6069440a16705a49a650ab8dd233ea853c11f0c4231da844c0870901421e04f807480a34794028423b80d608ea618c6f70a0230c2484c395121141ce0e0917aa0e30b34a18506b8f2a1b3c9ad503d8d1e426a424c2930ed51b4e2bf83950da61b34367884923a120ee41d925c9c6b146c81e4bf18df24d6a3f1c0fb17e21f8c71a50678d2e01b411d505f8df2378a820c861223208e24dbc649136d40f641d9284a06f13ec63e503580ee00dc63b502f8c4e26e2808d0ab0b913fde9e981469feb01b471382790502165c660926302893f86054925e947b078c51e4fd9a6a2035a7dcc2f1055d3eae0708e6a841b17ac1064fa78e4a3e9636e82a89ee3073c34a90989edb1a4c2054f399f4e3d543148fb29e6b1d3c8c04eb59c8a0ab2759c2ad0dd245ba74fc2ad0dd212ca74ec74d20c93a661aa87429d2f1a3c6254e5b9cb60ab21eac51b018a0f5218fc48b063d3a2e2cc87429cc7140c8ae4e5b8dd2482a63dc58718f539363a590649c93420429986db24152fe634e8bf89c8b1ba425b4e379ada038c6ac4e2780da388e34b823c9c271a5480e45e790321a0432385e68da71a1c36947678a021d9c2c08e128bcf179c7244e1da01e45ba70ac67b21ad1ae633c86b89c2714048ae4c33892240124ddc9bb13f2192c4ff4c058dce1b7437186e90c8230cc7694a0980763012469ca09062e234a706c0c126e9327e1d785350e421cf439f8c9e9c13165425c4c578db21b6c29a8c56894f160406284a69c0338347048133025238025aac5850b1a12823e4ce130f922d544fb4e1394062d3c4dd4e05827e0a840924dfd8e1613d48bb86e10dd229525d4c6ef0de22ea26fdc6f7181137e638782c89bef14c46fac58d097137ce7fe84b694ab29549a344bd897a3aca6f8c72b0dd6127e24f849d003537be28989d4870f0e1c7b647d787b21f5c00d4c858dca32126f6c7810ef937ae501896d04da269a6f4cf2f1e4218a4778425584aa0022610c457184105560aa8153029a056476b41559bd2052c0aa8e9e9bd33a6474b4de78b9a11f26f2ce451b5501160228b8b0042000a6f1c6ed2435378608d8ddf893e030a6e8d0531629306604b8ff5183136be042848498ff31fc4794d978b3a2cfa0adcfe11ef619ac7ec415182a2056c7514d738cde3e926b8c49709e500160028fb09ac33ee47d58f589abf0cd499f8c989aa74b949ef4a6d811202140b6816114da442a699cd33027d351e09f81470b164eaa69ccb07215e0cd2699d14902cd34c6056848498bb25fc4c38be98a2625e2404cbe91012501209bc1370afa31721eac57f072a) (q (ReplayFast.packedGroup 6 0x6646464b63a8723c9a3fdc70f01ae508497c937b007617b43468b630ff6024c247930326be51dc436847e96c7508497c937b076a150c8d38ac10e5a51dc331886d03012b062f687969457113483247fb8e120efc633854316f20dcc1ee87fb09dd014639680509423143c28d8b8e94170c4c18a88ca936f15fc9ad49b58e5a14aa4ced1dd082925a6515830f158120de20d8f228fef1a1c9ff47818f0245ac188831714211fb600c801303a91f7e3a686c508f2498c1b447918b062d8a06bc0d70c5f18bc4fd472f891e13e2317c6491401181624b87f68bf714844f944cd8966103425b44ab92d226dc4b489b4875b1d3416d86ca85ff0f7c9b640d7a842035a172c74d211e0e5c04541e9a63a3044a4f410d831a050206bc10d0526035c32b8709237e07a426882e5091e149c2ae42e588ea16ca0f4c10d01ae195c37282e5075207a2172d4a1096a12dc29385870b6507a606b86570dca528436f810d05260ec48f981e90b660f6c29393e283d3035c3728657071a0434a5085e50b361c3c2c38c7d230a4b4c27d8c91224642740e0887b1106210c3e083ad187a27ca086d1bf0cae0bfc23c832f08d611d414980d70e1e12ac08684fd091e07a406e82e483d3035c32b91bf05fe11ac255870f08f20cbc08684fd0926123c24a84750bf6006a086c2930e12103420083b1021a157499681e31ff904361d8840d05c647c40f484cd240a01c4822810c8bf7448c0e382e599224714172455d8dd61cec25944fd881e12d2266d247249205b464244ab89222d342c384b7075248fa1d6c72f0c0a2dea17fd1bf0526035c32b870908d60eb436186c105fe133425584d18e56124437544ab8852002437584ab0e850b9617289a8899b035c32b82ff081a133217fc70901ae0a4c8df865708d60eb4408842900121a9c91d84d10dd620dc23a84fd03c60bfa27ec0d70e120a4c8df865708d60eb4408842900121a9c91d84d10dd6125441b84751ffa03741d882011c1230ec0cc8123055205cc16882fe89a30a4c38486e50c5e0ba425a80cd076247ca1d6c65701ae1c241d68407081a18ec266c6e5081f015425b43ada37e195c38480d7071211e4235847505261c3c41b84cd0c761b942f982e3240a109c0cc91db096a0aa4891840f05a202648e29439075a332477944cd8e120e240f2923b03c62cd414983d9080218c416b84b901ba442c8ed43898c7a0b6631f86e505b10ce68be8b9485ff32444f289f30a0e1e4483184d085cb4c1417242e38dca06a216cd255080212d216bcffd26bd0a1618a949a84230f64250863883d3097c3f640d781ae48e432b8709237e1c3c10882e3059214f40f486e705b20b1c16b85b902ca0a1431d86c51f0626a2142c40904a107a691c870f05c614f4164821103c6079406b859b0cae1c248df846b08f22bb404585b302d6324439594bd05fe06140f4863b067247c406e828483d318bc6f889a901ba07a219cd1db071218ea17fc3c90c72121c26642e38526195c1ed821103c6079406b92390e1246fc235847912c6022c06985b102d605c4214913900120b8c52a863b0d861b0474582ad006e04fa171c657237e11ac06b847912c60f6c0f292390c5e45dc27d8c8501ba17ec5af86ed01ba1f2c0a089a9287245ac66d89f28423035c91c821115da0a4c38484fd05d108468df865707b618fc6cf86a723a248ea0f4cf6f05c90436310912281af0a4c154865724721c3c17f853d237e11ac23c81e901ae07940458339021a53040c286c10d86078c149870905960b44108872b1be21bac009842705c605cc2b4858b03310b8e395855d0e85084621480090dd612840098210821b0a4c08682cb05510436384863b255a195c1ec8293237e2cd437581e303ca0bfc086901305c602f4250801b0ad203742fdc28523b5043638482930cae46fc59a86eb0c764ab41ec81e303ca0bfc64892390e1e0b24168909d10f6220c40a87c1021a03743eb8df102e62d7c0ba85c913522b8c5e88ba70bf62f72123c253048e3e1a1d6cdd91da20384749410d8f960a148ed83ad0ad2043448b935b0f020c5418b85a914210eb6156862109410ce614987090e5a0cbc3758305297a0304250801307b208461be8c5083d3035c1498657237e11e491c870f05fe14f416487090c7a4cb435384090cc61bac0f48a0b24721c3c17f82c90a7a0844166833919190b963e58cdf26b5084617f8c9124721c3c164909d10f2207c26889e483d30cbc8d940d78526035c15440f7a38e0b9206bd1bf24720bfc32b846b08f20eb42f984270dca0a4c387853d01ae0794318862f05960b44045818523e2037414291db0aca03da0c2c00f0422314207bc70f050a476c07b8173033206140a240f78e1e03dc8f1812281ef057c0848147224600dc8f840d7a37e48e417f865708d611e41d685f3084e0a4c38782c901ae1a9c36186c10c5a03dca448b3b253a07a409f8185a24600dc64240f781161b7c372870f0a7a4ecc07b80cd0ada47c43a1859927ce34cc02f841481af46fc17f8c9124721c3c164909d0cae11ac23c83ad0be6109c36f86e5052618fc20480d7059a1f7c044816302d21fb42b68185133a239c71f8598933b1a448ed8239046e42cc95f41859892476c85981848fbf1c3c164853d033a32320c2cded1351035e32b863f079221ec8df923905fe) (ReplayFast.packedGroup 6 0x4be41c6870f031e06f459f87671229145ea26863e86db276432b947d0cae1a341b68efb0e5a4dec97c870f031e072c14a93090a2e14e42959079023e0ca60448329136114e622685988a2f145c0de80cd06da195c9bd870f25f200ec0e582952612331c346874d044242f477d909b0b0a0efc29c8c4f06f230ec31f8b3b19190e5e2c28c2a86db145c0de874d0cae4dec97c803b0e1e063c34680cd217a072c110841f06da1b5c205874320f243442c281230e9a1d0c20594b92352350c45b436d8e9a14e43318743089a1d341df83790c7e1a9c36294b927723b2a110d20d072e079a0dec65726f64be401d870f031e1a342f680cd0e0e0884600827f27e61a9ca4590c504722de40de836d24e9088632b937b25f20334110872d0e0e00ec2f681cb14ca263e41592748443195c383874d26f6070497c803b071a1c3c0c7868d019a08844c78a6508de2adc1df9477218e2de24c7c6570e0e4dec97c803b071a1c3c0c785ed019a072c5328df112521be44c78b7d26b619fc4b74b7d86220c3c44d498f92ae227c4c7867f062e4f6a110c6ed12aa25c444e867f061e07cc9ed822112fa426c4bb4b5f83e63fe2562c44f0779299660283dd2671270e34a81cf0c2d212625a8df30faf16342a046138c16330a258c3a529390f4e1e9864d1a4110ae01b8146883f17b48a9837926450f4e33c8a64865b0e9c30942d7876a5272108cffd096103f624f856481af035c5d1857b16c9035e2bc8b7c819b033406b841f01fa084463586508423035c066841f01fa33cc2f6858d04221ce41498ccd09260f4c16b81e31991084606b85ed0e124b7c0498ac50c1e2f4499192e5076a078c268842b0c2503f66f689c30526035c066870f0e721d044248b5f199a33240f182ad0eaa3a4ca10947d0d2608440e987d701fa1fac3e8832c9d2707944edc6ad23f921262f68a3d0f2e21224e1c9d9019a035c749917903a6072c5af87d1263e1c2414985ed1be2183c1c689c30f6a220c8c689e4938746f44ed89c30afe398a749c0cd140a19644de4b5f8e120f6c5af49d393a619344ea4cc98bda1c24664863c937f26fc2c188a69d1715fc4524e3f8d2a43ea185cdef0c9a0c2a6f7cdef13e1107e20f8ded819a34626cfc0ad05112f8e5f1864d13de15e44e94d218cfe25aa68cca010c9a2812532c67f14c9339e04384828ca319443878e8e8ca3196432889fc99931c249f28feb1fb25222215c42b244928f6a0d912290931c244248b5e8c2717b41dd82d6883f035c2f680cd0e1e107c98f8cc90e721cf43a08483010e332c05580a7014245b48fe8a3d07b60f6420384010c263464149902903a6051c16b8ce69a33120c0558d212262348484b84829993107c2f6870929522d7e8fe91530f130794356441f8bda11f4349949d089a0ed485e8543234e198ca10841e825b332c24240cd819a11d4096432d93b227ac45b899727da26a2096c0cd01ae1a34196858d01262b140968788958b0eec8d14789819a11bc38780d7031e33d419693bf08f61a34049870925f24dec2f6803b217a3324045878907be4c8c8fe81e30d8a3ff416b8b950cb51e2624785251a3119763be949b26610cb619680d7039e0cb406b868d09fb4dbc308432d8e1e035c0c780cd277e1c2497c937b007613f400b83a506fa0de41bd90d1255e454c2ac91dd00122e54887912518920cb498c44fd8bda11bc44544a586720022066c0d70cba03349fd83af0dca13f2066c4a501ae19743879421063a11ac3468d9f03a6073c0e58cdf002e2b1429e878927962d7c9d982d52882033439d8fd90c16442402f800d027d2d7e3468cdf002e11e41f38047082a32340ce808902be442c35891db27211e2638780d70cba5084562853d1b3e074c0e7831d0f1206645af87eb276611e40238c8c99d74ecc6a14ac581ae1a3432e8d9f03a6072c66f801708d61e24385849b01a2030c562936b021230d420385b724e12b1606b868d0cba367c0e981cb19be03443c484a50e16005c0e79421063a11ac7b78b5f158a0c64a1c933319d6376645b8315135133ae376935b105e33aa5afc0d7094a19746cf81cf28420c742358f6f0f0250e45af4d9f9ff6035a66fd0d3188e183a5afc6ed2666336c5af431d8a360c725afd2f526b52b161748d4117492b060b88c34894b1c3c06b865d08d61e2434690e527ae1c249bd85ed071a0ecc1d091dd28fa40a40e58df116be337c1509421158214f41648663199a121c99989d9094a1e543da8ac51106401c5294cdf8e121c3c06b865d08d61e242f6868d21ca0ecc9bd81cb1be20e8481491dd27ae166466f8ac10a7a339e16481990cc6333405e8c8c95830f6c5609271242651da66fc68d21ca11e462582e5065a51da664c7090d4e079431e488b8d1a45944458610998712b4375484182d2210264ed3b9216131ce95f8238989f4eb4100465d8cba4efa61ece1b11352f462da912f0c2d2ede1da8c9d278d2e3e81485ef0f2d1fee9f98b3b05691a962f78ce68cbb1c3c06b868d0e124be49bd85ed00761fec2a093430cba024c99181e323ba198c16b465d8ff61c3c06b868d031e4be49bd865d26861504a10803b0e120efc633804d06f2198c8a98ccd058e1a9232ec7fb0e1e035ca1092f926f600ec2f68709031e0ed41d285390a0a4c8c97281e323ba37c4331865d16ff))) (q (ReplayFast.packedGroup 6 0x75c27d8df907b6091a0ebc47901161a9c76880cd066a087c546936106e6075a123c3731769075e0eb80cd1bf6427443c87db185626a41608996843f18fc92a83db048e3e1a0b7c1bd022a045c03381c71da2033419a8475043e033404481e709f637e4627870707b605bc80184ee843f033408b81c70112079c0e6870f151a4d847ce8b790fd1019e08b81bd019a1c3c10f8297180a2b5c1ec8067267107d6066870f06460a5480f81c718e607d48498c9907b24d020fac295021652ec0b181f498e7485461d810b281e022a368c70707b61b4208ac1bd08f2045262ec62f18330334387880c8ad704642b585690dd23cca2b5c1190ad530063488c73171920361798f70822b045445b89d9101a27923ddc0cd0e1e0bcc6fc853d0f751f7e3ef9214848f09ac359863f24aa51342048fcf1f7a091c60c8db69453510c0f381c7046d045608b81bd019a1c3c08a947d1ee211d450c82f2822b04543174a1994524fca08ac117037a033438783db180a33ec1ed8c050d2209fc9f982e50d4e11ac50c80dd00e24102067c2a30936033c08a80c2943330143838f33297607ec80184f902da303418247bb819a3b443dd496992d20c4c1868a1895371b9427c47d99c8e380c6cc8ed48f230d941b38187211d088611087908cbb1bd454d4117837a11d40de865d180231743ec93331ede1a341a68117019a0c743c5902a98bb4fec1d78c118dca45ba3c3c6e7052e0a643c347d9980219740de80cd0e1e165c3c287d90dbe17bc74e8a2c8cbb06f423a865c8f231e44495465d98ba06f4600824109f61972324c0cd155619245564a298d6242e40448c109417282c514890098bb0c7432e44678a72119c450465d822e06f445b89f30afa11ac32e4c5982364c2221dc11b0875197645b8e8b019a4d8c32e4c5185463782622c89d062e2552452c67d1149287618b8a1c98231d340cb90909803045c31749ed8032004c8f0498f892e329c2b28c11255a13c20c2d2ab13d9045e0de8475019a06f408b81850b2a1c3c150898f09f611ac54884b3078a42aa548ce091a7643d2546c70f019a0bca544c3b1073e4ce24c7c0cd030a045c2ca81bd25a637ec9eb88d50f960a843c589f326b615ec4e54185931e06123adc75b151a15fc548475b8af615e454446058c0a125c62c875a830b06145f4ce2113e506160c2898f88ea06f248ec6e919e10bf65f48aa6830b0c740c288d5022e0a840de80cd0e1e0bf497c937b074228b217ec7cb1da20bf437c878b26b5061646a8117054206f406683c5030a1a3497c937b05ca0e8469d818724a640a20c2c117054206143c5c96f061e265a368c6c5258e18ea0c2c8d50f9606f4376877d10f606121e2c087010a063419e878a830b033423c8c2b0df2427427d8df90e0e0f6c1e2818519910f16066847907b61c1c0c288670dca400c3208011078a314217ec6ed1802311417e830f0da2317246ac46b03791d5646a857d0b062a322fdc5810b062da208bc1bd022e11ac23a92ea844316042bf891c822f033438781170442295c3c04221837a17ec98f9333019a045c4c793d708ea37ec6fc935a822f17ec0de93d7263e4dec97c83b30742109c346847905ca03340e5874d04420ccc99c8cdf0e1e011c08b84750a7a0b242cc86631895045e3aa8117270a15b2233c31311a10576233815c9da303349a94ecb83e6256262ec0cd0e1e300433f8c5d26b517ee45b8e8b037a11ac3e58c2b0df211d42fd935a9d170c5c4b74ded852e0ab2664c8670dca330e9c09002989f13ec6fc870707b645dc3204c45819a25c2615c0cd131101f68ed807d16760daa46ac8d50af6236a4dfc9bf0b023a2a199c707066530060668954837b06f49df4bd1839e2e8e9b7947a95371bdc37c8a9a96e71a6c622465d8dda427432e887a941f31cc11b4659912e0da232bc59525b63a7c9ab84b2837b06f44de45018d2e23020dec1bd0cb10b5e2f682d6837b14040de450b81424afa0dec1bd0a16195c066874b0b1a1a349bd92f903961d0c11086d719e6107a3b3cb9506d1142e32b80cd141e1d9c285851d131e27723b3ca0f0cae06f497c83bb0d1a024c2f682d726f603345b9872d267e52ac1ef8ba30ece1a9c61b4ba387be17b49b290832772424c5d24b738cae1c3c50781bd0bda0b5c0c780cd0f02263c6fd933325d64d6a507c5230cae06f497c83bb0d1a024c2f682d726f60334507872d1df64cfca5584af0fd6331c17390bd1919283e50786f90cae06f42f682d70e1e063c99988b713e6265c4b7830f216d283e32b81bd25f20e342f682d70e1e063c06686ed151e238421e8a0e967f24f42ba891c94530c5c5144ac38aee2dca516c2f3279506f60de89bc943728b41868313143528b6516830f158506f60de865894cb1a4c84d46598cb228124d8d3e50679247e4198510911716042bf891e837b195ca3e89d90a36195c0de870f031e37640668657037a263c97c838d0e1e063c6fd909d10f620544458581116d263e9bd81cb25f200ec2f6870714ca263c19a94770dd6126c668498f8e5a4dec97c803b0bda1c1c4c7488ba0d6457433f89608ecf30ec3f58169212514e618b831512b10db62c08579129506f61b681bd16711406a3e8656837b0db40de8501167e033432b868d26f61d340e582210e1e17b45bc888b08de469a0dec65706da) (q (ReplayFast.packedGroup 6 0x3aec7528eab1d5235ec12281a303b6343a4bcc6e70dba1ab432241dba3b2076a4bbc0dd1f1d25c638383db091e149c4334349937e0d245f6493d8e1e4512496ca8f0b06238248fceb315120ab2478c72b092e4c2a445c1c12602181a40fd00519312046a4c85710aee252a3f3c06323951e2e2b8857d12791dd63748b9b0ce51d5682f8aa48ce74a7c99c45ff9d223ca40758dd689fb24c48898a4c837b001c1c683a9037a1d545bd86f919f913be1d882f79ffa528216ccdfb1bc506f637687751bc61f9c36686f70df217fc54c400785ee2f4400340d7839e13f2003c0071a3206f417b867305b2204406b82d905421e2a253c30f12dd0b6606681bd05ee035c0038c450df213bc63582d911161f4484e887b102a129c45b44ef81ae1e8406681bd05ee0f44277870f0ef2208c199853d2612207c08d90d300360f64465d1b70829207e44587d1019a31147ff887b10f2205440f88cb094f0c5c2538960919722b4454938f1155222e453831712bd1e865be8a1d113d1de61e883af25be10943a0875b839637ca34dc00d203119ce17b80cd0e1e0bcc7b8870f019a035c1798b0724cd19363a087391c1a1baa302c60511e20c5c50b4605861e0c4446542f7800e46fa0d4c945062a2c6a06bc0cd0352035c3268983019a06f406b81a905ee001c33c860518d619cc98f897912ee15fc16c862e8ce7146c4bc4605819a06a406b864d1306033444581a905ee06f498f875b28fa0bf406b86790dda1dd43bc87a112f225fc4bb8955294e4cdc0bd859b113a0a84618897112f607cc9be83db0e0e1a6c302867312f9222e17b81bd075e035c326867903520334376935512fe22744c1852102f64c7ca5389768ca7163496943898a422ee2185c5f307b20e7424e946c835306a417bc0d70ca627ea0d4c389037a06a496f874129460ebc9bf931f01ae19e418583d126aa072c7fe82f709f64bac066862e9047072c6f64389837a06a498f830b1ede035c33c830b07110cce199900126f90e26376877d10f62fc428d9027139d06a606b864d037a001c33c830b13de1be429081a926b60ebc2be935507110f4e56a8b09231e2932185c3d3037a31ac1858007037a1f4416c851b13a50c2e0de8bf106164c7c4ec857f13950c2e0038d1883532f8c185935a81af001c0de80cd00ce035c8c081a91116019c06b8595000e06f44118ee7105a23561d4910c904706f4003806701ae208c2ca92d3177627844f8935b241e15c44e383a918f6279a445c06701ae06f442cc3af26a9208e06b8067037a033438787858a6216548a18e9f241637dc3a781910a221b8448f874300c2208a160c5ab0c09035e033800701ae275416086f90a3621644f88579204e1e149ad882d00da310a42cc51b037a11a43c2c00705821be477389b7138d035e0038067037a1e1498f88591bde035c1e9947d05424d6c00381bd019a1bb436686f9035228345398b7326f90a36116828c90b303340de87850e1e0f442778cfb00ce06f44088785800e274c160851b0df20f4c3c28be326b51e1600382c10df2146c0de80cd0e1e0f4c9ad857f138e0eaca4e87850d261b7c2f7840b145920460c883d128fa4c7c42c47e981821eec81447c798c209646cf47bb80320e0c80146d1875652742c786930dbe1d0a033c6d100ce001c0de83af084a072c0e98ffd0f76033417b8527035213ec1e9935a8f7715bc25b42f7875e12d2033c6d107a6001c0de80cd0f8e0bdc49683890a364c7c033935a85ef033400387c70da20f4c17b942f13a50bde36883d3000e06f4066931f0fd21eec17b47e9800e019c06687c726b51eee199937d04ca307a1e9c007037a1eeca0883d3039e1e123ddd31f28fa4caa368c00711661eec3688007037a1bb42c692d313c2401c43d949b08d2271a368c00705821be44f8857d0a421b423efc5ab10211f0e06d943102c20d9a3ddc0cd000e1f1c45989d50a36160400386d1a6b619ec4fb462f8dda1dd443e918d18124d6a1e8c1d307a113be60283d926710e26459864d11610dce59f858315850bde287851b17210b963498bb685c715c448d40679116019a16cd37d26360cca160c0cd1309091e2878a9883eb143c54e41a98dee1be454e40239f8636dc7e78f3d1c563f2c011861d28010616a48808a80cf2d942c1892c800f06f408b8067000e165488683b1073e4a240e3840d23f5001e0de8117000e11d423c8a19000e317408b40798a4e31b2003c067022e06f403c859505c644340d483b1073e100436d86e10dd2125494480070c8101e608b81bd08f211ac0338691019a07d40c282790d8a1b4459a821f01ba01c403c838924aa145c36d84b4843f1ba436e80591a59061623c846b0d22283ca218c2f01ba01c411e81c727aa0e24383818483eb11e40fa93f3112e1a9c3ef41f5819a075e3878a56830b476c16c863f24aa18f4a2687c280cf2354033416f987652ec19d406780ce045c0de80cd08ea3dbc0b793f305ee4d8c85c831d171a4274a0c81cf110605d482c818482df045c60c862f00cf045c08a8691037a033423a847900ce09fc9f982e50d4e061c51494190632225c444888f189e30ac4cb82911c3203244f2870707b62a6c3204067837a11e423a8117022a03340fa80670da21eea033c117022a06f423a847903ea019c0e6947d041205bc04586a723ba) (ReplayFast.packedGroup 6 0x48ac2b7810720be0c5446441bd83ae13ec5279343071224d44e9867f020e15dc0de837517650a160eb85210a46143c0d486f909f6001c38786ed0e2621ec42182850fb60c4465c838d192e2c82188c91915e50a1657a8b0d111a428c57f8777293623fa0d4c1a9039e0a140eb851b12ba1be4003870f0e2621ec18882c3203e2ae44748179296630fa188c1d70e1e1bb447c89f10622526c57d83ab05e6321a188c1cf062106a614281d70a36148c59c800703ae1cc416186f9050a06a428d895d0ce21be4389887b0dda0c54a4d846916d119c6003870f125619c44744731850a21e40eb4311a03e2ae2142c1a903ae13ec14281cf1cb50a160eb8523137a1be400382850e2621ec42181a90dda0c4418a949b0e6232e4446838d192e2e12398c1d70a1e2f0c00381a90df21c3c147c67b0bd221cc80d828f16490c4637c8007050a1c4c43d884303ae0b0c0d4850f12ba13ec1888731197222341c692b9192e2bf2398c0070e1e24dc47586718cf619c2188c6f9000e1c4c43d884303522574477873103ae143c4ae86f9000e24dc2f488d120350a160eb8523050a25ac57c428583ae148c4de80070df225740eb850f03520a14389887b10861bb4188949b114232e4446838d192e2c02450c1a903ae143c37c8007161e19ec439829111410c4600382850e2621ec421873106222284477ccb9071a325c4e348a1800e1c3c55d8671161d0a1647d88a1120106a60eb831d03ae1484291850f12ba1be427d80070dda23dc161871310f606a40e78c6312d62ca4142890e83532d2437c81a911de223495d905f0ade2dec97f922a91df1c4c43d86ed126a526c1248b6a83531c3c3988315035219c447748f783ae1484291850f12ba1be40038b0d15ea25ac47b8b1a92d7073c1d7824c91ef223447b8aff0cfa378c4b589e092bb1c3c970895c93371f440eb495d92ba001c0eb82c30a361c3c27d87db15aa2eac00386f90cf625ae2f4901b03821c3c80f46718bd219c480d495d8e1e075c27d87db10f3146c58447db8b2a44ea161c6f90e2621e43ed830d05220c6c16180e7187d241e58694a315e922868b08cfc90e71c4c43d86ed0bd233f4439838d12b90b76395858505b91d6e3ba82a88a7328845c843d38b260ed463183cf83a61d6a0ebc98912d60f3c0eb8b9b000e1be438888850f9e22dc0bc8c5312dd075e1e7867912d6075c00386f90e2221ec3f0870f05e62e6c29c8ba9160e241c76c83d28a731be4388887b10fa1bb44d088a112b214e4407899b0aee1a4c1da899f0e5646a41ba446182f6289a1e7c96b079e1c3c17989a5160e001c23049e78bda52aa4d2c3cf134927560bc890292d70f3c5cd8287135225ac003870f05e63e14136896e932703244b0496b9352288c1e780070df21c4443d87e117361c3c4ea896b1a42463c67689930ae6407c14a8a1f13cd2e6e5cd81d6976b16d48914b9b8e1e4b825afc6dd0a86247259fccc11c4e3f848334a2383ae1c3c1798a219c3a0e9c514499b9142526c4cd4461916611844c94a1f82261faa4aec48720ad23460e0870f224520362da82ae8953013c85d9278879f001c38781d7101a4b842548b5f11a21be4388887b0dda0c54a4d874b08c20f3c4ae867f20be15bc2bb8d1f20c925764ae89b512ad234600386f90e2221ec3f0874b11a20c4c33f918f20be15bc50f88f291a31c3c97088d0943f1cb483244a9800e1be4388887b102a1c3c0eb880d25c22e6c4d08907167e12a433f870f05e62ea400386f927ea2c22254ca1f1446160406284a9071e11bc5104b3f800e1c3c17981d7101a4b844d0868d167d2ea6583878093431be4388887b0dda22844d0894712b12e6e23a8b5f8e1e0bcc4068007033250e4781498b874e4ce2406c70f05e6075c346880d069a2e6c9d780071eea262c346834d132e2d7c4b7498b9d96262a5cdc68d0e1e0bcc84c4b7d821e42cc6af4b73a18e510c61d4b3f8b1a32c459f8b731a19075e5be80070e1e075c179833515d23e825c8c2af1412387211bc07b046d2df637c870f05e6001c388887b1086001c8bd81c1055d2dce208827296cb15f49434b3f99621b8425b4b358dba24722fdc93107a626d42fd4afda0be1f7c1b94af18ec60aca461c3150626230a56dcecf01b650fc0b085fe95af03ac79449ef94a2463c56d49478cfe524a48cd2cd144a23ec58789ef29264534a4d8b0d0aee2bf42988c9b16150b8e17189189207240c0c18946849b436c12682350dce037250cca1902f24a8458d47618dc21d82339c6e90ce51a962f686a493771cb489546ff8db247d21a5c30d06951b4e28986d2895712ac4dd46f78dee1bfa561c50720fd2afe2588c5483a307449aa4a9d8b1631d254dc5951d3d2a662c48bea92c702ac4b144b18bde12c2546c6ed175129ce2498b9a94c71ba4a5a4a5b8e5a49d2230c30d08c121a633c92808ec31b944344215854608520acc0110ec101260ac804894af15fc5314a2d8afe296a106c6fb041928a69e582ae943b512c06d4a199202060c4a24a17a7d60362506c311117127c628d852315e1274e4e9850f13dd1dde3bb88fe93df289418b88fa93c323fc1888abe93a70c4c18a850f1189273e3488cb0938f253c18a8b208e6b1cd482949b79fbe3fa41f78dda930b3f1c6dd83ef1f7d0b0660592ad058125f6003928683b7)))) (q (q (ReplayFast.packedGroup 6 0x1a3434786c10d8e0aa41de83ad0dd21b741499483137a34b44f74a25801628fc3f089c50cc608dc3a687431446410c044816327720d9422686c5138a198c1548293043e289251fc8790a7d081e00582370e9a09fc0e381cd0d221fec178853f138a198c103917e944f2c1c19e47f58e9a0bc47d34207a0862b240558a2313a6411423f815f040e4ea43fa4a23a08620c2005c237144e0bc429f89c500161d3451a470da2ae0cf411c851788a64ee2005ca2705e2271429f800b002600ec063c2ff1379002e513823704fe0a0c005922d05e214fc4e28663054a5084473851707ca1c34511936d191a031c6758adb143f045c48945178d8a18fc50f851707be1b648b289ec946b0da48388c8c845308a41844a279362136a512c9ef1379288e2268ab6943f1b143b5863e941711bc36391a90e5610a48be49ff889a0ef24f0c441084d235e6eb88d71d210d8e4f083628d771aec1e149f1a41a431c1b24237810208da4f7c3e526d9235e0708ada8cd719ac7f948239d9e27c46eb423790461c3c29f8007138a27bc6eb823711ae3b3c4f8c0e11d2108de175823693df208c38789c50a7e08dc1758daf251a278a11bc8230e1e271429f80071f6108d611a8695046e30a22f8c74f289e512c1b48457a192120211bd3e90072115c61085f1156e021c11b49e381b632324e9c08713a527866d790c90909274e0448196938f0964a25833c927b093c23e48ffa3524c8434c415b927a056c1f788fe936342bc50b49a58d5a18fa4d0cacd0035267ea0a837b03960f0a4cdc5dd06d5263e13389b08f6f2d146cb8b4886af0d5c3db495d927a25ac1f6895c92d736846e3866b1b8125766e48dcf0cd6368a4a2c03b055d24f66e98da70cd6377249dcfd5230524de28689e292571d3ca28491b9046211c50349198dca1b6c661490f980a0ab2483c9e3130e241c0648ec6920f278c1e589fe920324fc1ef48ff9fda3f8c3358f7c91f716d48978eb483af0e8c0eb48f98a3e14345de48f7876a11f2477c693118123ae2da912f11d30ab437484b491b74db423e885d889e2302423c85d108d22868ff8b5a90bb14cc3f0484785e21d24423432b8d3a2f1207bc2f128360a4c382832b218603da411cab110ba21e429f8823167a244c59b80c511420bac46b8a8501923902450cb371226031429f8e709047217443c853f10460bac5d888d71796261c06488a091af1d3c06d9431287e0224042818b06d2198c05882889143390443ec0c512a5208e43e88790a7e22844118f71160e08149a78f7291a303244f148c39392106c4f448a1969e3ec2442c64f13fd21f6501887985e2203a439c581018a0e4c95b910290bb21741788a0690bb21743e2853b251a3bfc5f2817b12a5217629d9050908f34c4946836a901f3e9485f47e185e241423dbc36b0f6e0d9a3efcf250cd63cba0e4c1c918c51f6e2bd85750b0624ea0e4c3b50b261a4c96d933b006e37cc0e4806e8f9f24c42bb8b9e8eef143c52947558a1e2f0a398d1b5173215dc49546738aee15d448d414f98fa053c63d4671952616044704653839e1a5c15686530dce451a329c1cf055a4a2437390fc8bf71bb4388887b0bd2211c70a44fd891e1f721b9c5850b56263c2c28b41181616ac08d92ad0bc60e642784349a79e2df400d4311a5b63ad41dd928885872f342bb8944851f071c944424d876a31ea098c131039e093463c92db07764ce2142c3a52671093e2589029157d07d66fb84ef038e396a0ebc673055106f61da9354835306a40eb851b1526093c0eb85210a46143c0d484fb000e06f414281f5051e1634a518a86851f31bc54141f58a42148c28784fb11ae2a0454b8315075e0dd46568a950dca15dc9fd81f50cf20b62142ca7b14f229f4123c58d294506f612781d70a42148c28781a909f6001c53f8247037a194c54341bd954a236c0de83150ade34741c68c6c848f148c28784fb11ae2a0412385830aee2a2c64d8a94848f0c54123867b05b1093e0eb851b049e06a454941bd952e4b4c54141a9837a06a40eb851b051e0a1418e8a4d0cfe001c46186f91bc61c4c44287cf10f61f842fd84fd175d0a3e0eb851b0a4606f459c8007050a075c0d481bd0a361be429082c3051e0c44526867f0626378c2348ad5052a0d22188c1bd13350a3e1508ad2850b075c28d81bd1611093e0eb84fb0e1e1f6a0dec1d70352143c2918521037a0a1400382c3127a1be4003871310f613ec376828f049e28fc1888a35158e2ca418982a12936243a188c3af294621742b7905f062a0c4c464428f89f6001c527934315b20c4c33f83af0542378c1ba89350aee2eca142c1bd03ae1484291850f03521be427d8007050a163414794a315f10a3e37c870f0dda289457983af195a0dd43728b0b22ca2c44389887d0fb623ec2bb880e850b001c51389070cfe15bc2ca87771bc506f60eb852303521be427d80070e1e1bb4389887b10861f6c0de828519720e3464b89bd141622343e587df06e61df2142c1bd0e1e075c27d87db0df2001c1428713110a1f3c43d85230a1e06a44e98311051e26f2188c7e10dda29444f7893702f2526c6298b6d136a2f02147c70f037a1be4003828e837b1c3c0eb84fb0fb61be400382850e2621ec29085230a1e06a40de89bd000e22343e5831114162dec3aa43118df21c4c43d8cfd071a) (q (ReplayFast.packedGroup 6 0x2c32e84b30dc2124c55990650781197639d800b025a0bac178858d0b261d043c693b901b61972388c37505fe04b417882eb00161c442c682ad18ee0c4414b8775146a0814868858d0dc651344738c0509561fea388c00b025a0bc42a090210e2212ca3f8c51713a6079a388c00b025a0bfc178878d0a82198c3a68ab305d6436c06c87410f1a150433193b90cbb288c646437585fe1d3409682f105d6002c38883750b1a240425b84b912321b8424a84fb1566419406c89bd0956241c32e87f086eb04b438882ff05e20bac00585410f3e12d4372916507be24641ba4711825a0bc40058711108d19663a6847b0bba239c32c484780163ad4005812d05fe4b44178858d0b0e1504423936d0f3e0f7a439d1db0c3709ec9dc861a908f16cc2a087b705b63f6c7a28d3f1ba92036370849300761f7655983c08f5b0404004911f219a4afa388c4fb1cb61e32379c8d113110bfe4de812d05d61f7400a80d905e221cc0e587c908660bfc42d86f3089e102c3c6928d272d1bce00587dd10e6072c17f885b0b2604b417887c9086613ec256884720ba19dc48d86f311890bfe09682f10fba0064005871109720bfc2c6878c8e23002c439812d05d60bc43ee81cb0a82163448087c90bba12dc48c84fb002a0364483865d0e2220343d648739bda1f72424ce311f223d1c767821913251fc6388887b10861fc241ac0c913c91f764de800b025a1f7417888730f9210cc424803b1ffa235c90584b30f1a1cfc2c9883511b5235e0058849025a1f7401d8ffd095e0bc443987c90866211c33b82a503aa1a5c4bb86f309f6246c462c71110f6210c44589fa9093002c3ee90db20422314424801b24160edc23e4849918a002c3ee902107462122462c12d05d6436c06c87dd05e221cc3e4838d09f60ab445d8213117122ee6118c049173241c3d6865d0e211eb644087ad10f6210c64b89f513ee08344ef487390e6001c48d48738fba002c1d383bb251218347fe83b50866211c424d20b08f9211e09682f1001615042578c288ff7014c4b747dd8fba40843fd84b500151fee09682f10fba002c2a0858d1d691fc64fd87f113951f7609682f100161f7400780130ff612d4a3384b916aa11f23fdc12d05e2002c3ee81d305d6003c06c85410b1a24043e489bd0bba1fec406c80d106335a49fb8d7e901b0fbc7638e8701be3c823fdcec31b8a038474147dd9ffa2122096c80d02590b7e9d982de825b04b41574437874e40a2108c74f1416266a096c00b025a00ec4188211141204b6005812d0b1a23e2096c12d055d0b96173836a825b04b4005874d101e15043c6866315660844172803b10621afa172c00b101e1504439412d8fba002c21b812d0ff60b9423e47fb8f1a0012096c12d0ff51e3645c878c90630e9c9b047fb8fba21cc005421184220aba3eec541086f211c0054211842209de3fd91628423002c13b8211039e1e6c2558433195e08bc4de8437000a1d3c4cd44378a4624da13bc27722c620c415a43758fc212ac1ba42778016073c10881cd04ee1f84255837508fa0e8c9b0437586ea0b6c45c89ee85b71e343db85b31fe109de40785408423002c108866d04ee0b6c21b92ce85b707340e39361002e0dec7fe8cad0a661d3c44a81cf0f9210cc6578559045e0b6c4f893c104ce269213bc2110fba09fc13b47dd8016071c0e6936106f63ff43ee88d70e8244323eec3750fba10a213bc277038e19b4a1082a9243a25e2108c1c7001622ec108869122c60ad4418858d0b8e064c8ab846f141d20c60b18830842322ec0e681c7039e002c10888c50e721cf434b82db06d651241e08ffd0ab20de44f88b3b0c7d2316005812d225a32ba096d44d025a2312108c00b04221d0447cd00f096d084645d800b04221d3c657836b0dc217746564211917607340e3821091af15043a4809d06ca274c0b182b304722c1c8ab421180164a3423e809d0b26150410848bb839e002c13f822f219e1f242198caf11760774a2688c59da60aa245dc00b245a211423e48b9a68623e2439d00f096921162c9845a8ed31da430f86231f591da67a8861d1eb508de06c8c8c840f41c491441db8f92235a04ec2f10e920daa005c2370016027485d88611bda506c3a6880d009e0bc41568c77010a0a0c051853f138a303c10283691a86386c18c88cf1172231445d81170df21c443b48844813b002c63b89b100163ee429f89c50cc608dc3a6809d0d1a289430b409d80163ee44de853f138a198c11b874d013a0ef4347915a813b26c44af8353046e1d34005941b1bda3ee451a809d10e6081429f89c50cc627b49b686c107ca1d0c5118619040e058470d81db1327264c4aa4873846e002ca0d8ded1f7226c451a809d06b627fc3469098813b08144e2853f243a079c4e9846f013a21ca51acb8d28d24fca4d8c00b18ee08dc0058fb90a7e27144d8874d283637b428b8ae5147e28d44ffc00b1f7227fc11b4a3f80163fec11b49ff938a14fc4de86630d8a239c4ff89eda6da0f9469689ec936326c4128495f80160aba439ce1b12dd145e90e8cd706d10eb64b3889b10e6257a103ca232086145a005c5b50016081c51f87e1138a08dc3a68663075a293415289ed149f4db44de49ed87be0f9497c89ec949b00ec35d868d144b41945119043089a4ee21d6ca3f0fc227143318237144a) (ReplayFast.packedGroup 6 0x75c0c9848083af1d3c1b490ed284a16bc22b40f7804a11bc07b8ded004a0bc4175800503ae13ec63b85dd146a08141de874f067e145c0f78b790cde12ac11841ef946a08141de874f067e0da418c866f0f4208c408b88b5130e26544eb84270fc6302c4f441d781ee37b401282f105d600141568c770532075c1cc85d32849075e4de874f067e0da487694250b5e0cf412f8a3519ea075a0deca330379075e1de866f03de075c118cdc51e863e340e18f7a83df370c7c58f4103863de20ebc3fd022e353c4b641bd8a32292a07bc02519e60012012c02503de009417882ad0eea150c8d380f70e9a0d7c088c7c90bfd03de1788025055a1dd42a191a701ee1f247488dd7251a2b5a07bc2f1004a0ab43ba854305d60a64002868f213603dc1b489d30732306ca1240f78a860442052c0170785009607b87bf05e203dc2a1812d014a0092096c75f0621009615686e301ee0bc42a1812d095e1d0c33b8c7706d213ec14b81bd095611f48bf90d1210a1e8401241bd825a11f400282f101ee150c17582ad052e1fc425786e30e861b9c3608b14825b0bc407b8543055a1ba425b82eb18ee0da423e91db2772488207bc2ad052e0a6463b82f105d600140de91a7122e04b407b89d3073250942cd8165056638fc0ff8e1b12aa25940eb896c81ef001417582f1055a0a640de91a7046231dc14b812d0dba247437383690e7a18549ae8039047a323406a8c0d011207fc07b423186a6076e8768c8c83af1be483e412da34e04b405282e706d104b61de8353025906f61758005055a1b7414c86e918fa12cc39f811106d20e64a1281651869044636e86e921da2b04a1240f79a8630f2063c70716f247c432d40a58e9a11f2031cf191b8a0394761402580a6226c4b28b6512d9002ea0d906106790016002800b0b6a013402790bb18ee003c0c680a5004a351c1b44005801603dc002806305b60bc4063853b1f72318479a8259022208b49a541118016001403182db05e2031c29d8f350b2e318412c8191028605a499040c783ae3872031c0050016018c2a081910b223cd4630853f1c3a42bc0a38141128a49ac5ec81d70461018e002800b0a7e018c0de800b000a018c2a0851101ee1f24219845517b1018e00580050a7e1504288806326aa04c441940638016001429f85950a8206440a085110e9e0bac07b87c90866018c01c87d3018e218c35f40c78a7e165449f838d0f92303427d82ad137a22ec45c40638b2a3acc8869478800b1f8403180c703b600141d28a28800b002c03180c703b6075c41e878d0cc6044401d80f70786005c1be82bf0ab2001215fc1db142e0afa0edc0c700c6002c2828111054a0bac00580c70b2e03dc3c6866303b646b4127835f20164e2c4f141db8f1a076a2d6c59719820d7c8244111818e07bc088450583220dee8e58cc1106507be34993448223002c54d89c5283603dc0ed40c780c6002c07b83750cae271433180c70c1a0442063c00b00c60dd45d1941b01ee07bc0c885911066512c063437585fe0ef442d8a9b224e12ca088cbd908f9018ea108063001603dc088883d043b28a400b893c8223018c0058e09138a198c1ba8425039e074c0e582a505b6165c7b6949d049e1064372938b0282036c088821c86eb03dc005936d07ca0f7ca3e937f002e12c4a3c8511127908762d987b70b59031e0a18825032216ec08985f080c7002c70480c70e9e141407b873d0e7e293c23e866d08b6018c24240c7801638244e2866305b6408c10e837500160b6c70489c50cc6165c82480c686eb03dc6d782db001638244e28663204611542cb90492836036c69887c910910b6e00580f703de087e24080a10a2107be23e80f780161d3410f82db06ea0bc407b868d144242fc9c986d7203903de10f800b05b60dd41788945219e16fc29d83bd07863cd4630834f00320dec8be80f703dd16fe17f82f1055e075c15486bf0dc646821bac00b0a7e15040c88511031e00e41ba84378b2a05043a68ab3074633049cf81d525110dd62ca81910282063ca2483750d7e4794882941886eb063c28880390322216c63b8ae526e10b6e3fa82da85ff16542cb83bc85b7087c3a6800b05b6063c17f8a9b101a12ca17fc00b031e087c3a689c5077a198c46342db843e002c2ca8597031e0ef203ec74d00f9087e10f82db00160bfc17890cf1c3a14ec79a8c6104f603dc0f68a0a85ff002c29f85411d660644288910d08564dc210fd42105b61d3400587e1043e38744e286630e8620f4347827706e9087e00582db0fc2063c3a6821f1c122714331917f018d087e175800b05b61f843a68eb3138a198c3a189bd26da0ab437486dd0dce239c1f286c1043e300c55a421f8d1e0f9423f86c1010e087a16dc00b0b2a164429d800b05b61f840c742db85b609dc17f800b0b2a16443e280c78fda031a16dc7e105fe002c2ca85910f8a165c2c5873b05d60a9416d89bd26da0f7c43987bb0c650bfea0d800b0b22165c63b82fe85b712ac4f782da86eb0a8417fc3c508fd04b633793a48017002c09682f105fe23ac3eb88fa85ff04b400582ff0e9a0dd438882a50cba12bc25685bf0d1a0ed421b90651aae0404920800920e2030a2dfc00b06ea1974257812d05e2150438882ff0e9a522ca26846f0d7e4fcc13f869122fe16fc11c465d86ea1c4401d82ff0e9a))) (q (ReplayFast.packedGroup 6 0x94002806702520ef435f8cf304fe11f2094c9bd00ce044401280ad000a31b4175920d245a070417881ef0902423c13f88e70d8a16bc3f6858507c23744606812e8223301c0124067804a0bc41758005055a31dc36e8297123a019c1de8cf3015a23b2033c9bd18da02b4240827f277a115c03340ff9256239c23e40678d6619bc3d08fdd1ef2019c9a7404380ae088a012c2f1004a131c219804306a6014e00484170d4610cc4de83ed21d6175a021c0072482130c2a4812911690096029802505e2001402180ff03a6072c0e791731eda10644e98543251a32ec2268c1b02c2414ca4e40ff80860d7c1a98053004a0bc4175800502221f2407f81ad28862dcc3f889bd19e6405c3108203281a00dc2ee8457000103fe088804301fe0da62ee928c81ff0bc408887c900860d7c029802505d6001475889bd251a102c80b862101fd054601d86ba81ff0e641a9818b0976174c2218c0b023e115c07f411180860d7c1a98053004a0bc41758005097611bc3478c4b1566274c239844d0882150c8d390c51836412c93189bd01fe001c0a883fb1d82038474040ff9bae3e447e68f691fde3fc47678eeb012e117c07f404380a6009415282f1000a010c0e981cb0d2645cc12784b11eda11942a191a7093604442ff865102a23a3c1fa83e11e3a03ac74241519ace21f44eb41118e9a04541b440778aa2374a021c00500860da43a782f100ee150c2478053004a467c1d1803b071a13ec3a687c90e7a0a94175948b087e04440e382390036510c1b984e328261bac4de946902a242321b9c2f100860da43a683558f92076e41881db18b5054631f83c907fe1ea44408717140d04466d785430f9218848fc911901aa1aa441881db0fbe3bd203bc2f100860da43a687c90e9e014c0028eb1234e17fa021c053004a0bc4175800506aa431c03b852b0816405c3e489bd0c4243b408885bd097611c42e68443112e302c09188310086076c7968ef11dee3c9476f81510486168a0edc0eb01ca390a088ccf30be101de1aa805305e201dc8cf885d0a8501de012835500a60a9417880051d62469c03b849b0c421a5c08881158d9611cc1338889239e022a03bc2f100a6001475891a703b5014e002811519e6014c1a9807706e61ce436f8c8b00110dce03b811500a6064c0de8480862326f40f7d36d1faa462449d41bd8d1a410a03bc05306a601dc08a8053032612040298115031617642ee8025000a33cc0c992bf0e9e070417882eb22fe0dcc310811f137a04be22b812e80033e447758f7f1f9a3a440008e30825f0ef433785051d0238bc0978ee880ef1cac9e44053822a1d3c1b4802503de073c00282f1054a0bac86381d300ee0eb40e5846520ea12ec188865d181a12648d485cd0c1a182426f86a9137a014c00388851405014e4db815100c606f41f780531d8d06f60de8d948cbb512c84491ea8933001408a874f06d207bc01282a503a6072c0e78077075a11941758311289641d467983730852120435489bd010e47ac08f801720f20f847ea895c86231d3c34693a285670acc6a58d510fb2000c729862900ae2cb2159c90b0a36244a0f7c2f1022a1d3c1b482b3004a071c24c87c905d6001467989bd077a0704285831109f607bc2708c0d168203dc2824311804a0bc400281150e9e0da415981c7093226f43e48cf308ae17fa159c025000a04543a7836903820bc431087ed0f6243b41d682b306221a648d443118e9e0eb48d4874109f60da467984270cb2302c4de93ab03de045c18883fb077a14144618e071cfd0ca63f58329214d07be1de81ee8c5b137c32045f188ae32322dfc3f91a99141633788af114e2924455449988f6300444b91568567009408a874f06d20acc08a800505e233cc4de84578a4604ae28c89d6822b0b9c178812b0a86469c08a849908ae11f224cc4ab0bfd0456178812b0a86469c3318025054a001408a81d3039611962f68234822b0bc40958543234e198c01282a505d600141de847d0e9a11941b481c7039a4fcc348917f046a11fc353862d01421c349b692331a8617fc08a891288cb18848d385430e9a076c1b4412b85ce11f40128005054a04ac0e781d300ee0eb44f384578e9a4ec21d6c7370ecd04ae012800502560eb423e874d0d224eda1d6d11d0e821cfc9db847c8257001401282a505d61c1c09594490d7e216c01d8cd111e21eb2095c025054a0014247812b096d0c466a688b485f3469c2a18c8c85b7015463642bf9ada35540998d48856718840ed412b8e0e015415940f79aa235341f78e07000603dc0958e4a856712d42ae803b28a508d693984990035075e9dc85b680a7038402980f6837b35740eb80df1afa35e46b78d771b02352423181bc83af000c6ad8d6b1ac6359423281bda99220148cd40f79cbe0fbc730405381d6039471d83ef1c790096012805301ee48247b640f780a6009417582ad18ee1b9c81d85f10bba014c012800505d60bc41568c7719e637b414c86e30dce1b7411a903b084a43442f886e907324554956940d1682081407b8007118625b417c8d4e81ef08143fd4053804a0bc407b87c908661d3c0eb9017081600146798c771bda11544de820500a606f41d641d785e203dc3e480250e9e00140eb8525055a0a642ee83bd06d243b40f7c66f00c5075e07b802505d600141568c770532) (q (ReplayFast.packedGroup 6 0x2c0128005003a064441e8f3501521b8c153920d028645f2054c00b003a00946308f350e9e2f640a480a9202e08bc83089c681533cd40a487c6803b0094896800b004a0074054874d22fe09fc8b182b5027a41140c3825f144d02a60128b07015203fc005818d0162007207fc02506c502a600e800b01521cfc1b08cbf08f902a6819847c803b002c0128005003a02a407f818e8153009410e801d8016009400e80a90e9a0d941b5818d00ba3dac36540a9801611f42cb8485251a464200ec025055200940058d3103ba1fb499c80370e9a423c00e879080a73794757400b804a44b4a1080530e9e0094054800b06d606f40c586912085062e029874f004a002c1b581dd06ca062ca43883f000a1fb415486e90dba1b9c14a9155067a0f840a6c26726c9002e02980a90016062c847405985320352005c0a904fe014c005920d000a00943a7836705520a5465e8a6d0b5e0532005c005004a014c054827f0e9e0d9c13d82a700161ba436e8a6d0b5e01640a6c211284902a6029874f004a001483781dd0152405c0e787c919e60ef46b940a983ba014c3a78025000a02a41b2836b0326062c41f82a90dd21b743739155029a3db4240414d8e9e27c43f683e10326017458a40a9804a2c1c029874f06ae009415486e70dba1ba40ee8053000a48343a783670152062c144883f04b645540e18b150299077601282ae83873db4a274053804a09cc012800500a603fe38190be812b27644cb89f313d61e8c45b4053a842014c01282311d2e01f407f823104fe014c10f809507c212c43f64095846209fc07f821f192609ec029868f004a418415386e90dba1b9c04a945d0c2a12ac0ee8fae81ff08c413f827b0e9a070c01280050e0e423c53682a901fe1ba41b385431a1213ca118cd31004a2c1c9468362843f070c012800516be0aa20e1c053004a1d6a0a6c7ed07c1014e029847c812740a4049874125b5014ea10805281ff05c42a19424812b25149ae405380a60a0c9dc819700a64ee43a6802506ce2c1c65e406188622022029c74d05ca009600282eb004a014c03080ff032211bc04a814b06a200240a1c72b20d21cec36b86e10b9a43cc27c8c0d0285052e0c88549025e1cb455a85a5131e1d4a097c14b029a130c8748546812b1cec39586d70e6e1b842f1809508e216bc12a80090cc2336459940ff80c2014c01282f1000a03fc2a1812f22e605463e48432825f1b848b783a3253e1b7c36b82f1031e10dc1a9865a81ff428c8d3866280c3014c395802505e20bac0028429001243340308cf70902063c1de866f0bad018639584290012433423f405380a600944098053004a0bc4175800501fe46b41af837b0d26165c9aa85430282303403040ff80a600942cb8e971a620094029859705e2001410f81510a8603fc247929f0b5a188406584d3038602bc22c8447025d070e012805320460d7c1bd4151843e0bc402980250b2e3a5c3e480052146469c7c88dd70b5a054419f8f4702b231dc0e182051efd087e1788053004a165c74b87c9000a04a42a191a71bae087c22a8223a51a472a10fce9120460d7c56b40618d4a183a029c053004a0184a2781498b22239a030c0530c3611f2029c053004a0bac0028061032216443a78ab50282457c859814918ee0ab436e82c119a90186012805308fa0bc40c74053804a001402982ff06ea0ef42928060825f2d347fb406188fa1d348bf88331e6d014e012805305e2001409485430b2206448d4812f0d320184058412f85e2009402980050252150c2c891a9156a0644175833f0cb2479436090ef21ce05a419e8263029204bc2558d2d05590526a3c8510825f19bc1184129891e45ba033c8f12755014e002802500a606442c8874f156a178c2d5821f02e22f640c88c2d23ca43bc19393ab001e4dc42884053804a11f43a68053264e11fa029c47d0e9a0094175835308fe02840a3813f0e820f1491982a0804b00941a8805300cd031e2eb83ed0865025683485a710cd019e0128067018e025207fc5430eea0ab2063c44f10c90256033802506ba0bc4002809509623db44778a65293a150c2f686a507c2511494b4095804a025413e80fe812b031c033802506ba0d6c17882eb015a04a40a4812f0f920a2404480950c4203540ed409585e21f24012835b000a025427081da825f11bc5598542818f00140638c6d0c420094175922d00ce0d441ad82f1015a04a40978c0d12a2035490a949f01120a2423791a71252350c97787a112fa22d2097c025000a0d6c17889bd18da17c2063c067004a0d441ae835b05e20bac0028c6d055a31dc6f686e9053226f428b93bd015a04a40a4803d025e031c06a84ab18260224144846f234e045a0a4c45508a621da097c2990dd231b401e80c70956115c9cb41298886110443b41179fde19ac7bf4111959a0f8202cc25700b103fe13f80b080cf0094033944f11ce1b142ea8872812b298c15640678252019c012835106b60bc417580050976522c07f8741268a0a9490681d30396073c3058465289e40e436281110b7a33cc2e594af09e2423c6818c0d0292025408b82b31471045e2ff8d43143d025622b8d4319c23f9404a8117116902567758f7f1e523f347f7824b012a168a094c00500ce109415281cb03a61194012835d0222513c83291650b9617bc1f0929680cf) (ReplayFast.packedGroup 6 0x7040c2867b06da1ccc2f4867b0e2621ec37784650d3a23cc4988373128506160c28a990d2e37b491e806b25111a962c988d48d3b5074570871515a919ae23480048cb30ccc32c85e90cf6088467e901b071a070433586738b263ad2335c67b0bd2406c0e0836d18ee1e8232cc6f913110db66f1836d126244a45d345a7800a11ac110448b806e0ab2232ca931546146c2454333800a11a411042f780d608f20c2c295000a11b444b94bd030908862fc89cb000e0bdc32b81c1044217a4199422184422a9a199c6870a42180217bc9cb03520bdc2d391be85ef0bdc37c8657038217a48e64329802e047a17bc5a7000a1a1c32b81c1125a06f419481c7039a0bdc19943298d3211948ac82950651195e387807b22450b8e3ed82e2851f0044147462f85262cd21aec35d000906fe2fa81be8b5715c433945a998ae327a21bc9b521c10c565399110826f0c5409b4345a14e0482129c01306890576129815c86bb1d3c36842218bd24bea03dc007000a01ec48f85a9283616b44fd89d90a36195c4e5407b8b520014a0d85ad0dda4bac03d862f086e1c4c43d8c7704422e244918acf1a165072110cc770b5a16a403d862f2836001421b871311061f0411092eb0d0e1bb4a0d8005086e1c4c43d865911061f0415686e906ba2a2427d852718f616ac9088f0115862ffa32cc94b283a2b8a110d2eb129e411c5ee407b8b5201ec110462f8c5e16a4975941b18ee272c34383331c6a1be45d3893122662b52317d41b0b524bac2d68aab129e2f7437c871311061f0482345a9800a16b4918866b000a18bc2d44437a6c610dc6fd45a98cb2169ca0d85ad18ee27644df869d151e2e244918acf0df2342c28d85a88d3b26fc343839516ea2362335c1910b22506c288814100be30340ed435d86ba0ab2330c017251101ee03d8661055901ee43080a1171a01c463b82ad002201ec4e98ae48cc331dc430874d0d221b8c14b902d15c906f60de8de2873315fc1ca929510750886a0d80070e1e08841cc465d8e9a26ea1ccc3990cb227644f986d3139519662d689fa8caf1b4c41d86f9154d0e66002862f0b5a27644fd89cb1312146c1cc4651872a34da110c005123e0882317c5311cb5088663b822081fb409407e461b8a1e4722302c1e305d10b7e38582de853b16540078ff6837f0a740df45fb95ba16841e58b228be31c2c37584f5059a00222d6c425238606a400283b307424a222c1c74b24c10f566a093868667238454983d50a361b3441d422184421e843e588b7139626242c186f9000e378a110c2210b5a06a40028ded066626fc3d089d92666146c81545ad844206a45a9800485b316142b34221940e0b642d687cb04421f446fd89d91396001c41d42219bf618141108a1126b516b615682d9224600143748a891d6a12d42b784fb0f961e8431742d9855a06a400287870b5a26fc99587a1000e0b622d6c6e705320a5c00290d30c2a1d0472245ab9bf6378c9ad91b90ea9169e23a80048b470ab424c880a84f707147fb803704f515de41581d08ae722d44e4805712d9145e18a8cb28a0b2e0c20d8bd289c74c241b39004873f0a5418494bb214d074682e8ade838b167c9ba4125a21a0ec41cf828f003504362ca81c503a23fdc2698085024a0432269c0731a76134a146c0370519134e01b8eb283a3188486d41c5800a07442ca86570a4e071224cc1d11442195c9aa82a50c250dce14883728917122c2fd44718d3a106c434446591a60c3c506445788ae25042ba892088af160c2bb8b76849b0934492848d124d110e3738c84888307fc6808dec849b122c2448932839309340e442c38f160b0a0e2c1cb03a637cc7fe83af03890eb67fb83ad272110de86d897086c71a141b144319d9a2d7220cd13508b5000e7038e570005102e06f8f2887ff0f940f742bf991a38cc6ac8a47057d0fce2c685dd09710f666a883f51a990f166ae8e591b0e038474d4305905646c216fc2df06090dee0c1837a837b1b340de43578f9e16041ab43ad807209ea1ccc6f910750dee0bc88c886e71bb428d848b0edd0dae0c19010843f192c0ed4211842228bc108821e86cf022410094ba86cb2cbc20d8b4282db303464c816d06090d8e189886a86bf30dc0b7435d951212d21adcbbb19fe0e221abc5731285008e0118fcc86a748fc5a6433f9066410c60a433d9cea36cc0758f06864f46a42e684430ac90c6e2598c650db64c32172cdbb1e2203ac73d42c181d639da15ac7b704fd0a261448984856711ec0c042a7921624244884289851236cc1fa8fba85130fec1f68db4850b13ec53b878c84ff39e478780eb1b71062e142827f03150a167dd8db307e63ef2141c3bb131509fe1fc83eb1b6907ce57381f314c109f61dc828484f73fdc03980850249097e1ca8dac84b73f4c7e483f51b79095e50d869d12d1095630f861d1eb9092e2d088a11f9d08c65718b1f06362a9a117cbad175d02c60588bde843f0c54467421d8e7e1c920eec19903b9084618b8313120907763778a191955070e2be8b70837b1bbc9534193a772047c64c418b9b6e0fbc7e14187a49a2f520a4c5b90acd050e1ec882b133903fe07f86850d061a0452040ff81fe297c3458b8081ff1a1c3448a4281632f5c2ce8bc481532f945ed859d17950096287852116d50076371800b8b6a0ab2002c0812842))))) (q (q (q (ReplayFast.packedGroup 6 0xa6406c88e9000a0c72105c7470e42026e36e82ac80df0cd42d08fcd1f7a3cf469f8db680470014179806f00461a3404d9427069e205c5e883c70b2a41e441993b92972381204dc00505e6008c037809b0e3a082c29d821303a60a942958ab6842714ec3468213225e0e34002861118ee11bc37285e5291643ac2ee85d520f2036433a8257137e0a440ed4257866a1684117cd451145082e29984af05060e9c1dd83b5095a184c3758c77188e109c9dc80db0b722ff4061409b800a0bcc011809b00dd07ae0cc81eb2872323428682bf0a3e24d20f5c1990621026e34683c70e8a32240e781cb0e421b7436d912f000a43ac22681eb20f2026c2c08599277204742dc856c81370d9c984835f01364eb20f5c1cf0d1a0014658809318fa1a4a011c06f042644bc00282f30046128c27d871f0e3a2f448d6849916c241e40f580d9033e1aa463b8335040a082c117825b16462b741e589891eca0ae4764422f845e095c502832b09120c844e544a38046001417984a31c26194c23e44a3804601bc00282f30392183480e8833044611f20e4cda5055a184436e932880472f440378023000a0bcc38f871d09f6072429d84a303a60a943148ab6894700143548213225e0e3463b8159066a081410584a304b631fc59194b315ba031474444a3845e128c50284890655082e19a82870d5222842d0895b1e7e3ddc1058f888623228ca1c82be804701bc0118c79039e1a546f68295291648f2011c06f225e00141798311004618342f4844d190606646d780db063917a6897800520f211f42c0c0d920860c72125c3350d52092a011c00505e601bc18882870d52084c8978c77066a522c8758159040a2ac470d8a310045128e1178781265e28143ca85810cd10c461da81559c9211f2037c00505e6270c037935502aa1c7c38e853b084a46b480e859103a6072c152868d0c1219346f8827b21120d7a0aac00505e619c40aa83e50b6a0c420aac00500de4d5463b8da5055a0cd430a82990e82036425484a307ca062c59194b315ba0f2c28c8dcb1d0a0384762406f9386001417986590e3e1c742f4842503a60a940aa868d078e459437285ef188e01bc8d489e10a76211463d8693a772036c0618121275a0d7a0aac135084a072c0e989c3000a055403781c90a7646a431485dd0c12512c3ab8df10d26401419a867381ee09fe63f8288839314cc0e4847c82ab1aa400289c3050e04d421281cb03a6486445086730a7618a48d4944b1bce177430480db0eae37c43499005066a16840aa827f1fa63d847c48dbd10023f22349c7571be2138a339c0551be5196600282f30cb219c63a28c8122c9196621285b507fe196232ec3350cb919ae0cc831c8cb31aa400289c3084a074c0e5877b054a228432c85b502da0d7c3b1831c8cb30cd432c465d831631fc59194b315ba0f2c06285191d09128e3548335114216847e78e7d1f82128c4d646598b422ac47e746298d26405218ecc8d160a38cc48681791c6d0a461ec88a7113e22a4458889d05220c722f4c5b5225e10922e3c9b312ea26644c6834b135d16ae47a817b02f22bd214fc00f053e21fa2d3cf5108c63d5a282cc4d248e08e20f9c96704da27da07dc94d15ce2f4c28281f301f63b8a0dfc1fb037d0c862bf83208af30ebc608860e8a3b000c6a183eb1aa11446972801b14aa4904129420d940a22a410688b087331c2c1cc4507a21616ea129c29f04a50836327820c88ef518423b44ff934e275c4e48313145911de6f582870d52201c7ca44318dde1fda1adc9e506b628021ccc29f27c105269d9814886e716cc0548ff086b7192c1ad436da3f60edc25c436190ea0f0425a431d89fe0c721adc48909fe41b2106c20d0d710c7624486fb0da908363cc820c85fb10c45fa41c38fb6070a171c4910291070e17185ab0385094e24d8ce8831b0224358414b864a48ba086c1a900e7001c002807308ea01cc3a68005030a1c3c12984fb05fa165432e891f18fa03fc25990f5021a1b8443140ff8e9a1a3c1d4919880e700140c2818d00f601cc0e680ff0e9e164418e84fb107a11dc023851110c608b40a5431d831a01ec2fc8ee7232903fe0c6807b00e607340e381c1000a061417e85951ffa37cc969838d1bf633fc389887b108603fc44542fd863a094e0c6807b03821c5c43d884322f503fe3438b8880e7063403d81850bf203fc2c880730d32171a039c591032210ac3a7851100e60a341b640ff8bf206140c6807b038203fc27d831d0b2a44747048dfb071a0d6a07fc18d0bf203fc03d81c1030a1c5c43d88430c0e0e341298595223a071463d850684a7063438b887b102a27641cc89ca831b06141b9866b05fa21ec421800519820634129836120e6389a129c06d0d2e165c8198bcf24020024129804708650dce002846906e5141e07a89f313d628ec4f24465875238221b9c18505fa21ec421800506e641cc48f437385fa21ec0c282a113b227cc4b789970af245221b6d0cb264d0cce2cb814127b2470217ec7170e261be455382fd0a3a141c543888d153d06160c281a884433f1c3148f5e830b17e40c285a7237d06161108005030a1b3c37c8dfb11c222343388a9308d20bf438b887b102a42520c2c2210e2621ec4218cfd22f60e340e086730e2621ec421917b038231dc110865906661c4c43d884322f6) (q (ReplayFast.packedGroup 6 0x2e00280230dc6002c39683350012105c21a85fb0d45008e00282f30046040c3a281c302460d3c08988910b2a1afc31084b918f614cc4dd827a8227048c0e182a50206008c00282f3026a055438e81130a75055608181c3000a0bcc091834f00460ef42da83ff026a081c081800505e6048c1a78023077a0552089c34f0b2247940e286210fda044c25081d0826b040c0e1800505e6048c09a853b23ca096a09ac103038600141798123069e008c1de85b507fe048c0e181030046001417985c7069e0ef42c891e5038a30340aa412383860a9400282f302061d140118123026a1c740c981dd2242202a0eec0050a9e14cc3a293b91932207c08f905d21161d5a0c9c1350206008c29d852b05fe26f209ac12303860a9400282f302061d1401181350a9e31f40ee86bf289245fc2c6819283bb070c09a8c7d000a0bcc081854f02460a9425a8df52772207a09ac103004600141798135077a113496141358246081c0e185b5000a19ac0e185b507fe040c2958123040e008c0aa412383860a940818023000a0bcc091871d026a00ec415887f0a9e0f0209ac5b5000a04d42a78c7b0a66066410f822e826b04d42da8005066626f20c5c5d522fd048e0e185b5000a0bcc08187450046048c0c5854f18fa1afca24917f01b216341178199056a0dd20c5c3bd014a14ac1414123838616d400282f3020607742a78c7d096a1e7c6fa849507c60664091822f0a16147419a8c7f031508be2d08335045d07760e185b5000a07743e28311054f06642d083351e1a0b046db41dd838616d40028103004614ac18885a1066a055460680db010a058495f81dd1a8a24320eecfbd1c160a9a0e1c00505e6040c3a280230642070c1a78eb31122165454d90db10b631dc29981dd075908de4b2896112aa25641a5895683bb16540ee814709a600e442980fc83bb348c1a941c381020c844de800505e6040c3a2802306b608dc27d8c77077612bc8bf854f29160f94a2493b901b2047417181c3066a1e040cc81db07b231fc0ee94390f96336c45643bb98ee0014179835b03320c844de81030046153c10fc3e52772036c19a82891646087c574436da26a109a11bc00506b60664190802311d20db41ba8875092a08da1bad449046d0db619088e918ee26f4002802306ea21d424a836c86eb51241b6c0d905690d8615a8c8c86b70c8400282f30a66396a15ac335056a143456e4321800a0bcc0818321069e028c1ad87c50a764ee406d82e719190d6e011810306420014179834f077a028c4de83ff07ca13ec1de8005066601444fd4333866a0a2459194b315ba2ba41e583930c963f5a190c081064214ec0028199055a0a6406c831c864326f408180230a560bfa188c3e50cb90bfe4df89fb06b62762140c69100be013c140823c857f41dc15acd1701de038c6ba422f833216cc15a41eb96a219445984155935a25d44d7866f0192140c760410380460014179810303d6055401d824b0fda1aec0ea81b3045e0bfc15f86db06c1092e152803b038e092c38f871d20664402125c2ff06ea0db4819871b10fd0556081802303d60014179824b167e05541de424b855a0a6436e86e918ee0bfc15f871f0e860c44125853a86230bfc72483bd08b2111c0a38ff70b9e34ba15fc72110661d1c136d28d028d07ae0818023000a0bcc0f585b5137a0ffc38f826d046740742ee825b04663052136c53b08fa36bc44391a50665096e80e85dd182a1154a3c420d8b2a44320ffc82301c603bc6bf41eb800a0bcc75980a303d607fc3a38c77055a1b7414c872101b20f9415f41ff8f8a14ec4f741eb81463acc00282f303d631dc2d0833500de096c35488a10cde3f02037c7c50a7601ba051c05f009e12a463b82ad010a028c2c591ba83d7001414382ad053203644ad89b912ea26644d7862704da3ab2081c023000a0bcc08181ff00760a940f583bd0d7621fc34b871b089a32820f5c1ff054a040c01d8023000a0bcc72481eb038e3ff4106887508f907ae00282f31c9200ec31081d501b206cc0f5822f8e3e1c74256875683d744bca4581ea83ff008c4de8291020644bc00282f3045e0ef40ac80a501b207fc0ed425b8e8e405a0ffcc7703321d1c2c7904903fd029600780a483ff1d8c0ff828729161fea117c00505e6392412d420d8e3a15da081c023000a0bcc081871f041a14ec188822f0642036406d8621202e512a190c53b0b6a177414881da845f14ec00282f30e3e0c841038c0d01b2036c83885a1001e18840428161202e01c4117432b860609640b743218b6a341c81781da8623040c5fd80230206083418889bc857f0cd414482bf0bb62c8a188c2910a760ab414c80d9057f17740ed42918bb6189c4fe420d800a0bcc081871d0e3e008c2998199052216d41528c7b026a26f423e8daf118214041a2845501ee0832148c00505e6040c299825b855a092e3ba847c841725fc06489dc8207008c00282f3041616d412b83ff02061d1c0cc87c5063a081c1254103800a0bcc10585b5054a0ffc12b825b020606643e2847d179e16cc3db8b628207405c081428381b219aa081c5b5000a040c50e831c84b716d400286210fda03641f181ef063a1d8c12d86af066a16844508e7d1d7a03846de425b800a1d8c1af4257896a12e436d82138e7e1c82105c00505e6082c0cc82ad0102) (ReplayFast.packedGroup 6 0x485a114c323052a043c71282290cc10b069e48742856b07e411c42a78af2063a14ec11b049d0a6e3c98004852f10fc818847d192a0ef2141d395021a2ba213fc29502dd098e14a832a84b72e745bb838f168506de13182cb06a248740db816f0669095e37286e70185093625683c2834b4f9c0d2424b8a8a16ca119c2eb160d052e192829b05be052a117c54127f614f2063c0130e5a01344de822f0026005c00c8417204a031c351422f8012001419a421f8eba07ce9b48039160d07ae2f687012646431413283df2505077e0e785ac83bb0bb401c41c985360f548d941c38e02068e5e4874500721c8a0c9c1f31345062637486db0c09061e30d8cb916ad05ee814861082eb109c875931281cf0994a2f8635058e3012051cbfb217a028c0ba80a7008e00cc073817b031203342fe842513f1039e7de80ed1ce9028e5fd80e70146061c31791dd0559061e0c3817505e61024002417582ea061e73780ed17f63e72014c1a3005252320bacbfb05da061c02f8174831713d42788497207d05d60ba80e7181a04fa0c3cbfb030e1d1c3908ce30e0a028c07341899e7a03b4734418782ea112ca1c417b9f9a03b473d40e782f6037c0738e7682f738e40768eba82bb240c0bd89d5163901fe003810d0e1201fc08685950bf21c3ca10912302ba002c310880b038a09ec085872d05424bb4804843682bb1c3c08694212246070414981c7041a03747fe838d214213ec20884330dd617940c3407f8d1e1c3c03f872b0922214494f81a902ba4d7c211830b08de062203fc07f02bb1b942f286df0dce4a7c90d84fb23820e340ae8ff50382061e301871682bb17e442a82ac80ff1c3c03f846f08d605740c38189253e4d7c086418987460e2c1ee81de830f01fc0ae842d070e04320aec46b253e11cc025843280ff124c24786e90dc21a3c235876b085a01fc7fe91af021905560c38bc28017002c23a93af02aa002c23c90f918e505569d7940f031247e401b800b027e042c91d405181ce03a46ca400b801606bc0e081550b221d2c9d7872d20ca47e4009803b006600dc215859f198a420c61b82610ba617746fa846f153a1d2c2c8872d20ca1acc0c585f70c32064c02880070a463fcc7188dd71fe23f34047815c80a31d2c2c8872d20ca2fbc5d88b4700a1062e9b2818b03272d745ab81dc83170f840f7400b80160626346834d275d040e08183ed07f63632005d1f926d2001401b8155182a06248d293af0d3e2c1c671800a82ab0a849d74135820626f2091c4eb09ca4172089c03710c6075205fc7030e4d028e06c80db001e0214023406f991a38cc0378a4701da35b2037ce3328b2356201cc00505e6002c38080390e5a1b7c19a80090cda49f432082650996233201cc00505e6002c38080bf007212642f6806f054a048c09a86eb0e7e1d1c94787e9267901be0e181c88073001417980bf001601bc0518c770071028e38082a5014600ec12581d5040606cc09a40a3a2de095c372871f024500e61568eb31536436c14b8c0506f248d400d866d169a00e414e406f800a0bcc05f800b0e0201bc15280a302aa14ec390873f02250556380859102272dcc09a85f50be61b94002834906460d9c3b59093184e18fa051c00505e6002c380806f054a33bc2da80bf014614ec390821f0e7e435c0c940a3800a0bcc005870100de02fc3a382330e4101be00582ad180a47b44de80bf000a0bcc0058c7701460ab414c80d900de14ec80e82c502aa14ec1568299014631dc002818b0bba044a0c5c53b01b219bc2ee822e82ab0ab460291e507be17740099371182901be17987010d3e1c843a3806f251a0d82089c455182902fe00282f300161c040aa871f017e048c37285ed0be6044c0c5803b0782140442a418b800a0bcc00581550e3e02fc09186e50bda103c0894123854a1c043ab876b1231044e05f82a5000a0bcc005870119de02fc152800505e6002c380876b00160014179870102aa1c7c05f82a50316246429d811316e618fc9f290931876309c11591a8822726f429d85b5000a044c2ee824d23521154091418b92321bac2f9853b000a07ac5b9863f0d4e062c1af41eb8a7614ac0e0824d03d6498416e8621183a0e5a126c53b0b6a001408985dd0a16048e07b8c0d024507ae27d81dd96a22ce40f58a49168902fe05f815500160ab46028c2300aa3ad2089c33504fd02fe00580bf23a6243a05fc00b055a3014a268c77055a0a640aa853b0dd2002c00282f3180a19b41cb80bf01b2070c4de871f1a0e07740028c770a7613ec126858f0e8611540ed8357022638040018d3f1a99093619a866f045f076c19e8ae90caa28120eecd0718ee0a6429d86e9180a19b41cb80bf031614ec2958c77000a0cd467a866f067a000c63f4123866a0a240918c7e83871c04212841f02b2079c1328c232505055600282f300161c040aa82a50e421cfc0e1831b04ae12cc0d6803b123212544d041c3800a0bcc00587010e421d1c39e8155054a16d40ee81c319de087e3b581ee83bb0a94380876b10ad070e3e2800503320a9c103831c83270cd42d082be82ab0014179800b0e021c8439f8747055a06643748299180a12cc06c91d3063904d637587bb2645048e19a828915d252cc1c989a900c605e40814113849a22cc4538a69115d040e78a83f51b15008e14380ad04e1))) (q (ReplayFast.packedGroup 6 0x162481e856b00ca1d2c150874d0e8a166c54685b9142a06a41088d2b01c1052600a843a827b01941d583a507724cfc09e815918b22afa09ec3b9074a4cfc032829d0fd5048e3b48d608233158c53340ed8846238c07684970b62108c471933f1a6a1c2c64c40ed95da4d2206ac1af01a9038e347846b25b2462c22d40e197d22f948d3881a81ab0804681925680cb2f3c3a5874d024603b42c480e300ca15ac06a808b25da06a4036806b0232157c01786b5068e046c0cd872b25860a5407081cf18761ecc4788cf9111e2fd4036846b095637a409ccb2717ca05fc4a9412381da16242b581f91975046661286e92902127a076c68f0b121cac3a180d501da1ad40b894bc81db03b421180d50ac21a3c08c81b122cd046611e943500d607ec00d40ed81aa108c2b08015001e0a8ca4a8f33061211cc66c40d581aa1624959868f246e15a42b286e50dd2127477d80e300d6525c00d945b01da09e4116822702de06dc53740ed8b1215a42b2849d01c601ac347872b256603843a140e38b1215ac347872b11ce0ad465d40d58b124acc3478423179e035408c86b501c2073417b40e1a92e006c18081c7286903562c4872b052a108c959868f061207ec00d81cd00d6239c11e4043862e015c02181390f4a1f3205fc53103e902f69a98288817302e409640bba216239205cd36901722fdc34682a7039e1ec40e581d3017601566f980550ef502ee0e581d31ffa42bc1d7860b074e44bc05d822f095e393421382c681770e9c1d782930cc631f4905855d065a02a42d9837305a6480c7b38bf481734da48e181d3039602e45e380bb0a122f8205cc4fb26d2090405c878c817713ec05ccffd241502de8df8716816703144a740998132098a04bc335218e418204ac7dd25b1023e872917910ae00ec42f407d8806215a038c22504c5017e2d68a0680b700546fe4047a8de3e82019c52f06861c0c39b805b0066003c24d942301761bac156860b119500ce02d8ce30e0614bc1a1873d00be00cc8bb818b0372183a019c52f017e0d0c39e805f00e200cc023808505da0352038c6170c220ecc623405f80b614bc2aa8ce30e060d0c39e873700be10541d983ab0906062c8698c4709ce4174308405f80b614bc20a83a106861cf494b817a80b714bc1a1873f0e06016c02f8d71194e01f4606405f80e2017c03e83430e924d4a038c07100fb14bc92c407180b60f5c1a1873d0e921c0c297829502da13cc829849b02f5017e3818c9f19c602541a187490a5e02fc17683350e7a016c0388405268a017c15f4071817e0bb439f873d0e92338c30790d720a5017e1a187370e0614bc05f84e922e9016e02d81d300b6073c1a1873d0aaa14bc05f87030e921cdc1eb84e500b645d430786e7024613b41ed8ce305da502402f8061186a006c6ef807118a20cd2038c2870d5209a404580a7033201ba030c16b04ae006a02fc20120ea081404494951869016e1a1873d0802185a027c30122ad00c6018847f0902205c038403188aa09c4647402fa44616ca016c44d08fe16341de40218a8a40c200fc02d1b360c740108e1f005a366c0768eed0636177400f8197057605847ab8ea7005e0fa4203840d1ea2169c7a784c906de00c41e6402f81da3bb42ee8311003f00b46cd8f59003e0fec1fa8f4f1ea251342708320803f00bc09380ed1dda17740108e1f005a366c00f808f01da3bb41738b8b085e2642017c0211c3e00b46cd801f01da3bb418d83e9080e103401786b3009e1b1402e8f4b1e9a0914a168209041e08647a4800b1e61013e7a78f511eb20fa40108e1f005a366c7ad88dd006320143b98b8a805f0fa409380ed1dda17740108e1f005a366c5c580211c3e00b46cd801f011e0c6c3b6919300b610bc241402d97f603b4776802f0ba63d5c7aa90bd1e9e013c2048f591ea22d643ff8783001a39ac0168f30805f39ac7aa80ed1dda0c6c0718ea702c241349ce802f0b2e022c673908f00f900be85e80ed1dda3d540718ea7209a38249ce8f4f0042387c0a280b9181a4ecc0a582ef09763fdc8d38545092e0fa420490df1ea245c40308f52804303b47768cd300be04ec09e8e6b02ae00842178069088a11542288f531e9e0dc40188d9b2176416c1f484091eaa09247a880e308ba00bc75387f928821ff465a91d5079900c601084451ea611540ab80ed1dda017c09d8ee11cd602cc09e812719a603840778ea71eaa2e840a480bd06b22a847ab8f4d1e96117c2a88245012e4452010c157063611fc0768eed1cd600c46cd80e11d4e03bc7aa8be702c23d6401083410ed24954500402181da3bb402f8e6b0062366c0778f5517ce0fa409e80e11d4e055c05e85a702763b840a4816100423d2c04b80b7047e34a2018c15701da3bb402f813b1cd604f418d90bb0062104c7aa80e31d4e510413b848282af03b47768e6b0bba3d54077815680bf03b4776831b00be366c19281970bba0c7618e8f54864b017c6cd80ed1dda0584190cfab1d4d055e02f8d9a817b058405e414981da3bb40b081571eae02f693284dd017a05242d94311800a0662076c3111b3639ac0768f550826013e18d804e863b03bc735431b814e02ac7768d9b062303ac735430b88ea063a17fc74520f50b8e17890ce85bf1c0439042dd8dbe073ca3d42c780120ce465b8272825f04bc2a442c58d06) (q (ReplayFast.packedGroup 6 0x29cc6368c7b09f612aca1c81031e4a2d44595860106c9032e25585b5086501868e181cd052606ac88b870b2386123c82e81d70a02090403080d105d21a5c2c983991d32032c0bd8cf3096e110c0278169048a046c34b84510a0909160b4812125da32ec3a840cb8b260a4c06591fa848306ac149911883af123c14981ab199e084c1e084b703560a4c2478ccf04260f0416d406183560a4c88b80610b26161c2c682a905a2075c37f4061891e12dc0d5870b2386123c82e821325ce00141499117199e0f0482491c3091e4b9c0f2817b052633cc154875105a21bfc0308cba8357470c247873b0b6a09cc0d582cb28ee12da0d5d1c3091e1cec12082930426091400b85b500321cac36f87390e5a1c2c32281ab28d208e467984b70892461c116872e848b123c39d92e70dbe4e6446682450a4a17c402542458e561c2c9cc88cd242649c439785b50459090639d848f07ba12dc24791c30e764b9c10983c10e5641a436f81c7225e0b1c0368510809f1c2c0688253009e0ba211ec5f507c108be3959031045b09cc876800884270a4c63c404b84e64304025417ba14a14a4385821281e3003c01d92e922de047a065c48f1982032c9c591a480a34e5c02880f080b70f6c0bd805b0372434a01ac4b9006a4a8a113c6f7179503c66bf80f11d45089624b90048007000c2df8d42818f113c23e40bf818e4e62012d1c509f61f4401282251be9009601287d1238a02fc30d40258cf6009400382271922378a113c777021a0c4ca10850f162500963e89037004908963aa83af0c35009601289eb0aea143c5b74025804a11a430d4025804a204427d8c7d17d100965f484fb18fa4d0c5f4852109f6143c5d9857508ca009210cc811000e4c1c33f9287062e252c49c859d1285053e187814e842314a429a81dc841f0c34651420585da30e4294803884070dec23088bc83fb1a34348834483f7142435e41f98b1a13bc25c41f5819a1c4a0b7c72b21ee305a0afc2f1217d04c62d4816e80fb1a3497c807d026104660cc94390207040c08c412b82be04aa02dc00f00b507c61be824c80471b1c01141eb87d20a42092c5950249061e2ba8186837317d48d741b78dca1cd20d9cffd10e906c62c7832683371ba427141979a3634920c5c72b0b45061e33e915083030a148d3417f8076267a0bdc99d26fd05e629b800482eb1d143ae8891007214e20b7ca2105da00e40abd0a50e7e2262098c68d02ae4be409883a7011d05ae9da91da82b316d41404157a6f612c40f5414f8d0a1dfa0a5c1db059a0b9209ecacb08f904ee3969449033d04ce1768705052644bc139894510fd04c60f59178825704ec57841199e423c641f78d9481fb0ea42c985310a4e14d448f82030c42053c8e090d923564eac86e40eda2f607048e14073846601ca03ac68d0b0601d206bcd1102d502e6002912280eb01d4076874b0172035c2c685330bc5035e05c8bc90d1a046406b847508de052c1df80c70172338c23a80fd0262208208cc0b919c611d43a5811881af02e467184750d1a1d2c08c860e817304f423a846f031e02e42d6800703be1ec421980d7025604c45ab8e30825711bc05c85ad027a001c2198475000a06a4149818f03be035c0e980ed0256076c16a8ab70262061c2ff41318d1a46a2095c005000e3c0c5838781025604cc739412b922a148c4df88a512f9035e2198e4e817311d40c7800500ea11bc076868d0e961acc06b858d0262178c88d8cf50a4a02e41798335272a15cc71440d788ae001406b8211148a04ac27d815702b22e7412d80c50ee105664eb8a4504220c7a095c17519ea05640b5816f02562cbc28c8b6682df2e7428c8b4282d7244c28c892e825704ac51b8af702f2015c20d8e1682b32914108845702ae05645a18b2f15ee05e441b4159948a275c0ac831f16ed0566378838f25ae10f452c415788ae244c4a08921271224ba0a6c6df20c9052e8f78610827b11d415990bd25a101d603a85bb029a11bc2148171001203b409e94190295053609e868d0e961b2ca3e818c827b172c237807508521a3409e85bb02e20024614413d8d1a1d2c237807526f2141c365888f058101d634680750dbe174203ac47b08de04f46718475031e01d4214868d0c22060416385d0827b11ec67185af0d6a0c2c237868d0e96172c09e414b8b961d2c8af910a827b0b0466c8a0e81db1a3423781750d1a1d2c82180ed1676443c36541198db21c8c07ecbc9007103b634685830e9611bc2ec82c081c30bf46a8408d87de26f2032d03d00ca1d143a681a9140d01960768065207a1d2c15085890662023408c80e1082e03f208cc00f049d03f63a6874b002606643a28cbb08d61b0c976825d0a86469c0f880fd28723ca207eca8d17d2001c25582111a564d942f28c6881c3004c0718c76811b0a540708065207a1d2c150808d0232019481e874b0542038404681490846006c39580fd052a37b458381b3186e354c18140ed98f60386032903d0e9a1d1439580e109220ed41d183b707524cfc0a480ed23e2156480f87b323f20d7c0a68c3a81db038407690eb169903b607083a9076a40f43a284ab0e960edc1d180650292006c99f874d01da3ccc3618cbb03fa4bb41798fae81fb07f497640e1a4a204f4070801908d60f0a070c065029204f42c4801b204a03f41ce837f052a) (ReplayFast.packedGroup 6 0xf43de829e807b1cb41498005037a0a7c9b492e0806f1cb4149801399a21ebc89140038526000c00c801700260e041c18385006e002401e403780060e141c18013002e00641498005009a00dc025803d94aa10e41f240378702005c14982cf05960b34566872d0a8e44148be886d098616940a98753098e017406f85488063193c255800b80ea2812001c17905da480c149800507be0f8404084bb009e009c0188003007a00dc04481e5291213a427680d126e633344d58633003617941348065001612043e48079010607340358e2281071f2400281bb105a31dc0e08deb0736064a03ccf8d1f220fe46d4400b8e96476c0ca917f00160ab2032c48508fe037404481bb281e48540328344807b0a4c27084df0c62522201bc04f007a121423f868f006d00f601b83df02f20f840278005010212ec0138031007a0bb490182930e7a1d0404580d30b5e52248a585e30c6e498c90a844120d201e404183fd07ee25aa03cc11703fe01e46b44037809e022c0bc83df07c2013c00280810976009c018829301a652240f186310c7208d42728067006e02ac0b98085157902ae040926300dd019e17680b8807b0bb414980050116034ca4481e30c6208d40e6912280070014011803102f20f8404083df0976009c02782ed052600f496282870176442c47e81e50d92239c976948913c213b427081e902ce019c65885d9102e11bc84380830006035a041c201022d019e04082ed000a11fc0ce84fd2046469c0338116807b0014018817907c202041ef84bb004e013c149803d26e6487c274818901ba006a033c0cd02723c5c1fd8d90807b001401183e107be0a4c2fa863129120344069801b0d6a23940e6823b289d00c6002817907c202041ef84bb004e013c176920305960b3419780311892096414580230d8a224c0308b1520a646a40db4031809e0014197817907c202041ef84bb004e0a4c018803d00ce05a404180ab014200542fa8a15275502ae00282710a09020e002817905da448a033c179009e00c4002832f07be019c1298d47028a176492d4067807a05e40278005059a0f8404083df0976009c149884b0886137c055403d82f2013c0188081007a020c0028179009e0a4c018920307be0f8416582cd065e019c042884b0022020417681c1039a074c84280ab09aa136425b8d150aca02b406687c901c603ec27f896c815b0c640a540ab859a01ba041c00502f2013c149803124060f7c1f082cb059a0cbc03380851096020425d8027010602ac045826723b502ae1668741010202ac9dc91a900dd02ae176919d0b1e0be2042c2ad0b3e4eec09f4067801e05a442093ab023a162c0c2814712c6496c2ee936680630a4c24583df010a05a4002832f02560b341f080810976009c176829300624674222912300ce0054050806d0242302c17c40a1846a17b40ea408585da00141ef808504a6006c01b9122810b001419783e101020f7c25d8027002200c42298085083a496a042c28f21fd009e30c83c905621cb446686a302de4e6401384a50a9a0b342d28547048602142618153016a1d4c0d081a704ce1ab49ea8552810b1cb48f48841025e1d4a027c081014202b40278b952731013e05680ab0142021404083e107be05e41768293000a084c0788015001e126c0688ccd29120c6443680b903aa013c1298c51047208540fe820d8f92052a078c3e107be0a4c078843909aa13a410640f1842602ac050808501020f841ef817905da0a4c002823301e221b4a448ad11a6631b408e800301ae17fc100c0cd140d03c60e683df171e0044042808705da480c1498201041a135469a80f10a8630b447f4201859a080461d42338142020401e421387c20f7c0bc82930c62137c168820d815602040374179a4060f841ef808104e605e40028d3882f30a4c638817905c108263a4869b1f71078683d873d22f106f606e8ffc8317084417f41858dca18f20bdc0ab20a905e62748638825b191c500411f845647e2074c121023e003c0744055875e04b40e981cb00a9049e36b86df08662d2c003863d100e199a07ec7010c7902de2148427093a0b6203fc1790fc101ce14a87b280d30434a10870f00fe01cc08680cd02f61a2410480b710f6210c150806880ff049c45b40738d12082403981850cae4bac06681c1037a119c11987a080e708242fc80fd13e601cc5c3857b00fe21ec8a482a115d501fe81385210c921c5a039c17b00fe27cc0bd8689041217e48df8073071a02dc43d88430c0e272c0e0843100f631dc93340b78e2e13ec85191c480e717e48df817b13e6165434482091c123acc0948c7b09f6070431081c5260a09ec05b942901ea21ec1898073104e2c642ab8b1281fb05ec344931122d2479a034c5950bf20a4c0f09123031607043108ff70c0e01a41c68e0901fa438a0ebd2670542119a0bdc10d284204340bd8313135105ee14980cd17d21a2491381bc824f049c0c28689062e03340bd89f303571484943417b8afa27ca082d197273103a65d28329060d01e60ff80e91c850186247870b0526018429380790dbe157203cd1c30526084c03080790e16123c82e85270aee04140688cd080c301848e1821302f60a4c385848f0356032c2bb41ab841a0014247870b0526084c8e1806102f6032c2bb8cb90332445c0e8838520ba4ad42f281c10b6a)))) (q (q (ReplayFast.packedGroup 6 0x1e043008731250d00ee16881da806301d42f68e93265900460048025002600740018031002217349388b8e802342bc0098009004a009c00082ed0bba00ec3f6801d00620044015829303a2135c0ed403b803a42bc00980250012009c000800305da46a4008802b05261a4434b822b0d520db40ad4031a15e009400482ed000214fc2c6910d0076001401290af05da002400880010a7e31ec2c68013004e007400183f32352040c011814b03b6059c0a0918b01ee0adc018403b804a42bc17680090022000429f802b004e072418c83f3029500ae36d870b005500de0028deb0f9200c673680eb1b5100b631f863b05a21b9437f802b89ee14fa013d0af05da00145da401d8002000c00e86250bae009c1f58662804f1cec3708009215e0bb400080030bae17342ee8549004e12dc29f40278c4a199423186d70dc2284c93884f9066e08b416682d1098643cc05b8435098a10bc020802a801342bc176800100121b8439d8027096e150a013c001215e0bb4004873b030202043314009801200960008003002616d40f7401380ce42ba004d0af05da000400182930a82150c03082ad0a82150c2da919f091e12dc002812903324eb423e92c50206005c4f3816a8003004c00080030e12002485782d122a5004e14982a90002000c00482d10c7e4cb41bf86df0026009400286c3004e448a009c001004a000c384912f00120a4c0a882a905a24cb431f8ccb002600b49028036802700040018009052644bc012870902a220ac15482d1265a00c405c803b19de0f040308697002500c6372829300790096384912f05260bb4099904f04e612b444a86ea80034da414982ad052600c4025912f03d610cc00490af05aa20ac1668005007633bc1e085930002071c2808697254646a43a84001807644bc0f58433000a0a1c42a91f9101607c42478c3b02ce1144000802508ed012e9b4804b0c16017a025c031215e0a4c156912f00124da4168812703b20b540e5819e806300241498bc90062017c15481cb0c1600145e4818f00ea44bc14982d5009a04e406684330095013616a81cb0c1600145e4818f00ea066489782930a92012e0ec8cd080632f248978009052612ac21990af05aa20ac01892d9055900c600490af05aa44bc5e484ab0866000c149803100c2123c01ecb17055900c689784ab086620ac00293b300620ab42ca859f012a1d2ca204031895644bc002803102f600f43c685fe807b16343a5945719c900c69d9912f095610cc4158541095e1d2c8bf802708de195ca2490d1248a038445a40278076025200bc139040601a450c4009a38642bc176912f00121b6c36b870b0e12005c013803100de4a34821920b158900c685782ed00121b6c36b870b0e12005c01384ab225e0da40ed4027804e14fc2a0846f139e1afa013c4ab225e009c237920b0779005e0e7860d215e0bb4004870b0dae44bc0028017007a00c419f813c807b42bc17680090e121c2c897853f095e150465085df0022076a018c005157a01ba00bc2ed000a01d40c785410f1a2dfa004d0af05da44bc14980050012005c305860d039e00f416580310dd61cb439b90b9024e31243654031802e072c002912f215e0bb4018860d0dc21d84633819f0a7e2714060844d08a2051455e8c8c807b001489790af00120bb400b80310396182c01d829305d2430ca3b86eb033e1e5c55b80c10a7e113422881450ec601ba018c60d0396182c01d83a700623ff432d403183960bb414982cb01263ff406186eb24820a9c09340178526002485782ed019633bc01d882b078212ac8978005002e21540f8848f089e230401884770ea200942f09396806311bc013c78d1045005e14980cb19de00ec41583c10b2601840e386972546004e8d48540801300ec89782930026002405283bd10fe05fc22882c68013004c0018017038e0024a0a843f2891005e01d81b903a900268578013007644bc0018293000a071c00b813b289233448f8873b00120b1c165910510da4afc322805d0281005e14981bd0006001418a80170596009c39686df10821912013c31905da018443a85410d2e14ac15e820c802f0bb403088750a821a5c004852b057a0d52009d0af00060a4c30581cb265a0b2c00984d105ae0404004832c802742bc3058003265a0b2c31d81cb0526004c668817f0011004e857860b00064cb41658017273241e43058003265a0794306844d0c861ab2008c0cd00622fd2001c003002200f41bc912f004e004a01ec37907be0de48978027243e003c14983e10bda029403080a121b5009e002827307c20f7c25d8026806f001467791228027480c1498005002500460018379047a0054897837924060a4c00891ed09d208bc3754011802a004401b837924060a4c002803d00960f0c8148a6f05da14fc50a84df20d205bc004917d0b4a0b743ac854a809748d400a837909a212b483486eb05520a3c0b78009094a44148be85a5227a21b43a991d7034a099c082403d86f201bc01e804b214647b2025c005033233cc1ef403d802a00441bc83c320521ebc1bc801500220f0c81480b8806f1cb41bc92030526001401e804b006e0d9c98481490182043c37593692246182c1a2404b802a0044396837907c20f7c4d5848f16c2093c1e1403d86f2480c1f083df007a071c0df403d80c21cb41498005006e) (q (ReplayFast.packedGroup 6 0x27aa03ac56913d501ae2b689ea80d3046c4f540678b1627aa032c58713d501862c289ea80bf1a3c08a402d814e2fec427809b2151005e1c889bc8027040c4de4007800e2fd2008ca07000f019400885bd002e0a8400386ed12de22dc33f8947062e44a443d86f90026262200bc06700be00442de802d03be005c00180070f424bac4b789cb0d1606aa02fc05f13f6265c0ef84a703be00442de8be913b225bc289867f12f9004603089f30352019c4d4801311021d94066802d00ea28140ef806914024c7c008937d265651fa034c01311021d940668bf912dd018602f806113e601d44fd406193e60184032c05f03be27ea030c061000e017c4fd802d140a16b40e9824712de2764342851b0e2e21ec03288b7062e3b62032c1910b2211a44264061805a0184001853100f6019c0e581f880c31f44003806500c1019e02f89fa80cb017c4fd81d30b59018638b887b102a017c4fd89e513b2397445b859103220d74426405f821a0334009887b108603b200dc0f90452006a02dc56513d501568fb89ea809f0e3c4de404d818a397428180f28097005489b4045838e37b200bc8590059000e5c9800308d20114086804d002e22346fd83d307120b0c025907d17b90116234804d008a005c4f58003111a252402a80a908d62f945e58509179612342e181fb10722abc55488df1a4e29d2026c0030f0a21642c983a9096e125424384b909f6000c4468045002e27ac2d9804b009a03fc7fb806d009e2f942b8822717962fdc5f786f314d62bbc26786ef0f72053a027c10d298e21ec44188270f822f742b8900d262a1712026c3350099012e02580a8809b0bcc1418f9e809704340aa4045802e011402583a9015e164c539933b00da0a82025c04500061e12022c59300aa005c1d484b7221a31dc1cf81af0335005e1d48c7a80070ea463d9369009628f4a10846908d6066402286a50752164c446918b097212dc27d84070dca005c0018476808b0ea42c983cf0089012e42c94210d4a11ac23483a90b264da448f84b70ea218843708887118211547fb4045875251ca00bc0cd0e1e31ec8e585b3002e0864796404382c204fa020c0a31df100f69a988028077007423e40398a6a049424a90a0806f193c4de4031800200e2016c005000206a2015c5e722b9009e7f78ff10aa23baa011c82b083100763a2801d08d600145e48031005a1a3401b8a65005500760118bc9006200743a280750b720d0c0134023979200c400e802d0e8a1a34044817102ca112c0114031803a1a34018869f09b2215a01bc08900470634011402b803a01d42db40278e8a01d4346847f180e07da00ec879179200dc016910b19ba09ac3a2870f00ea1a342fc86b3278a012c30b92f90c1e070490683770db217bc37e80d50e461c8410284fb187640a401e89e1004e0fa41a1846b080e036c00e82570086509c0228041005602c401d402b80563d843118fd2808b2b7459182311ec616744f5404381ea2fa40748545008a52cc1188a3118fe22fc062804316050116a1c8f091c223c4c7858f111e0e00ac21040278d1a012c30785ef006e00b43a292f90db21c8c01e89e10c2e03548858cdd18760ddc03a93c5004e301c0ee842f0b12165c22984bb032e19cc2d085ab1e1e0114784404b806e00b48858cdd28ee1d1403a804b1456301a025c0750e8a00dc016910b217a4f141a1840d01b601ba022cf0b21e23b5a020cfc91f8a00ac058403b9c5a36e472a8fd0806f1a343a286cb00ea00dc34f881d0fc21c8439486d90e0a183c01c90bd08f2063406d819d00dd00de5fd8075179200dc01d803d081a00e429d83b505ce4ee406d84da807b1d14346814d0c1d00ee3468745006e446c5e4852f05360cd405f9064806f1a343a286cb17922fec03a80370a5e0a6c29493930076023c22690e4807701d401d844d02d500ee4de868d0c2e183c15285ef2172156c1f080bc806f00b43a2868d0d962f24018856f17f613ec38780750bf21acc01b83e908f211ac3c3840d0c2e183ca3c86d921720634358855b02be036c0ce823f26a608dc0ed83c50cbe344c3f2878f0faa1dcc13a804506260dac1058d74806f2f24018873b17f601d429d817507ca00144de84af023100c603e869e805b073c7fd402b84aa0882013c07507c212c460340258e3e375a011d2c50d950076146809f1a76185a008c0110ef20002008c0110bda1c24066870f0b5a000414981cb07a242bc29e82c91d2234f40a1801b03b207fc767800d0815004603a80110bda1c2485782cb1fd618f2008c07503be000485782eb050e16b498f83d103960a4c2f68709002621ec06686ed0012341400e801108ce4cac3be401185263334000931f07a2072c2f687090b22071406093b3205237c418291ab0706004200ecdf117d9004e0098c9103e9004e0128cf3004a0184066871709f6008c013801d0025009e06685210e2d008e066871703ea1bd40114025819a2dd438b40238a422f7a00ec05b0001004e5ee806914b900460f285ed22ca276a004ca05228225ba000c0011379000e384932d0f1218ea000c025003a00248d48003000200240138013002200c43a0873d0cee42bc17680250056070427d801d000a06e42e685dd0046044c0168103182a1b043e4803b265a1ab437285e5010e099c13084f7090209c461d81b1006e) (ReplayFast.packedGroup 6 0x86008802104ce521c12c802f002a009c14d82e3013a01dc4e98a010022019c171829b217e048c36d943d00b5009e00d8020804b0014007833480430064013808901b63abc01280211bc9009600a926d004900be0178015004e004a017c0111312022400a807b005e49b43a4829b0f8620d475b402f8022022400c8f9f04b2021c04e833520c2012c4278db0804f004414d801524da02240438025066a4184007884f0a5e012c12840258032010401f40218412004200cc011101e022c5839352802b004400c8015004200040079352802b0054010c07f00210056000801500372c1c19a40158002005200cc7470a6e3e9a000c0110e8e42b429b8000802b004400a906f001b0aa40be8053001a310200ac0110e8e005429b879c802b0004002906126a6004400280810002418419a906f05560a6406c8052802705dc4f2400f802207cc00880210036003c14a800500021c0c671816d00320664a1c8015160e1c7c009844f089a446a010c01103e6004400d800f052a0014000803719c611f40138c9d003a00b40b694390cde04d4031401b8022003c14a80050002087c0b680190042338c5838025005e006c01d82e700c6029475f401b80220084671872d069e006c150403b80220084381821f052a1cb401d402f80220014007821f052a00040b680190042338c5838025009200bc6e2404980220014007821f052a00040b680190042338c583802500e60bd4028809f005e36746e18d770c461c7c44393ad27720b9c19d8d8b1b660ae4024818312fd01460088005001e087c14a800102da00640108ce3160e00940178dbe80770ef42608ab6805f0044396802119c6087c0138597069e11441364027802200ec1de4025804e004401280850136372c38f802e804b00446e6808f004a00be443803b0cdd009e008838d012a028c0468fe71d8e1c7c072888705ce0162010c1f30021005627884f51e660082007cc7700220a543968b0700621c0c5668ce3000200140079107002a009c31984d521524a346d7848508fa1f9c0104027802200c4671800500020a54396835f010e026401391db25864eb2013c0110062338c242401580220a543968b0700621c0c088400f80222c1c0188703002a0a543968acd001e296c0678001000a05b424d80c300d2338c1f0807b0c6617b405084f30e3e009c017827f18764eb402f80ae805f0044002803119c60a54000816d0936030c0878199001e00dc00c811f0d9650e40ed8a0500fa015405989d0804f001400080708043089464c40198b6a31da003c0110fc216542c68199006e0194125873f0e421b6c25a90bd000e008402893b3005e0064077802681174da40084003800600dc3ba8031055101de04485b880db18ac35c40599b2a3c640468f2080ab399473386b71cb1012e02c816c80870a5428b8c5f026d00fe77c8dab01d639ba01bc1570021008e01b801b852a1cb434b859700da21c41918e250036008c01f846d18e6010c0458cd904b24352021c10b297643e489f403f800200143a887030e321c6c06c8081251a094201bc8710e8a0042017ce8d1d2a154472840199bb601dc6c24007800e0044380908100320074055401980224da400c8011005e1d74a264019802200bc05480370b2a001c3809081003247c4266804b08a200fc0568222807f47c40848043088500660088037000e1c0485e863b0c8209940f38019216a06d40d688cd043609ba01bc00700221c043729325091e1d14a26863b26361902017c02f081a004400382df0e7e10043808c3900061c048408ce70d5a481493e402f8022001c3809081006e00fc25684af0a5243ac017403f806e0044003870121021a7c6d781570b7100de008803702ae513201bc011000e1c0485e9081006e015401f80b505ce164c2278cb5033100fe875803e816b02e40028011000e1c0484080b5016d00de0089299006d02e60089299017200de0028036817342f402a8021017202ec0528f1b0aa23b6a05dcd830aa2363a01bd44d0022001c3809081016a11f494680c71b5e02a4920803728aa00540d990bd016e230438f8efd014a362205ccd93014a3c7a01bc011000e1c0484080b51b5e30cc14b85b9006d02de50c807d02b902d600880070e02062c85440ad889e4c3c65d40a98022001c380908107620edc23e8157034500de032805a800f004400389f3016a10343f089a9017202a405a8c390dba1b5c20688210fc211e43a29325113200dc1588007207202ec1a580ad016e265a05dc34b030614240648aeb1376081c0cc8ea0817302a43a2889913c902de9369263278502d605480b101222802058c01d13f502be3d38484815302a450240ab875e23da01bc0a9140a2f2400e80ab0fc214d401b40ab8e8a4c9444c801d0156001c81c897f006e25ec4b9846b081a30e423c88210dae02b40cc889113762a42056c50903063c7430e86231e56039c77740ab955a02a40558535000102ae38290a917e502a63598007015211f41da862681530ebc0544007800e0ebc05380a9825a27ea053c4751409001e0038ce303ba1e6a01bc98301222602005c0371409001e00384ab006e002a052c3f51379028e1fc89bc813f0fc44de409b87da26f204ac3fb1379024e28c89bc811f0fac4de408587ee26f2041c3cb137901f632a89bc80f715142db40798ace))) (q (q (ReplayFast.packedGroup 5 0x2e008801d0e8e007c16f8a010016006c4ec803713ca1bec0418a05229e17ac036401b801a00443a3801f05be280400e800b140a00544e589a90de215fc8a785eb06c611c400d401f802214b44f2853313b2122429b84fb002a272c00f89fb14ae024403e8a010386281200fc00d002200544e5853313b215fc29689e50a6e013c73188190f561ed4378874713522e5c0c3801b92de1a84030915e803300241438f92802b11a4008800d0006276400080050e8e024c04081dd001e009429693530cc6405c00a868f281600247c3401580220034000800f26a600140ee852d004a004404080930cc639dc80e94b68027004434a8747000a00c40e785371911003643c8010800b00449b48011000a3e94654400580220034002801b0042005400c809723be1e9c19d8335213e05a40b1906104fe213c1288db10a5e004c50087010e461cfc03c86e5249e03f200cc01105c62802006c011000a006410b800d055d001600280250032007c7cb8019010236aca268f99014a3e8200fc025003202046d580951f4100160088021004e00dc00c8025005a3e5c017801f05fe1c040408273000a006c00a927f08fa1144014803b209e17b413e862c807700dc5bc92d8805300647148f8100523cea017c011218a079c0f094ac805b004401382ff004a00640408dab001e001400a80a3011a3e747cc84e1251a00f2013ca010037008430c81ed0036009401683e5004d00b600c80210c3207b400f801b004a00fc00880370c32005435787452725009e00c80468037004410b80110c32008400d88210d5e008430c81ed003e006400a804100221864016801b004e50f43f08021003200bc66391df1dca3e6c7cf855100d601d436d821c805f00b400d8027004218640f6801f003200bc30f803b1f3a3abc25f8f9e80770044010943d0fc2005419d83e702d20e0c03580131f6900be75c8fb7097e3eca013c0110fc2008430c81ed003e006400a93fd23be2bb4013401b804218640f6801b0076048a00dc0210c3207b400c801b0c32012a00dc011005e11e4362805d013a006a017c0210c321aba016c0210c3207b4017804900a21abc0088049286214d400e840d005a11ac59d89cd13be097c4e040518c320064025ca71008d0126008802110421aaa017c02f004218640f6801f00320054020caed007f3e8c30f8fa0805f008430c81ed003e0054017803b177e00fc020861f1f6a17047d840419f6617047db403f80221f84010801900823e8c01f8f04808300443f080210c3207b400f861f004200647d08f03007f058c19d403b8c3229c2017c0210c3207b40914027803e3ce47d484bf0979) (ReplayFast.packedGroup 4 0x74502801312de314c3f7868506260a1c00488b7033215f4652877c8027000c5e889fa8017003400089f3116e15f40cc89a90306022c4c48997066a4d4c655820e800700344d4800113e6060c04589890dde002c4e5800317d2004c00a867b041e008c4cb4015801a0044009800b13961a5c00089f3000627645f489a90306022c4c488b71bb2066402680c513ca0054502855502b215241e34015801a1bbc0c1808b0d0220bc02193528027004400680010016272c0018be90dde26a44f98183011626244b78689041e265c39692c3140a314c08387ee8017003437789a9000227cc0c1808b131210bc2bd8687041e265c14a807302da002c0eb896f054220bc45b8199206a015c70782b91bfd002e0068011135200044f9857b0116262437781830d0e083c4cb8295001e002c01c89d90a2a172443788388017004400689a9000227cc2bd808b1312060c10789970e5a4684502829502da22dc0cc8043058a031427d804500de00d44ec40018022003400589fb003e00544e580050002004c00b81dd001e009401b935313b20ef40498fbc802700440098e4913b1004e00888291402005400589fb139615fc1ca801313ca140c01580a68027338c008400b8022003400f8747003a0b7c500800b0b5200cc4ec89e50d52453c00985030031)) (q (ReplayFast.packedGroup 2 0xc2cb89cb00121a0c34380b11409002600680110006019c2ca89d9000227cc3788597139615bc39f89a90306022c4c4820f132e003c20d82fb06862792001c00d002226a400089f30306000c4fd801d140a004c4b78c530fe61f04004813113b22fa428a92068013004400689a9000227cc0c1800313f6) (ReplayFast.packedGroup 1 0xc00289d90de20002002c011000a08440034001801a0024007800b000222dc4d489f3018a010a007c00f0cf627ea007c011003a19e450240098022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42663 : (runProg 6 (evenMask 217) (s42663,get4 s42663 0) p42663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h94 h103 h104 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s42663 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z1845 104),Z5906,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2582,Z6918,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1224,Z5445,Z1224,Z1224⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6232,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u62 Z2783 62),(R Z7148 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z620 u5 5),Z4985,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1487,Z5602,Z1487,Z1487⟩,⟨Z2245,Z6520,Z2245,Z2245⟩,⟨(R u121 Z3046 121),(R Z7450 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5096 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2367 62),Z6763,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨(R Z1893 u5 5),Z6000,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2622,Z6978,Z2622,Z2622⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4908 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),Z5483,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z6300,Z2131,Z2131⟩,⟨(R u53 Z2829 53),Z7198,(R u53 Z2829 53),(R u53 Z2829 53)⟩⟩,⟨⟨(R Z649 u69 69),Z5010,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1578 u63 63),(R (R Z5642 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2261 12),Z6604,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7472 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z811,(R (R Z5120 u20 20) u84 84),Z811,Z811⟩,⟨Z1741,Z5769,Z1741,Z1741⟩,⟨Z2405,Z6821,Z2405,Z2405⟩,⟨Z3449,(R (R Z7739 u28 28) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3763,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1952 104),Z6072,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2663 u116 116),(R Z7049 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4926,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5516,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2198,Z6356,Z2198,Z2198⟩,⟨(R u104 Z2907 104),Z7268,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5034,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1608,Z5680,Z1608,Z1608⟩,⟨(R Z2293 u76 76),(R Z6704 u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3207 126),Z7542,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,(R (R Z5139 u20 20) u84 84),Z864,Z864⟩,⟨Z1761,Z5804,Z1761,Z1761⟩,⟨Z2461,Z6857,Z2461,Z2461⟩,⟨Z3521,Z7775,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z6160 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u53 Z2722 53),(R Z7075 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4965 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1389,(R (R Z5565 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2224,(R Z6444 u116 116),Z2224,Z2224⟩,⟨(R u121 Z2959 121),(R Z7322 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5064 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,Z5710,Z1652,Z1652⟩,⟨Z2336,(R Z6739 u74 74),Z2336,Z2336⟩,⟨Z3326,Z7604,Z3326,Z3326⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5162 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5850,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u104 Z2500 104),(R Z6885 u74 74),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3591,(R Z7817 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5208,Z1076,Z1076⟩,⟨(R u104 Z1851 104),Z5942,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2593,Z6925,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),Z5454,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2086 57),Z6248,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z2790 62),(R Z7157 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z626,Z4991,Z626,Z626⟩,⟨(R Z1498 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u12 Z2249 12),(R Z6536 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3059 121),Z7454,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z788,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z788,Z788⟩,⟨(R u65 Z1704 65),(R (R Z5751 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),(R Z6783 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z7704,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6020,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2632,(R Z6992 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4912 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5497,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2162,(R Z6312 u28 28),Z2162,Z2162⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7223,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨Z1582,Z5656,Z1582,Z1582⟩,⟨Z2271,(R Z6624 u116 116),Z2271,Z2271⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7484 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R Z2427 u63 63),(R Z6837 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3471,(R Z7751 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3782,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,⟨Z2668,(R Z7059 u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u12 Z503 12),Z4930,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1370,Z5527,Z1370,Z1370⟩,⟨Z2207,Z6380,Z2207,Z2207⟩,⟨(R u104 Z2924 104),Z7277,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z705,Z5040,Z705,Z705⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5692 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2299,Z6714,Z2299,Z2299⟩,⟨(R u126 Z3303 126),(R Z7568 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z897,(R (R Z5146 u20 20) u84 84),Z897,Z897⟩,⟨Z1765,(R (R Z5815 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R Z2480 u40 40) u64 64),Z6863,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3530,Z7781,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z291,Z3828,Z291,Z291⟩,⟨Z1177,(R (R Z5311 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u104 Z2067 104),Z6180,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2732 53),(R Z7086 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u12 Z555 12),Z4969,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1393,(R (R Z5576 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2230,Z6460,Z2230,Z2230⟩,⟨(R u121 Z2963 121),Z7373,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5068 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2345,(R (R Z6746 u74 74) u116 116),Z2345,Z2345⟩,⟨Z3339,(R Z7628 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5170 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6889 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3611,(R Z7830 u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1080,Z5222,Z1080,Z1080⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R (R Z2608 u116 116) u122 122),Z6937,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3876,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5466,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6264,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),(R (R Z7168 u74 74) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z632,Z4996,Z632,Z632⟩,⟨(R u62 Z1510 62),Z5622,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,(R Z6568 u28 28),Z2253,Z2253⟩,⟨(R Z3092 u64 64),(R Z7459 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z800,(R (R Z5110 u20 20) u84 84),Z800,Z800⟩,⟨Z1724,Z5758,Z1724,Z1724⟩,⟨(R u126 Z2390 126),Z6789,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7728 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3755,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z5246 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨Z2655,(R Z7032 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4916 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R Z5507 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2183 u122 122),Z6324,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z7249 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z660,(R (R Z5020 u63 63) u127 127),Z660,Z660⟩,⟨Z1591,(R (R Z5662 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2279,(R Z6648 u116 116),Z2279,Z2279⟩,⟨(R u62 Z3192 62),(R Z7491 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5130 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,(R (R Z5788 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2440,(R Z6845 u28 28),Z2440,Z2440⟩,⟨Z3498,(R (R Z7764 u28 28) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3799,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5279,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1963 104),(R Z6116 u74 74),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2674,(R (R Z7066 u74 74) u116 116),Z2674,Z2674⟩⟩,⟨⟨Z535,(R (R Z4936 u63 63) u127 127),Z535,Z535⟩,⟨Z1375,Z5543,Z1375,Z1375⟩,⟨Z2213,Z6408,Z2213,Z2213⟩,⟨(R u57 Z2941 57),Z7289,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5050 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R (R Z5697 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨(R Z3315 u127 127),(R Z7590 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z909,(R (R Z5151 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1789 u3 3),(R (R Z5822 u63 63) u127 127),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u104 Z2488 104),Z6870,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3545,(R Z7794 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3833,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1205 u20 20),Z5426,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2071 104),(R Z6196 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u53 Z2741 53) u61 61),(R (R Z7133 u28 28) u74 74),(R (R u53 Z2741 53) u61 61),(R (R u53 Z2741 53) u61 61)⟩⟩,⟨⟨(R u12 Z564 12),Z4973,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u90 Z1433 90),Z5588,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2237,Z6480,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7421 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5088 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2351 62),Z6753,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,(R Z7641 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z1023,(R (R Z5175 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1826,Z5866,Z1826,Z1826⟩,⟨(R u121 Z2542 121),(R Z6893 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,(R Z7849 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5230,Z1088,Z1088⟩,⟨Z1876,Z5984,Z1876,Z1876⟩,⟨Z2613,Z6942,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5475,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2123 121),Z6284,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2821 u117 117),Z7179,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z641,Z5004,Z641,Z641⟩,⟨Z1553,(R (R Z5631 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u12 Z2257 12),Z6588,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3103,(R Z7466 u116 116),Z3103,Z3103⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5115 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1735,Z5762,Z1735,Z1735⟩,⟨Z2396,Z6795,Z2396,Z2396⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1948 u40 40),Z6052,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2659,(R Z7044 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z4922,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨(R (R Z2188 u74 74) u122 122),Z6340,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z2899 u40 40) u64 64),(R Z7256 u28 28),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z677,(R (R Z5028 u63 63) u127 127),Z677,Z677⟩,⟨(R Z1603 u127 127),(R (R Z5671 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2289,(R Z6668 u116 116),Z2289,Z2289⟩,⟨(R u126 Z3197 126),(R Z7520 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5135 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5796,Z1757,Z1757⟩,⟨(R (R Z2452 u103 103) u127 127),Z6853,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3505,(R (R Z7768 u28 28) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3805,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,(R (R Z6132 u28 28) u74 74),Z1969,Z1969⟩,⟨Z2683,(R Z7071 u74 74),Z2683,Z2683⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4958,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1381,Z5552,Z1381,Z1381⟩,⟨Z2220,Z6424,Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z7299,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5060 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5705,Z1642,Z1642⟩,⟨(R Z2319 u61 61),(R Z6733 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3321,(R (R Z7595 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1794,(R (R Z5836 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u104 Z2495 104),Z6880,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3550,(R Z7806 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3858,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R u104 Z2075 104),Z6212,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u62 (R u53 Z2774 53) 62),(R Z7142 u74 74),(R u62 (R u53 Z2774 53) 62),(R u62 (R u53 Z2774 53) 62)⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨Z1459,(R (R Z5597 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2241,Z6500,Z2241,Z2241⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5092 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1689 65),(R (R Z5731 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2360 62),Z6757,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z7663,Z3375,Z3375⟩⟩,⟨⟨Z1051,(R (R Z5181 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1833,Z5878,Z1833,Z1833⟩,⟨Z2560,(R Z6898 u74 74),Z2560,Z2560⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5190 u20 20) u84 84),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1846,Z5910,Z1846,Z1846⟩,⟨Z2584,Z6919,Z2584,Z2584⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3863,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1228,Z5447,Z1228,Z1228⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6236,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u62 Z2786 62),(R (R Z7150 u74 74) u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z621 u5 5),Z4988,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1495 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u12 Z2246 12),Z6524,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3047 121),(R (R Z7451 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5097 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2368 62),Z6764,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3385,(R Z7693 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5237,Z1102,Z1102⟩,⟨Z1902,Z6004,Z1902,Z1902⟩,⟨Z2623,(R Z6980 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4909 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z6304,Z2151,Z2151⟩,⟨(R u53 Z2837 53),(R Z7200 u116 116),(R u53 Z2837 53),(R u53 Z2837 53)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5011 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1579 u63 63),(R (R Z5646 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2262 12),Z6608,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7475,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5121 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5771,Z1743,Z1743⟩,⟨Z2423,Z6822,Z2423,Z2423⟩,⟨Z3454,(R Z7740 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3776,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1135 7),Z5265,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1953 104),Z6076,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2664 u116 116),(R (R Z7051 u74 74) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R Z436 u74 74),Z4927,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1364 u28 28),Z5518,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,Z6360,Z2200,Z2200⟩,⟨(R u104 Z2912 104),(R Z7270 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5035 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1609,Z5685,Z1609,Z1609⟩,⟨(R Z2294 u76 76),Z6708,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7544 u116 116),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5140 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1762,(R (R Z5806 u63 63) u127 127),Z1762,Z1762⟩,⟨(R (R Z2475 u40 40) u64 64),Z6859,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3522,Z7778,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u71 Z1172 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z6168 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u53 Z2723 53),(R Z7078 u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u12 Z550 12),Z4966,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1390,(R (R Z5571 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2225,Z6448,Z2225,Z2225⟩,⟨(R u121 Z2960 121),Z7337,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5065 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1653 u94 94),Z5711,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2339,(R Z6740 u74 74),Z2339,Z2339⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨Z958,(R (R Z5163 u20 20) u84 84),Z958,Z958⟩,⟨(R Z1815 u67 67),(R (R Z5851 u63 63) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2503,(R Z6886 u74 74),Z2503,Z2503⟩,⟨Z3593,(R Z7821 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,Z5214,Z1077,Z1077⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨Z2596,Z6928,Z2596,Z2596⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3873,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z1233 u84 84),Z5455,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z2792 62),(R Z7159 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z628,Z4992,Z628,Z628⟩,⟨Z1499,Z5617,Z1499,Z1499⟩,⟨Z2250,(R Z6544 u28 28),Z2250,Z2250⟩,⟨(R u121 Z3060 121),Z7455,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z794,(R (R Z5102 u20 20) u84 84),Z794,Z794⟩,⟨Z1706,(R (R Z5752 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u126 Z2384 126),Z6785,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,Z7708,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z5242,Z1109,Z1109⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6024 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2634,Z7005,Z2634,Z2634⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4913 u20 20) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R Z5498 u63 63) u127 127),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2163,Z6313,Z2163,Z2163⟩,⟨(R (R Z2874 u103 103) u117 117),Z7244,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨Z1584,Z5657,Z1584,Z1584⟩,⟨Z2273,Z6628,Z2273,Z2273⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7485,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5127 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1750,(R (R Z5778 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2428,(R Z6839 u28 28),Z2428,Z2428⟩,⟨Z3472,(R (R Z7752 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3784,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z6104 u74 74),Z1960,Z1960⟩,⟨Z2669,(R Z7060 u74 74),Z2669,Z2669⟩⟩,⟨⟨(R Z519 u3 3),Z4931,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1372,(R (R Z5531 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2208,Z6392,Z2208,Z2208⟩,⟨(R Z2926 u116 116),Z7279,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5041 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5693,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2304,Z6715,Z2304,Z2304⟩,⟨(R u126 Z3304 126),(R Z7578 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1773,(R (R Z5816 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u104 Z2482 104),Z6865,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3531,Z7783,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z292,Z3829,Z292,Z292⟩,⟨Z1182,(R (R Z5312 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u104 Z2068 104),Z6184,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u53 Z2735 53),(R (R Z7097 u28 28) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u12 Z557 12),Z4970,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u90 Z1421 90),(R (R Z5580 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2232,Z6464,Z2232,Z2232⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7393 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5070 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u94 94),Z5718,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2346,(R Z6747 u74 74),Z2346,Z2346⟩,⟨Z3351,(R Z7630 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1820,Z5860,Z1820,Z1820⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6890 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3613,Z7831,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1081,Z5223,Z1081,Z1081⟩,⟨(R u104 Z1862 104),Z5972,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6938,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3877,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5472 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2117 121),Z6268,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2815 126),(R Z7169 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z635,Z5000,Z635,Z635⟩,⟨(R u62 Z1515 62),(R (R Z5624 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2254,Z6572,Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),Z7460,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z804,(R (R Z5112 u20 20) u84 84),Z804,Z804⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z6790,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨Z1933,Z6040,Z1933,Z1933⟩,⟨Z2656,(R Z7038 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4918 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R (R Z5508 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R Z2185 u74 74) u122 122),Z6325,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z2878,(R Z7250 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z663,Z5021,Z663,Z663⟩,⟨Z1600,Z5663,Z1600,Z1600⟩,⟨Z2280,Z6652,Z2280,Z2280⟩,⟨(R u62 Z3193 62),Z7508,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5131 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5789,Z1754,Z1754⟩,⟨(R (R Z2448 u103 103) u127 127),Z6848,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3500,(R Z7765 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z259,Z3800,Z259,Z259⟩,⟨(R u7 Z1149 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1965 104),(R Z6120 u74 74),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2677,(R Z7067 u74 74),Z2677,Z2677⟩⟩,⟨⟨Z538,Z4952,Z538,Z538⟩,⟨Z1376,Z5544,Z1376,Z1376⟩,⟨Z2216,(R Z6412 u28 28),Z2216,Z2216⟩,⟨(R u57 Z2945 57),Z7293,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5056 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5699,Z1638,Z1638⟩,⟨Z2313,Z6720,Z2313,Z2313⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5152 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1790 u3 3),Z5826,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u104 Z2489 104),(R Z6872 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R Z7796 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1206,Z5428,Z1206,Z1206⟩,⟨(R u104 Z2072 104),Z6200,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R u53 Z2743 53) u61 61),(R (R (R Z7135 u28 28) u74 74) u116 116),(R (R u53 Z2743 53) u61 61),(R (R u53 Z2743 53) u61 61)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4978 u63 63) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5589,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨Z3018,Z7430,Z3018,Z3018⟩⟩,⟨⟨Z754,(R (R Z5089 u20 20) u84 84),Z754,Z754⟩,⟨(R u1 Z1672 1),Z5726,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2354 62),(R Z6754 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z7648 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1827,(R (R Z5867 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2547 121),(R Z6894 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7851 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3713,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1089,Z5232,Z1089,Z1089⟩,⟨(R u53 Z1879 53),Z5988,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2617,Z6955,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4904 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5476,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R Z6288 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2825,Z7191,Z2825,Z2825⟩⟩,⟨⟨Z644,Z5005,Z644,Z644⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨(R u12 Z2258 12),Z6592,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3104,Z7468,Z3104,Z3104⟩⟩,⟨⟨Z808,(R (R Z5116 u20 20) u84 84),Z808,Z808⟩,⟨Z1736,Z5765,Z1736,Z1736⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3445,(R Z7735 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z5258,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1949,Z6056,Z1949,Z1949⟩,⟨(R Z2660 u116 116),(R Z7045 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4923,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,Z5512,Z1359,Z1359⟩,⟨Z2189,(R Z6344 u116 116),Z2189,Z2189⟩,⟨(R Z2900 u64 64),Z7261,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z680,Z5029,Z680,Z680⟩,⟨(R Z1604 u127 127),Z5673,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2290 u76 76),Z6672,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3198 126),(R Z7522 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5136 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5799,Z1758,Z1758⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6854 u116 116),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3506,Z7769,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3806,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1165 71),(R (R Z5291 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1975,(R Z6136 u74 74),Z1975,Z1975⟩,⟨(R Z2689 u20 20),(R (R Z7072 u28 28) u74 74),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4959,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1384,Z5553,Z1384,Z1384⟩,⟨Z2221,Z6428,Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z7300,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5061 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R Z5706 u63 63) u127 127),Z1649,Z1649⟩,⟨(R Z2320 u61 61),(R Z6735 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R Z5157 u20 20) u84 84),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1799,(R (R Z5837 u63 63) u127 127),Z1799,Z1799⟩,⟨(R u104 Z2497 104),(R Z6881 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3572,Z7812,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1217,Z5434,Z1217,Z1217⟩,⟨(R u104 Z2076 104),Z6220,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u62 (R u53 Z2777 53) 62),(R (R Z7143 u74 74) u116 116),(R u62 (R u53 Z2777 53) 62),(R u62 (R u53 Z2777 53) 62)⟩⟩,⟨⟨Z609,Z4982,Z609,Z609⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨Z2242,Z6504,Z2242,Z2242⟩,⟨(R u57 Z3032 57),(R Z7445 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5093 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1692 65),Z5732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2362 62),Z6760,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,(R Z7665 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z1054,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),Z1054,Z1054⟩,⟨Z1834,Z5886,Z1834,Z1834⟩,⟨Z2572,(R (R Z6899 u74 74) u116 116),Z2572,Z2572⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1848,Z5918,Z1848,Z1848⟩,⟨Z2585,Z6923,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5452,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6240,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u62 Z2787 62),(R Z7154 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z623 u5 5),Z4989,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1496 u94 94),Z5608,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2247,(R Z6528 u116 116),Z2247,Z2247⟩,⟨(R u121 Z3048 121),(R Z7452 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z782,(R (R Z5099 u20 20) u84 84),Z782,Z782⟩,⟨(R u65 Z1701 65),(R (R Z5742 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2377 126),(R Z6777 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R (R Z7695 u28 28) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z5238,Z1103,Z1103⟩,⟨(R (R Z1919 u69 69) u103 103),Z6008,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2626,Z6988,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4910 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1316 90),Z5488,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2157,Z6305,Z2157,Z2157⟩,⟨(R Z2850 u63 63),Z7211,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z651 u69 69),Z5012,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1580,(R (R Z5651 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2269,Z6616,Z2269,Z2269⟩,⟨(R Z3120 u122 122),(R Z7477 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5124 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5772,Z1744,Z1744⟩,⟨(R Z2425 u63 63),Z6825,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3456,(R (R Z7746 u28 28) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3778,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),Z6080,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2665,(R Z7054 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u12 Z453 12),Z4928,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1368,(R (R Z5520 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2202,(R Z6364 u28 28),Z2202,Z2202⟩,⟨(R u104 Z2914 104),Z7274,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5036,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1614,(R (R Z5686 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2295,(R Z6712 u116 116),Z2295,Z2295⟩,⟨(R u126 Z3301 126),Z7561,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5142 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,(R (R Z5810 u63 63) u127 127),Z1763,Z1763⟩,⟨(R Z2477 u64 64),(R Z6861 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3524,Z7779,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R u71 Z1174 71),Z5304,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z6172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u53 Z2729 53),(R (R Z7080 u74 74) u116 116),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u12 Z551 12),Z4967,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1391,Z5572,Z1391,Z1391⟩,⟨Z2226,Z6452,Z2226,Z2226⟩,⟨(R u121 Z2961 121),(R Z7353 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5066 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u94 94),Z5714,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2342,(R Z6741 u74 74),Z2342,Z2342⟩,⟨Z3335,Z7617,Z3335,Z3335⟩⟩,⟨⟨Z961,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5852 u63 63) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2507,(R Z6887 u74 74),Z2507,Z2507⟩,⟨Z3609,Z7827,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3674,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1078,Z5219,Z1078,Z1078⟩,⟨(R u104 Z1855 104),(R Z5960 u74 74),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2605,Z6932,Z2605,Z2605⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R Z1234 u84 84),Z5457,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6256 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2809 126),(R (R Z7161 u74 74) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z629,Z4993,Z629,Z629⟩,⟨(R u62 Z1504 62),Z5618,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2251 12),(R Z6556 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3069 u127 127),Z7457,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z798,(R (R Z5103 u20 20) u84 84),Z798,Z798⟩,⟨Z1712,Z5754,Z1712,Z1712⟩,⟨(R u126 Z2386 126),Z6786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7710 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z5244,Z1114,Z1114⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6028,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2651,Z7006,Z2651,Z2651⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4914 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5502 u63 63) u127 127),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2164,Z6316,Z2164,Z2164⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7246 u116 116),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z655,Z5018,Z655,Z655⟩,⟨Z1585,Z5658,Z1585,Z1585⟩,⟨Z2274,Z6632,Z2274,Z2274⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7486 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5128 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R (R Z5782 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2431,(R Z6840 u28 28),Z2431,Z2431⟩,⟨Z3488,(R Z7753 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3789,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1961 104),(R Z6108 u74 74),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2671,(R Z7061 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z531,Z4934,Z531,Z531⟩,⟨Z1373,Z5537,Z1373,Z1373⟩,⟨Z2210,Z6400,Z2210,Z2210⟩,⟨(R u57 Z2939 57),Z7287,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1630 u64 64),Z5695,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2306,Z6716,Z2306,Z2306⟩,⟨(R u126 Z3305 126),(R Z7588 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5148 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1787 u3 3),Z5817,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u104 Z2485 104),(R Z6867 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3533,(R Z7792 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1197,Z5418,Z1197,Z1197⟩,⟨(R u104 Z2069 104),Z6188,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u53 Z2738 53),(R (R Z7126 u74 74) u116 116),(R u53 Z2738 53),(R u53 Z2738 53)⟩⟩,⟨⟨(R u12 Z559 12),Z4971,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u90 Z1424 90),(R (R Z5585 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2233,Z6468,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5071 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5719,Z1659,Z1659⟩,⟨Z2347,Z6749,Z2347,Z2347⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5172 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1821,(R (R Z5861 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u121 Z2535 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7832 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5227,Z1082,Z1082⟩,⟨(R Z1868 u116 116),Z5976,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2611 u122 122),Z6939,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3878,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5473,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2119 121),Z6272,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2816 126),(R (R Z7170 u74 74) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z637,(R (R Z5001 u63 63) u127 127),Z637,Z637⟩,⟨(R u62 Z1516 62),Z5625,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2255 12),Z6576,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7461,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5113 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,(R (R Z5760 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R Z6791 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,(R Z7732 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1123 u94 94),Z5251,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1934,Z6044,Z1934,Z1934⟩,⟨Z2657,(R Z7042 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4919 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z5509,Z1353,Z1353⟩,⟨(R (R Z2186 u74 74) u122 122),Z6328,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z2882,(R Z7253 u28 28),Z2882,Z2882⟩⟩,⟨⟨Z666,Z5022,Z666,Z666⟩,⟨(R Z1601 u127 127),Z5665,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2282,Z6660,Z2282,Z2282⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7510 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5132 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5794,Z1755,Z1755⟩,⟨(R Z2449 u103 103),Z6849,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3501,(R (R Z7766 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z262,Z3801,Z262,Z262⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1966 104),(R Z6124 u74 74),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2678,(R Z7068 u74 74),Z2678,Z2678⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4955,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1377,(R (R Z5550 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2217,Z6416,Z2217,Z2217⟩,⟨(R (R u57 Z2948 57) u61 61),Z7294,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5058 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z5700,Z1639,Z1639⟩,⟨(R Z2316 u61 61),(R Z6731 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,(R Z7593 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5154 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1791 u3 3),(R (R Z5827 u63 63) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u104 Z2491 104),Z6878,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3547,Z7799,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3840,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1207 u20 20),Z5429,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2073 104),Z6204,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R u53 Z2744 53) u61 61),(R Z7137 u74 74),(R (R u53 Z2744 53) u61 61),(R (R u53 Z2744 53) u61 61)⟩⟩,⟨⟨Z599,Z4979,Z599,Z599⟩,⟨Z1447,Z5591,Z1447,Z1447⟩,⟨Z2239,(R Z6488 u116 116),Z2239,Z2239⟩,⟨(R u57 Z3020 57),(R Z7432 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z758,(R (R Z5090 u20 20) u84 84),Z758,Z758⟩,⟨(R u1 Z1677 1),Z5729,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2356 62),Z6755,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,(R (R Z7650 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z1034,(R (R Z5178 u20 20) u84 84),Z1034,Z1034⟩,⟨Z1828,(R (R Z5868 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2548 121),(R Z6895 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7852 u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z1098,(R (R Z5234 u63 63) u127 127),Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5992 u28 28),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2619,(R Z6957 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4906 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6292,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2826 53),(R Z7192 u28 28),(R u53 Z2826 53),(R u53 Z2826 53)⟩⟩,⟨⟨(R Z646 u69 69),Z5006,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1574,Z5635,Z1574,Z1574⟩,⟨Z2259,(R Z6596 u116 116),Z2259,Z2259⟩,⟨Z3107,Z7470,Z3107,Z3107⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5118 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1739,Z5766,Z1739,Z1739⟩,⟨Z2402,Z6810,Z2402,Z2402⟩,⟨Z3446,(R Z7737 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3761,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1128 u94 94),Z5260,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1950 u40 40),Z6060,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2661 u116 116),(R Z7046 u74 74),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4924,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,Z5513,Z1360,Z1360⟩,⟨Z2194,Z6348,Z2194,Z2194⟩,⟨(R (R Z2902 u40 40) u64 64),Z7264,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z693,Z5030,Z693,Z693⟩,⟨(R Z1605 u127 127),Z5678,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2291 u76 76),(R Z6696 u116 116),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3201 126),Z7535,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,Z5800,Z1759,Z1759⟩,⟨Z2454,Z6855,Z2454,Z2454⟩,⟨Z3517,Z7772,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1167 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z6144 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2690 u20 20),(R Z7073 u74 74),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R Z545 u67 67),Z4961,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1387,(R (R Z5558 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2222,Z6436,Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z7303,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5062 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1650,(R (R Z5707 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2328,(R Z6737 u74 74),Z2328,Z2328⟩,⟨Z3323,Z7598,Z3323,Z3323⟩⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5158 u20 20) u84 84),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1805,(R (R Z5842 u63 63) u127 127),Z1805,Z1805⟩,⟨(R u104 Z2498 104),(R Z6883 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3579,(R Z7813 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,Z5436,Z1222,Z1222⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6224,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u62 (R u53 Z2780 53) 62),(R Z7144 u74 74),(R u62 (R u53 Z2780 53) 62),(R u62 (R u53 Z2780 53) 62)⟩⟩,⟨⟨Z615,Z4983,Z615,Z615⟩,⟨(R Z1469 u61 61),Z5599,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2243,Z6508,Z2243,Z2243⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z773,(R (R Z5094 u20 20) u84 84),Z773,Z773⟩,⟨(R u65 Z1694 65),Z5735,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2364 62),Z6761,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,(R Z7671 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z1060,(R (R Z5184 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1838,Z5890,Z1838,Z1838⟩,⟨Z2576,(R Z6900 u74 74),Z2576,Z2576⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z1849 104),Z5930,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2586,Z6924,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1230 u84 84),(R (R Z5453 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨(R u62 Z2789 62),(R (R Z7156 u74 74) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4990 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1497 u94 94),Z5609,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2248,Z6532,Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z7453,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z787,(R (R Z5100 u20 20) u84 84),Z787,Z787⟩,⟨(R u65 Z1703 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),Z6782,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,Z7701,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6016,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2631,(R Z6990 u116 116),Z2631,Z2631⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4911 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5493 u63 63) u127 127),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2159,Z6308,Z2159,Z2159⟩,⟨Z2858,(R Z7217 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z652,Z5013,Z652,Z652⟩,⟨Z1581,(R (R Z5652 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2270,Z6620,Z2270,Z2270⟩,⟨(R (R Z3121 u116 116) u122 122),Z7483,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5125 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R (R Z5773 u63 63) u127 127),Z1746,Z1746⟩,⟨(R Z2426 u63 63),(R Z6827 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3469,(R Z7750 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3780,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1956,Z6092,Z1956,Z1956⟩,⟨Z2667,(R Z7055 u74 74),Z2667,Z2667⟩⟩,⟨⟨Z493,Z4929,Z493,Z493⟩,⟨Z1369,Z5525,Z1369,Z1369⟩,⟨Z2206,Z6368,Z2206,Z2206⟩,⟨(R u104 Z2920 104),(R Z7276 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5039,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1627 u28 28),Z5691,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2297,(R Z6713 u74 74),Z2297,Z2297⟩,⟨(R u126 Z3302 126),(R Z7562 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5145 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1764,Z5814,Z1764,Z1764⟩,⟨(R (R Z2479 u40 40) u64 64),Z6862,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3527,(R Z7780 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z290,Z3827,Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),Z6176,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u53 Z2731 53),(R Z7081 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u12 Z553 12),Z4968,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1392,Z5575,Z1392,Z1392⟩,⟨Z2228,(R Z6456 u28 28),Z2228,Z2228⟩,⟨(R u121 Z2962 121),Z7366,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5067 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u94 94),Z5715,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2344,(R Z6744 u74 74),Z2344,Z2344⟩,⟨Z3337,Z7627,Z3337,Z3337⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5169 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5854,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z2509 57),(R Z6888 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7828 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R (R Z5221 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1857 104),Z5964,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6933,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5463 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6260,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2812 126),(R Z7167 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z631,Z4995,Z631,Z631⟩,⟨(R u62 Z1509 62),Z5619,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2252 12),(R Z6560 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3071,Z7458,Z3071,Z3071⟩⟩,⟨⟨Z799,(R (R Z5107 u20 20) u84 84),Z799,Z799⟩,⟨Z1723,Z5755,Z1723,Z1723⟩,⟨(R u126 Z2388 126),Z6787,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7719,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1115,Z5245,Z1115,Z1115⟩,⟨Z1924,(R Z6032 u74 74),Z1924,Z1924⟩,⟨Z2652,Z7012,Z2652,Z2652⟩⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5506,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2173,Z6320,Z2173,Z2173⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z7248 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨Z1590,Z5661,Z1590,Z1590⟩,⟨Z2276,Z6644,Z2276,Z2276⟩,⟨(R u62 Z3191 62),(R Z7488 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5129 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R (R Z5787 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2434,(R Z6844 u28 28),Z2434,Z2434⟩,⟨Z3489,(R (R Z7757 u28 28) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3795,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5278,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1962 104),(R Z6112 u74 74),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2672,(R Z7064 u74 74),Z2672,Z2672⟩⟩,⟨⟨Z532,Z4935,Z532,Z532⟩,⟨Z1374,(R (R Z5541 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2212,Z6404,Z2212,Z2212⟩,⟨(R u57 Z2940 57),(R Z7288 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5046 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5696,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2308,Z6717,Z2308,Z2308⟩,⟨(R u126 Z3306 126),(R Z7589 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5150 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1788 u3 3),Z5821,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2487,Z6868,Z2487,Z2487⟩,⟨Z3534,Z7793,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3832,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1203 u20 20),Z5423,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2070 104),Z6192,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R u53 Z2740 53) u61 61),(R (R Z7128 u28 28) u74 74),(R (R u53 Z2740 53) u61 61),(R (R u53 Z2740 53) u61 61)⟩⟩,⟨⟨(R u12 Z561 12),Z4972,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1427,(R (R Z5586 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2236,Z6472,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7419,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R (R Z5724 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2348,Z6751,Z2348,Z2348⟩,⟨Z3353,Z7639,Z3353,Z3353⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5173 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1822,(R (R Z5862 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2541 121),(R Z6892 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7838 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z5229,Z1087,Z1087⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R (R Z2612 u116 116) u122 122),Z6940,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z3879,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5474,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2121 121),Z6280,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2818 126),Z7173,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z638,Z5002,Z638,Z638⟩,⟨(R u62 Z1520 62),Z5630,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,Z6580,Z2256,Z2256⟩,⟨(R (R Z3097 u28 28) u64 64),Z7464,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1734,Z5761,Z1734,Z1734⟩,⟨(R u126 Z2394 126),Z6794,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R Z7733 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),Z5256,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1945 u40 40),Z6048,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2658,(R (R Z7043 u28 28) u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1355,Z5510,Z1355,Z1355⟩,⟨(R (R Z2187 u74 74) u122 122),Z6336,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z2885,(R Z7254 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z675,Z5023,Z675,Z675⟩,⟨(R Z1602 u127 127),Z5670,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2285,Z6664,Z2285,Z2285⟩,⟨(R u126 Z3195 126),Z7518,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5133 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R (R Z5795 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R Z2451 u103 103) u127 127),Z6852,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3503,(R Z7767 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z267,Z3803,Z267,Z267⟩,⟨(R u71 Z1161 71),Z5289,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1968,(R Z6128 u74 74),Z1968,Z1968⟩,⟨Z2680,(R Z7069 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4957,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1378,Z5551,Z1378,Z1378⟩,⟨Z2219,Z6420,Z2219,Z2219⟩,⟨(R u121 Z2954 121),Z7298,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5059 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R Z5701 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2318 u61 61),(R Z6732 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3320,(R Z7594 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z917,(R (R Z5155 u20 20) u84 84),Z917,Z917⟩,⟨Z1793,(R (R Z5831 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2493,(R Z6879 u116 116),Z2493,Z2493⟩,⟨Z3548,(R Z7801 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3854,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1210,(R (R Z5430 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u104 Z2074 104),Z6208,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2772,(R Z7141 u74 74),Z2772,Z2772⟩⟩,⟨⟨Z605,Z4980,Z605,Z605⟩,⟨Z1450,Z5596,Z1450,Z1450⟩,⟨Z2240,Z6492,Z2240,Z2240⟩,⟨(R u57 Z3021 57),(R Z7442 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z762,(R (R Z5091 u20 20) u84 84),Z762,Z762⟩,⟨(R u1 Z1678 1),Z5730,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2358 62),Z6756,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z7659,Z3373,Z3373⟩⟩,⟨⟨(R Z1044 u5 5),(R (R Z5180 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1832,(R (R Z5872 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2556 u117 117),(R Z6897 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z5235,Z1100,Z1100⟩,⟨(R u53 Z1888 53),Z5996,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2620,(R Z6961 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4907 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2828 53),Z7193,(R u53 Z2828 53),(R u53 Z2828 53)⟩⟩,⟨⟨(R Z647 u69 69),Z5009,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1577 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u12 Z2260 12),Z6600,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3116,Z7471,Z3116,Z3116⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5119 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1740,(R (R Z5767 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2403,Z6818,Z2403,Z2403⟩,⟨Z3447,(R Z7738 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R u104 Z1951 104),Z6068,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2662 u116 116),(R Z7047 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4925,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,Z5514,Z1361,Z1361⟩,⟨Z2196,Z6352,Z2196,Z2196⟩,⟨(R (R Z2904 u40 40) u64 64),Z7265,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5031,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1606,(R (R Z5679 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2292 u76 76),Z6700,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3202 126),Z7538,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z859,(R (R Z5138 u20 20) u84 84),Z859,Z859⟩,⟨Z1760,(R (R Z5801 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2458,Z6856,Z2458,Z2458⟩,⟨Z3519,(R Z7774 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3823,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1169 71),Z5300,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z6148 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2692 u20 20),(R Z7074 u74 74),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u12 Z547 12),Z4964,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1388,Z5561,Z1388,Z1388⟩,⟨Z2223,Z6440,Z2223,Z2223⟩,⟨(R u121 Z2958 121),(R Z7305 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5063 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1651,Z5709,Z1651,Z1651⟩,⟨Z2334,(R (R Z6738 u28 28) u74 74),Z2334,Z2334⟩,⟨Z3325,(R Z7603 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5159 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5846 u63 63) u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2499,(R Z6884 u74 74),Z2499,Z2499⟩,⟨Z3589,(R Z7815 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1223,(R (R Z5442 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z6228 u116 116),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u62 (R u53 Z2781 53) 62),(R Z7146 u74 74),(R u62 (R u53 Z2781 53) 62),(R u62 (R u53 Z2781 53) 62)⟩⟩,⟨⟨Z618,Z4984,Z618,Z618⟩,⟨(R Z1470 u61 61),Z5601,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,⟨(R u57 Z3034 57),(R Z7449 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z774,(R (R Z5095 u20 20) u84 84),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2365 62),(R Z6762 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3382,(R Z7683 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z1070 u69 69),(R (R Z5185 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1839 u40 40),Z5902,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2581,Z6902,Z2581,Z2581⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42663 ok42663)
