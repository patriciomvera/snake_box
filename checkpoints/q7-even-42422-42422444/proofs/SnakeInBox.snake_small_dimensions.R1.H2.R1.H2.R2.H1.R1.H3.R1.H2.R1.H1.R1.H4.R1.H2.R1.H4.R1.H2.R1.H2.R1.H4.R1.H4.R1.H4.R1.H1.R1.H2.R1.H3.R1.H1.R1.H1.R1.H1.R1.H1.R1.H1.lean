import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29935 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (node (lf 819750800968704162) (lf 1130525562193559572) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1679437) (lf 8191264200311683235902) (lf 1679437) (lf 1679437)) (lf 62129454063665)) (node (node (lf 1695889) (lf 9150539922645040398388) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 855777395541000234) (lf 1433647) (lf 1433647)) (lf 121510599237781) (lf 2105565)) (node (node (lf 270359) (lf 131955757547606) (lf 270359) (lf 270359)) (node (lf 135802505322663) (lf 675616915288408076) (lf 135802505322663) (lf 135802505322663)) (lf 6510321693) (lf 3506491)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 999881587628425238) (lf 13624729795) (lf 13624729795)) (lf 108203214782563847118798886) (lf 3506553))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1130534358420930582) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097415308) (lf 8191327257303536304202) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007267)) (node (node (lf 9731940489) (lf 131953610063926) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1130525564072607792) (lf 12819226795) (lf 12819226795)) (lf 122610110881943) (lf 3252619)) (node (node (lf 3959660571) (lf 1966192) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 5903633724897170210836) (lf 1531963) (lf 1531963)) (lf 123160269340830) (lf 3375437)) (node (node (lf 2885984291) (lf 138001460928574) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 792721500716531744) (lf 15369609413) (lf 15369609413)) (lf 66528037642343) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 8855355984270085161004) (lf 13221666949) (lf 13221666949)) (node (lf 96768365985928) (lf 1130494776672829472) (lf 96768365985928) (lf 96768365985928)) (lf 16040714439) (lf 2007221)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 138001997496390) (lf 132503030833321) (lf 132503030833321)) (lf 66526963769431) (lf 3326221)) (node (node (lf 85837127663781805736280084) (lf 9150621000632472748108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 6493947550754970746902) (lf 4094124061) (lf 4094124061)) (lf 1153045214430691488) (lf 3473755)) (node (node (lf 99517413499043) (lf 137997836746760) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893165251) (lf 87967910199328) (lf 13893165251) (lf 13893165251)) (lf 925805) (lf 131951865233436))) (node (node (node (lf 112711552868493) (lf 136350985551916) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124898341) (lf 1130514568150859812) (lf 33538124898341) (lf 33538124898341)) (lf 14430150867) (lf 13872496543863466164312)) (node (node (lf 954862087519248516) (lf 131953878499386) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915996881045) (lf 138004682096744) (lf 103915996881045) (lf 103915996881045)) (lf 1117015867454570708) (lf 3490077)) (node (node (lf 2214846487) (lf 9150621005030519259220) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 7969786155846221561878) (lf 105015911309471) (lf 105015911309471)) (lf 107598678076773038304034852) (lf 3506539)) (node (node (lf 8412526037914533249156) (lf 1130512367516958732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118760544960648) (lf 8191327239711350259754) (lf 118760544960648) (lf 118760544960648)) (lf 1957999) (lf 126454307012636)))) (node (node (node (node (lf 548883) (lf 8412634124301227360296) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 1130493676490096662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388872717) (lf 8781650082664010203198) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731837104)) (node (node (lf 113261375897744) (lf 126455917625396) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449485359) (lf 1130514568553513002) (lf 7449485359) (lf 7449485359)) (lf 9002984002601856041108) (lf 1941725)) (node (node (lf 729111) (lf 126458870415456) (lf 729111) (lf 729111)) (node (lf 135252682399894) (lf 6493974566855176880140) (lf 135252682399894) (lf 135252682399894)) (lf 15101305045) (lf 3277119)) (node (node (lf 6509830173) (lf 136354475212896) (lf 6509830173) (lf 6509830173)) (node (lf 15235375299) (lf 7231844337501482516506) (lf 15235375299) (lf 15235375299)) (lf 127008828350631) (lf 3391869))) (node (node (node (lf 2483134469) (lf 7527109346167288709164) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 1130496975293464602) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 8781650096957661364312) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 11879456905) (lf 8265060179407863906358) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1130512370872401982) (lf 16040583343) (lf 16040583343)) (lf 118211661586583) (lf 3350935)) (node (node (lf 102815008792731) (lf 8486457149184428113996) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 7969687075554907602964) (lf 34638576050203) (lf 34638576050203)) (lf 1843297) (lf 3211601)) (node (node (lf 15235063971) (lf 1130480481410842632) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 7305793446681575456800) (lf 15369543813) (lf 15369543813)) (lf 66527500738601) (lf 7527091322972686172188))) (node (node (node (lf 9731907717) (lf 8412670155297269645356) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 1130511269347491872) (lf 102816082665643) (lf 102816082665643)) (lf 12396716473473078771788) (lf 7986798679)) (node (node (lf 99516339626131) (lf 1523770) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080961229026328744) (lf 138002265931850) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6510288981) (lf 3260687)) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 6493974572352735019030) (lf 12685107381) (lf 12685107381)) (lf 843875) (lf 3514795)) (node (node (lf 95119098552453) (lf 1130534357481406472) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 8781650066171335786528) (lf 15503843527) (lf 15503843527)) (lf 7584194661) (lf 8265060165114212745244))) (node (node (node (lf 112711552966797) (lf 112162266251316) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238057828838834188) (lf 1130496976098770982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14430134419) (lf 136905708437720)) (node (node (lf 100615985488019) (lf 126457528238156) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098981675319459988) (lf 5903633718300100444168) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6375956507) (lf 3227943)) (node (node (lf 6375596059) (lf 136353669906516) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 855766399552307222) (lf 105015575691422) (lf 105015575691422)) (lf 1099008066820260004) (lf 3441009)) (node (node (lf 56628540153895) (lf 1130534357749841932) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996995) (lf 7969885249331675054128) (lf 5167996995) (lf 5167996995)) (lf 7449927759) (lf 98967321215016)))) (node (node (node (node (lf 1335429) (lf 8412670153098246389800) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1130507970141470742) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 8781560013969997512772) (lf 130305886871749) (lf 130305886871749)) (lf 140753663525040)) (node (node (lf 3288473613) (lf 7896044233139708969014) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 138000118644778) (lf 4228243495) (lf 4228243495)) (lf 52232775721031) (lf 17249018097)) (node (node (lf 172041) (lf 126459138850916) (lf 172041) (lf 172041)) (node (lf 8120623157) (lf 738667311682322444) (lf 8120623157) (lf 8120623157)) (lf 14832803997) (lf 3178821)) (node (node (lf 88521290514576) (lf 136354743648356) (lf 88521290514576) (lf 88521290514576)) (node (lf 11953868503918561476612) (lf 7969714100451206758426) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1108016365720846534) (lf 3506557))) (node (node (node (lf 9463472261) (lf 117659287601196) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 1130512368456482842) (lf 92919941079177) (lf 92919941079177)) (lf 7449731147) (lf 1126035163149254866)) (node (node (lf 1812127763) (lf 8855446061760190873654) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 1130525565012131902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9076798002144061571222) (lf 3383707)) (node (node (lf 102265185861787) (lf 117661435084876) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911211163) (lf 7969714097152671875092) (lf 105015911211163) (lf 105015911211163)) (lf 53332287299617) (lf 3375445)) (node (node (lf 1017906985415508131) (lf 1130491476527284232) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125908377182341) (lf 7453376406470775062560) (lf 125908377182341) (lf 125908377182341)) (lf 7449894987) (lf 7527109337371195686940))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 102266259734699) (lf 1130525562998865952) (lf 102266259734699) (lf 102266259734699)) (lf 12396716473473078771728) (lf 16712130775)) (node (node (lf 117108525670533) (lf 8412670162993851039802) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961228892078224) (lf 1130534361910591562) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14564384981) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 117661971955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 8191075027137100775446) (lf 12685058205) (lf 12685058205)) (lf 15504007363) (lf 3457381)) (node (node (lf 125905424130181) (lf 720652914045222924) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575865442498) (lf 8781442902787499622436) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7315693613) (lf 8265096193911231774748))) (node (node (node (lf 918828892453732493) (lf 126455917625396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915460059301) (lf 1130512369261789222) (lf 103915460059301) (lf 103915460059301)) (lf 102762974726248130400632852) (lf 761917)) (node (node (lf 117658348609682) (lf 117661971955796) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228309015) (lf 7969714090555602108424) (lf 4228309015) (lf 4228309015)) (lf 1558296054108602394) (lf 3260715)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 891795194960723990) (lf 5570601027) (lf 5570601027)) (lf 1892455) (lf 3391859)) (node (node (lf 10847144912193109418018) (lf 1130493676355878932) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 999895880608383024) (lf 614467) (lf 614467)) (lf 131957436235982) (lf 100066832859176)))) (node (node (node (node (lf 1597603) (lf 136350717116456) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 137998776270870) (lf 2751782921) (lf 2751782921)) (node (lf 990904631520952460) (lf 909835981749305414) (lf 990904631520952460) (lf 990904631520952460)) (lf 811059)) (node (node (lf 5435957257) (lf 112162400469046) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 1130512369932877872) (lf 11879702695) (lf 11879702695)) (lf 122610110882003) (lf 3162371)) (node (node (lf 729121) (lf 131956831289446) (lf 729121) (lf 729121)) (node (lf 434217) (lf 8781442889593360089100) (lf 434217) (lf 434217)) (lf 123710025162959) (lf 3227975)) (node (node (lf 123156108132496) (lf 137999045009434) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369543875) (lf 765699904562872352) (lf 15369543875) (lf 15369543875)) (lf 1108016365720617126) (lf 8264898035527627112476))) (node (node (node (lf 10000375941) (lf 131952938975276) (lf 10000375941) (lf 10000375941)) (node (lf 96768366002340) (lf 1130525562596212762) (lf 96768366002340) (lf 96768366002340)) (lf 13893198023) (lf 958517)) (node (node (lf 10403111059) (lf 112162668904506) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 138001863278660) (lf 97318524526761) (lf 97318524526761)) (lf 1777753) (lf 3178765)) (node (node (lf 18143888236565) (lf 8486529206778466173004) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998013082) (lf 972858889278717972) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1153045214564942040) (lf 3490133)) (node (node (lf 55528894341157) (lf 1130500272620437512) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229558850871362) (lf 909815091028377632) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1630363545496207402) (lf 117658213859356))) (node (node (node (lf 9887797112474236461060) (lf 9150611975841031946284) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941055131685) (lf 1130496975964553252) (lf 26941055131685) (lf 26941055131685)) (lf 696403) (lf 16577650871)) (node (node (lf 954848892909928580) (lf 9150611983537613340730) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482805) (lf 1130525566756962392) (lf 1482805) (lf 1482805)) (lf 16711885015) (lf 3195163)) (node (node (lf 8117414155484147122316) (lf 9150593983432754987092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1432179320012783646) (lf 7231916392896497319958) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 57731139018789) (lf 3359083)) (node (node (lf 125906229436549) (lf 1130496974353940492) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564237449) (lf 8191210146121038413866) (lf 14564237449) (lf 14564237449)) (lf 16175177901) (lf 8412724189696705167388))) (node (node (node (lf 647199) (lf 8855355988668131672116) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 1130525563401519142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 121510599237843) (lf 2056413)) (node (node (lf 1543675913) (lf 131955623329876) (lf 1543675913) (lf 1543675913)) (node (lf 34638307581975) (lf 7305577262904345001996) (lf 34638307581975) (lf 34638307581975)) (lf 761933) (lf 3178801)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 972859988790345750) (lf 13356277955) (lf 13356277955)) (lf 61029808365607) (lf 3252619)) (node (node (lf 127005338443943) (lf 1130507970007253012) (lf 127005338443943) (lf 127005338443943)) (node (lf 113263389532354) (lf 999895881279586352) (lf 113263389532354) (lf 113263389532354)) (lf 1974385) (lf 102265856147496))))) (node (node (node (node (node (lf 286725) (lf 131952670539816) (lf 286725) (lf 286725)) (node (lf 1035923583082487970) (lf 1130534358286712852) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535388921925) (lf 909831585313407038) (lf 44535388921925) (lf 44535388921925)) (lf 13577312605488510992464)) (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1130507971483648042) (lf 3288719403) (lf 3288719403)) (lf 119311307415701) (lf 2105533)) (node (node (lf 5972959255) (lf 136353804124246) (lf 5972959255) (lf 5972959255)) (node (lf 135801968320663) (lf 675616916899020812) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3522875)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 8781650060673777647638) (lf 14161600707) (lf 14161600707)) (lf 108203214755541699262988326) (lf 3187075))) (node (node (node (lf 2483101701) (lf 8855256905078282829868) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 1130491477735243802) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 118754235842640) (lf 1695823) (lf 1695823)) (lf 2007251)) (node (node (lf 10805715085) (lf 136351656640566) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 138000521297968) (lf 16040452267) (lf 16040452267)) (lf 135804250415303) (lf 3260675)) (node (node (lf 3959676955) (lf 2031736) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399003) (lf 7969669061156398088212) (lf 34638710399003) (lf 34638710399003)) (lf 123160269275294) (lf 3457357)) (node (node (lf 2886000675) (lf 138001997799494) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 7969786161343779700768) (lf 13758931077) (lf 13758931077)) (lf 66527500754985) (lf 7822230220953321111580))) (node (node (node (lf 13221798021) (lf 9150503889449974857772) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1130496975696117792) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 8121147495)) (node (node (lf 5704491029) (lf 126456320278586) (lf 5704491029) (lf 5704491029)) (node (lf 132503030833297) (lf 1130525565549002822) (lf 132503030833297) (lf 132503030833297)) (lf 6510288983) (lf 3162383)) (node (node (lf 85837127663781805736230924) (lf 126457528238156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074925) (lf 693636811356061718) (lf 4094074925) (lf 4094074925)) (lf 1859683) (lf 3490139)) (node (node (lf 125905692565667) (lf 1130522262853320712) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430036163) (lf 1071944679627030560) (lf 14430036163) (lf 14430036163)) (lf 893029) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 102266661453876) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 137999715794980) (lf 24741897609229) (lf 24741897609229)) (lf 14295916739) (lf 1153058410315284696)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (node (lf 134153036538020) (lf 5534689829625983565832) (lf 134153036538020) (lf 134153036538020)) (lf 6376103963) (lf 3178785)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192430) (lf 8191147084731138834454) (lf 105015844192430) (lf 105015844192430)) (lf 125909316706469) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 1130514566540247052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14497136776) (lf 8781650071668893925418) (lf 14497136776) (lf 14497136776)) (lf 7584211047) (lf 131951865233436)))) (node (node (node (node (lf 548899) (lf 8855355982071061905448) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 1130494776001740822) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1071961172301643838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507124990128)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 138000118448170) (lf 3154468903) (lf 3154468903)) (lf 9003002017000365523092) (lf 1941693)) (node (node (lf 2214764553) (lf 131956428636256) (lf 2214764553) (lf 2214764553)) (node (lf 135252212498582) (lf 7305631306099873546252) (lf 135252212498582) (lf 135252212498582)) (lf 15101305037) (lf 3309887)) (node (node (lf 10625756950164884652048) (lf 9150621013826612281444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 7305631313796454940698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351) (lf 3416479))) (node (node (node (lf 4630618117) (lf 8855274919476792344620) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 1130500273828397082) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 1071975465952804952) (lf 7449747535) (lf 7449747535)) (lf 2056419)) (node (node (lf 11879587985) (lf 8486421108292781178934) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1130514569895690302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122609976533143) (lf 3449251)) (node (node (lf 102814874558611) (lf 8855392030659290234956) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 7305631310497920057364) (lf 32439015923739) (lf 32439015923739)) (lf 53332690018385) (lf 3244369)) (node (node (lf 11476983971) (lf 1130484879457419272) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 882793493264105504) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642281) (lf 8264961085922410414108))) (node (node (node (lf 11342520453) (lf 8855392013067104190508) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431523) (lf 1130512368859136032) (lf 102815948431523) (lf 102815948431523)) (lf 12396644407632502292496) (lf 7986798647)) (node (node (lf 117108525670547) (lf 8855355991966666555450) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 1130522267282505802) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8120901717) (lf 3293455)) (node (node (lf 121506572230805) (lf 8265105231896812109908) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107373) (lf 7305631311597431685142) (lf 12685107373) (lf 12685107373)) (lf 15504023779) (lf 3375461)) (node (node (lf 125905692598437) (lf 1130484879725854732) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 1071944679627227168) (lf 15503909063) (lf 15503909063)) (lf 7584194637) (lf 8412634117704157593628))) (node (node (node (lf 774704907479523460) (lf 116560312827956) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90673421238059478307602444) (lf 1130500274633703462) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 963886882651390098) (lf 140754200461528)) (node (node (lf 118209782145171) (lf 131955086458956) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 7969669054559328321544) (lf 1499191) (lf 1499191)) (lf 5570650139) (lf 3309863)) (node (node (lf 4228112407) (lf 8412724221582542372950) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 7453367393773962166294) (lf 860289795624386718) (lf 860289795624386718)) (lf 1099004218327990436) (lf 3457393)) (node (node (lf 10846928735012546469922) (lf 1130485979774369812) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5167996995) (lf 8781541988576371720240) (lf 5167996995) (lf 5167996995)) (lf 13503521126143398363182) (lf 6863008542915004121128)))) (node (node (node (node (lf 1597573) (lf 8265105207707556298792) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 1130511268676403222) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 999906875724660804) (lf 112713566560397) (lf 112713566560397)) (lf 974947)) (node (node (lf 5435957261) (lf 8486340043499488362550) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1130534359763107882) (lf 7449468967) (lf 7449468967)) (lf 48934106488855) (lf 17249018081)) (node (node (lf 5972860937) (lf 131956697071716) (lf 5972860937) (lf 5972860937)) (node (lf 450601) (lf 765688909446594572) (lf 450601) (lf 450601)) (lf 14832738461) (lf 3195205)) (node (node (lf 1008894837821505680) (lf 131956831289446) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11953940561512599404548) (lf 8191075029336124031002) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1108016365720846502) (lf 3539325))) (node (node (node (lf 10000343173) (lf 123156845821996) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 1130514567479771162) (lf 97318121824393) (lf 97318121824393)) (lf 6375989319) (lf 991349)) (node (node (lf 10134659219) (lf 8855473083357955145782) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 138001460822078) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 102265051635858) (lf 8412724216084984234060) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126004373065261226) (lf 8191075026037589147668) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 1351717) (lf 1130493675550572552) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 891800692518862880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449698347) (lf 8264979100320919928860))) (node (node (node (lf 24740152582149) (lf 8855446056262632734764) (lf 24740152582149) (lf 24740152582149)) (node (lf 102266125508770) (lf 137999447556128) (lf 102266125508770) (lf 102266125508770)) (lf 12396716473473078755344) (lf 16712130743)) (node (node (lf 117110136348821) (lf 9150539925943575281722) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 138003608223824) (lf 3691421747) (lf 3691421747)) (lf 136903762043093) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 8412724220483030745172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 720658410730946582) (lf 12684992669) (lf 12684992669)) (lf 15504007331) (lf 3506533)) (node (node (lf 99517413499013) (lf 1130491476795719692) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564253893) (lf 8781442903887011250214) (lf 14564253893) (lf 14564253893)) (lf 7315497005) (lf 8412670146501176623132))) (node (node (node (lf 918828892453707908) (lf 131953475846196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95119232770189) (lf 1130514568285077542) (lf 95119232770189) (lf 95119232770189)) (lf 102762974708232082422267924) (lf 1711431637323710524)) (node (node (lf 117659959222418) (lf 123159530176596) (lf 117659959222418) (lf 117659959222418)) (node (lf 3691307031) (lf 8191075019440519381000) (lf 3691307031) (lf 3691307031)) (lf 1810525) (lf 3326251)) (node (node (lf 10805829783) (lf 8855464093750886432854) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 891795196571336726) (lf 5033746499) (lf 5033746499)) (lf 61029942616135) (lf 3424627)) (node (node (lf 100616656707747) (lf 1130494775867523092) (lf 100616656707747) (lf 100616656707747)) (node (lf 113813212455107) (lf 8191327243009885143088) (lf 113813212455107) (lf 113813212455107)) (lf 131957436235950) (lf 102265856147496)))) (node (node (node (node (lf 106663500726404) (lf 6715425585324827770924) (lf 106663500726404) (lf 106663500726404)) (node (lf 7046766631) (lf 1130522263792844822) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 8781560015069509140550) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13651122103079349665842)) (node (node (lf 3288604689) (lf 116560447045686) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1130514568956166192) (lf 12819243183) (lf 12819243183)) (lf 119311441748167) (lf 3187075)) (node (node (lf 729097) (lf 136354877866086) (lf 729097) (lf 729097)) (node (lf 8120606761) (lf 7453376395475658784780) (lf 8120606761) (lf 8120606761)) (lf 123710025162911) (lf 3260743)) (node (node (lf 123156108116112) (lf 137999850315814) (lf 123156108116112) (lf 123156108116112)) (node (lf 125907840311491) (lf 7231916398394055458848) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 8855193845887406506012))) (node (node (node (lf 11074117765) (lf 136350985551916) (lf 11074117765) (lf 11074117765)) (node (lf 792726454291169416) (lf 137999044902938) (lf 792726454291169416) (lf 792726454291169416)) (lf 14966972619) (lf 2040053)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 1130525565414785092) (lf 132503030849709) (lf 132503030849709)) (lf 53332287348821) (lf 3195149)) (node (node (lf 18143888236557) (lf 8855464088253328293964) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 999880487445594132) (lf 1548349) (lf 1548349)) (lf 1013431976714764448) (lf 3359067)) (node (node (lf 95119098552483) (lf 1130507969201946632) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229559387742274) (lf 8781559994178788212768) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1630363545496010794) (lf 123155772080156))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538393350187) (lf 1130500274499485732) (lf 33538393350187) (lf 33538393350187)) (lf 5704933395) (lf 1117028512710705334)) (node (node (lf 954862087519248530) (lf 125356808634426) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074931) (lf 1130534362850115672) (lf 4094074931) (lf 4094074931)) (lf 15101272277) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 123159530176596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1432179319744348190) (lf 7305703369191469744150) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 107598678076773038304280644) (lf 3391851)) (node (node (lf 6641602578041397330052) (lf 1130500272888872972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14497136836) (lf 855777394668585002) (lf 14497136836) (lf 14497136836)) (lf 15906676941) (lf 9150593952646429409308))) (node (node (node (lf 1216014783430770704) (lf 112162266251316) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 8707709976289488486540) (lf 137999850209318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 119311307530437) (lf 2056381)) (node (node (lf 188437) (lf 136353669906516) (lf 188437) (lf 188437)) (node (lf 65425170161703) (lf 7969660049559096819724) (lf 65425170161703) (lf 65425170161703)) (lf 761885) (lf 3211569)) (node (node (lf 12819095707) (lf 9150666042126304673878) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 82470352060438) (lf 13624713411) (lf 13624713411)) (lf 65428391780391) (lf 3408249)) (node (node (lf 127005875314855) (lf 1130512368053829652) (lf 127005875314855) (lf 127005875314855)) (node (lf 13826097355) (lf 1071953475720249392) (lf 13826097355) (lf 13826097355)) (lf 62129856913489) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 136350717116456) (lf 548869) (lf 548869)) (node (lf 1035927981128999074) (lf 1130488178931875862) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388921869) (lf 999903577189777470) (lf 44535388921869) (lf 44535388921869)) (lf 13577312605488510992432)) (node (node (lf 1695903) (lf 117659824472116) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 1130511270018580522) (lf 3288719399) (lf 3288719399)) (lf 9003002018649834406084) (lf 2007277)) (node (node (lf 188425) (lf 1753174) (lf 188425) (lf 188425)) (node (lf 104465886920854) (lf 7305604284502109274124) (lf 104465886920854) (lf 104465886920854)) (lf 6241820701) (lf 3211583)) (node (node (lf 8191210140627843104918) (lf 9150666047623862812768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 1071939182069088278) (lf 15235342531) (lf 15235342531)) (lf 131407143526599) (lf 3219847))) (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 1130493676758532122) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 1071975465952673872) (lf 5436465227) (lf 5436465227)) (lf 2056439)) (node (node (lf 11879456909) (lf 1490998) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1130534360165761072) (lf 12819226791) (lf 12819226791)) (lf 119311441649815) (lf 3293443)) (node (node (lf 3959644179) (lf 8265096220299510841420) (lf 3959644179) (lf 3959644179)) (node (lf 33539064422427) (lf 675621314945531924) (lf 33539064422427) (lf 33539064422427)) (lf 1008928926440472734) (lf 3490125)) (node (node (lf 11208532131) (lf 138002266234954) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 792721502327144480) (lf 15369674949) (lf 15369674949)) (lf 66528037642341) (lf 8412526031313100505116))) (node (node (node (lf 1122313) (lf 112161729380396) (lf 1122313) (lf 1122313)) (node (lf 3959791659) (lf 1130500274231050272) (lf 3959791659) (lf 3959791659)) (lf 1071978770998051014) (lf 8121147479)) (node (node (lf 5704687637) (lf 131953878499386) (lf 5704687637) (lf 5704687637)) (node (lf 132503030800529) (lf 138001997692998) (lf 132503030800529) (lf 132503030800529)) (lf 8120901719) (lf 3211535)) (node (node (lf 88521223397525) (lf 9150666036628746534988) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094074909) (lf 7969687076654419230742) (lf 4094074909) (lf 4094074909)) (lf 6913040483) (lf 3318163)) (node (node (lf 125906229436579) (lf 1130525561388253192) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 972865487422292000) (lf 15503777987) (lf 15503777987)) (lf 893005) (lf 1277980))) (node (node (node (lf 112710479093893) (lf 7822257255745224917044) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 1130525563267301412) (lf 33538393350181) (lf 33538393350181)) (lf 14295916691) (lf 140754200477940)) (node (node (lf 5838921751) (lf 123158993305676) (lf 5838921751) (lf 5838921751)) (node (lf 134153036538004) (lf 5903624711100845686792) (lf 134153036538004) (lf 134153036538004)) (lf 6241738779) (lf 3277089)) (node (node (lf 2080595991) (lf 9150666041026793046100) (lf 2080595991) (lf 2080595991)) (node (lf 105015844192414) (lf 792716004769005590) (lf 105015844192414) (lf 105015844192414)) (lf 130307497435301) (lf 3309935)) (node (node (lf 8412526040113757855876) (lf 137998105182220) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14497120392) (lf 7305793455477668479024) (lf 14497120392) (lf 14497120392)) (lf 7584211023) (lf 136349911810076)))) (node (node (node (node (lf 1161964990027153412) (lf 7896161319033439420456) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26940786663461) (lf 1130496975025029142) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939107644646129676) (lf 891820485338775620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153054011731837104)) (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1130522265135022122) (lf 4228243499) (lf 4228243499)) (lf 9003002018649834291348) (lf 1810621)) (node (node (lf 270357) (lf 136354475212896) (lf 270357) (lf 270357)) (node (lf 1107989974220062870) (lf 720652911562194956) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101304989) (lf 3350935)) (node (node (lf 123705863954589) (lf 126459138850916) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 7453205266386399789082) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3441021))) (node (node (node (lf 2483200005) (lf 112161729380396) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 1130507970409906202) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 1071978764487688286) (lf 5302214727) (lf 5302214727)) (lf 2056403)) (node (node (lf 1204243) (lf 112162400469046) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 138001460625470) (lf 1450033) (lf 1450033)) (lf 9076798002144061571270) (lf 3482023)) (node (node (lf 837756402579759250) (lf 9150539935839179931724) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11584825526706189451290) (lf 7453205263087864905748) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53332690018337) (lf 3293521)) (node (node (lf 15235080355) (lf 1130485978969063432) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 7969876233336327274528) (lf 117111747289221) (lf 117111747289221)) (lf 7449976907) (lf 8486322014807327686684))) (node (node (node (lf 11342585993) (lf 9150539918246993887276) (lf 11342585993) (lf 11342585993)) (node (lf 837765199746654370) (lf 1130514567882424352) (lf 837765199746654370) (lf 837765199746654370)) (lf 12396716465226540220432) (lf 7986667575)) (node (node (lf 117110136283283) (lf 112162668904506) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961229026328720) (lf 1130525565817438282) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8120967257) (lf 3326223)) (node (node (lf 88521223348365) (lf 8855401042256591503444) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 720658409120333846) (lf 12685107357) (lf 12685107357)) (lf 15369789635) (lf 3391845)) (node (node (lf 99517145063557) (lf 1130485979237498892) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044291) (lf 765702103586127908) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605) (lf 8486421093999130017820))) (node (node (node (lf 918820095555379332) (lf 117659824472116) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292645) (lf 1130507971215212582) (lf 97318390292645) (lf 97318390292645)) (lf 48933972254741) (lf 2056379)) (node (node (lf 118209782210711) (lf 136353133035596) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309043) (lf 8191029983444245594120) (lf 4228309043) (lf 4228309043)) (lf 1558297154291384394) (lf 3162411)) (node (node (lf 6375596055) (lf 8855446079352376918102) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 882787995705966614) (lf 1597507) (lf 1597507)) (lf 9003074083391570215076) (lf 3482023)) (node (node (lf 10847144907794660253730) (lf 1130488178797658132) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 630859) (lf 7969903263730184568880) (lf 630859) (lf 630859)) (lf 132507192058063) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 1130512368188047382) (lf 3288670247) (lf 3288670247)) (node (lf 130305886871693) (lf 8191327254005001420868) (lf 130305886871693) (lf 130305886871693)) (lf 974931)) (node (node (lf 2214731785) (lf 8855274924974350483510) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1130507971886301232) (lf 7449600047) (lf 7449600047)) (lf 65427317907527) (lf 17248952545)) (node (node (lf 729109) (lf 136354743648356) (lf 729109) (lf 729109)) (node (lf 8120623145) (lf 7305703363693911605260) (lf 8120623145) (lf 8120623145)) (lf 1826911) (lf 3162439)) (node (node (lf 123156108132508) (lf 136354877866086) (lf 123156108132508) (lf 123156108132508)) (node (lf 13758931139) (lf 720660609754202138) (lf 13758931139) (lf 13758931139)) (lf 1071983720075411622) (lf 3383707))) (node (node (node (lf 11074084997) (lf 125355869110316) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 137999044706330) (lf 97318121808009) (lf 97318121808009)) (lf 7449731143) (lf 958565)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 1130534361105285182) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 102265185853586) (lf 8855446073854818779212) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004373065261210) (lf 720657311219318804) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 12986944728738600517664) (lf 3424597)) (node (node (lf 55528357437477) (lf 1130494775062216712) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 891800694129475616) (lf 1630279) (lf 1630279)) (lf 6644391979) (lf 112160655638556))) (node (node (node (lf 42334217805837) (lf 9150593961442522431532) (lf 42334217805837) (lf 42334217805837)) (node (lf 102266259726498) (lf 1130534359092019232) (lf 102266259726498) (lf 102266259726498)) (lf 1728595) (lf 16577781975)) (node (node (lf 117110136283269) (lf 117660227125306) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 16845176912) (lf 3959857203) (lf 3959857203)) (lf 15101272279) (lf 3293463)) (node (node (lf 8117414157133615939732) (lf 8486511196778003169364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564735) (lf 8781370837496880168982) (lf 1564735) (lf 1564735)) (lf 1035953273856082082) (lf 3359079)) (node (node (lf 125906229502117) (lf 1130493675819008012) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277897) (lf 792726999885283370) (lf 13356277897) (lf 13356277897)) (lf 16175177957) (lf 8486457122796149047324))) (node (node (node (lf 253969) (lf 136351522422836) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 137999850012710) (lf 130303739125925) (lf 130303739125925)) (lf 102762974726246480931749908) (lf 2105595)) (node (node (lf 117659959279767) (lf 125358553464916) (lf 117659959279767) (lf 117659959279767)) (node (lf 34638307680295) (lf 720650714149552136) (lf 34638307680295) (lf 34638307680295)) (lf 794717) (lf 3375405)) (node (node (lf 12819112095) (lf 9150611998930776129622) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 909809593470238742) (lf 5570617411) (lf 5570617411)) (lf 61029942616103) (lf 3473779)) (node (node (lf 127004935774371) (lf 1130496974890811412) (lf 127004935774371) (lf 127004935774371)) (node (lf 113263389532354) (lf 972874283515314224) (lf 113263389532354) (lf 113263389532354)) (lf 131957436039342) (lf 8486340035802906968104)))) (node (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1130525562327777302) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464460) (lf 972886378143219782) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2023669)) (node (node (lf 5436088337) (lf 117659958689846) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 138000521101360) (lf 16040468655) (lf 16040468655)) (lf 119311441748119) (lf 3195139)) (node (node (lf 1269787) (lf 1884262) (lf 1269787) (lf 1269787)) (node (lf 991285) (lf 891789697402585100) (lf 991285) (lf 991285)) (lf 123160269340878) (lf 3293511)) (node (node (lf 1335331) (lf 138000118751274) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7305703374689027883040) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243941) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 1409068) (lf 13221601413) (lf 13221601413)) (node (lf 92919873962120) (lf 1130534358689366042) (lf 92919873962120) (lf 92919873962120)) (lf 16040714443) (lf 2007269)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 1130534361507938372) (lf 132503030849705) (lf 132503030849705)) (lf 66526426882133) (lf 3244301)) (node (node (lf 15944730714125) (lf 9150611993433217990732) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 81370840432660) (lf 4094124085) (lf 4094124085)) (lf 1153045214564941984) (lf 3391835)) (node (node (lf 99517145063587) (lf 1130512367248523272) (lf 99517145063587) (lf 99517145063587)) (node (lf 1468229559387799623) (lf 972865486348484640) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 1630362445313294378) (lf 125354795368476))) (node (node (node (lf 9887797121271134814221) (lf 126455380754476) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 26941055131661) (lf 1130507971080994852) (lf 26941055131661) (lf 26941055131661)) (lf 712787) (lf 2039929)) (node (node (lf 954862087049461892) (lf 8855473085556978401338) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074917) (lf 138003608305758) (lf 4094074917) (lf 4094074917)) (lf 16711885013) (lf 3391773)) (node (node (lf 1302559) (lf 9150611997831264501844) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 7453277321781414592534) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 107598678076773038304280612) (lf 3441003)) (node (node (lf 8412526040113757855906) (lf 1130507969470382092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760544960648) (lf 8781505956480817807402) (lf 118760544960648) (lf 118760544960648)) (lf 15906676909) (lf 9150611967044938924060))) (node (node (node (lf 1302673) (lf 8412670159695316156468) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 1130534359494672422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 119311307530389) (lf 2105589)) (node (node (lf 5972877333) (lf 1736788) (lf 5972877333) (lf 5972877333)) (node (lf 65425170161687) (lf 7231799293808627335180) (lf 65425170161687) (lf 65425170161687)) (lf 6510321749) (lf 3309873)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1071939182068891670) (lf 14161584323) (lf 14161584323)) (lf 61029808136231) (lf 3424633)) (node (node (lf 127005875298467) (lf 1130514567077117972) (lf 127005875298467) (lf 127005875298467)) (node (lf 13691871426) (lf 8191237178713918963774) (lf 13691871426) (lf 13691871426)) (lf 62129856913457) (lf 123156577386536))))) (node (node (node (node (node (lf 286739) (lf 1376296) (lf 286739) (lf 286739)) (node (lf 1035927981531660455) (lf 1130491477466808342) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 42336231399437) (lf 999903577860980798) (lf 42336231399437) (lf 42336231399437)) (lf 140753663541484)) (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1130512369530224682) (lf 4228259887) (lf 4228259887)) (lf 9003002018649834406036) (lf 2007261)) (node (node (lf 5972877321) (lf 125359358771296) (lf 5972877321) (lf 5972877321)) (node (lf 135252682399910) (lf 7969687071156861091852) (lf 135252682399910) (lf 135252682399910)) (lf 6241755165) (lf 3244351)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 6493974574551758274586) (lf 14161633475) (lf 14161633475)) (lf 131407143526567) (lf 3375485))) (node (node (node (lf 1409392645) (lf 102266124582956) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 1130494776270176282) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 122052770775120) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 10805715081) (lf 7896125297933001785398) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1130511271360757822) (lf 16040452263) (lf 16040452263)) (lf 122609976631495) (lf 3318163)) (node (node (lf 10404224882845128286226) (lf 8412670172889455689804) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638576115739) (lf 7305604288900155785236) (lf 34638576115739) (lf 34638576115739)) (lf 122609909481630) (lf 3178833)) (node (node (lf 11476967587) (lf 138003608412254) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 8781442900588476366880) (lf 14295801989) (lf 14295801989)) (lf 62129454227497) (lf 100066027552796))) (node (node (node (lf 1188972292932182020) (lf 8265096202707324796972) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 10994520702001000833058) (lf 1130507970812559392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 62128917192781) (lf 8121147447)) (node (node (lf 46732801187861) (lf 136351925076026) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 1130534361642156102) (lf 797232803100295312) (lf 797232803100295312)) (lf 66526963769429) (lf 3244303)) (node (node (lf 88521223397517) (lf 131955086458956) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 693636812966674454) (lf 4094009373) (lf 4094009373)) (lf 827491) (lf 3408225)) (node (node (lf 99517413531813) (lf 137997836943368) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430101703) (lf 8781623044573571514400) (lf 14430101703) (lf 14430101703)) (lf 892973) (lf 7822338307344378200092))) (node (node (node (lf 112711552835717) (lf 8412553066105004310580) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 1130534359360454692) (lf 26941055082509) (lf 26941055082509)) (lf 14430134467) (lf 1153058410315284696)) (node (node (lf 10256777044239291965458) (lf 125358016593996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 134152566636692) (lf 7969660047360073564168) (lf 134152566636692) (lf 134152566636692)) (lf 6376022043) (lf 3162407)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (node (lf 105015844126878) (lf 8781442895090918227990) (lf 105015844126878) (lf 105015844126878)) (lf 1099008066820260036) (lf 3408241)) (node (node (lf 1368103) (lf 1130525561656688652) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891809488611885104) (lf 1663051) (lf 1663051)) (lf 7584210991) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 8265096200508301541416) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1130500273559961622) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849541) (lf 909834883848290372) (lf 121509793849541) (lf 121509793849541)) (lf 140753663541424)) (node (node (lf 2214731789) (lf 7527109351664846848054) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 1130525563669954602) (lf 7449468971) (lf 7449468971)) (lf 1761367) (lf 9445858999802391134396)) (node (node (lf 5972959253) (lf 1835104) (lf 5972959253) (lf 5972959253)) (node (lf 450613) (lf 7969714092754625363980) (lf 450613) (lf 450613)) (lf 14832804045) (lf 3547567)) (node (node (lf 123705863938193) (lf 131956697071716) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 720660608143589402) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 3473789))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 1130511268944838682) (lf 97318121824421) (lf 97318121824421)) (lf 6375989323) (lf 1859795)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (node (lf 62125695672361) (lf 1130522266477199422) (lf 62125695672361) (lf 62125695672361)) (lf 8191327264458147414166) (lf 3514795)) (node (node (lf 86871888846994) (lf 116561923440716) (lf 86871888846994) (lf 86871888846994)) (node (lf 105016045559979) (lf 720657309608706068) (lf 105016045559979) (lf 105016045559979)) (lf 53332689952801) (lf 3342673)) (node (node (lf 15235113123) (lf 1130488177992351752) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 8191237162221244547104) (lf 125907840311429) (lf 125907840311429)) (lf 7449976875) (lf 102265050841116))) (node (node (node (lf 92368641532036) (lf 116559775957036) (lf 92368641532036) (lf 92368641532036)) (node (lf 95669055742114) (lf 137999447359520) (lf 95669055742114) (lf 95669055742114)) (lf 101553901350691461298487312) (lf 16712130791)) (node (node (lf 99516339626117) (lf 8265096210403906191418) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026295952) (lf 138002266128458) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123709622509781) (lf 3211543)) (node (node (lf 103914654638221) (lf 9150548947436481200212) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 7969714098252183502870) (lf 12685058221) (lf 12685058221)) (lf 15369789603) (lf 3424613)) (node (node (lf 125906229469349) (lf 1130488178260787212) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 792723701350400036) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 9150503880653881835548))) (node (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 1130511269750145062) (lf 97318390292621) (lf 97318390292621)) (lf 102762974726248130400632900) (lf 892989)) (node (node (lf 100066162565266) (lf 1671244) (lf 100066162565266) (lf 100066162565266)) (node (lf 4228309031) (lf 675614717875765256) (lf 4228309031) (lf 4228309031)) (lf 1558297154291384346) (lf 3195179)) (node (node (lf 6375858207) (lf 9150593984532266614870) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 882787997316579350) (lf 4765294659) (lf 4765294659)) (lf 1099008066820014244) (lf 3359091)) (node (node (lf 10847144912193109426215) (lf 1130491477332590612) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 647243) (lf 972874282441506864) (lf 647243) (lf 647243)) (lf 132507192058031) (lf 7527091329569755938856)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1130514567211335702) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 1071964470836527172) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 811091)) (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1130511270421233712) (lf 11879702699) (lf 11879702699)) (lf 52232641372183) (lf 141303889133792)) (node (node (lf 270345) (lf 1867876) (lf 270345) (lf 270345)) (node (lf 991287) (lf 792710507210866700) (lf 991287) (lf 991287)) (lf 6510338135) (lf 3211591)) (node (node (lf 1008894837821505680) (lf 136355548954736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 8781370839695903424538) (lf 14295802051) (lf 14295802051)) (lf 1108012517094375590) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 126455380754476) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 1130522264061280282) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449862223) (lf 958549)) (node (node (lf 14161191059) (lf 131953610063926) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 1130512371275055172) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 1286173) (lf 9150593979034708475980) (lf 1286173) (lf 1286173)) (node (lf 1126003273486385306) (lf 891794097059708948) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 123710025179297) (lf 3473749)) (node (node (lf 55528894308389) (lf 1130496974085505032) (lf 55528894308389) (lf 55528894308389)) (node (lf 1468220762757849154) (lf 8781541979780278698016) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1630363545496207434) (lf 116558702215196))) (node (node (node (lf 9887652997286160605188) (lf 8855464070661142249516) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417261) (lf 1130494776941264932) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 16577781943)) (node (node (lf 810733704834072708) (lf 123157785346106) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959873587) (lf 138004682096720) (lf 3959873587) (lf 3959873587)) (lf 136904298930391) (lf 3326231)) (node (node (lf 8117414157133615939724) (lf 8855446078252865290324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732412989545260630046) (lf 765694407004733462) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1876069) (lf 3457383)) (node (node (lf 125905692565637) (lf 1130494775330652172) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 8781442906086034505770) (lf 14564253833) (lf 14564253833)) (lf 16175177933) (lf 9150539909450900865052))) (node (node (node (lf 385055) (lf 1474612) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1130522264866586662) (lf 97318390243469) (lf 97318390243469)) (lf 102762974726248130400518164) (lf 2056429)) (node (node (lf 2214780949) (lf 126458065109076) (lf 2214780949) (lf 2214780949)) (node (lf 34638307680279) (lf 8191210127429340741640) (lf 34638307680279) (lf 34638307680279)) (lf 761941) (lf 3457325)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 909809595080851478) (lf 6644359235) (lf 6644359235)) (lf 57731273252903) (lf 3506547)) (node (node (lf 100617059377319) (lf 1130500273425743892) (lf 100617059377319) (lf 100617059377319)) (node (lf 113263389532354) (lf 8781623053369664536624) (lf 113263389532354) (lf 113263389532354)) (lf 131407076245678) (lf 8855274917277769089064)))) (node (node (node (node (lf 872488965) (lf 98967589650476) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 137998776467478) (lf 3288670245) (lf 3288670245)) (node (lf 8707854107422429315212) (lf 1071965570348154950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056437)) (node (node (lf 5436219409) (lf 125356540198966) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1130522265537675312) (lf 11745452199) (lf 11745452199)) (lf 122610110881991) (lf 3227907)) (node (node (lf 1946378259) (lf 136355548954736) (lf 1946378259) (lf 1946378259)) (node (lf 991273) (lf 891789699013197836) (lf 991273) (lf 991273)) (lf 1008928926440472734) (lf 3342663)) (node (node (lf 2617548835) (lf 138000521404464) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 7453277327278972731424) (lf 14295867589) (lf 14295867589)) (lf 66527500755045) (lf 8855211860285916020764))) (node (node (node (lf 11074183301) (lf 8412634126500250615852) (lf 11074183301) (lf 11074183301)) (node (lf 96768366002312) (lf 1130493677161185312) (lf 96768366002312) (lf 96768366002312)) (lf 14966972615) (lf 2007253)) (node (node (lf 945840594210685075) (lf 123157785346106) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318390276241) (lf 1130514570432561222) (lf 97318390276241) (lf 97318390276241)) (lf 5973401685) (lf 3293453)) (node (node (lf 18143888187405) (lf 8855473095452583051340) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 972858890352525332) (lf 4094124077) (lf 4094124077)) (lf 1153045214564909216) (lf 3440987)) (node (node (lf 125905424130211) (lf 1130514566271811592) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736550504854511682) (lf 999887084515360800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416811) (lf 1130512369127571492) (lf 59926672416811) (lf 59926672416811)) (lf 679955) (lf 8121032793)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557072917) (lf 1130534363252768862) (lf 3557072917) (lf 3557072917)) (lf 16711950553) (lf 3440925)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 792716003158392854) (lf 105015911309487) (lf 105015911309487)) (lf 107598678076771388835266596) (lf 3457387)) (node (node (lf 8412490009117514285188) (lf 1130511268005314572) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13289160840) (lf 882798992432857130) (lf 13289160840) (lf 13289160840)) (lf 15906480301) (lf 125354795368476))) (node (node (node (lf 1433745) (lf 8486457135990288580660) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 1130500274902138922) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 117112149942421) (lf 2105581)) (node (node (lf 2214780937) (lf 125358687682646) (lf 2214780937) (lf 2214780937)) (node (lf 105015642742935) (lf 7453160222693544607756) (lf 105015642742935) (lf 105015642742935)) (lf 6510321741) (lf 3326257)) (node (node (lf 12819095703) (lf 136353804124246) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 8781623039076013375510) (lf 15235326147) (lf 15235326147)) (lf 108203214782563847118798918) (lf 3449251)) (node (node (lf 127005875364007) (lf 137998642053140) (lf 127005875364007) (lf 127005875364007)) (node (lf 13826089154) (lf 8191246185913173721150) (lf 13826089154) (lf 13826089154)) (lf 62129856716849) (lf 125355600674856))))))
set_option maxRecDepth 524288 in
private def p29935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32d4652817f02ea33fc11886091a3e283c68c8a1e9a3f040468ec1051361346e56e8d198bfa248267fccff100d345e04d8cbc9a2b1b44689c7790d8d33fe01d8cff0416013c1138229138d344603d85ff0dfb1b2c15ac2b50d4e1bf2687c005077134361448cbc9a1716cc50b4d09813e025c4e04365854a19b41b283669a0f28ac0b28a0e9a070534658436582fe05d41b28d029a0b00c40274d039412040451f49f1826e04e4035803913e10d960ba817f06ca33fe5228ccd8202283a1b2c2a506ca333433d867719ab09e412c883c999b05d40bf8a0d0202290a65ac66d00fa0d9a1b2c66d19a9083e33d86770cda32d41b2820f054a333413c8cd583560952666c66d06c6083c6748a5505fe3332660c17b06cd083e1b28a6714fa083c1b28cb50cf619dc3368cd502ba330452a8ce904f2339e150836699ab3354552866d19ce05fc66c4cd586ca299c53e819f196a19ec33b82ad04f233fc66a8cfc9a0312b40784cff854233dc2118caf0112060c56f4cfd850a19b403d86c70d420d8c37482eb03d50d961b2817f144205d467dc10114a9330e65b8ad6994b19b4670436599f632944e4836514aa33dc6614ccf828e337a661c191029a04445014ca58cda0d8c67d8cb504ee00ec1b28a55198633dc33b86750c4a187c185804f03962b843328609194a333c635806907f624e41f68ad0999f19b46674cc399ee18ac31282a5034a08c40448203079216421b2cce3054a29f466183651391330e67182a514fa19b41b18cfb196a09dc552821704e62a4c0d1809b0506095c661436599f632d41398a93034609dc552809b050600ec67b8257009e082c661836499f732d467c8ce914aa19ec33b8cfb04fa33fc0bf8a2101fe03dc67e4cff996a339c67c4cfd9406272401f8c7e99f732d467c829b0cda095400a801919ba28f41b3808503060ffc56f84e915a133e633d86770cda09ec13f82a119e533de3368ca780fa329a67ac27f19e7069c12a4cb5998e2a4c41e8cb519d22a9412e89e90146331c5498cb519d22a94141883d04ba27a412c8a67007605d4035806f029a280c0a38a3d154a19e433b811502222b6c4e483d915ae105c04f8c5a99e3109456b4cef8c022b8262dc401127e104c5638abd15ae109c1b78ceb15be10ec29185270a52123c62d4ced8f061c52675c42702d201ec36186c70d361a8439387190896145c1db4ce982ea339e3368ce585360d9a65aca55196a05fc666c101144132d66638a9306ca333417f8a7d0516068c1758a551982043408c811714062b6c4e48033016603c42508adf195e339465a804f00f6082c669ccd30d9533963368ca699c719b41b34cb5996a2952666c3650cda18946664ce1854a0d9a66fc66d026133760bd8c9e99b702cc0774cd999360d8a66bc7950edd335604f8ad699a707ac35386ea99a304d400b83ff199f021c1b34ccd86ce332e152830a8eb71e2c3ad4cc98dd601ec35386ca997f19b465f4cc78cda0796150825083bb077400881e499830574336815f02c23302662c1a303d5330e17581eb0dce1a6c37c82b09983288451e8cbf817204d265ec2b1197701ec65cc6f90f061b0a65bc09f05621be434d86c300f610942138cac996b027456b4cb3826e04e409d8a0313d232c601c806a995f10cc2178cad958e24fc5684cab834a0802654c2a50ed7069410146ad8d5a1daa653c07f06cd3296315862503f6164a651c82f097a20c2650c0a7009d327e3368134993b10fc2934c9b8c4a0c2a1b2c66d06c70d940418362993319b415485f7010a0d9a64bc63f073e143c2424c95835a18c23c0c63b09ba198a357c6af0f01017e02f8420828304840a04c938c820b92648c6530d55323e0d4801a8ee71dcc30d46df8dbe1cd63bf8734991b18ec32786648e031d0c3a4870099171cc439dc7950e751ac605582c68d5718ec331445f8a1a055a19ac66d06690dc600a80170aa900be33987870f1a1ac4355873b0eaa1d3c276855b0aba18541b8802f0b02067c22f4c89853e093a34cc50f0bb60eac20b445f88b2117c1c8800d0e221e0c34c4c878c7a159c3448484990b069c63c4c83866a31e40d382718542093a126c1a704e20932640c4ab094e02fa63fc0a9046a013a49fc43907020ffa49cc939127e16742d28940927f25142cf893e927324f449d85a1127131f61598c7b8dce1e0c37c43378cda0d2c19b4c798cda0cda0c9c081010a064a63bc71b18eb1d8c3694c7386920b8a638c6350ac231be339874f0efe1e320d4c1a90c6131b621d83fe98d7029c0b9819098d3181c308829d08860222633c0b708d53196285841c98c7193c3344c61884a113a62fc0b301b1066e2858420832b066c03e81948cd7137c3354c5d8c7619aa62dc3b70896316638a84b58f061c9a257c4b50c5212ba62bc9bf09d22712290c641039e15ba28ec521010a147262ac46708d2188c1718c5383b2071400d4c518a261a3a627c4f907da1714626c4ed189719cc39d8c498f2a1e1a623c2a304a131160d5824c98871dec3a6c78b0e991bde33986f70eda1e3a620c4f907da13c261fc623019e0b9261ec0bd025d30ee61d8957097a25b261dc4c1098e253261cc7c10682231261bc347107130d623184650035179e2f285e700f530ce0d5829f041130c627a851708ba13b2617c5cb09fe102a330c6330cc1) (q (ReplayFast.packedGroup 6 0x94a6f5c0f91bd536fe31586251b7d381e19481269c0b01f41634e038652091a700c4f508ba145c2774dff82f633926e9cdd300f537f62f68dfb8cea19dc3034df98cf619e43368299058e01f40528131193e02d40ad41138226041c4f54df785320b1a6fac67b0cee19b413f827d1be70a5c12a4df18cda376a6f7c6cb00f637b6214842f086635ac5264deb8216281a6f4c7790e320ee26f3c625060d3796397870d0d81378e3a286be9bc3029413b82c68d43029413b86a09bbf33a45154ddd8cf619e40ac8d471b09376e0d5829f04a9376614c82009baf19cc3bd878b0f113756007803102b604ca6e9c7630d91374603e8ccc9b9f1c646e6c373076d1abe35787389b970a64655473d8f161cf23bec77f0ef937265168cbf14211cce3c587329b8f0ffc5554dc58cea19dc6c44dc3956a17fc5564dc184aa2a0a6dfc5930b2e11042fa4dbd856e17e42f84dbb955610c455a4db78cda36da6dcc17b06d536de1298251002a020c64f4db5833a094a6d9c025008d36c61778a269b5f09645124da79b4e338a6d6c26304ba297411a8a94997f05e465f4dab8cda02d40a481329b5310cc21784291ad628ca6d3c2a9053606ea6d2c2a906cd340e0518d029b4728a42d98a3298af315c4d74da1842a29e26cfc6750cee110c6c44d9d816234526cdc22915b93666312866d061605fc1b34d978c5618946cac5970bed364e00180469b230dcc0064d6f886610bc6b74d8f8142352a6c6c0b519b927b603e8cb0939736344f689cb0272273a4f6c13f027627b26c6c9ef144604f44e94d8b8cea19dc02780811b1318442fa46fd8be617dc2fc84230df9361e5268161142d354e6a98a0502be281a6bac15d1486057c0b08a29197e283266ccd7519b227626c2c0a1009d360e544893f150d33f60d18cfc9b030a843368255033a33f26bfc1a30afa07c26beccc503de15f45434d7b941a27d407c89b69af3025c04889a89aef083410b89b29aeb099c12e8a589ae71de435b4d71886210d46b7ca73127e29c268ac07b1a2a039a6b6c09f00f535ae49f8ac09ad3026c04b89b09abf067c0f64d5382c205945114cd984b227520ddccd90cda05fc67381ba892329cc2be8abe837706ec1b28d5f0922354c5394d678f0a1aea6abc66d11c209140918cbb99760aca6a9c365041e24fc6244491841e0d940dd8d5f1aae12441058d53041e35962be85751589358e1758cc49ac3289c519857d127e28c26afc20f0b66355a624ca710ae629ea3b7c61b0ce631243b74d5d9582348c5694d5b93c2348c4f34d598aba335e30d8cd70e95355e0bf8cbf0376083c1b28a69145215f4543893f1a4635565448c9b89d22a3a350c03b00d506ee0bf8cbf041e1244144820b06ca326c6918d55037629a45478a29086e355c0bf8d23151e19b40b4807b0d8e1a841b186e905d607ba6abc09f151506ee33682a104a209540dd82389aab326c107849104160d942d98d5382fe348c49f8cbf146629cc5668169034610dc6a98cfc9a27344c3744d53813e2b22691c43f1a4531f653989bf152e025c63e4d5182be04ec03d80591a9f1b0c3c186b89a9b00f40374d4b806201aa6a4c66d11bd351e33d8679006200cc0ac4d459516350e2ff89208d37007c69e804703da1acc005869b0e2a0ee26a0c431086a2afa353cd3f152e1bac69e86a7137e1c7469b4d3f8b6629ca354c71f00f61aa43664d3d8dce1bac34d86a70d661c746874d3b8d423426363807a91bb3424144866d14522a1c54589b7086a17fc46e81231a7301ec36186c70d361a8435987191a1f343c0234c9b86ca1894315859b041e124433b86750c1a326c4c94d3180f634be1dc86c71a531de438c4d0d84e6094265aca910cbe2a3264dc5ff0bfa2b52640c19d04a92a5e0d181ec8923082c1b2820f14d60a4c68e8c9b19b234bc53f81a3047e2a746408aa11a6207b437586a70e3a32d454c83b9077a0dbc2488a9707b22a7a65ac93f1a1932060bf8cbf052632d438e86a70dd634a40f682eb0afa03bc07a8a990166320265acd1d196a10fc21d8a99153615f469bc373077134d62be8373077d33661b2866d19b134ce1b98497077d34c62ba8aa29a5f19b4150825104e608e2696c57d077134ae00a82549a5319b40f58cc5033a29fc693c2a104a934966678a44993719b464d83629a4712ac2934c9b86ca083c64d8a9c9a3b10c421a8d19953624fc54c4c9b94d633e46638a7f03460a4c10582eb03d61ba435086c713b6024c215807b02ba326c65f8a2b02d22a8421582930dd21a84363809300f6057437586a70e3a32d421d8d0d8b662a6a65ac42b0a4e123c2558a990afa0ef21b2c66d054a34941078d1d1a320d94152866d19fe33e4152866d06c60d9c17f818302f632d433d867902ae082c691825d1a4e10dc12e80911a19348649f8ac29a3b0d9467c8cc71a423472692c15d06cd34661b28cf9198e0a943368d1919fe34763368a4306c60bfc0808a0c9a330d9467c82a50cf619e43368d191a420d8c1b382ff00fa05ec0ab8d2304ba34745038d251409349e5288a391a4b04ec3ce4d1d81f604044f78ccd1a39348e4e9810113993486152866d19fd347e04f842b1a211bf637e807a8df71e1437d4d19854a19b465a8cff82ea0d9a666c033009d32d63368a4506c60bfc666436586ca0a9410786770cea) (ReplayFast.packedGroup 6 0x10d4690cd21159933ce6798a8f02ba021403d86c70ef21c642d98acd127e0ffc561836d1a5933ce0ae8085010619b412a8019034e0ffc5328acd0422008c2188e6e9903389c0ae84371902391c734807b0d8e1de438c8e6b1ca2020c7388e5b042e08446794e71810619b40ce82551cd9396e0ae84371cb613a454d4e69886e042c0ae80830cda289c5158a29042e09540ce8e5a9c8f320421b810b02ba39a45138a2b0346085c72d4c81886e389c085815d010a391c5138e711452368c03d85b3127e0ffc3638d61190228c2738c10b02ba020c70a8e09139e289400f82111cdf01ec72ac6c30f061acc0234e47886e389c2f3817302ba01ec36387790e3239a47358e55086e389c0ae807b0d8e1de438c8e691cd61b0c3c186b9010619b42748a8904a2385412b8e4713c539b62748a889cd70214041866d07ce0ffc00c836d04aa29a46968d829cd3389c04285e702fe05cc21b815d00f61b243b187091cd20ffc1b6893f0d8e1de438c8e6b148234b45254e6b8bce02140bf843702ba01ec36487630e1239a41fd84010d861e0c3938e61155a14bc2254e6982ba3984733c4e91555398e17d82f50edd389e2f381731c7d37a62d98a4c8bcf04140858a0506ae2874042866d0106179c506825500320ffc7324cc9999207b22f3c10506ae28747138a0b0bce057404280830516398c51085f70ae237a40f686eb0e8a1b2c03d80991431398e0828a0b05160d5c50e8e27021628147318e6589d2285a731c5e7010a24fc1ff8a1506da15f41dc871d0e8a1bac10c81ec86af04140c08a0b06ae37a610e8a1e99030db46f446bf884a01ea1abc1050302282c2f3818314220a440bb8a07012a0574042808306ae07b42b886bf0bee283c510857d142a24fc50b843100f61b0c3c186b9190231ee2d98a0c8d7f179c503809502ba31ec51085e91cb5179e041866d033a068c12a8a0c86af04140c081831422042c5028a0b02ee281c04a83570522057404280830dd61b9c3a287830d961be435f8e1f056e17e42f385f514411afe0c0810502162814505818314220a440ae86eb0e8a1ba43bc87070d7e32045068e6186520d62640c10b030228140bb8a07012a020c33682511c2a095c72389cc86af0a440ae8085010619b464086eb0dd21d143bc86cb0e0e01ec1ab8329141a095400c83ff142e109450c4e5f85f22292718c431086a38c272ec329112d396e149809700f61b0c36387830ef21be437482b70bc607b263dc285010a020c2fb85f50ae217e40f68c7b056d396612a8a429caf05dc0c18a468ee31e2c3b8861a9cab13a45264de380ae378c3754e5384ae091a728c4e914e5393e19488c89c9b0ca41ab4dc1810619b40ce81a31b81392e24785290a39391e00f8e469c9315c42fb4e478276015a722ca931c12299a721c5f71549042e082810a9c830a341418a949c7f025471ec099149d38ee0428083085a10c45618adf1c7316342fb4e378bee16345604e2f852a2a4a716cdf10cea19dc2fc86090b1a2a1c54c8aa9051a025c15b4e2585e22aaa6f7c6751a1f19dc30843eb810a298449f83ff14be0db424b83b68217042c0b8817d02f632fc0ae8a0b140e284450e8df1012a389c506828d00f61b0c36387830ef21acc38c8def05d6389450b85b31442343c50f83eb0456283a712c085010624fc1ff8a1500320db41048e238ae20ee26f7ccbf02fa2874713817b1422042c5058df1141a0a340b88a07012a05747174deb8ae2080a687c085010617dc2c685711a1e28523f8c52f08a10fae1058cbf0216282c6e58a09044a287a085c17102fa05ec65f815d0c4a19b40f3830d1bd61fc45038a11143a02541488e271bde042c03d89cd0d861b14363801f0f061e143bc86b90d3a1ba464082111412382450681a307d604cc09b8057048a225a640c0830cda33140f58c81141937be65f817b0fe228441488171140e02547168a0e8fe305c402287f11bde02546b48a449bdf1fc40b88def042e03fc5224def9bd605c40be815d1c460a4407f8a511c4a1bac3a28dee9c4b020c3368cc503d6320452147f19c4a1fc271ac0ff14a138ce6408a8e9c4b05c404a808d13a636ac657c0f913dd209621b8cae8fe3389471182911bd632fc0bd862503ce0c340b8815d010a020c07f87f1104a0b042fa88b714aa178c2f38d139a2607ba412c66d112e36dc41282451485388e0bd81711c4538c6526893f1495389610e8e249c5f01ec1ad86c90ec61c22712c17101fe294a6f5ce251bd538b610b8cbf02fa2874713815d0cda32f412b8db7141a38ae12288c89bd732fc0be8a1d1c4e05ec508829102e2281c04a815d010a19b403d86c30f061ae408589cd003e37ac4f580b5026604dc02c840107f6285c2028a189c53095c16343eb997e05c45038085002e02b405a83ff001a27ac50b83eb027e0162085ccbf02e2281c6d5810b13d5389e2178433142e24fc50a4e2582e205ec17c8e2381fe291a710c42f00f5387e54a82f9141d36e6336829b1b7138760bf830699e719b452d8cf314fd1c2e383870b0ef21d1437486cb03e201ec2b88437195e386e14e85f69c33386451e4e09834e382270cc3291525385e1ff8a9a8e3f1c3438f4e158cda09bc1284e139a9e01ea707c07b1c1e112a708c07b08a2383e25a86c29c1b0a743034e0b8732314a704c66d04da))) (q (q (ReplayFast.packedGroup 6 0x1c6436287850dde0d5404286790cee39fc7438e791d0639f41f5825713da277c744ce7708390fae12381a114ce29942d983ea9d0f020c1128cb9045a0d546f88e5102ba38bc03d89f1000205cc73f807d0cf619d433b805104fa181c1664e858c5a18941da84b70cda28347138a8e9cff189411783091b9527c6728822d044a042c04280831ce60ffc72d837b145d000673f89f1044a37c4728815d045a38bc03d86c50f0a1bbc36c83290002049a73fc2251be239440ae822d1c5e01ec36187830e4e02145458a431cda2a3c274852f1512112c657c40107f5292601e806a8003001c1238257000127c633c8675149214f40c08caf0cea19e4524853d030214a41128df1045a38bc728815d00f61b143c286ef024232e44f88e7f026e1b0c3c1872700fa39e474180ff149e274c0368e818802112a524c2251be208b47178e5102ba01ec36287850dde048465c89f11cfe04dc52481811d0232be7428caf140d3a1609c80ff13d53a061128df11d0603fc4e98a431d0228fa741ca0d139a2824740c9ed1ca706847294e7f8276290c51f81a104c6091a524ccb9045a042c09089f1026e0d540c28a49027204ec73f866d13fe280446bc52f11ad39fe33d861f016639e417180d69cfb021403e83fb00da278c73dc4e913cd39e61128df1045a38bc7288cb902ba01f404180410072276471489de949308946f8822d1c5e394465c815d010a01f40418a55148638a46f48a491cef0dec1ff49f1844a0ed4041862b0c4a069411789f0892b12543b749f18b22080a000c2251be239440ae822d1c5e01ec36287850db21b0c3c186b3197201f404182c7041608bc0238001003e008c0938a3f13e22752714c07b0d8e1de438c86c50f0a1bbc36187830d6600941b783b9008e15c41058203033a38a41234e75943a28044f380b1027a049a46ac62d0a2a18941da84b70cda23542748497142d39ce1128df1021639c66d18a3c9cdb08946f88e709cd305dc64d4e2f851a38ba72dc6c70ef21c6436187830d660db400c8025008e0ee46f5c20b1bd539461168437886a109c56b422d876a0214022822d085a109c56483ff06f60f7a116c085010617d42fc85f70ae208946f8815d1ca208b45488ad5051a01ec72d86c7089a1de4200871907f60ee41b98ace845b394404280830bea17e42fb8571021608946f8815d1cb608b421b8e69077a0ee424b836d06e60ffc50b8173149939a60ae80850e321de4363807b051a28a4545844d08020fec7364437810a05741128df1010617dc2b88e511cb617d42fc8e6902ee2a3c21b8ad29cd308b4042815d044a37c404185f70ae2394472d85f50bf2290c5278437851a114403d85290d9a1c7c21b422d810a05741128df1010617dc2b88e511cb617d42fc822d1cd2114429484370e321de4363807b051a2a3c738c1811cd703fc5064437877a0ee424783730a3a10da734c22d15a6060407f8a18845b02140ae82251be2020c2fb85711ca2396c2fa85f90fe22a2c146822d1a71396e395872f0ef21c3438c86cd077201ec1b68373051a0ffc5444e598a5e3842728c1171ca2291c0b98105142139460ba817f1c8f04145034e439cae2ac40ba8a509c2f03fc3cc4dc786da0dcc6e34cb99972385c54a817502fe291407f8a0e9c2f32e404280830cea19dc70b8d1d1b122a9270bc2251be232e453f80850106385c54c893f153638e471ec5b31549385e1128df1197229fc146815d00f61b1c3bc8719010a2a8c71e83b906da0dcc70b4e3d810a020c2b885731c85389e24b88d49b8708ac69c42fd88620bf221bc085159a24fc1ff8ac306da0ee217ece31086e370a17bc2fd05ee1dba6e1c43502ee34826b7c93f1599350624b8d14997337bc1128085010617d41b28cb91a8237c41ab815d1ade089c6614d6f82ba17941138cbc9a83021404185f51b8619b44648085010617d408582251be2386412285fd152132e66f7892099033504563842d15a11e6655881811421179e194882686af39041438a82844b179c0b9879914820254112815d06ae29e46b7807b0d861e0c3938085010632042fa85f90fe229d23ccc225010a020c64085f70ae2179c0b983570f32294404a8e27197238ce04280830bee18ac312859715a624fc2128acc9c4f1e641ab821d15b932e60ae807b0d8e1de437480830cda332454b8e328f3308940428083190217dc2b885e702e6042c0ae866d0f3232e451180951b5237b412a819d199137b651481a3199132e63cc8225010a020c64085f70ae2179c0b9815d1972389c71e8ded1991389e041866d033a068c72c4cb98f3208940428083190217dc2b8815d0c56189433680950b2e0ed449f8cb9033a068c12a84e91b0532e66648429085e2b2253dc07b19720ada3cccc810216087451d8085010617dc31586250b2e24fc2748ace844b02140418c810bea179c0b9817f06ae0414085867b0cf219d4336822505220a141458dc9148e2ac45418a9504a238541608ab302ae277429e8aad043a1e62112c085010632042fa85e702e605fc1ab810b0cf619e433a866d144e29045368a79051a0a1c5348a6b04a2385470482c114f6055c4eb8a570a7a29d41128799827614bc3cc4c818bce05fc6408cf399e60a4c14a8a6c99e729f41488ab49903179c0b98c81022e2952640ce2706ae320453c8cf30862) (ReplayFast.packedGroup 6 0xacc0f585c704b615247314071800219e433a8677024a17d403883fb1bd60ffa038c0711c75049609280711c5213a40b48441087a2afc6f488d49c5313a4000866d1c52381c70bc367150501c600086790cea19dc72a80709bd70dec70b808880e3284c1468deb09d205a409289ed159202c404c842900f61b0c36286c70f061e143bc86b30e4e1b6437787190dd2049c03885f50bee17e42b88e51157e38e453982f9034607c2038cac9085202640408441157e35bc03882468bcf09742f34deb824a000433c86750cee284c1468deb1cab10f41fd83ff011217d41bd8e179c2e10826f5c4e902d22b2404c842900f61b0c36387830ef21c9c38c86e91bd617d42fb85f90ae2394455f8e3914e62b3c729c21d152d3946214809908a2145c1de4deb89d22b2404c8169085201ec36387790e321b143c286ef0db21b0c3c186b3000202042208abf1ade091c0388127015a00246c8c3b7091e03c26b7c19d0016000c0d183b9008e37ac5394071826e19e433b82571ade01ac038803d082d35be33c86770cda10744f18055119932c609b8081027204ec4fe8cb113c5284e27481691ade381c5098d829adf2b2421482fc824b048c0928d6f1ca20aa46c88ab09ca300043368d911c8f0d9c5584e3f8bf20ada71dc4e91c530004713c66d06ce2aaa6b7cd6f1c5210f41fd83ff08020db4713828105522ab4675822c9c4f19dc714843d07f619e41ff837b1c4e1082714cd6f09d200043368da5155536463368329151e37c41518e0704aa29e4566819d034e0a44532821100462b4c04c8425199201ec2b886c50bee1e14220869d1b222b0a6f4cac9085237a2713c0010cea17d40448e17814a18426f4c0010cda2aac56482a901320dac17582ff14e60a2c669c1a30432334c03d4d6f89d2048c33683291ade001c6f882a304aa06740d38de91c0f19b41518255003210f41ff4de9957e2b245398a61088202642148291042217dc2b88cc89adf0ca40918a13942610cc27480010cf219dc17e843d07f60ffc200801906da0dec2108d6f014633ac04482a315150bf63368a89159237c4151809905f9284e21984e9000219e433b866d142610f41fd83ff080200641b6837b084235bc6758a8b05460952675c09919d535be3368281050e022412a80a514fd284e3368a4d151202546f882a305fb095453981a705220896530810b80f608440118e548003042c0008099146a284c00080991ad62b2450982fd02ee020c04282250002026471b83eb1be216cc0034cb995be125c5104a1385fa00040428177076a0264046804515a627942748ac907f6104c1ef42fd9c7e0006112810b010a020c00082fd146224fc71c8e7293e310ac6b542fd800208946f8815d010a020c17e817502ee08b4509800713e201ec36487630e1239824f6ce6514390fae56f84e919590bf60008225010a020c1f581830302284c4f68cb9127e38e46b780ff05f935be5108431142d32e60c08d6e9427284c146828f155238e455a4a139be22a0c5438e391c5d27b64f683eb0302060c00082251be20574042808300f61b143c286d9142624fc71c8cb91bd2049c0588d0b144137a61f58cb9030614541948e17148d32e61128df11cda290a509ca15150e2aa40588e0693db0fac0c089ed1c4e284c17ec2fd14a9284e0008a13085610c46b58e3a942733c4656469f8ef21a7a4f6c3eb0302060c1128df11c4e27b47178e2893db0fac0c08e270242000465c815d00f61b143c286ef142627b449f8e471bd22952723c121026e060465c82251be204e409d80ff13d627343508e8293db04dc5258139027627ec4f086a113da394c52f4a13844a37c450943eb87d6391c71ace351439391e1f584e91ade24fc5268e3b81fe285a6b7c0011add389e1128001010a020c71c8d6f949603fc50a43eb844a00041f589f1810a020c4ef8825158638ec6b749df9c722b0c2148ac087d708946f88001000e05fc116828d02ba01ec36487630e1208b41468e60845b2aa4558893f1ccd001e64d8d828003042c1128df102ba08b47288001147a28a44f8828f00f500061f58001000e060c72b80ff1421001e00383eb1ca208b40ae89df1c4e01ea4efc9df000f000411682251be205d40034e2995060a3c55a4e27844a37c40858185041e0a3c509ce6b1485277e00089df0a2a060c70b8e5693bf0fac72380ff07d639441128085010628742748a1707fe396c1bd8a1287d7000411682251be205fc003ca83156a001c2d98aaa800f08946f88e5102ba00041168ab515060a3c03d808501060ffc72d837b154d0006728822d197208946f8815d06aa38bc03d86c50d8e1e143bc86d90dde1c644f8800102e605dc1f589df024e3a1400380af0162091c4f582571cfe340c50482631399277e0bb8173044a37c404283291cd228345478a89092e0ffc1b683b687d704dc1128df11ca205741168e2f00f627c4000817702e61b243b187090d8e1de438c86c50f0a1bbc36c8cb902423a144ef8e291cf2389c73a8257048e0fac0d08a089ceb021403e86790cee01ac0388013007a0ffc20b4e278c5a18941da84b70cda39d471389cc9cf337c4717822f1b960bac1ae4e298c5a18941da84b70cda014409e8e751c4e27aa4efc08300fa05741128df1197239441168e2f00f627c4000817302ee3a1471486c70ef2)) (q (ReplayFast.packedGroup 6 0x1ba438c828f000219b40d1857d092a07c44d082eb06d533ae14780010cda29d455681a30afa0dac17581f0956b19b41b38aa8864f01c431280ff127e18ac2cd805d02d219b4194828d064e237c6758099156933ae3368625127e18ac2cd88df0bc6238433a86770c1a209403d86c30d921e0c3b187270e120d7400086790cee33ac1fd83ff011234ee1bd80a5084133ae3368625127e18ac2cd88df104a020469d857d19d629d269dc2ef14e133ae2f180010afa11443f8852903322902193c32701322b5a193ca7d051a209403d86c90ec61c2455d405d800219b402e83271be23384541432780e201744ce882502d20c9c675828105420a5c1168a6d152a15f404b82171a7133ae193807100ba267407f80010cda316c675836719e533ae336825500320ff420081a704a2095c312893f0c56166c412816900f61b0c3c186b91c8e38ec2098e151b652ad653a857d158126761078ab4864f017407f893f00e220940b48a9314d22a0c149832718b634ec4ce432780e22a4c5348293000e03fc04383fb07fe10041b68326933b1ba414980010cda0dac17582191af9017607f805d010e0a041fd83ff08020db46758df1133933ae07f805d010e0ffc00c82810cda33ac14b82531b86025c04c8a9c9b8701c431280ff127e18ac2cd83ff06f60fec412816900f61b0c3c186b3157a36ce33c86750cee19b4210860d00d21f8c09088df0bc6238255eca7d154a2af410b8db299d703fc02e808707fe0db41fd840105022676003832799d62a2a02ec0ff00e2316c02e8df1000e138c2738df115260c9c2bcc93f0cea19dc3038578864f37c441281691c5e01ec36587450eca1b1c3bc8719152626741938323092a17ae2b98a90892b12542f54c5b812e023404c8a8b153a38544f2405d80e20d54679862501fe24fc315859b104a05a433a86770cda01ec36187830d72316c6e1825104aa095c00c81a707fa100402e812111be178c470860d1c2a38ec723c01f00b50176200825700f61b0c3c186b90c4a18ac2cd86750cee017471d8e1500d218343f1c7e30bc61f8271dc9d713c227542be82111a71370e038882502d20d54679807b0d961d143b286c70ef21c6431280ff127e18ac2cd84e309ce19b4003899d14d215f446f85eb064e0c8c24ac5c106ef0ee41de83770929316e000866d1526094412a82570032069c1fe8a670802316c011805b13d12aee177835c8af319b4315862511c2178c12fc59111bd0896568862b0c4a19b412f40ff80e213a427184e7104a05a4564809901fe0a0403d86c90ec61c241128a890af22aac152829b14e62a6c2bdc21719f915e62748ac915a219d433b866d065215e414c8e3a8af313a455d8ad084bf166c24888de844b20940b48ac901320a0403d86cb0e8a1d9456889a50cea19dc33682a11be20a5c5558a730c1a2a6c2ff821711c217ac65d8327064615ec2bc85c70edd03fe2748ac9013201c4568882502d20004336825f044a2a24147807b0d8e1b243bc87630dd21c246e18e4715560dac1b282ff19d227b407f8a4c9c8f2b2456886750cee19b419480891bd202ac71dc60d153617fc4704de9959219e433a866d0a7a235c5264dc3851e00043368a731b862aac1b582eb1bd1370e14781691cc108963368df104aa29cc0d382930449097e2748ac9013201c4568882502d200043368445076a097c544828f00f61b1c3bc86e91b8608b41b582eb1bd229cc17f810513d937a610c8cc49b8713a45688ac90cea19dc19486070cda23842fd8ace95770ca40b4828f06ba13a44d3c2ef14e5097e03884e915a220940b480010cda37c412a8a73002a06740d3829314c201ec10886c70ef21ba40f582eb01de0dac4f682f9155501c6038825f127e10f41fd83ff158610041b6837b157600945698099084e269c140829d054e0aa45508a791562085c0b38e6e934f109c04c85f50bee17e42b8844d18b20ee22dac097085a370a12fc071159a139427589a715a602642128de9010e0a0414e82a705520a8c5508a7915622a3c10b81a302ce332403d85710d8e17c43bc85f90dd232ec662825f04b616d47314de980e22b4c000866d1bd239545478e3b02ce391a71dc5f70ae201c45668425013200043368e5315620dac71d8e57158638e453c8add0516068c72dc21d1991395e2128d369ca717dc2b8842501320a3403d86c70ef21c6437483f107722b0c71c8a791ca62b7272ac5f5000219d433b866d04a2022416186109bd301c45668ad3000219b46f48e469c772b3421280990e321de4363807b05060a2c5508a7919d20bfc52880ff13d937a6038844115860dcc212809902ce042c547828d00f61b0c36387830ef21c9c38c83b90ae217cc2fc8a1387da1132085c66d1be2095453c81a70522042c5324433886634c2092c097011a276a038c07105520a0404384e9024a08b45558aad07f60ffc200836d19d5049603882a7053a0a0404384e309ce13a40b48a13024a24fc1fd83ff08020db41bd8de90ae217c42fc8e3b14ea2a745608ab9042e025c21980251cdd38ee0b48099085238a603d86c30f0637ae393844c9bd305a46f48a75153a2b0410b8097086634e26f4c169013210a46758a711532068c46ac217199104964d28ac9153629cc04c84290346085c03d8cc90d861b1c2b887830ef217c437c86e90bf2) (ReplayFast.packedGroup 6 0x41c546443380022682110cdf1151617ac72b41ef85fa0a540b3805d086603fc0f7805d02ce0884192c00114e2348c21f8a0b0a4e127c0838a7684430a5403d86c30f061be4000866d0442021c29389d51a46127c52f8217064a094c12b82b0864b1b1c3bc86e90d861e0c359819d034e07ac17c83251411297e54f8107141d275636387790dd21b0c3c186f9052a00043368a99042e275412b8253002a06740f582eb05f203bc50a49d5852a0ac2110c0010cf619e433a86770cda094412a8257034e09fc110843f0a4e148c044849f01461502110c6c30f061be414a8a99042e0ac20f7c29502ce01ec36387790dd21c6400083b5023e29cc2488a9b042e07b40f7800b05d60be41df8a17091e03d208fc07b0d8e1de438c800106e6047c5358221010e2686293848f076d088636187830d6619b412a81a714ae008c1108046823f0dcc03d86c70ef21c64000866d0afa395c1df848f0a4e021c12a8a9d033a235207fc07b00ba000433682971c12097c128825504ae067407f8227023e2afa113c6790cea10fc29382270a45267e0558540823f1b143c2869d0d861e0c35c8a5f13c2008c08f40ff80f61b143c2869d0d861e0c35c899f0046268453989d706e603fa4d0c57d042233224cfc6c50f0a1a7436187830d7229844ea8373003e03fe07f805688670a540b3807b0d8e1de438c8001151229a41f48a871a4610fc4cf8a0c87d315f472b8a8a85fb017417e8ad119e22a4c6f88a7d06aa33cc0b3800100f61b0c36387830ef21acc38c83e9154a085c2198ac71a4610fc510899f8a4e02c417c848f1a2910ce1b980010cda0edc023848f003e008c29389e914ce021c68643e98d8e1de43748a931be229f41aa8cf3000219b472282970422067c12a81eb002a0bac17c80ef14410bf60b380010886148c29483e91be20a9c71c85f5150e23842fc82fd0e2a1e0c393845115150fa600084430a4e0fa42bc843311c2348c24f8495151a041c50648e18fea2afc46bc42515811fd62168427159115e6143829114d510ce00083e90886059c03d86c70ef21c6437482fd09ce2a1c21982a31c91139e2218527091e059c691849514d2042c50644958cea19dc1518d88886719b45388a8715320a8c12a8217033a07b217ec0010886149c2478dcd05f90fa622182ab8a4e148c33c862b0c4a19d414e85f70b2e089e24f854101560222085c0b100e30be468a405d8c561894336807100ba2b7c113893f1586042c21982ab15620fa40af812314a233a455083650376368453c859b0afa1fd21f4cadf000219b41f48a79054a0d941b58ce905fe38d21f4c28f086a068c1f4857d092a3322155c3290555138e33a86770cda17fc30688e0855715e456f410b80e2017456f8227127e2b0c21a8a8f1be229e4149857d09c60aac55881670215138e02e8a8f012e316c14b8aa0821737c453c893f1586042c69c8495842e2a82085c2970215089e02e822708670264569425f852e3852113c07100ba2b7c566822715620aac12f43e9800219b414d8ce906d62944175815f19a50aae000866d19cd089e038805d15be089c6f8825e844f01c402e8adf044e097e2d98a8e844f017453c807115be10c40b3829500f6089c550821704be17f456e425f852a29ea113c6c50f0a1a7436187830d72017433682971c2a094412a89e704ae067400f811f9c8e015c1f480ff823e003202ec07101fe0174113825f0556025404c8aad06560d92155c05d00e203fc113825f133a0a3c412816900f61b0c36387830ef21c9c38c82ab06ca08b41938aac855701c4412805d01fe089c12f82ab13390d76556811706550c9e1ae83588557000414c8169051e19b41938299127e000455a807b0d861e0c39386c70ef21c6414c82ab06bb178c228844d0a2e10041db836d07f90c9e1b38aac84bf05a4194893f064e026456b825f013224fc560857315a90d661dc83bd06da145c74083fc864f2094146807b0d921d8c384835884bf18ac312866d04bd0c960118046855701ec36387790e321b0c3c187270772394469c836d0bf2082c1ff8081059d089e02e80ff00e20c941558227012e0264556829b1539089e03880ff00ba0c94155899d010e0ffc1bd836d050224fc412816900f61b0c36387830ef21acc38c83270536235c219857d14d629bc0128227008d0c9e038899d045a34b453642ab8502189449f862b0b36090c41281690cda0d5419482ab064e01ec04c8d6b15ae237c2be8a74864f0a04312862b0b3605a433686c90ec61c24193835d11be178c47082bd0ff207a462443278d921d8c3848abb14f90c96193832506ef025404b8099155a2a74195cce9149d0c9602e8071064e2674147862501fe24fc315859b104a05a403d86c70ef21ba424a88d719d620940b4899d051e01ec36387790dd21c6436187830e4e138c273866d134215f454b8e5111be085c2e0832b064a267c1bb49a18cea19dc306899d051e29ac2ff82271aad235e5548a710af62a6224ac071104a05a402e8327133a0a3c03d86c70ef21ba436187830e4e189407f893f0c56166c33c86750cda268424a88df0bc635f45548ce9149614f446b4d7d8afa1fc45368ce9148112560b4828f00f6138c273832b064a12543b249a199d62b0224ac001092a2ad23b2c0010cda0d9c53644958d961d143b286c70ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ab21f4c435076a0004293848f07d20db41b983ff09220ef2149c29314e90fa621a843286bb00141da800b005e267421a805d0002148c2948527091e0fa41fa835d0afa1a9c536828f19d201ec0af8a4086bb002c02e80010a4e123c2918529000a0ed4017899d07d20fd421a86250c56166c1ae8d488d4f0ed433684910afa0ffc53480191be516be1de8c5908a10fd621a83b50d861b1c3c187790e4e1c6422583b7077a10041b683f509210fa600283b5001600bc4ce843500ba000429185290a4e123c1b983b70e2a1e0c39383ed08950d76091807b05020a4c3b2400b800a017433a8677087e110c4ce800b155216bc1ae8a990c1a0d940dd85ff14e2085c40b435d800a017421f800b155233a408b8a4a8017001402e8443133a10fc315862500162ab41ae8a9d06ca06ec53a859b0afa085c40a435d800a002c1ae411f8d8e1de438c86c30f061c9c1b98e57076e15f42478a6b0a3a17fc4f8400b800a017421d8087000219b408f800b15560dac17f8105142d002e002805d088626742d9800a823f001402e8443133a002c147843b087e108c022811f14e6124410c86a6823f01742218005003f16cc4ce400b80ba110c002800b003e37c41b28a82803f017422186750cee002c3068005133a10ec21f8423010e047431586250cda166c00f825104ae047c09183259a9215f42718a6a823f088408f8a9b14e6085c2ff8cba84430a241498a6a803f011453f8a69042e15f446e400b810e0014000866d001637c470b400b800a0174221899d0876108c04380010016389c07f801f04be2a0c5348ce905260fa46ba86a8803f00144ee801f19d2057c4e940ff8cf219dc0288405083a19b4466400b800a017421180870002048c09080ff0016007c12f8ce31505007e002805d0886267421d842313b2007c4eb40ff800a0174221899d0876108c5448a73003f0a4c07f400b803e0dcc20280590d7a1aec3bc87850e321ca4110400580ba0004002808b012e023404c8a9d03de002c2d785eb1ad616bc56482ab064916be21f8ac0801701740028095011a02644f28097153a07bc0458001008a0ed400585230bd616bc1fd8a4f082614dc1ee45eb85320222005c05d0876002a2d7c3b5005e114e56483258b662b5a0f7c9e504be2a2a0c9ca9304be27a2017c62b0c4a2682005c0050132023404b805d05fa2b2454e89e504be16cc545400580ba00040f7828d065200141f3843b0a46002c192802f032635ac33a8677085629dc656402f80ba10ec1ff837b127e2adc4d180010a4614a41b683fb08020f9c28a8a710b5e17841558a991ad6085c0d18025008e1acc35a86b70f061e143bc86e70dda1c4c39581ed048e0e441c984530a92171c12d84f70b3a00ba2d7c3e70bd50c96005805d0002001421d852303de19d433b8435084e2b5c19282a703263622192c43b07fe0dec00082ab051a29d454e8ab9042e009402386b30f061b9c52f419387fe0dec1fd867705320224052819a8017001402e843b07fe000429183fb08020db4293848f03de0a340b3807b0d861e0c39386c70ef21c641db8529089635aa002c05d0002001421185270fea002c55f8d23093e064c50b422b854e38e2005c3ef000b07bc02e8001000a002c2d98abf1a4610fc50b8527093e064e0838aca801700140f7828d02ce01ec36187830e4e1be41aa805d00020024293848f032608ac192800b02162afc6918a16845700042918529054e38e42fa85f70b5e2a64562822b1c59064e00080090a4e2b1c0c9849f020e2b6a2d7c2991c6e17d42fc84508017017400080090a4614a4293848f03de0a340b3807b0d861e0c3938515064a068c1f6810b0326002c1ba85f10bf2318421bcd5d14310dd62b88cc9042e0874551400b853a002a0c9cac71a462882085c1670215002e004807b0d861e0c39380010016064c1138ac6832717dc2b88e5b15a9002e00080090a4614a42254009887e110c563400583de0a340b3807b0d8e1de438c86c50f0a0ca402e8515000210dc2d989a5000a149c24783b70dde1b64004800b06ea049c12384fb068e16bc626400583de0a340b3807b0d8a1e1437784370b66178436387790e321b0c3c186b30652021c5648d6f048e095c00284e3153500160b3807b0d8e1de438c86c50f0a1b6436187830e4e1acc00283b90ae62b3a002c081010e00140048047024e082c09b8cb1059629342fc89f1032510de02e86750cee2754537843715a2110c53bc2a71b1129be4ea81ef051a059c03d86c70ef21ba421b8a731536085c52fc2ef198927560f7828d02ce01ec36187830e4e017400089d5053210dc56884430bea148c2fc8ac913e314a422849d5876a01743158625086e2b4422189a1853a365221bc1ef051a059c03d86c70ef21c6436187830e4e01741f8843707da088221bc00113420bf62218ad684430edc725844a83df059c02e81ef07ce088417e8e07086e17ae4f88cac85fb0f9c6c1842715150886000843b0a4e123c1ff837b06da006449f83550cda08846f88e0704aa33cc14b807b0d861b1c3c187790d661c6455e83b713aa29c2110c0010876148c29483ff06da0fec20083e71b0610cc38a87830e4e112c54541ef85fa07bc2158431159107be17e829502ce0174000807b0d8e1de438c81ef1be22a241108a871a4610fc5068527093e) (ReplayFast.packedGroup 6 0x16cc55f4d0d810e00043368023197e04d400a80b504aa341c49f89fb93f62852683ccfd19e216cc6304cfd808a35ea011c0990846021c002866d146228f449f8da31466382412f8251144a273c12b807b004610146a7805a852b18940f78295197e01c43368001026a005431583b5010e164462d4a7786123762038c66d010e000409a801504aa02d465f8071087629dc0b58a2118f6285a53bce2f19d632bc53b857d19e32884676c0f9140533ae04c8423156e31866308a1680e332fc1da866d010e000409a801504aa02d40568017084600140b7844507fa10040388a1c9963295466789e8943b287407c8a0080e338bc04c807b0d861b1c3c187790e4e1c6422583270a2e28840388a7c995f2a4c2be8a688d3729a4506835985f222d214ac0990846001451e829506b237c46d1843b02de28e403d86c30d8e1e0c3bc87270e320c9a1acc005147a0a5404c8423144e15f434d8da308760d6234dc0051c12097c51289cf04221a6a1acc005147a289c2be83b5052a0264211816f088a28e403d86c30d8e1e0c3bc87270e320d6262dc6250612082255ec29114d1284e2bb8a3a83df07bc00283259b9228b43368001055704d405a80f913f107be671829d000a000433d86790cda32c40f78a350433337c09a80b518b602220f7cce319620014000867b0cf219b419281ef045628c466f81350bd602d462d41ef99c632c4017893f064a0a742fa85f70ae207bc146800500020aac0b7842900f61b0c3c18727142608645394a138bf2338c5094325853a338c65885f50bf217dc2b881ef051a00141da8427005e0c940b7807b157a1b0c36387830ef21c9c38c8e51089a32bc5664ce3800a000404a808d0132293c4f28ccf146932c6002844302de110421e842303de0a3414e80010cda338c6588a35197e04d450c80b513ff03e44ff4ce3800a00043368cd3946232fc09a8a15016a27ee07c89fa99630014000866d157a28cc65f8135142e02d4630c0f913f93166002844302de10f421180010cda2af45198acd14e632fc09a8a17015a0be46a041ef83de37c462c4c5b814a02ac0ad4c59800a28a4626ccbf141a19b40008135016a2b6e07c89f48d6f0edc67686b283df07bc14e800500021adc01785f70bea0ed42b884371b062a2c53484250522089c0b782188d6f07bc14e8005087a110c2208c4d15962b6c0b782910d6d07be046809903dd1ade211829d000a01ec36387790e322af451a88150d6e32fc6998a1895970014000866d14622b2c5434c4d800a00043368a27159629a256dc005000219b45198a89159734ac09a4abd87da2aea0b7c16b02de287465f8a3895772adc03d85710d8617cc3c185f91bd52ae65448e0914c12ade3548e56956b2b0449f8ac8953f34745524a7b8846125253bcd3f14f929be12982571975297e03d86c30f061be410b83751b79275612b8db49347085c65e49a18c2217c24cfcaa1092e283a46ec6110be5233656b8441158120562218ad28fef149c35a8522864b00042938523091e14a419247f5951e10fc543476582ce05a455847138cda0a6c00083668ddb344c03d46cd933a0dcc2be8d308d6f15dc56a44298852109469046a785de07c210cc21909c701ec36187830d66011c0018cc8886f19b41288433858602221bbc03d00d90cae534825f13ad0a4e2bb8ae084430ed41db83bd06da0dcc1ff849115a1047e2bb8ab280bb277412f8a828017189418380f4800b00141bb80010cda002c67082928017088408f805d0a2a0cac149800b000229d454e8ac1086e085c49f8165159210c467e8d811515002e149805d0002002c353432b800a138c4ce428f86562672110c11f00ba000400585230a4e001411086b7051e0d94149428f800a002c02e80010a4e148c08f82210d6e26742158df1091e19e433a866d05320a4c1b58ce905d60bfc2198541093e2a1c50a828f1b391ade00086250cda18b4153822b15520dac17f86b589aa12ca110c11f00ba000400585230a52149c24780050cea19dc33684e3133a10ac14986a70c1a08840dd86b51a461adc2ff86cd02ca048c50582170fed1b362ff842b1c211ade08e8a6b1a0e283c05882f31a291ad633a86770c1a29c454c82170bfe205a353c5230a4e19e431286750cda0a6c674836b0a82128418544e385260cae000866d1b490a4e08f805d0002002c29380051552348c24f8a11020e2aba08fc00b000a0a4c08f832b07d20d9455643e98cea19dc53b432b823e0a4c005800500ba0cac4ce843507d2088438c87790d8e01ec0918625076a18ac2cd8a750afa35221fac3b51b2d0cae08f83b5001600146cb82a91559047e149805d0002002c29185290a4e123c0028427023e37c4192899d06ca2a0c54a828f0bfe1144397870d0d9a01ec09184e2864b0a9c195411f884e0a4c02e80010016148c2948527091e0014353899d04420c94091807b023e0fd2192c625076a18ac2cd83248d4f109c195828105520a8c5418a6d152a068c10b85af1b8e0eda2d7c7150e3a1e0c3a287270dd611440f685f90ae217c2219c11d0cda057c6a98a4705fe0daa1aec4d50a810a4e005805d0002149c29182930cf219d42f584d5133d0cae21385f50bee17e42b885ae85270ed4005800500ba00bc4ce843506ba0a4c1f487190ef21b1c03d815f08660cac523443399d2)) (q (ReplayFast.packedGroup 6 0x14000843d1c0e0ffc00b837b193e28bc5158a31144e28a40128097042e011c35987830dce284c54b4021811a00846f888cd0cda000409a80b5197e318404680211be223343368001026a02d465f8df104210086010808d00460014000866d19e60bd465f8135016a08640b5816f142a10fc0894219804602340108cf305ea19b40008135016a32fc630808d19e6008c01082f5043a0fbc6db866d000204d405a8125197e03e414a8218843b19b40008135016a32fc10e8cf085eb00140008a3d119a28ac5198a31144e10c417a816b02de348c50242f5842e025c002866d00f61b0c36387830ef21acc37c86e905ea281417c86ed03d6178c0ce8a6e85eb085c04b80050cda0bd400a825304ae0acc2ff8a3485eb000407782eb1b2607aa010c08d004237c417a88cc842307b456d85b319d907b663d8a20820f2a6c71e8a7e80430ed40468023000a041c65f802102de0bec0388d0c8043008c04681070cda000409a80b5002a189465f83b50c5a07b43fb808d0046041c65f866d000204d405a8219011a008c6798107197e19b40008135015a18941868125076a320401082111b6e0a5612b89a28423387c507899f1a2900860838cbf024a0ed46408021052a084454d81a3092223520f6c66d010e09546834107876a1894315859b000a19d433b8a3d1456289c2be860d146a17fc4c9408d804602341f481ed011a008c00280010cda041c65f8135016a0d5c0b5816f05f6044e293849f0226286a1abc023011a07b40838cbf000219b409a80b50432023401186750cee2684046800106ae149c247802303da041c65f81250cda04d405a8dc5054602b42bc85710722085c67e8a9703461bac1ba87450daa0fbc50b82f901cd0e4601180f9941e03e44fb4357804602340f68107197e00043368135016a0864011808d03da041c65f8001024a19b409a80b51b8a0a8c2bc8cfd07220d5c63043919bde17c21abc1a306ea10bc50e41078af200140008a31144e0d5c29384ab093e28140838a3686af001424a8a29034628ac04b816f147236a452f41ed811a008c1f4808d076a07b465f82fb004604943368001026a02d41fa82a30042318217dc00500021894316816b02c605bc50385270a4614dc25941258002025404b8d25024900861b9842d0af219b40008135016a32fc03d86c50d8e1e143bc869d0dd231340108219941603e44f940218cda000409a80b5015a32fc0d1800d004227dc4f5821705f233120f6c08d0046001451983e906e610b4011800514560a1c04b8a27042e0fd41518a29034607b400085230a52149c2478005076e16bc51a41ed800a289c10b83f5054628a40d1842d050e025c0b7807b19921b0c2b887830be21be471f408d804600043368441011a32fc09a80b513f6008c33680870002023409a801504aa0aac05a8cbf000a110c0b781ed18b615c410c42ab9c820d5c53f421999d62b5456485b5153907b633680010046023409a80b5197e07b40f7c9ff143107b6011857919c6021c62c408d800a110c0b78ce30882108c0408087145628cc51a8a31050e2aec55b8401080610142b88a2f139e00f403782570df9008e00280010cda008c51682ab1b91008e0f780010cf219dc011808d1be20a6410c88cd07f60ffc69d85ea811b008c00280010cda07b4046893f07fe28c400b8134811b07b40f78cf3004600040468219052e0bd63368001026a02d465f821118c208763368001026a02d465f85b319f908463368001026a02d465f8cf0811b0014000866d146228f45138a33119a10c4704825f052e094421b8227144a273c044816f033e084404682bf1992178c40b41ed83de33cc0118005000219b434d8527091e07b41f383fb07fe100400c801706da0dec64f8a2f147a289c6b08025086a0efc38a87170e3a1e0c3c287450e221a743758393072237cc00285c30a8e266451481a3152e35fc006821d04220bec17a845b1ab107b601180010d36149c2478523076a07bc67986250c5a07b465f86b483db0ed46408005147a289c51988cd0afa0dcc70483bf144a1c740cf82110e8a1bac0f6469b83de33cc0118005000205bc34d83e707fe005c1b68c9f147a358421a83b90e321de43638ce300f51a6e31281ef0c560ed42cd8cf3004600043168c81156a347465f8219061a12dc14b8295159616cc2488acd0d36285a565c66d000204d40568cbf000a05bc5108cb914fa0be468a8095011a32c255ac1ef076a3204002816f19e6008c00086250cda026455a8cbf026a086418680b5052e0a5450e807b0d8e1de438c822119e2125c6854ab581320ed46408005147a289c519857d156d086633d86790cda0862466c0051ce1008e0118acb1be234ac4668a8b0b662ad2695c08703de347465f866d000204d400a8c5b0c5618941da85909a3b001451a4acb800a008c686808703de00043368acb146a32fc09a8015016a09546b58d069a1b021c00280010cda0bf421d8a35159204d42d9801504aa2a2a565c62503de18ac1da859b004600143168ad7146a29d4569857d197e286425b869b892e25e214ac6250c560ed42cd8caf0d35008e04381ef000a000431586250cda0a54565816f1a1a37c47178023197e04d400a8c5b1a2624fc2c84d1387921112686c005052a2b2c0b781ef19e63432565c08700020024113843b1596) (ReplayFast.packedGroup 6 0xc34000829d001628b44d780a900ea289c50282f90c4a18b40468a31096e084451c400b853a0014005821d088217dc09283cb0a4d0876312830d011a025410e8295955608862748ab0843b18b4312808d096e19b419489ed043a29cc55f8acd05f2125c448421d8c5a189425b86790cee19b44f684e914f22b0c17c889107da124c4478ad907b2105a04ac00118ad002e14e8001136e2a24054800b00eb1104044400b811a326a002c6790cea001403a8e71042e087405480951a46088400584a50a720662110c00500ea39c410e80951a460ed41168d23076a39c419482210b6637a469042219a460ed41f54095842e02a433c861f0c56189433b862d052a002c247819918d6025429481371a8e31fc2b483db060e03bc00b80ad0166121c1d9840104420ca417ac01f155508866408453024e1b6c36c87790f0a1c64394822108922b142fd8ac6852b19e433a82f5155613a414a8ab085eb0ca411286790cea086414ac5230a4e12842a0428f89d22b7a10ec075043a002c1e3800b0102111428c819885170bbc53e421d800a01d42118077043a348c1458aab14e62afc08f8ad100f61b1c3bc86e9134e35fa145c075000a0874691842300ee0a2c5368aa901f21b32145c453065216cc21180810c4a29f452a81a3013a01ec36287850db21bbc12382571966049c0568281860e03ba10ec21915562b341948de8843313a42d98ade842f00044df81ef8b66272203ac29d00ea02ac0448441088601d405586250c5a002c256809589aa066203ac29d00ee000403a89af146a288c054809480eb01d40f7802e841f086c04e8cc883df348c092c29d0002315c054808880eb01dc2218075023e13a4528809d1029047e564809d149903e6556809d148d025e00089b1013a2702002c077000226dc5448a2914d2025c5498431023e03e403d80051a46149c5438a8b091e0dcc6578093077e276438e80311b0a1d1463f820b0dd6357c52c40f995122a4c21886c70ef21c6409280f9151d049654484e91451047e5498a69150618ac31286750cee355428a8d230fea166c5458caf060e181c54882ef022717ec45940f99a46149c543848f06e632bc1df4097800226dc054829d01122a2451484431935025604e8075011101de03b828d051629b203bcabd150501d6221800500ea01dc6d88a2c80ef108c220807b0d8e1de4374844300ee082c03c8a6d1552047c54b4079934e13a41778a7880ef108c03d86c50f0a1bbc36187830e4e110c040829d059e0b1c2fc825700ee0ca45568a470fe22ac203ac423088201ec36387790dd201d45138a310346284c0f84075884601ec36387790dd21b143c286ef088601e41058cc500e901e6220844301020a74163825700ee0ca45368aa91566068c2bb81f080ef091c0d1807594e601162748a78804336fc2f940059512326c51440018cda00040108ce100420004336809719a2008400280010cda01146738a28808b02540028a2b144e085c04b893f14620f9c022807900ea01dc010821d041e358469e8a96812f0084000866d012e04d400a8d27012e000465f809500420874107810701f2333c67c883d189a16cc12e89e281f301146ba85b31b0d025e01080010cda339c01080010cda3694466408d888600ba022c02119c601140008ca4808b0114000866d011a04d400b83ff010e07ba046c045012a24fc0108005144e28c45158217050a023410784350afa36046f640958042001400086250cda0a6c674836b061632fc07c4045804200043368ce1004218940228095197e04941858db8812b025c04a8021000a377c511404580420004312866d008a0a041b58113197e0c2a089c021000a289c1428a2b19d203e608b8a22808b0084000866d022604d400a8d27043203e401080450cda087410781bb020e10d42188d710bd217946c182170ff2091463e421d8cda00046d28020843303e4010811303de0a841548107041e31342d9857b14e507be336800106ce0082089c0f900420d540028a2b1466289c0898431051d044e10b800500420004336807b1b021b1c4668a290ef20aa43748d6306d503e63898021800a0084192407188860fa2011c423085a08ac5544021804600140008021127e01c46f882ab022603e403a807902de10ec29383ff07f60bec247836d080232fc5158a31147a0edc51a8715096a0a5207cc93f07ce001400086250cea19dc336862d01f232b468c8a31012e32fc09a801707fe0ff4211843b080201ec560860d1a4212dc36185ff0f0625f43938517089d03e6000866d043a086409a8125002e02d41ff83fd0846100407c8cf100f61b0c3c1872703de0a562ff844c843300140008a2b140a28f404b843500f61b0c36387830ef21c9c38c821907fe0db41db848f092e149c51c421d800a000465f8a2b147a025c21a807b0d861b1c3c187790e4e1c6410c83ff002e0db46c84219800a28f421a8a2b012e10ec51a83271471044e21e83e880e3008449f8023000a0004038807500f205bc21d852707fe0bec247836d06f632fc5178a2b1462289c01282170d6e011a038c021127e0014000866d19a6008c0108579011a24fc00086250cda18b40898cbf026a0c3400b83ff00e210ec50c8a7515a612dc17c8211892e22ba089c579011a0f9c0028a3d1456289c6b08435012e085c271408d927e))) (q (q (ReplayFast.packedGroup 6 0x15c42fc800914e62b3c148801d061a285c17c8281034607c437487790e0e3932140c66d15122ae4128821305821fb200ecac9076a05740b98181149a047c56684291cb100260028085010617d433d86790c4a19dc3368009061a0a04704825f04a21074160801d02ee055c10e832505f2281c50f89cd141204ec1098796843b087409087a6803b13a404180850bee15c40ae8a6513ce00747198a7915a62b74109829101261bb2140c62500120c340028083010a17dc2b8807502ba01f400086790cee01dc1408177044a0a4c1948327141626d453a8a41016200c4212809d00f61b143c286d9024e04dc1abc21100d90c9e0bb82ef0346020c04285f70ae2057433c8677043a07c420b83ef0dd61d14365807b07aa025a149c17702ba01f400089b71516290c5348a0d0062109404e82f90dda082c02742258cf619e433b866d083a055c1498329043a0bec17c8a75148208944eb42fb8cda281c50c822513990a4e5458a4314d22764506840502760be43d442818c4a00241868075076a000433c867718ae001c00e8329041f084410e4009800a021404185f500fa19b40b98181041e382412f825104aa0b04008804f000226d44d489c5138226c404b89b3052210bc2028008841f00140c08075076a01dc00384e914f2068c0c08173010602142fb857102ba38cc5288ad3041e2b72113c66d13ce29445698225827610143d8421d8cda0fb44474075800a0574042802f190233cc03a8aab14da26745548dc106e615f410e8a11016216cc541805d1c122974014800d0d3a1e14362871700f634cc0478e42843b038c274879880eb18940028085005e18ac2cd807514e62b44248821d010a00bc56884910c4a18ac2cd867b0cf205cc112832902422a243f0825f02ad01d60028085005e33cc312862b0b3632040ae80830cf619e43368227061a0a040bb832700ea090c704825f04a209540ab8257033a0bec1ab8a71141629041958a5706e602c409d8029011e0034149805686af0be450a8a07141227342be808f143e084c66442fb85f631246b282fb8cda224c09087ac80eb01d417d85b314d10c9e312862b0b3619ec33c866d14fa288456382f915c215dc4498e190242097c0ab87ac85031894113830d000a02140178356844f18940028085005e18ac2cd8181060e13a453c82ef050108761868359142d01d62d9807483270004046c21d136d00260148d50800b000433c8677000a097c14b8009032628cc4d78a27147a273c0548089011a0f2451a841d147610142ba8942811b00140c98009147a289c5198a2d04be19e431586250cee166c518857d011a0c3450282f9083a0c9a0c9c005052e064c1b683b5044e08b21b6c0050486064c02e8e0914ba00a40048dbb155633cc336829704aa06745548373011a28440588165001a1a743c286c500f6024c5564193801219b4002829704a2095c12f8e090c4a19d433b816703260ed4113836d01520234044830d0792181c1c88acf14e62b4456485fb0aea264a1c8c6750cee181c33c841d07d600741bac3270bc622da1b6c001137e049600089c9086204920c9c00919e619b4002825f0cf218ac31286771902166c046830d06da145420e8193134a29cc50b8ad109222b244f182f9112622ac04983230216117462741938cee19e412f841d052e19b4128825704aa1894315859b033a090c0c98375064a19dc33c841d05f228644e68a15080a15f44a1437584be090c193839106560dd453a43918afa2b044f08375880a22b2193c3ed1155064e5108ad70326391456380b1064d0db6312808d061a0024315859b06da29cc50b8ad109220d621b6c0090c4a02341868357803a1894315859b008a0a062748adf1aca22d2046c66d000a0a5c1408254801319b4002829704aa097c33c86250cee18b420e808d088611040048a39146228b45198a27146a273c1408405061a281425b82f9092e229a004c005011a110422180090529023614b84370be900260048005052e19b412a825f011a2384140835714e6285c55f8ac913c62b3414882f901620dae24b80931a290d5e046825f0cda0a5c12a819d04a2095c70489ed016213a45698ac314ca279c193c37300521014049805b001a0a4e34f86bc850300543128280824b00044da89c1136626a41488029080a024c005ce1300b5001600280091ce2059c555801f150500260058a2d02d605bc0048a048017059c0b2876514220026691808c800b00140058e71024a0a4c17a8625061a19b4194800914e6285c17c8896801301dc1da821d01520024029c2ef0649007627489ed05f229e2004c32907de13a40f685b307e202c453e8adf0012068c293848f0216039c36986d10ec61de435186f10db600341238127003a014c12b813700d627a2149c12500160bd4312800b0c56166c0928e71000a0c343368329052629cc50b8ad109220be44494293824a002c7388625000a0c34194829305f60c961788a0a85f70be40f642938c4a18ac2cd866d112616cc53e8293158d087600081ee824b002c7388625000a0c3403b8a83151229a45068a9305f210c403a83b5000e10fc293848f021610fc293849f0a4600044db86790cea19dc545854101262764113812504230f5420b4125806202a4037806d057205346ee40758c561894543859b195e22d2005c625000a) (ReplayFast.packedGroup 6 0x42e04d81670cf219d4085843100f20a3e336808704a2095c1398d1f197a0834531410b82ce19e433a80790cda021c17e825104ae09cc65b820d14cd002628a857902ce061404385230a4e14a424780091482295471889d3012201ec08586c7140e1de469187191a6a292a004c16701360a3c4eb813b00110a3e0b38009027627a4218810b00f627343638d5b0ef20dcc2be8719077d08960028007044908b62748a50844b19d433b860d051e13a468d42138cea15e40b3867914d62a7c55284e9154201e421f8a9d153200ec1b9857d1a5d061633d86770cda33d412841138cea00140038677020e183407f83290226114a093c5b314f9044e33685b319de231207fcd451525011609d87c4803b16cc4db4007800a15e40b3866d000e0a8c128825504ae069c0228a7b003a29cc54d8a611592083407f4045800a001c1518044803b19dc33d8005000e0a8c336825104aa069c13f801d0146095c2bc816714f60224221802f09d220546d080ff813e32f200ec0070cda0a8c12a81a704a2095c002857902ce00745398a9b14c22934106809b14f632f200ec005000e0a8c00e8045810a371200ec6770cf60a8c336825104aa069c13f819d04ae15e40b3800114f601142218089014200744dc4045805e01140b3857900ea1b1c3bc86e90d861e0c37c86a70ae217cc2fc84e914a2299404d820d056d007600089b51ad235dc65e4007800e021404185f50cea001468740078c4a19b40038a8906520c1c00e400983161b941f78dd2800f00142bc81670c3e189433a866d000e002453a8a6914d6109404f832901fe011422185230a6e044c1128257060e199c65e888d062a231a089ca6b14d229d433d86790cee19b413d841d13ae101412e882881ff002433c867509d203fc53c4009800a001c00481130886061409382130449089e2128d6c844b00c405386790c56189433a867700de105c1ea821d8c22165c2f8421383460ca42bc816704ae091c377878505de1c1472641278886149c247857902ce29fc545809f024d06162218527091e148c29485150af219ec33c86770cda09ec20e81850652084c54e89e504ba0fb4414421382ce109410989db013e01ec08586c7139a1de46e78d5a842710940b38093080a383a0c2c4430a4e123c2bc816714fe27645458091024f109403d84e70d8e2a1c3bc8dce822715e40b3811319360ca40d184e915a610940538aa1013e01ec36287850db21bbc12382571a96340c09b8a01015f02bc09341138cf619e433b827b083a326c1948e7b022604962748ad2822719b4202882904ba00be2748aa08013001400385790cf219d4004802f01ff110c03cc52306ba149a017c0a102ce326c19481a300ea1b143c286d90dde091c12b8d4b005e04dc09380b113d901d601d8a9d149e2b4c04d8e208077109403d809f013a2912017c031014219ec33c86250cee18b46a5806f02aa105c05983d907aa3402004c6750cf619e43128677083a055c00484430a46149c2a084a1061a0892004c009065213a411340098cea19e429e89d914862a3c54584050a5e2392003c57902ce00044da89c1136e26e404f84250652068c03d86c50d921e143b186d90dde1c24123825704ba09644d489b30076001c68180a3135601ac0578137024d001e0b380010cf219d404a84430a46149c726854105f212844d640058cda0014041815d000e28b45198a27052200247388a3d1c12097c1288431144a273c12b8029005e002c0498a34805f101451a4009944e0a44519815d010a020c33685f7147628d42b884250012382412f8255144a273c0ce821300f100265198a35084a020c04285f70ae228ec0178a27000226bc0ae862b0c5a0024049809d139e288c018811302e60492004c291043637b2003c00502ba001c5368dc1001233cc4ce8dbb00ea2a0c02e8e0914ba2acc2ba8213155a01e60498cc880eb001c17a8009800e29b45558001137601d40028085010619e430f862b0cee19b42fa8aad156600241218e0904be094402e8a5d0ad210741608405042620241ea8559154d00260038aab155a10940028083010a17dc2b88ab314da37040ae8077001205dc07c8078801301dc0038009000a020c04285f70ae22acc5568a6d155600044dd80750c5618b40c280ff13ba00c40898125829a31fc05f83c50362006a089c03100fa19e433b835681ff10946e0815d012601e610d8cc88013001c0028075076a06041164007800a020c31586250012001c5398ad100f20c3450b82f901fe164c56785750502044c56440ff8cda397203cc007000a19ec33c81731bce293403c83291512097c4f181570276269c3d340798cda00764d38896800f19b4002808300f2094412b867b0cf2001c0bb825f02ae38241218625003a0c34004807502ba187c31586750cee049420e86070b2615a41eb8663041e0dd410e82fb05f229d407f832a843b19ec33c815702421f8a107c6750cee181c56b89e915c2101449c4079800a001c312801d061a00246798075032605dc1128079065216cc33b867914fa288417c820e80f32a4c53482930aea2a42003c625003a0c340048075076a001c12f83b50c5618942c98390803b00140c08173001201d41da867b0cf219dc6f3800704be10740ab80790439001e10c8006801301d4002815d010a020c31285f70bea)) (q (ReplayFast.packedGroup 6 0x9e452c82e3024a340c4fa82df10ea21bc65a8559024504964ec8cd90122042e1f78cbc81ff000c00080051be226dc0538d05000a37c401d8a7f0cea2a2433c867713b203fc549860d151610742ff840511d503fe0028df1000600044db8625054e03fc0088d47040231ac18440ff800237c465089b68077000c0028df10cf619dc055803b01fe085c03cc23300f2042c682827c821708cc0558df681ff000c05580051be200044db82331a0a001400180011be226dc03c823301560a6433d867701fd00ee0028003015600ec11980099a0a0022083c2f113d903fe13e82c6801308cc05582991be219ec312867700f209f416580090022376410183091bfa02560b9808880f308cc03ac035194100ee055800118ae05dc22185ea801308cc055804e8007002455580051be22a0c001801f803e0fa42218220801300146f8866d0012042a00ec1a503bd002600e8005000619ec0048df10cee00ec07f832900ea01e41188279024a062c04a80a1020d062e212843115ad041e33c8677042201ba04ac67b0cee00146f88003001201e411882790416007407f81670556025408385b319de062a092c67b0c3e0b8c33b82790cea189433280750c5616440c980a10cf619e431286750cee18b40378d4b082e05541ec839f01ba15040598124832718ac30f86770ad219e420e85b3041d01e60028003001237c400e80ff065201d401d804f0cf219d403e808100f103fe33a86770c1a03fc53f4095812a02bc522809113a502be04d808f13b5025603d86c30f061ae404a8a4514b6276c09d802904c6015a04accd9197501d633c86770cda00cc0188d47006e272c20f83ed0f61007600282a7000619d40b38df1055619dc1f4844300ea1b1c3bc871907e223740038571015e0ee42748ac2801337c404a80710325000e0048001137e0014001801c824b12cc28e4009800a000c00e8008823f0f2c259401d8cea19dc30380a904660a641674009800227240008df10039000e00480050532000422180070bea17dc2fc8571000626ec5558a4700462ab407c8aa906e60ee438a87830e4e1144226853108062abc1ec8aa68007001414c8009088617dc2b885f50bf2001c6f8816700062a24564811f157e0a34213807b0d861b1c3c187790e4e1c642288e4b0779000e0b380050532002422185f70ae217d42fc80071be2011411980a9015e0b1c12b8125051a000c0f58a4f1496024c1b989d30772378438b8a3f0f0a06843778e0283d70a3412b8007015e0a642fb8571013a023c71b81eb06e6068470186f30e3e0ee2001c28d04ae02bc0b385f900f61b0c36287830f0a1c9c3778e03000606841f6800b089a07ae531827713c904960578df114862a2c543809d06e60ee438a87830e4e1144226853108062a34091c3d91509044e0898a4f0126274a089c09d011e2792057c42d11ad011600089b7012e27044de828d084a0dcc6984009852a00146f8800915120ca400089bf015208cc5668a4d0cf219d4336853d159214bc02780330062351c4e587b2801300146f88009007713a410c8a8e80131d940028df1012a001c004803b04660494022809d0459011603d86c70ef21c6430f86750c4a199433684e9151e2b74561832907e2231c1dc85a30fe500ee1468c9a80130a64211842d13bd001e220822a800b00145168a270c4a0112002c0050002001c4dd8aab14da2a54142803b001226746dd822102ee2ab404f85ff015e07ac11340af933a29b4315862502ca2844691859b155215f40918d48801329b454a82850c56189433a8677044205dc221800902ca2844691821c801305dc556809f084a00044dd82270d861e0c3938009015d00ee003800515562a54523815f14da0a1410a8aad152a291c04d803b0d861e0c37c8009056d00be15185f6801318045594007800a00040b38579000e00240898177005e26fc54d8ad1159210ac04f85ff00f607ae36187830e4e02be05389f1033100be00380050cea19dc004860d0c4a02bc0f58307124217fc0178a7483d718940228a6a831719b454585e713c902be2bc81670cda2a9453e8ad7084a027c03d86c50d8e1e143bc86d90dde1ba4057828b042a330c4ea81ea815f00044e480a702ce2a4c70c81a3048e095c12e89e91a96340c09b80af1405044e3128113060e269c45241138c4a13a453c8045860e00be17788a48013001c00285790c4a00240178a731536293404d818b159a06041868e5f142d00be0048083000a001c312866d005e0604186804504a20614139811305ea2902089c2570c4a0c3427284eb0af2059c336811301360fbc10985b10b5a08344cd8a0b114a0bdc19188c8841b32f410688a505f22822109ca7d14ce083465e41138c4a0c345358e1f11490116312830d0af2041c0228a430b662952022c16701360fbc0f6807b0d921d8c38480450b66397c534404582ce29f454982f91c9900be0028225005d002633a8005000e15e40b38679001229cc54d8ad1149a026c089818b159a011403c8423051d0116526867b0cf2278c0ab8044831729340b3866d104a01ec46486c302421e0c371818b0a5e2b22089c66d0217393c5444009800a001c0898213044a00240858a410c4a0a4c691830d05eb397c503429394aa290431586250b36292c2be891c821715e40858a7d0cea19dc3068d4314e9) (ReplayFast.packedGroup 6 0x27340168a0c8043000c3128cbf061200340b88ccf0cf219dc0298020801b000c08e8625197e0c240028045001a082c0148dc9148e2a540b0807714da37c411882ab150629742d98259133a008c68b4077823a37240b0866d05e60a1444683ef1a2e095c1228db7150500a6006820b000600140228625197e0c2433d867707de0fb404b8df104620aac13c8077011e327c041808d005228fc52182f104b22082014c16b0556189465f8309005236ac03d408d8cda29fc178808c811f0aac3128cbf061202d404e808f00f705ac178807a813b03ec4fb40978006189465f830900a62292047c0fb13dd01ee336809b197a223412280f713e900360018005008a02740068c9f00fa013a02ec6790cee1072006c0b5001901163128cbf061200044dd89b9135a017417880450fda37c410a89b4805302bc0c2802919b232f2014c9db14b629fc1318029001501de65f8a07141e28240b1809b197a095c12c8db7141901761058cbf000226ec4dc89ad00ba0a1c0b58d69008a36dc12b810a80bb05c466f8145026e333c65f8001137226b46bc89a913560a1c0b5802700ba015c35d87850d8a089c4e0405d8002095c12e8db7136d011665f8001135a26c402280f71355011600089b7137219ec33b8dab135209ec016c25d1079003604e867b0cf2013c6c2807d012d00160018cbf000218940028df1001a08cc18489bb137e26b44db802d051a16cc1788171199e02ac02e89c8801b00140018cbf0c4a19b40068171026a005453b400d8006000400680051be2000c65f867b0c4a19dc1848df91b96376413e802d00223612016c0051be2000c00089bf136e00b40f7403b802e0eca016c0011362058c14c8df1197e19b400380450ae217dc62d8085002a04d2002c003197e0474000867b0c3e1894336830d000a05c46678cdf026a051400a807b00ee00b401d8dc9137629b44ee89f9150608d46d682e514ba37d4179808e807719b40b88135002a01ec66f81450156333c65f805300ba19e433b841d0076048a047c2df103501ee3368df2805b000c0028171199e047465f8625061a19e433b802d1b922aac53689dd05e62ab420e84051566086c3f7402d8cda05c409a800f0156333c65f804f005901763368135015a047465f86790cee0a74044841d0846110c220816f00e2285c56489e3159a0dac55f402d800219e433b89b5137e26b417c802187da107444c40058006047400080051b9226ec5558a6d148e0584016820b046a297455982f3033e01ec1218db7052e0174160808f004233cc4ce8dbb0aea332203dca6d00ee2a0c66286eb0e8a1b2c55680f90d7d00b6000800d81fe26ea004c0a9009d00160018cbf0c4a0c34336802d19e6001412f829704aa00540ce8c9f010a05740be86790cee1074089800914e6269c566870b06b500160018005020e00b411a820b0cf633cc0018cbf0c4a0c3433b800d04fa36ac03d8123942e03ec4fe407b83da062c03d85b319f5041e001800501ff02a4027809d806619ec33c866d1ba900ee0f683ed0076226204bc15b19bd00ee17c812714d100b60018005053a00ec105823500420b046db800d800632fc312830d0cda01dc0068a89134e0232006c62b036232fc33c867707de0fc41f6807b012e0bc444c841d082e36ac018809d0346331437587450d4a0e5400d80ad001a04044f7802d147d027607d89f2812f19b450582ef011b2234122882080f718ac30f86770ad219d4312866514d2290c6ba8a0d1516296454882f9013a067c66488a30b3e227a01dc29d000632fc312830d0cf219dc336803b0486097c12a841d002a327c04285f500f600261f6800905e2226203dca73134e0a04567403b853a000c00280a90cf619dc01d82c704fa01e60188d8480e30fb444c403b8006001400fc03518fd002650582ef1131001665f8001136a26fc4d889ad0522058c17c8005139210c42d989b71b6e382412f8257136626a4047802907da002a002c0010cda0a744e08097084a01ec36387790dd200140f8819d034609544db4005853a00042b885f70882271c2bb89bc8007000433d8677000a37c40018a33135e28a473882a7000e28c42168373001228ac00f803b04623354512403b945600044d78a2d0c4a048c502830905e208043f681a5043e289200fca2b145a37c4514828d000226bc51181630136007c10582311b5e32f200fcdf1145a288c0b18007146228a41468a2b013601ec36387790e320a9c00f81a51c46080a00fca2b1be228a433d8677144a09e412c87e7044628ea004c003146600146f88e71000e28c41b9842d054e28b4514828d000226bc11980a9146a007c0048a22803f058c04e807b0d861b1c3c187790e4e1c641dc85710be617dc2fc84430fe228e2001c0051be2000c01d8aab1506007c00089bb014e37c433d867700f100ee002867b0c3e03fc194803b00e208c417186750c3e1894332866d118e0c74431403b81fe0ca401d8003000a1894336807102460c2404681250b66041c50b41258cda2884178888c824731ac6a38ca0811b0a9c312866d0612367c4f6808d020f3894446408d8cda13a40838aa11b361faa038c03b000a37c4046800100e2315a046c001011a26fa07fc0051be200ec15581670006000433d861f0c56189433a8677136e29fc54480ff041608c454886650ad2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5403b46eb860632543188389003517ce0d282088be317c404385f28dd32b9c0828b228dcf12fc26184c512b11b962e78232865f13dc22c8280849b0cbc126413f88d618c209cc13f02722c1a371c65906191b86288842e8dbb054c31781068db7195425b40778bb21a3a002c00500ed17ae27b85ea8db3151c2e1822c8dab152c0b546c38c5e189c25945998c821b0a2cac5990c4e1652369c6d3171604f458546d3827e04e458244778bbe11da368c5d502a51b3622b82808d97042457446c982022b8a363cae901f62b92362c1170222041459046c386a2314235fc1d501f11af62a585968d770d2c19a4047808e1caa35cc0850102066235bc08100fe17da1fbc37b07ed1ad61a68c508163059405880e68d67119c307c3890c61182e305867f0c1d063e0c7869a8d5f068410b85b68d5b085c3a046a78c861982352c4610d471964318469f89ba325a34ec54704651a6e286853c8ce7152c0a9466b8cb212b215bc0cd01fd0a3e27f82b7051d19a62f185490b6d199e1cc83a9003500ee007803a807b00f40394665844e1da2325c64b0a921dba2f3c5c50bcd198e3318b0108062bf2331c405080e2db2224c38d08911566246855889af137c355448b89ae122a0c9c1930c3f087c140461b8a8e08b22fcc4c90bd7116414245e988ae12fc14245e78a8e09141f685bc8bcb068410882328b77087c14245b58d5e0a122d8c6ad03410ede1db819e8b5f123414043598c660d622d6c13d161d166e14f81ab040516060d786308afb18c40d78c788a6f14dc292452f8a5e14ac2988bae8a5f30542978bac8af702ac0ba80888af302ac0bb80888aef005c2b38c3501b115d62e4855a899f0f0c00d43278a1a133c23083268adf151c1484059880a01622b6c03f01b915ae2c682088ad3010c00d45678aa2158632b86308563020403f85f4848f018413d402185060ac401082468abf04942ed85dd00e5157621a857307710b461a88c9285930b4403f82c88ab71514116455988ae12ec142453f841a1d2a29dc509021514d632980e18d22027206dc0e1001e036a112c2250e8d13c61cf812289d7042c273c62f02a51396150836889c7042c25ac6290d55127e113875c892b1a4434744918baa1842246c21f03d9122e32886aa89131a4c355448789ea14d2242c7330e9a08cc30b828088ef01a4210447583aa03fa239c1a3041e16ea238c659096d11be32c830888b70e940914453815614e40bb8c68889f1a542a044498e6a0a0221bc1a10867085c2de442f88c2058a214c20f0de9108e26d810a87eb0eac0924219843207b21f8c7470a650fbe1d28c8687d71a2c3418606878f0c9422c83bf8e7e0ede39a828487270e842104391871a08ca1c1c0d1020d0dd62a7854d00350db615d843286d70d2c347432589ee0c920c7c18f031a02221aec1cf01f10d6e26d853886b3375c330435785aa0cb219cc1a7049d0cce06980fe86571df43ae43298a8e16f2193c0d302c50c9622c84f0842b1a2c34684168317160410a818a86470fec1ff837b03350aae24b82ab18ee039a048c091080e00ac005412d82f202e409641e38a7e1a0429d41a98c6206a400d854d03c5024e049802b0812016a18ac385070618c217ec35101f10bee2eb860685f3189c04e42f782fe022217ac18101dd0bce1cf841685e303e407042ef89a2118464b42e98352077a173c0c9037a006a172c37907a1053e0a7806a85c7005464981e285bf0dfc1be863085971a4462e40a7814e333215bc21d03d9011e6b98046855710bc69942958cda320a149c63b0cd50a4631a855e851f111c617428d8c6e11ca145c63708ed0a1e31b8474850b18dc23842818c6e11ba13bcc370f81097e31a8560846718d42ad422d8c6a1572011c63b004508ae3bf8772844f1dfc3a741eb8f1607aa112c78b0db9088e387870284431d243a1421f8e921ce210ec7490e4908663a486e0842f1db43af42158eda1d5a109c76d0e4508463b68750841f1e543ac420d8f2a1d520f8c70d0e5d07be3c9867283db1e4433941eb8f1219ca0d1c7870ce506863c78672833f1e3433941938eee186a0c5c7750c350616327878082df18ec631416b8c7a15a20b3c64105cd058e31f848682a718f42b341518c7a15ba093c63d0ad5049631e856c824718fc24641138c7e1222085c63f0909041e31f848a81ff190417440f98c820b8a057c351187d027631d8664812f18ec334408f8cda0ce2046c66d066500161f3800480f7190463940018002270a03bc001137d01c600089b880bb00044db4057800226c2029c0011351011600089c6805b1a5c347402982a61a340a8402389b2194433140218df61bba006c1770a4d0016001866d06c6000c14d8d98800700143128003197e0c2450b8e2511490016001811d0c4a32fc1848005000219b40068171199e337c09a8137028a00540108dc913762a544ee89f9014e024401380291be22a0c2d9825d133a015c153800700461af4044820915521de422185710e3234cc5584029800600340b88ccf0042277466f814513f2009c08e8dc9000a2a543368135002a04dc3128cbf061219d433b8a6d05e608540148a8304aa0a8c4ce8609156617f445b4029850a0244662825d1bc500860018cbf000a00340b88ccf0c4a0c24010802900ba0bc403840298cf619dc6f8827b141e) (ReplayFast.packedGroup 6 0x170c295cc6f045911de154860c87e3151c2e186ae848f0db4123808886d719b41b543ad8196006a195c56b065614aa1c1c081010a06421abc1890f79019e033842084df10f430541218a1e0eb41c1402f805e144c1a98069024209bc1ab813502b215b406e827f002237ca1abc015002e095404383fe84df020c042826e86531cf41f8431b8636201a125c33d1191048601781210e5e0c7447e83290496248a194c24307ce11dc49085c10651092e28983530cda092c03483570c761a4c347474988ce006a397c02f0242092c121872f11fa0f9c23b876d0cde0ca62de8547122d07be2e18328824307bc090866f04860f9c44184770b7a151c443447788b201a41a9851307ce1d743b0873504420c9408e815901820a1c1c684768e7307ec2ca472f8a260d4c336863d0d1e01a434a835786ae11da380c1530a5b0e241ff412183de04821abc51307360ebc1ff801b01020214095819902ad07be1d084768243090c1f387490e7100be01781210a5a1d3a090c02f024207ba0d7c6510959048631c824307ce06bc297895f035e0f9c12186390a5e1f7c1f382430c7214bc4608121064a1c041ab4619843e1d4a0f7c02f03de06be0d78255010e15661ff853187120dec0a941af835e1de20f7c24307ce14c439781ee88e7195c18341ef8c6e14bc0f7886702421e92161c43d0c0d09be12a801907fd00be017878510ed01861378874805f018431c802f0586090c1f389210b8211cc2f18469123914ae2d086a6844718bc31384ac80c30f9c017806105861d94439822308d30e8433942c384860f9c3c3887684df0d143e14219887a17d2030c02f127e018404083f3058608641d0826e8493152c3aa42198d261a04125893f04860f9c295842100ce006c43b86390ebe186431c87850a5e15643ba84690491050e10c81428a570f9c1c688770c72186431c87850a5e263c3ef85c10a550b0e03080810c7600bc1a5866d127e0f9c347840f058609be13786eb83960542295c0c708b2123414342c384860b0a21bc549086d09be1ef8151006a0f1a030c02f00c21d5a124c65109b212b2030c68107fe0dec2108061127e14ac1ff838904920e1c1bd8017002609cc1378755011218ec33683c7047230cc375865306c20c223abc3ff06f60e24017824307ce054c161426d847e09b411e47558c9e1642161c09d0c9e21dc31c87850efd00be017843d05861a04303474188d218c2161c43d05851ca634a86068587182c1378421058219b41a5849504860f9c43b83a10585157e22c832519160a02236c0b3061510ce23480eb08e10b0e3ab8639068a1d52017c02f07fe0dec16082c3002624fc1e3c04f07bd00be1ff837b0712054c01782730e8100be1f3802f06961e2413f824900c2022412186bb06c221dc3e28639068a14bc39440df813e38a2017c3ff002e0dec1c4866d04860f9c08e812f02e2157c137826d05820c8c092802f086618e4092824301be1d0c3ac40df802e004c06f82430ebe11b41e3875688670f9c219402f87fe0e241c3863b0d2218c4327802f0c0d157e2af87408f17170c48343c7818e0f1a3c4c6910c211d061ff837b0e81125631d84948e831084340861088671cbc219886a8abf0ffc08e801306f60e2412183e704e6157c3a087878eda1e161a287c48e8b1a5429e474184861bb434887650e8a19bc3a1843390de0c942a384330e811e0e169864a8f03178c4b145598c6e1f7c4c780c70b8215623bfc52f131e26342e085e308e51df6330864511091de60d3816a8eef137c29c47758a5e25da3b9c3a107bd1db631c87548ecb18cc31b88808ec70ebc210475f8ebe0d143dd475f920e18e4297432d8972025a111c5c10342085c2b5888883df07bc0d08223042e0cb23acc52f10220c6c4ae46198e86186224fc49f04591d5e3e1831b0f2d1d5629789168ea31dec330474f90c60d043d047498c6e1d16297886e8e8721ac1a287b68e7321f431a852e8e532454188889e8c3314bc47a453190fa1e8c43286350b86151c1a084368a5f170c2a384368a5b0cf41a287ae8a570a8c2fa446d897214b429585310a5e11b4599452d8e52304c2968baa865b16f430c8547065a219a397c5c310dd1ca62368b3b0a5a2cba173c1cd05cd0b8e05982e2855705b415547078b861c1a0a0c341028117e627b85f88d4b18fc352457b853615ea29bc1770a6d1c9e34a86108ddb175c30844238a12108a334c17d0dd911de28984768aeb05cc078456f8b8615ba2b5c5c10cd10a862ce857485270a9c2b541338d260a4a098c66d0266005c098808507fe05ec001424d85420932245c69309151c960be8c3c8e470a7c622471d8bb2175c39180810e391c8e2eb83fa8e3b3534037801300620fe421c83de8e3310ec1fd4715818a17a2389c4d102151c461a4808c829f028c0a74205834a0812387c34906691c361178dca87770dbc1dd470b8886060c291470986821ee2383c38f0add16b62e085c50b8624ea09cc1390b5a2e42382c6c515d603ec57347038a12058a37ec6490c8a265208ac11515c51bee32b854b0b211be663c826d052912ae32c84ab061519964b0838f1281129e2538c9c84bf172412f86650c091bd60198c5e828313ec0a046f38c620b7c378c55300351bbe0d58c888ddb10ec29146bf869e1afa167c2c70bb20b3a03bc50d06a6)) (q (ReplayFast.packedGroup 6 0x19628985db00ca1d8a20fc54f0a9a1fc2017c2190d2e0e8401741a98a9e09c206ec0dd02e900be2ed834d0db6144c2ed802d005e19a420b402f8256144c2ed863d0cda00bc20f806502a6054431786270351138e27b855e89a7005423584e2805b0e9401641bf8a92178c2dc41af8b2e16440fc85f48197034c649402d805a144426e84d3021619fc273402d8a221c4c01681af01a621da016c5110246041c23284630c5e00b406581af02ea04740938c531116115425c87f30ef61df443985ab0fd206fc0e88c3482eb0d34347833501a305d40aa402d805a032e28885d502a618bc2a7854d020e032c068801a8fe71cf462088688fe30d3400d87ef825609c23c8c6470c8a2272347c15502b2028c0cc44e38c7a19b42a7863089a7137427141af835e134c34c87db07561a3a34cc5c70b82217a269c90f074a0c7434c87910c7214441a684d30972042c091846101a21fbc1a184c310a11fbe25c810b0c5e11540d1873b09861fd46208c35023a321409344d38a221fc43f7834310c2217c42284d3088e0fb43f688508fdf18e428887f30fde248a3fac94909a624c23f9c1a30e7630c41f688ee8fe318e4288834d0cda1ec43f5894903460fb439d8c3112fe1c4e23087128d3306bc34c47ef89a624123f6c517065230c23f5c34310791f9e2e285c70b8221023f1c5c50b8e210a3f0c65703f6152c2c947db8b8a171c416468f8baa1a3a3d8c5d509291e8626e80968d1f144420f834d0db6052434746db852a0542347c5db0db9134e23084d3021511a61d285be835f0d340d7843b0cd2148c1c3c183066906be16c81ae8493176c23442198c7a176c35a402d869a18f433685db0a2600b20d7c83d121e24fc31c87b907ce0d0c2e38219035e1a3c1fd843d04921e443ed42198f72243c10c85c7068618e41f384f50342068c10b873b186224fc3dc83e70f4215ac34783fb07fa021400b838701de0c3c45786db11691e8645b8317132d1a3e1a687a10bb60eac0a942198b8e0d0c49f863907ce1a3c0d787b106be086412484f50fb706840d182170e761cbc2b58c3112f11cbe618897c8d1f171c1a18511069a18f431c866d07ce1a5c34785db07fa0e243dd87db03461cec39747a18c5e1e823d8c6530f611f6e288863d0d2e1a3c2ed87908faf0e1c1ff47d18cda1bca3e4c37b07f906be23081ae8f43143c1d581070bb6153c1c4827107fe02d404287a1025d1f1e2ea81508f7719b435247b9805e1e643d9c69109ba31720d7c4d3035d182614c86088f630d34297c52f01191eb61a1883a8f43143c090801b06f610840a4810684e331e413883348f2313d427c88e48f1b08b43afcc430cc11d6627a87ba8eaf0f7c6c784208e870e34083471d8a9e06fc0b545bf8baa19ca298c6431285103632a863087e3170c3c842c385861f3c27f87da8587141c28089368427084c27f85010f95084e49985070fb1053e32b86f2805f16fc16185d70a62103401782c30bae16fc31d86910d6a084c3a185d70c761a4435a866d029e1c041f3836b0bc218e41f888f486d7175c3af402f8586175c2df86910c7600bc1b5461f89f224a2161c3fb010e16fc04283fd070e0e2430f836900321c7412782c30d16023238ec43d0d221764303461f8c7619b432986308b7f084c206831d11f510a6160827e881b084c43543458d3a187c3a941b7837206dc3f3426b8eb21e82113c34508510876282826a80bf144c02f42138f1a16fc2ec85d70cfe1a2438e85d50a7212e41f3821d10f6221c40f8503071e116414087370422084c10b8707044e103238ec78d0bae0ff41fd85d9010e00641278013002e0214040871d0d161a243ab819901ba056a3c1c8ad0f06250a3c6c78d0f3114c629882c307fd1e3634886070f1210f43c646b58cda1ad2017c4f30a2600ba10ec4f704390c6e18d89228f4b11642d74485871e12123d1c1fb08e51e561a187948f3321dc18e8922843b20f448b88ef068608720a7c2c3029e0fea3a7c2430e9d053e28587450a160b0c24a83ff029e0c8a3cac1b90ad91e4e18e88768f23171c41a42478f12091a0a7c013029d1e3e285853883df090c0f7428b85161d4a3c6cc8d0bed1e2670686108f0f386c308477f8cae0c2a3bcc083032116be31b85ae8e2b18dc38a81ec88530d0c3ce426b89fa1eea028c5470b8615bc1c684210c0e184402885e1055a16dc214826a8e2b087c38a4775858a0af4044476d8caa0f2c25647658cae0272297c6ef060d089e13181ee843b0e3c2e2863703da067c297821d044e103413187068c1f0e1c307470d8daa165430586fb0e191d86329809c8def170c37b475f8d22181a3acc34710391bde2e385c5107d0b0e34882c284d31bdc134470191e614043db460d8c1a1c043e384ff0fa11c0628085071249183628184fd0a0a1f222acc7d70a0e24b2246c1fb0b2d0a2e10f828a86230c4445244378b8a10da207c48d05150e4e32a859086970f6c01b83e2848f10f42fb402f8c1a0e4c207802f010a1c02017c02f06960e4c340808d048e181a1c9c60d072602142ac4247887a0aa41234393805e0d2c63c860d025e005c1ff843d0726104c30586a102a11d5e0978c788d5f1abc046474f823a31e2397cc3112091abe0bd8c788c1b0d2c0178c79023a23f41f388770f0a18dc48b85c303da0884192456d8a8e) (ReplayFast.packedGroup 6 0x18d42d781a1071a08440284449889213dc47e44958c9e0b4a224c02d092a135c32984590d2614341a6877709be14540bb84e50a4e04740a3843b09de1064224873e892b19b41a6802d0a1a125447c84d70c9e213c12d896289bf1a4c26f46038102149a2fcc65305a5135e01682d38d26135a0f4c4f709f224b20c5ccd7054103760f788ec804318d4410883710620b4c32680dd0b3a178c0c5875d0ed2180c2fc860503d200823f1c25b10e11f6e22c845d129d096e2ce85e304b5137e26f85408f4313144b544e3863a21ba016c02d09c51bc632a86310c97154437842f38bae0bca323c55303ea165a278c4cb098a252a016c02d121d019631a84f0805b019418e802c80cb019443b44f18cbe1e52032c53300c910be2e187a087cf1344217432d837a073400d432581f20b9c64943118cae07ec2a883c50b2d098614a81451925019601684f511fa019431981750b86067c39a80c510ed0886188887680cb23f427a832500ca18cc1a685c3033e1cd4110406591fa13d422c866f098e0d3403d81b3052a0474032890504c219642cf85a9123a201c1e581fb037a07342788596864b0d34196811d069a131c0f784590b86127c45288ef0c8e144c325873f064a0f9c03d81b30f4216942d48921100e175c0de81cd082e0e5400d476786d20aa415285948e0f0f2c1ed461b8bae10822b6c38f05161c1a016c02d1245159e23385668043027c01042618c360cac3a9425b8ba218d412d81eb034615b43b3820f0c0a09642fc425b84b61d9c3a6875b0c3609842fc45b9813e17fc1448cba80a3105c1f380508487090c2f085b88f5b0b1430547a18cc2310c30d47658cc21dec356c74d0e66186c35682848d6b175c35a4747862e226a36dc4f712b5127e1a680150fdd099632987a0805b00b4487422b8fc6261a06ec2d30c9a08aa065c513092900b6016891701ba0994065849f0f4a2482348c6910ec91ab606081b301fd032e06e80ca865300fc00e40cb869a032c194449f8c6a23bc482887708ba145c3f58c4e84cb037434f8264865323bc47e84c903dd09964778905088e11741f6851709860ca212dc5470c0a096c132849f0bf10376016866d069a144c24a85c701ba1a7e32887ac8b8f17042e385c310ad037606e84e3805a245a0bac7eb10ed037606e8635023a05d443b87eb09c505d631a834d02ea138e48284f5189638020bac671120a380439f873509c623f464980c10bd10376289834d02ea0a5403d869f01b912562eb84948bf3151c2dc41758a2605d41a6827100320054235847d0bf115f6336857d04e117e631480968b6f31bc34e456b8ca6025a299c34d019513c62a887f089c7144c26e80d309e103761a680dd04e1134e21e860f07fd107e35685b688170fb4205432f836601ea0f7c3ed071e0cbc2718737023a085c0f78c7885b3083c2b542198c22007c1ef40a38c6a15b2032c4f708b20b64700402f88ce314a016c90f00ca197401780a3005a0864032865d0d2d00b6032865d005e028c01642d98c961cfa016c02d0efa019432e802f11fa248416c88ee8657087c26942d9898e0fb422387ed05b2131c195834d0c7a19b448e86db12090196032890e865313d419484ec84430a3c2fc406580ca248c01688fd044221dc051834d06ba23bc33682c912420b6429985170c7a0fb4264874685b30d3416c841e8e8f201c41e82af120a194426c863117da119c1fe453391de116427a83ed088e13b439e8747099214ca051c34d05b2107c2ea80a30da205ac0958e0a8f63073c093478388ce18c2397c14901fd1b6e32a8c550c61192e39a84d3851e0a12196c29500f50b6606781d901fd0a3e0608c9284430b643f5890f005e00b436d84d304921df432786390fce07b4110834d065a23bc1f6828f18620e34339867f00462412196c6390fce07b411089671022251c08e83ed065a1fdc39744d38db6243c31c802f005a01943f3877d0346083c26988250fce116448e86390346083c32582d30f05192e0d1820f0c961e0e45b88151159134e3f3802d0efa07b4110834d09a6047432987ad0f05019603285db0742107c0a946db805e1a44646866d069a00bc3d88513005a14d43ed86da8f07380449887f312a11b6e33687b109e6028c08e863903da088447e84590fe61e0a196c32d0db52096497896312ce20561f6856a90231fcc4a344e598f2139419a40dd8022005406e4763871a0542269c65304e21d8c00c84d30fef19fc01147f58a0624d23f1c5e313051eb626c80968f4b1a44011432d871a0cb43d244378a962042017c02f10ed031606285f8814717543b1402f805e1fdc3d680a283530f2c1f140a3805a1df440a80a30c720d344c484bb0fc607b411087f5023a31e4121894907da10dc0d4897e8147205422c802d0efa18e43f181ed043e1e9414280c10c721f8c0f6822108b20e344768c41023a028a0d4c1a91329205601688fa8fef00bc3fb87eb121e00b43be88149037152c0934815898e1f6c22c863903da087c062828481470d34051481187960e4a0d4c1a9079619542cb86ef18f11fe632b87f89013175436a47f98796165a3fbc02d11f91df627b877c814706a414a8271024a0044344815502b2028c03747f5864a0fb44a447f388b231023bec4f509f224923b1c1a9052a05aa2afc63d0a9615820e8c1d102a1))) (q (q (ReplayFast.packedGroup 6 0x18761a781c704f11236310861d0796123233ec67d0d0a18422f2c5450bc92326042867d0d0a31a2343c4cd12a9114e343867d0d0a114a2bcc5790c0d114e3938453089d231e32b830c8a3f060c28f48b782ea006a45ac63f060e0c2c0bf84710d4a03c2459c03900e522be2ee81d50da922b60e585dd02d522ae0dc801a8af3110c2bc48a78baa181a1c3c17d070d05a60b281691701228e0b2815f02d22d42037c6890d16055a018c03100dd1ad635a837b000522862218702913f176c0a845118a22041a44ec641192619ec318410d978a043459f489b8caa191c43d801a913308c40d282ff054a080244bc50f024516de2d285b69127224c57c413b95f62ca409d8b3091272cac09d8b268e070aa42fa43b98202045c08c8aea86e70dcc21683b88d93136c3814187821a061c36286c8853f0f642a041db806a07840ed85dd02a506ae0d5829f04012246433868f806a05ce03f804e82ab1a3c0b9815482f302e40bc443988720e041e8488f921e06243e245838b3e160a445c0b301e5121e28b8486889b109422642f9839e03e4345868305f205aa443c34901fd2216284869506b5220e1ea823a9103073c2a5887d81f21a2c0b5487b8aa20f342cb486f81a60b4242ac84d09922152423c4cd0996211a436cc35021521ae34681628dff1a3429e42b3813e0acc22681f10dfd219e1188caa90cb10b46e6485f874a1b422adc55b18861a9a2dac5b50cc121461d2867286470fec2eb8322909f163417a470183c2077c179c34f192509ae28782f2843b08743804227844e09aa422c5dd0dd51a762e1869c87eb176c1fa41c38bba070a414c349192515de0598574883700642bb441988361a2420c4825806a323a40fc34f038e03e240ac1530e3a199a36fc4fb08b2030c14286df028115e614e85788f0f1e1c30348118b8217144a247f7810602142fa47f181d61b0a1e7c0eb06150ebe1e785ed07250af615e85ef0c1502862ea83af03a101be050806e873b15341ce81528fdf33a400147ed86ce0c1a3f5c62706111f8e2c586308f2b060c1b347838cae165a0e1c54f038605aa0b8c17102691da61fd80028dfb153c3b442bb8cb21e0a0a3c6fd028d069e13e827f05760952029c071034e014a3a0c6550e811dde3bb895909fe24b23bbc4fd0a0624da3b4c5d502d51d2e35b860a8e8f20bc27e883284a30a5c12846e3810e1b8a0bcc17901e11cbe0418e048dd3329c14d82c68dc7020416341a7998e20f412e805c8223069c12940fb8dd2044407d8aea81df05e405c80ee8db7055c0ad86db016a3634020800306f6006a36dc019002a04d466e80850d6b0ffc001469386160c1c326c17f01e100be31e86a30c7a06e4017460380fa180a1a2c3510689145623580b7192513be152820289cb0c7418f87e8869b0d3443044df867e23221a2c34518a5127e17b830a891313d436d4471861610fe05d8630869b091447143458192324a199c0c900350c861a88332863717dc30542f5854e080a130cc990005088609482f483df0c6c43b41b98cb21d020cec70b0a4614740c086e2831b03b42384175816e18c20a6c1810609051e3218978828b0d3413080f88253132c0ba402180a212e4016814d00a20084032c4cb11f90086028802100ca19640168129124501960288145028e328c47e84bd09ee01944364149887e0f8a0a3c05105ea014425c83450041051625c802d0a1a0d3407c8c93052a05140a4854103c619fc0ce8c648043014425c802d0a1a0d3401086950bae150429c818d09ca051c20e819d86460fcc6364021804206742998220833b014401084cb0e8d05d626288f08043248c02884b9005a1a4c01081750a1a18a40b181ef0a8105d6016812989721222010c1b90b8e04a4016848b005a1a4c286832105a6137c3bb864f031a127c0ba8527028e10ec20c83a3072a006c0ce884f103e151c22c8021107106e602884b90d6a00b4245812911fa00b4349850d05a6137c3bb864f031a14540ba811d028e149c21d8419071a19340dc856f0e961cec22c84ee8c9b13dc3f188728253014425c864d005a14341a687950a82078c33f812909ca149c043843b0ed21cbc6324795805a14341a6818d03de139407f81470ed2021c29385390cfe0c8c20e476986d20ce438842f591f612fc48140dd89660bd4256405180a20c7406e475d8c8a25f235ac02d029b14341cf8c970246118c35a867f0842105c0a6875c81bb037443b475d98da078a35ac50d0a8214e40a68c6d08310146028892283df0d340c6814509c90146016869303de32440284345805a1a4c6484051805a0144349850d03de05d42a08145096a1c0a0f7c05109b600b20bac02d069a13941c3818d0d3503762998051868a037447e86b500a20c7440e405181ba0d1447e86b5069a07bc028831d10d1014622c84f7005a1a5428685c302ea014443b46b5805a1a5432086b50eb90d1649080dd068a23f427b883d0b4a18d43ca8876868b171c1a280dc8ebb0d340f788ee868b23f427b83448e0f0cb407c4345924200b41a6883d0b4a096c48e84590eba0d14322838d120a13543834765862e22823aec5a50ec91cfe26a844e89df13dc27740dd81ba1936224892289af0e341ed4449891600b206ec44909ae0d3406e88fa89af04cc01644498892248a094c34d02520e1a028c1b90bae) (ReplayFast.packedGroup 6 0x5ce0b9820286070c0c04d83d900ea2cd407e8bc486ab199c05e856086070f6404d80f713710c0632b809b07b20f5411880350df626dc2c8801d0d12177c317855102c60eca04dc9bd02021dc411880350cca069404d830101660c0c00f8aa30ad10c0600f8b6481371dc44de83d5046200d433281a501360d543478a1f16f62dcc5b4842709de0c044df80b5016e2d1c2af86bb02be00745c28257051234424dfca1f0ad11a3e11880350cca0bfc059830315661c7a1aac771046200d433283550d1e3334059830301021ad438f468f84621dc401a8665034a1a3c4df865710c527060598dd101e126fe1aa8a1f0fd605d42b4468f84621a3a4dec3d50462029c5da8bc1084e0f645e28a53006a19940d2801f0ee2013c5d282eb00fe022c43186570ad202b405980b5016e2d4c5ca86bb092605945e582891a2926de4db89bb8462069401a80469373040c59f49b78df6152c1ea8152936b324c34581529367195c37d854b062a1f3a0bbc54102ee14e24c2c47f18cd25ee18e8872897730ec4c2897b097625924d8cbf1092e2f9a4d7c161171d1c8e0b28161172d079639181e5060d22de60b8bdf0b66303a3e7c033116d00de01b83b28ab3156428285030f9d037e21580de935b30942fe8bee8dcb18c464980b70ad1075e34a850b0c2210740528416838717740eb81c30ccd0a2e281838f05161b9220bc41d1492105a421c843127a174c42c48438ba2173c42149ab8ba2173c4164879887a0fda36fc2c110f113260c484c90dbd252e346868b129521e6341849088ef1a0c345861085370d9c14d847683af075c0a945c58b82171443c48cb8b8a232a0ebc37503ae05424d4c659199611ba4d3c1910a81269605f864a9347268c5d085fd1785268e30085fb174d2686401831910e5267e2e18912933b1a0c011487b89c62452242c5cf090904ee27b813a877f13dc1df440d8c7e10322c1c6430b051b6e33686da8043155c01040518aae01421e6c6550799014e67c80528f1f195443d41478cba051a386c6250c5617c42cb8441127e1c0c00141938c6e064a0d3c5d9034d0676221819c8b7310ac2dc46db8cf61b6a2b6c5030ad90b8e00782e28d4719043514511807e323a1d6c5d50bda0f24386439d8d2a1e3a090c5db07560e74368862f0a9e144409083ac85cb0f9417283e29337152c35e8591054e265a1dbc637076d265e22185f487eb152c1fa49958396227a242c50309091b9e31b86e6895b0f2c32a84610959224634a850b0a7921d64ca85e3132d1ebe32a84b28ee308c4448466b82fe0bfc66d45798d1a324a243c3a10da10da62bc861081bb12cc05980dc854b0c2418582a510e908960bd836882830504112848685af0b5c3b8428189760a02267c1fd06150d0e1a1866b01d6133a3cec79d067e1eba21dc43b1ced103e31b840e9333198c5b549938022005406c477980fe1de24c3c0cf0192192a4bec3ff083106fe12281be8e9302dc3a4496f816a04ba203cbb9080e2c32036c03900d925ae00c82528d530dbc21a86a8902b005400781de88530e241fe41c98bb2072421441d1902a1c741ba866703a1258e0a8895f8d1603fa372c38f0dc9256e07c846f03a603ac00d495987961ce21e6c551079a16424a8c3cb0d79253e03d8ca688eb0d3c23a494b9d121082373c50501860eda343c6e7129e132c266894a84bb132c343425984ba2c5c5888259162501d61188074929f1b9c4b786e70992253a4a3c5fb0bfe2fe24a1c94316a204145794943822e040457645f38106080a0a1c9d102850ee61dc85f292830e3434e4937869e032423a4269868e174c02a850704d106fe2e081be912f0e7c44b49358c4e18a41f7428188ae0e3c281828092671a04133c67f082d046e3138306822b17740e586d481f703ec084811b0229097612e8bd504c62f3a12ec26704ba2f32498c93f083124be26084c711e1011e00e82f303c10096012804690eb3254101471f834a15a2151c2a30b290eee38f83ba90cb16242c786308fc7039c63b8864817302e417f808e8d77161c3f1408f8d761bbc04745818b0209521e8c44107a102ae2a88590812b02ac04a48698c620b7c05d8c3508d5100e04f86010805037e2ff80de8ad30b7c2b44863834a08c41014855834a1c02423c09f0c0211423fec43d07f51f5e21d87d68fd3012c1f247c381f2324c365c03f01b1092e1258876894721a418e88ec867b0cf4251881c8c3b1764160861c8abb241c26388f489470cf419f88628937128c24d8630840f157410345f38be62bc40828b4e8be7046c36545838a8a160a2aec5f30481031e47d87c3018e21d2258c84710a90d0e32c84b0867b0d0c19e88268133144c20b40478132011c201436f86de1572276c44109d9199631e8641034a0782276c84f0b1a00641e8444d8cca262a201c40308990efe22c83bf09d91b1e3fe81890f2d1b163f481b70ffd061e36281870d8d24a6282850712511036230840c913f0e8444f428588ae12f4142492d839e0e9440d413b88b2030c1424139827204ea492c4db089d139e1d284e70845238e1d2871288b7142426d845a91c3013c1f2441f87da171420f84ec912707ec11f46d38da6224a46ec6830139235e30582cf0c0d2356313887c8ebf176c0a9469d8ebe1a72466c50109fa1f4a3acc4fb0eb11a1613e80a500d9)) (q (ReplayFast.packedGroup 6 0x2c44be83f881631c8c058848f01ce1f8c36b83bb182102c62928101172e2eec2748bc88127195c381859117d62edc60f89870335024603a801f006a08c40d28665004e029c3b8804f00fe218c09e83d70cae04c40058169003a01e412b857101020bac6e884b90bc216442a8864b021e261c4be83f9015a0334049848f0a4a040c05881ab03c210ac0808b9d17622c2c14480908163125c0588c27177e066c4d840b1928e030a049c09302e61c6c6948c750e5602c4073816d02c22e545c38b8908062e32049c1ab03c2076c36086d7012602c458241e197ce2c7460c8bb3051210c40b0809083b707c4291810301ce1b3c6b38093163e2c542018b1a83572f945d48c0d033708a436340ab806a08c40d28665004e01d43b8804f00fe218c1eb801f0cae04c400580e3061205a400e867f04ea02740558337194d05ce21a83bc82db02c44d780e682d326cc2df82b082cb17f42ff8bc08137196425986c30c5a027a03ac2310136081401a81a50e0213bc00580e3004e01d202dc6350c6e2572015c02b084a10142258de500b5030e47c88eb0f82030c1f683be82bf23f447789170f8a030c2b6415d8bb21c9a0abc65d0b4a0162084c4db0a12048a06fcc35020d027e15d88aa8137009c11881a5006a037c09e40758fd626d40ed40478bfe114415a872c8017002c3b880350462013c03f88630cae007c0138665034a04f406f80b31382006c1e581310acd002e3b880350462013c03f88630cae022c0408079003e01d401381a5013e125409e80df0a6a0c240b7809d05c20f5c653867f0d0219cc00e825704f60ac4198859102ae1544296800b0212026c4478046827b00d40f0854b03b5046631789a48213198c4cc810915fd027e04f80ab8ee200d4118804f00fe218c32b83090156043e2a5864b016a2152055c0350462013c67b877100fe218c32b808100ea009c33281a503b618c406f80bd186a1f3c3a480d9078a052c1ed85910c0613843a285f4813f1dc401a8231009e01fc431865700f2007c03a80270cca069404f858d1b16161c1ed81db0d7630d406f82e102ea1d2406c845f09c1027e07e809f0ee200d4118804f00fe218c32b80270df6007412b80ab001504262048b74801700d4118804f0116020403c801f00ea2dbc5bd8b6516062d4c5a38b85021200ac0af842b0512002a04fc771006a08c4027807f10c6195c045808100f2007c03a8027034a03f437d8591013600740f088550aa2192c12b81090192027a084c4010cc60fe45b5840915fd03f63b880350462013c03f88630cae007c0138665034a16241e281db06120d943e780df90aa324c3458672813f1dc401a8231009e01fc43186570116020403c801f00ea009c37d85910aa2026c4be80470c160fe404f85290d8e239c2d385a9123d027e305809f08961cac694810916ce2d6c1b78b5881372d345be8b5f16e22d0c5b6828902be1aa2014c5df0335009e11880350cca06941ea83d9004e01d400f8771009e01fc431865702621c7c07e8029016605d405a854b0b0e1b0c00e81e104ae03340b7803b0802026c1108b788137011c1108b4516fe2d840af828901bd011e4d18b4916962d54213828904520aca014c0fd0ee200d4118804f00fe218c32b80270cca06941ea801f02621c7c03c807507b2026c023816f10aa0c242b186fb021e06e443c86030052093409e402987b2078c1d28035009e01f403c801f005211dc63c8da4805300a408c86c70452057208ccb4902322d3a0aecb6316ba13a45a041098c02016207ec771006a08c4027807f10c6195c01383d5003e04c41ec810901fa152c42a40fd806a08c4027807f10c60f541ec80270ee2007c32b81310212026c332871f015a0bac03a85910c6206e443c8465017a180c07e810381c60584451816d172503f61ec8035009e180c0f1816f00f215c400f83d501fa040c3438be917da0aac5f940fd827203f4369410387b218040b780790052007c0818477027b324c0f7410384521e6a07ec0fd020504c6027807f0c56362c2c841098ee200d4118804f00fe218c32b801f00ea199438f8175016a152c2c3801d04ae04240808b91178e2e8c5de8165045216e2081c49302061f8c59641198c0212ea087c3550cf21b6c09840f7897a131c409409f884e10ac2128c1a81370f6403a809b008e027c07b80fd1779027e5bc810f1699011e01a8231009e02043b886570cca069444c86b50e3e02ec2af8046813701d459c8119165d0166489891f0b52200a013c3d9046200d404d8027167a308c650810f1781009e04d89bb02e60a9c43381a504620bd42c385710b16007c0d583d507b2026c181868f084e00d433283a102ba37c433381b906aa21a45928b7716ca2d1c69b809f0e2e359c0138b0304e600c2013c027027a01620aec173054e219c0d2823105ea161c00f81ab07aa0f6404d83030d1e00d4332866702ba226405d80030ac1057633382f50b0e15c42138a1f16ee2d945ab81b906aa34dc04f8283168e34a4684815d02d2110c2934173846200d40d28771060205ca0d5c09b0462069401a837b10f226e40d58201010e26dc00e81e1069e0fe4209841104f526de1bd89b693730dec04d8231034a00d41808203010e1c044dbc3a107f121e643c83a113751a3e1188035183a2cdc650810f1769114621585ff08a1) (ReplayFast.packedGroup 6 0x6c317818d011201241f5820485570fa433e86ba84470f2c3b686230c5a0d2c04f418f80b204b40be83cb0cae16543c185ef0c5e06343f6417d8796195c0be83af0bda058422283eb0c16154c2a882230f721b8c17f895a82fb19b41e5843309ca19041a48567031e07f400d817d0d7602bc3e1418f879610cc2ca87830bde18bc325818d011201241ef80430082221a0bec3cb0cae0e4c3178223031a0bfc1f5860b06da14ba04ac0590cae04b40be82ab047602540c785870bda17bc27682e30f2a0bec32082b485c717b41a483870a4d063e04a8059055617bc32b82e30f2a0c1a04ac23b0c82016415585ef0bda1a5432b818f012a161c17587450cf21a3417342eb80b204b40be82ab04760254175858709da17b42f786410cae33fc17d82b58d760ad418442fb8d6a000c1ef807906450bae2c386950bda17bc0c786410cae19b41a482e7992605d43e1415d8026106a04ac059025a05f4155823b0d2a17b42f7818f0cae0b8c04a87450d1a324c23687c2812b1a5467f830d012a15dc2ba815d0c2220544af42e380b204b40be823b0cae0d2416bc2bd06c20a0a15ec30d02f21c3a15dc3e30696013a15ac103017601f4235801306fa0f1a155c059025a1ca41f585d904760aac649832901f10ace0818308855701643948657025a05f41f5860b0bb21cbc11d8283861609f607880b3192505f61e584d507c60f6c229834b02fa00dc01d804f08ce0f3403f80a91b161bc213dc62f0aa2058c13ac0d5055509ce34a808111ad095e1b0836d005908ee09684e4844718bc2c484b6833b1a5417d410f821e0b420bec6950bae0e741b4817c832f18bc2548782825b016409681fb12b205842f78197033a02243ba8282833b146c0ce4197845218bc0fd8161079610cc0c6889b0eea012c11d804307bd057e160815c825b01640fd8161025a0af434a86570cba1e8c0cb8893047a15ec3ba81b3014e060c11088910d36057a0cbc04d093d05862f683c90b2904b618e887702ae09f40964157898a13344b8412d90ee04b43e24137857a0d9a02cc059032e16942cf891880b3065c2d2865d00b209ec0cb859f0b4a246413981970b4a24040fd8657026e055c183830b02fe03c405980bb0d91055e18e8257032e1694439881f0b8e30dc47c845702c104de0cb859f0b4a24640cb8157032e169411182b3026e0c74439812d84ea04b2159c25704e7055c0cb4257832e095c2d287c084af09f40cb85a512f5088e26684c512d9065e4898257032e09cc2d584d50ffe0f2c32c81fb062208a44ac86470fe2088c00d899700960a741f0804304750aae066801a84e7244c13982568513115c3734283809a224a139c5ab0ffe09cc0cb84e303f6195c13a83070616329c0bf819101e20d9c05980871926149c34186fe84e709cc48985ab0ffe138c13ec65706a20b4401580f903f60b9c183830b0f1e19320cbc9130b561ffc0cb84e306a2168416880f905ce0c44488427b83f61e3c32b848d04520f2c4ac862b0aa6046c45084330036012c11e856907bd065e489819704f616ac3ff427b89c6095c13ac07b039a207c1a486410cda195c0fd830b05c61c1c32583150f05065e48985ab0ffe1ef4139865f09c604b618881fb0cae207c183830b194e04b40bf819706ce3394154889304721ce46c783d7065a04e6059813884e7244c12bc5a1122109362388692845307ec3fc420581f2080638f83de83e3233428287d883df1a2408541e3865a078623386f083b707340d5c2951052060605a80d882fb1a542858540828706040be808f0619015602a8142834b11f425a419b88c21bc20c5cc9302ce07340de868d186a058a0b9c34f020e03fc0acc46508c6074c0e0801a822f045c0ac406986a601a20aac17902a903460bd80d082e3264c07f412f825e25bc40a888680ef01dc028416d82f20c22098c1310b6905a62a2864903150596242875082c3132c37340698bbe01a413e415b816a324a09ec33b0b5d04c60608828822f05c40ad410f819e0cca082c0b301e1040e21f80f081fb2bbc08b8b5281cf04140808af481c7115c1db40c388ae0b5a058c35300d2177c13f40ad8a120d6a055c5c30d59029e28489248127176c1d5850f0db902461d284dd0d5619fc34084ea8117189c31484dd07dd01d66058c030b662f6a023c54f034a05aa015c017064900a62fd860117ed009e2ed86d4803f242c28b8900801708c400f800b01c6009c0d283db109e03f200fc23100ea009c01a8665034a0f5c00f8771009e01fc4318657026205a400e80290c1614d42ec87270b0e1aec04f847d09c100a601a8231034a19940138075014e1dc4027807f10c60f5c00f86570262002c0b4801d04ae022c0408079012214a401480930bc216442a883f90156011c0808b9f161200ac5cd40478512011a055c0ab02022eac0b28407178208a440540ab82022e82049c00b01c601d40d28231004e00d4027807f10c61dc432b80910cca029c1eb801f02620c240b4801d00f200a429480810e0615c42c8855107f2024c0558101176d02ae21683731a521cac0808bc3174e211c5e5409382022eea048c03504620694332802700ea029c3b8804f00fe218c09e83d7003e195c098800b01c60c240b4801d05c215c404082eb1ba201e4055827b0122376c04983310e0616442a8864b015a)))) (q (q (q (ReplayFast.packedGroup 6 0x152c32b863d0002157c0ba80bb0e09035e1e581730df610cc38586b4800b19d4002849081430f5400586bc812724bc27840798baa0e841248487113e189c2a680790dd602840e88093033a026406b83e507b608c41e7843881af0e842ea8249113e01e405086eb090e1534049819d013204840e8862f0c7a138406b893f086619a40be40938baa10644be8421087a1a044534079890e15341d0889f0492175404981d903aa069c03c819d0ee624fc04c41a7883225f4371826e833b01ac350874a8127121c313862b0c5e0e8444f82490c7a0a9404980d707ca0f6c03c893081af067427040938baa024c09080d6833b121c2a686270c5618bc31e80eb094a20943b940d78166035c01f815102d60ec41ba418f863e1e5a0c6c5d506ea02cc074882919261a0c0c6829b0235063617a83ea808f189c023418381d6011a0bec659061226a41858795045e11dc2be404786160c2402384ee82e7152c32b863d0abe06e438f81970615058e1b8817482c3140c3e641598d2a06742eb824703ad053e41a833f1181053641b833f1185050e21c8756825b1f0c057c3710371002648b80090b3e2472047c619052101b63ce8341068e209a02cc31d111100de2838926801308ec01b812d00b2002403680d5019a192c0a1808f015e0f2c26883da8287023c1e584d1081a0ebc35a83da80db002401b812d0cae0164036808f08c213440a1408f8a3a029c00680870bda09ca036c009006e18bc03686c90226134428e406d806e18bc364862b001218fc1d3814f0a3a0f2c26887f08013016409680370476002404780af0cae0354066864b01a6053402783df127e09ac036414d8cae00dc11d808f01aa033432580090c7e01f4653866d0f7604bc08184ce80db18fc036804f07ca0f7c23e86311bf6001c0a640af8cae0354066864b0c7e0e5c1cf847f04ea1f2431887d103fa19dc33a8ca70c22013c002408f811e00dc11d805900122214096817d015e0d241b0888702b20a540168c3c815f329c0b080af11c105860be847902e6046637484771925023e04780370476195c1d38119028618b40b041438c7e18c433c81628233195c23d889c811f00dc11d80590cae18bc0be839f011e002402c823b006e0e9c4148ca70286182c2f782f7198204620a1cce51bfe05fc08c4009806e18fc096865700b200240c1818d08fa120c24086310cee37f4001893f02860fea0c6c037025a01640c685d70a1e09ac1cf842100f224fc1ef418d8cae00dc11d81830012134409680590c7e023c1fd80030c6211e423d8173031a182c23b80ff08e6002c27683de831b195c01b863f07f6000c096872f0565060e11d80370aa6154413a805908e6161c1f58c92801300dc2568009047604b432b8059030603540c6847f186a0f940fe89c10619063631f8c970c62023c3b441838cae00dc11d84ad0012016431f8897011e0fec0018631015e05860c18c34815f0e9c05783e50d1a00d407f4009847600dc096865700b2154c004827b02c20af418686890d021a340c68610830707f445a417d8af2041a0a6c00500a5050e1ef8079084104be31f8c350ac102be1d383e50066048a04ac00b07bd023e2f683c9011e10a42c8408f8bda344a02fc3c508d62192024c80d0982203a01bc12d0cae016432e8095006e012404380810bda37f41e4816111920fac30585910c5e154400484e109421394237879501f2324c37c80b50a21012604a80490a3a00da024c3cb00be07f401b8095025a195c02c80490b221394320870b0a4601f40a1808f0e5e02bc04f804f0d6a0f7a047c3cb0cae16440fe83e90556027c24c834a8093017c01b812d0cae0164317862b0c4215442c383eb0c1608ec024818301f2324c1b688150a21012601b804908dd017e01b809500be147c0a6852480bf195c1e58783061601261e580eb09420d2c3254037812a04b432b80590cba017c27080370bda0f240b080090b2100de04a865d00be138402c812d0cae08ec320812f03fe07f4004808f009213b41f183db069601e4005804f194e02a435a82ab05be319c01b894b01fd012602c8657025a37ec1f5860b0b220f140248641015e006c05ec1751925012632082c70092006c0ef817501fd023e00481fd0c82195c3368349011e13b41f183db00160b7c3e780fe811f002432b85910c160f14320866d0c620d24047825705cd023e04780bd08d504be02c8657025e17bc239817d194e127a057c011015d05f602c80950cba017c11d812f025a1384320818f0cae19b412640498c820044007804902fa0f920c7c6570c5615442c283e307b60d2c03c8037009e175c05486110d02134c20e412f80b2195c11d812d00be02542c983eb0c1604bc185818d8aa6063439780e9015e192a0c6c0f106da02cc40a80fe825f195c2c9862f0c160fac32082bd06c2095c1b6812f0af905f62b4804101fd00262c4858707c60d2c004860a815f0d3c0e980ff0072069a033c35f06c2022202fc059025a0f2c219805f010e02041d785ed088a182c2a8864b0dc60b3c303868107fa0e8c033405f80b204b40be83cb0866063c0ff81fd0476190410285870446017c316849d013e02bc23787c306ce1a2c341834f0e5e184202fc433031a1a8c1b380890cee19ec35a80030f86017c1fd42058c82195c1e581fd03fe10cc6fd83cd0726) (ReplayFast.packedGroup 6 0x16c206ec16b0226171c06e87910eb20d62089c4b90246044a097c1f50362311c2c941238cae07ec183830b02fe369c45a8553024609f4346827a8247256445084ac8227171c0898553037a0892089c4b9025e0e340c181130246073461a4183830609d2091c1230d1a03fa118c4f3021608a4091412f897208c409780dd03bd04be3198317025e16da118cc97112e08a62318274805300a44d6422583ea08e411e81b1052e01341664223805a0cf2103cc4704a2220c2ca417989aa0f2c32a864702f10816016807883e323fc14288f483df00b40a741df899a1e820b8c1c502e1075e0168823048a22520c7c39502f5037623084d1031e19541e5868d01ba324a0dcc4c5099625320b0c1b9125205820eac2751925072616081c70c3a376c11c406386a6018c0e44047822a265402341d3840e08fa0a9c4f709f2249a01bc153006d070e33386d0806f00dc3e941b992521f5203fc07f0f7906a635b87ac8287175c177850f073e050c13541a78692073c13880b5110d06763df8347106d066e19f88be831f19541e584d108c203741f3418d9c5620f20c1c3c507b505ee17e81bd021d05e61a880ff019e1d2406e416b8002057e18b88a482b7223419f8820825f04bc28085071151054e28285030f95054632a83cb0c8e09c407787af0e4a12ba09ec34900f604f41128294827b0d2403d8339011904e607c8c93102a1b2a097c7a909fe1eaa093cc6f0add048632a895081af23340f88952808f176402340a98c7e066a052c51712ed020641a8245118101fe1a3883480f320e419f88c480e7010406c4027839e009a029c3490e220a540bd876680930a7411f403d87361d7a004c17501b1001605d8308800300240028001007a0c741d2807300fe01240294073839e020201ec31d00020014004803d0b4201cc03c888111ed01e603f887e80e700f40048001099601e40e7881f00f60bf403685c100e501e618e803d0b4201e4438403d800a23e400280090002132c01e81cf103e01ec0b382fd06ba21f446a8c390d161a0c3468521071a010406c80b30fd60c2c4a781f7059a33fc120829f08b2087444f87e70b5d028628188e880ff1f8432b81fb0d7a1104381830680f3000400280090cae07ec3f086bd08821c0c3d1800080e7073c0b3835d018213dc3458763081d014e002892080931684438403d800a25ea01ac03512ae13fc495403589fa1fd2000c009006a000401e845b074a136c07b893507ca002c4e0830a807b1424471800880030014000804900fd000627280050012195c00086770d16157c05280a9007a159402983c50a29014e2a58078807b18f440d80ff05be319a000c0d70b561fec002800909ca1b540ec81c5033a029406b85ab00e6152c0a983990cae028412488af00020d1427b803d07fa1f9c09080030fde014a090c38d038a152c32b863d0abe1b9422a813c81af001418f88168153152c32b863d0d7a164c1e480d680e7132c262880c8003002432b8035000a02a433a867900e60002054c0090a96195c31e856102ea02ec0c3407380e614f201ac005006a012405440f7824e054431781ee817b324c34680de8153001401a807f80fe200a040c12712c615342a7827480ff168440040498b56168c48c4035800a002432b854b00920e9409380350012001402488510cee152c1d280a50cae18f41ef83c900fe035c2c9407f809200241d2854b024e214433b81fd025e07642724049800a002405483a90092013c1ea807f010217d437d40498cba002400280a509c201242a586570c7a000405e824c81af195c3fb87030206231a05ec009000a029432e84e10cae152c31e80a907520e640fe80490002158400d80bb02ea03ea024cc3b0b5603dc02440a980120014052854b0cae197409384e107ca00d601a804f00160ac42c940a58a96195c1e586bd03fa01e4333899b086501e604a812680e70f4c4cd40058012175400284e700e6070c0078079126e075423a834f05e101e6002807302be1392039c0090baa001434a87890e521c9c03c871d03a2005c0398793039e043c07c87870d1a110c1c1853c80e70b142ea81d10cae0eb40fd8073011101e600485d500f2001439487270d2a1e2435b82c680f300242ea80050e4e1a543c482c701521ac4272863d0ce6195c404854b0732314c03c86030a7a19e434680bc80f313540d4407381d20c2a023c6eb05821b7c0e580a504fd001600485d5008e07440028793039e03e40b3807b11aa1a0c059830b061207dc1b380850f0d001600485d5008e197403c863d0ce6195c404854b075a07ec11480a107ee001412640478012035c039885f0a9e0e9427287c703b2011a039c00909ca17540b581d9038a067400b8345001213942ea816b03b207140ce81d500e60d240ad829480e71394004816b03aa076432e807900e6035c0ca818309c217540e2819d002e04840c7813902f21ba4653860b07a20aea0bcc195060a002c1dc413982f204e20c1c0090baa13940b581d9038a067406b8659030505ae00480d709ca17540a883a90dfa05ac023c5d5031a011a0cec66706ea054a0bec0eb054905ce10182f50c11048626584cd024102961bb80a50e9504864aa85a3101d035e00485d50ce620241cc84e5068a195c32e80090baa19cc40484e50732314c05083ad08d2035c2708687032a)) (q (ReplayFast.packedGroup 6 0x7340e382330c9e05bc0708c9303020a540e381cf0972097e03682578b8e095612a87c483a7020c03e81d284ab241414488fc848720f448b891d0ba208fe2a28222846703e40e681bd186a03e41198c93037a09d41cb810b0d023174113423b87860f6a119c4dd044f057c49142258a4e14f202ac2c3032a015441e42238c6a14aa03ec08300fa0b3210ac459076d081e3cf882b1096132442940a5814a007a0ddc1bb0005037e270820701bd084e4a489690ada26420ddc5f1037608d402240e5916208ac4b680e5170508263a682a0840f0f6411f41b5847e163c1f040558fca06d44a4834700a907e61c7896483e307c42e685cb0b9220fa0f8c1f110ae174c49d41f18b9e174442040a583e207d42ce80a483eb145c4bc41f1930616744c041e3803e250a0f0c9890a2e25fa0c8c43906f60f6a087c2fd0382043a004c6410012066c0c841db8e82078400d41d5984230a42d98be083730dec0ea40fd8c520e2a073c0e701f9004e00b801301b103fe32b82828087010402180fe805300a46158bf50bfe308a0dbc8d1048a21220dac98903121f920d3c2451099066e07c8c93007e317a0c8c589061505e62ce8545051505c627d87c482d713e427d87b482cb13ec3db416389ee23d2056c39f0159056e472838f11e504c605884c70261042622c81088263066c419412b8e32000a08fc1b70d8a06d440e411d82c60362089c6950352135439f817703210436416833f1171040e0e7889e81df0a6410440ad88461a0c10a87d70159030e1ab89068157088c113402b86a200aa053c37d130900f62a6803c80b718cc02d407389f2107a029c34505f9009e2e183570f150086053865d0042207c0138053097201cc03680ab096202c419f84c7117d02ae06986e080e712e4053833b015601cc32e810c80e702ac32a864108c215f4077811e80a7009c40f80a70ce20cec0b58053005a21bc058835d01f2324c0a781b301821b6421787530c2a16ea029c81f0042029c19d806d015601ca013c81f0042029c19d802701860c9c02984cb0161014e05580528187207c01080a7067601b40558112804f207c01080a70ce20cec0b5802700da0c9c05880c30366073c0a786d9085e1d4c30a832a8187029c19d80f8816320bc19f88ba804f207c01080a70676190433680ab004e01ec0e682950256078a055c66d035e03e2013c0a7103e008419d81128043029c19d816b103e009c010881f005a029c19d81b900e70c5c3d3834710410086053833b02d6207c010802780da01cc058802680e7195c0fd8c93060e0c2c064864c804f01b433887910cc21dec3998027029e152c0e787b1071a0c84039833f11761b3445e4073905e1b3441840278f2219843bd815b00da19c419d842f0a8e06cc1908073067e22ec01388bc80e718cc41788310186209a013c457015500860108129097201ec41481bd039a30d413a83970a750086053833b0372207c338816b00e60474013810300421e4447a88ff08ae04c2081c073004e040a08ec86f00e60474081c81f014e05ac081807e823b073c1fa4103867606e43c8832f085d01ce053833b0372207c0b5810300e601443c886610ef61ccc39e88810ce20cec47388f503e203044438295023a1fca039c0a7067606e40b5816500fe152c0e781710f62221c0d3807282cb05e43c88165105e0d1c3db41b98cae07ec16b41038a66207c0538103125a01fa081c0a70cde05ac3c886610d3a1dec1c6874d0eb6108c314810282f31ed41a3882c81631974058886f044102c605884c50e1102c626288bc80d301a405882b904a9054615c8238826f0b7c06ec0410765029e40f888102be037432b81fb060e0c2c0bf8da703b604da006c5090d2a136c053853907060032086c02d0972054434340dd83ea195c0fd8307061605fc06e85c70c8205ac6d381f902f203c41268015016602ec2a18167036604340dc875d0f1a244a086c4f304f612e43ae86610ef61d34086891283f307d432b81fb060e0c2c0bf8da701ba171c320816b03f2081c0dc80f1049a02cc2a18167036618cc1ac81a10c8a08441168972840f05e40fa41f983ea195c0fd8307061605fc6d380dd0b8e05ac45a855302f209f4078868d001e02cc13d80df02ce12e41c681b306b231c4322897283eb03743b241db869201ec13e81af8cae07ec185864101d6159c1964183927e10ec25b410d8a8615442a9823304ea1d0a06ec16b0cba03740af81790cae07ec183830b02fe09f407886830d1a0d241a880b3194e0d9c67281910552224c39c83d7027a04320bcc65703f60c1c185817f062203ac4ac82a90e0e0d241b3413d897215043434053805a0d441e58179039a0a54029812b0dde226a097c74709ee091427a88ce82470d240ed807a822713540a8410988ba23c206ec86f01b9041e1f981ae81bb037408383490622324c07c80cd0659041e06e807b105206f413a83c5027a014c0fc82a282070d2433686410db2151c0d98887056e03543258631186a07d40d882430b25037606e810308460424314862f08ca118c06a801b065a04ba081c1030aa606f40fa82070361040e1d3839704ea30d436440dd8b8e19040b5863301ba195c0fd8123060e0c2c268817f04fa369c08180f10d1a18bc0668167020e06cc1c6839f07b20f4c11f8739055a178412f86050426) (ReplayFast.packedGroup 6 0x3ce06680d50c82006c16f806e80f30c1c0b3807b19ca01e2032c06500a101f603e825119ca046c0d840d3862a0f6a056c00f016e03ac1a1846f13521e5203cc30b0dea08da028c02100a221bc03c834900f620a40de80a480f30064028886f000202b40d985c702e201e2056c01900a221bc03680010b8e034c0728759015a03e2072c0f506b1034e036800102d6171c31983590346190c298820f01ca237c2f3885c80eb051c1ac40518042006403a82d10182034c000802580a203cc3bd8733004903ce353898c81cb26344c788db037e216a069c5c7003201d417e81b30002034c0b1842f0c8613dc47b40a18142156c0a940a18142187a069c00100f301e43bd86a70cc224440a68613044501e63a680e500f2053c150814c80eb00842e38019000203cc03d81b302ca01d4321819d01a501d6330807506b103d6321891c81e7006403681650002034e31981eb0ef61a9c0cf873501a503be321842e81cb18cc0f540e3899a2422069c8f702761efa052c27112de023e041824f0d5d01fe12d883a80eb1dec13b807f0412067201dc3a30fd1008e1cb82748033008c00c834f06a21a34341868b00ea0294047803b0dda0b1420b83eb0d061a2c123408f839e059a01dc02300320d4406980a5011e00ec11381330f4a0b2c0ca80f307b2061a069c0a500ea008c00c81670d061a2c1f5821908821e1a052c019014a034c11340a580320d4404782e100461f1c1a7833b044e1e9416584b907e20952047c0230f66089a03ac0190d06323411340238212008a026c04d07b201d2011c0a500320d3c1a88683044e008c6468c5d07b2023c069c68318ba1374646835105c2264c1ec80ee814b00641a783510d061a2c19d8521044e008c62e84b909ba095a047c19503a603d40c3407582ee269a037c0d510d901a6307801a8093020c3bc8224808723641228858806b155424d4031862a006a00cc15f003204cc491401981ca006440f802c804b17ac47a401981ca05ec00c81c901ca010c00c815f10de248c47e82f906d60b2c34f83f10972241417e8c93036603040f784b90efa038a00fc4df10c100660188395008600c4072801900d200f42e3836310de25ac07e8181006a012404780d303461cec0af88750d3e144c00f806f078201d4012826718b9007e28e801f17fe301c5ec857312f2260c2d98c30803f007c2f181b6809300f41b18c0b0092029428e8c088093057c1b1869f009103f6072886f00620064034803d0b8e00d40af892311fa1a7c48284bf01fa023c069828f01c503f6072886f11fa010c018815f124600d400c8069007a1a7c4828457097e247432489170c6a15142e3896b01fa0ed407c81b3020215142bf853f045903f643788fd02be248c01e869f120a115c48e8649122e18d42a2896b002e03f4080c59d040a171c052851d17c6075c09782ed0edd03f634f89051856307c0798b850202125c5e58c2d0d7214da069c1f509fa08aa024c87512d60122065c1a711a501a60e38068806b00c402180e50aa20e541e280fd0eaa034a018c031070a0de43d88019020e0f0c01a402584160f5c0e98525014a30046028c0915ee2ff42fd8024806b0394437806f008623f448284bf103e2474437891704a604342ce80350195043647e8917019613f40ad88b681970a3c0654107878a00c2047c0790bc60532018c0e50062041c113869f002e006433385ad071a21bc17e8c930366030447e8905097e023a083c017003200c4333837f01ca21bc0af80430eaa0e4c17e8c930d0e084a018c107044e00c408680968063039408382fd103e010c07e83df002e21bc0e782270d3e00c207ec55101fa1642086c6290c4e0e2a083c0430712089c3aa869f0322207c1bd80430712089c3aa83df05f2005c34f80e510de00c625c803081a70dec43783890b2a0e4c2c882fd09c2002c11781b480930d345ee40318efa00c402480c1019707c448b88fd123a24142a280e30196167403c40cb81c60a2c08640498af2045a021c0e502f60394021806f0882006414980d301960b2c070864f0bee0f5c02440cb86c6032a069c043078a17c2065c0030c820f0c1e2865b062901be1c0817a80870394021806f0196175c0c78098819703940bd80e5008601bc11385f1191a19fc1ca809880df010c072806f044e032c31280e080df03940bd8017087a17d42f882b10fee0a9c03780d30c9e041a069c6970e1a1662037c135082a0664037404381ca1ff411382f900860b2c07084b90c52189c328864f103e0bf464981b30182034c37b817b07160e34047c91711fa247448284570a8a023c1464043844e0be41b187fd00060394437821d00860ecc01d837d0be2190432786f2843b0bf464981cd019208cc10e8629012a165c2f842338c9617c210ec38b02f5084e0d980c1042507be0f780b1816215b408641818c6a06020fac78112cd06de0fa898283571a1413c416589ee05920c0c637036e2a02083c551127e041a077c24101de08f20b7c98912fe2524140896881cb0394084c133044d039607c81cd038e08cc0d5816f044e03e41198c93038e073c06080e500da20f448b85d1043a0b2c25c869f11fa04241db40e5839e1a7c0e381b30be2222c036821d0a3a090c12f81811202029426180e4830301b441e8917123a17442a2859d044505be113869f01f2))) (q (q (ReplayFast.packedGroup 6 0xf0c26b8022806712e42f588fa8043007c0d986f70a1a135401080230d2a0e3429c83db07ca002c2554013800e21bc1a8835d001a207c16880c100261a1c0194013801a0064003835106ba21bc16880f90a1a00d40098695089e14e40bb8577006e002c11a83051b4a182a01bc14905c900d6003800d103e0d441ae886f05a2030425c8033803e1bdc0f48027842a23ea011c01f0dee07a4020402183d200da003c00700f6207c0de882906920292009c0c10021001e00c8021000e13642b54007801a006440f80210cb200ec42180330182008c2ac806d004e07dc0038019004219640118033132600ec009855501ba00d4006881f108622cc060864101f21a0c33d86a30f9e015426a85390a36129c1ee400783660734170822f006e036405b8006807700cc0118019004219640e7835d00de1a2c38e852103ee074407580ad08de0f4c3ca84328067008c00685590032008432c881f00da190464981670d161a0c33d81b3037a073c0e68843122a02bc0198569013e0f0c2a1804d0446086401d4027803201bc18582e10335008e010846109a203d406680230e261a3411d870680471344025801908c203d406a80cd103e008c1cb81bd0e0e01f434580268097073c1d280f680430064320802100520be4329804b0ec219d4341811d001e1f0a025c01904ca00a600689228043006464986830ec2207c0b381cf0dee06cc649806d001a0084025805b0ab2040401481ed043e05ba026c6f700da0102025c16719260084006881f039e1bdc0e681bd036601b405e838d02020b0c020c9150c6a049a010c00d103e059c0e78020806f016c0d08211122a00dc22682a10081010e3418760808307e44a2403b889a24e42ce81f8806f07b40d0821f04220a4430b8545050e2582014c93d0fba21640218268804b07a44ae893d12ea262c1f685e90a921cdc39882170e7616f43a787f28023004448f402182d6247c48a807f1235004648a8221123623b40bc88fa801b207c010800d020600341ae868b0a4200340e7815f02ce010417e88b306ba1a34341868b00f6000432e80111326036412980b311aa0c241858ca703ee0d9c04285f70f0e0b341208259009a0f642588029040d00461d2800d8042004400c800d105201ec1a481bd00a202941a486590a5e0d7c03d81bd011e051401686950d3614643ba831a802300341a4807b037a20a4008886f0149004600c800d069201ec414829501820144000865d00220514016814b0d2a04f4012401182460036028800d00f20042013c65900361c1c0f980a080230064013865900a20034320801105a20d4406482fd0e0e175c1ca83c30132086433a86b28023009c028800d0032000400840358c8219e4346812c802319642eb86410352004401b864101a5004600883a3009600ec1ef8045006900de20b865900d610841ca803313261d2406c80b3030500ce3208c9302ce19ec057832c804f014400680790252014400685d7004e1a5439481590f0e166421e8260804f003402885d70032000432e84e10076051c0d48037032a00cc0138bc4806f0b441a880c90e0e0e541ed8439013100ce036806b00ea13cc06b89410c35003600c803310de003423080510dee01b40328037097203d4066865903ca0004040809309e61c4c1cb80230e0e07cc34580a18d060c2c18380ed0535024e31981a10422024a040c195018602045cc40938cb20004320809301f206cc051409388c219ec34686310e26150c1c840658a12044a01bc86f00020654268888f17890036028803310de003400c8033006e12e4437806d0dee00040ef80e30a8a01940d981bd039a088c1188c35004603d2032c019006600dc25c886f01c6077c036800101f21a34049862902160e340324093803203e433d803302ce033401b8693097200640f9816701f21a340794037803200cc437806d00021bdc0b580748067190400c8033036606f40e68107006e0b44060809309720144050850d02f61d2434a86590e7e0f0c1a1836907b619dc16f40a180020392049c6f70002028404980b1029d028600086f7014100de00c81070cb200cc0e681b30dee0004028864100da00dc08980d38cf21a3408e8c92806f00dc30680d2806f024c01b80ef02c1041e01981b3003200040948147020e10bc0a74107828e1bdc1ac842f02a5040634a868b0d1a0402072c6f70efa039409880d281cb1bdc0f7809381260d6201ac3c30069034e12e823f0ab9024e309864304462442019c6f700320004028864102ce03e417e833b0cf61a34049865900de04dc0f3811d006618cc089860d01ca068c25c825d0aba08341f083b50b05024e00c80f90d1a1a0c345833b05fa1bdc00080510202051c04980d282031ca43c3838308861d1207ec993023a004c0078555027d034e306835880f321bc0a140078cb2066c2378795096e001c305406f85fa0c2c70e807880cb18cc4d5816b0bc90146010801900ca01bc02884b900fa12e423080f505c206f406686590002190413a80d3037206ec2b440d388c2196425c8641021619e4069407d88c203e403d867b0d1a1a94085837f00fa1552037c06f039a06f40288065097230d407a802300ca01bc0e681bd186a014425c853b02ad03d64358c9280df006403d806f00fb07cc03e823880df014425c806502ce03e4346802300dd) (ReplayFast.packedGroup 6 0x1e5429e401f8046059c3208c930cf6003400b854b0cae09340058683013a22740ec81c5186a1a2c27086730cce02ec07d40178046005c0068657000e012c01480690061005e0148023000e00c40068657003e030400781fd004e00b41a780f90bf21f0c0cd800b0186065404b80b7016a015c25c801700ca1be428e81e313462f045e585ff174900b6003804d0061009e0068023001e07f401480070062190413a815d0cea061200fc0290046001c018800d0cae011a006c00d0042008a006c023005a0bf416880c9007e00cc0068023000e00b417e82d101920154329886f0442008c003802d05fa0b4406480550ca600cc02986bf038a00f447680110592030443780510be221d40138111003e2f5c28180ca804f001c17e82d10192015432983510082206410d8bd2803f20ec48f85cd003e009a016c0230042248c01d80230092001c329802d008501263298023008f2374649403b804600ce0038029006600c601889148067001c32086530076011c01980cd00aa1a4c07c81ad0d0619ec0d28630808f001c0b382f300b5009601286668083166c277808c8047008c02440378c7a18bc315854d0cb205f400d402581d601644d48202804701bc01182c1004a01040318037039622b4422837504820f641ea87f0808301bc0118047006f008c29a804080470094011848b0f31008e011806f004a018408a80670d3e211448f890d006e128c408838d09fe111c20583ed05b21c82033c06f132a018601489150d3e009202cc659079d009601285350f31009601281330f310106014887a800b0014318403780b2246a012c06f00da04540128079004621141d288ad0a861f6c2518903123e243448d85e30a2e01ca012c06f00da177408a81cb00c20d4c3298761108a265434088ad012e00dc1c685f10a8612e40e8826507a60f6403a82410fd61df428e8429057e1114044806701a20304482824b123a23f42078041004a0b542e2406180de01e403685dd004621140e8838d074a183406d806b00c2204434388fb018e103a035c8ad0c4e18ac31781cb006e21141d485dd0c7a1d842b5868307b206ac136858100d602e419880be80f301bc4ca806c80df01bc2fc879880df01bc3cc40778e1610ca037c53504ca02ac34c806f121d01d6341868102aa03a4082406f891221dc31c81ed043e031447e406d8052245a035c16d066901963ef88db130225dc0c4814080a30044164805080bf01ec07c83070dd211da00ac0cd002900a60148023124501462f88050801f195c007405190ea2fea014c65305a600a201dc05f05e60d3c01981c101f100a6028865300760d3c132802905e603e40e0869f0066038403580650b4e2482034c653013a19d434f834f01f20bcc31d806880d700a440340658ca6027433a869f069e03e4179863b00ca01a64c3810f0c6209341be83c50129019607c819503360c2c00580e680a300a4024c807063221da01dc03b04ca194c07080490052014202fc04b0086059c02dc81500ab1a4c654876b0612020c07840518ca6025c329855709b2012c026c8dd0271012e17e82d1019e032400e8692809300a42ab81dd0592268440380490b4e0abc5e740498632207201dc1b30ca600a401d88dd01f1010e4c98033806613bc236869280670c2418385f3020900a601180290a6a248a014c04302662484014800710ed00a6019802903f61d843bf87a30d0205fc19d87850d3e04140aa402985b60b74132869f123a23f401489048067010c34f80430266010c29a800704ca122401988fd10ee1c544824043800e1e62014c4570051010622b86490325003e007877e8077155c08f403783ee054201ac74901360d0c335812a8067155c2e4899e80630c7c3ff402d81160242015c3cb00bd00a631a8168804b170446540238f260086003831f100d004600888048033001c32082e8802f001c32086bb05e9004648f82af107500360e283750385001e003800d069200640fd877f192602cc1888706801b0064008800d000e19540fd83070efe03b46d380eb035e01bc00ac0d501510046003800d0caa00640fd83070efe03b46d381af02cd0036003800d191a193c341801903f61dfc649800f81661a4a006c011000e003400c851d03c2195c0fd877f060e1a4c0bf8ce5002a003c00b80b301fe0d9c673868d010e0aa41ff80df03161a1c0ea4011800e006432b81fb060e1dfc0bf869301fe00ac341868d06ce021c02440078052001c328809700521364003c0290c82001c1a880190ca60b4407c80cf019206f4349800b0ec219d40188200800f006401080070052194c17c86410ec219d407e40078052194c0038641019a035434981f30ec2025c33a84830021008601480190027010c649401180d224ca003c641000e004c336807b105214cc0bd881f039e032400880190ca604dc18a84490ca602543494011800e004c414807b039e207c0bd85330cda190400c80110cb204dc18a802d09aa0f6a008c00d0026207c03d81cf1086001c41480c10a6619b41a88641028a0a54016814b004a004403b86950279004e00c80130ca6025c320800706a200641ae82d110de03e406780c9037a004c26c86530d26002c3b08675026e00c41ef40138032207c003835101f206cc16880c106ba1bdc437800d003e016c00980210eee07b410f803302f6)) (q (ReplayFast.packedGroup 4 0x9241e58121086e19cc3e480350cce000c26a80768013001400080230012152c017887c801300040118641000a159c32c8007005200c4005800d002a00fc170800f0382043c00d81db001213643f8400f8046001c0028001001a002c01f8659003200740cb877e801b008c0148007002600c2005c0230052001c0188001133a03e2002c023000201b400286bf0cb2001c006866d0cf6079407c803f001e013c0058cf7060d003e02e866d03190036011806d0d7e000432c8007001a03e4007868b0d061bf40b9805e801b0014003803f0019003e011800100da1afc00382c9000a03e403d82fd00421a2c346800f107600444718993004a049412988750be200dc5e88bd70072098c58c400f8d3e0002006c1c5006e00ba002c0070c82059c64981c503b219ec01b809e8003008c003800d0002003c35f85bf000a19b433a8dfd0d6a1ba42484005801a195c007854b0046190400088090b7e071435f80070abe15a4053800510520462007c023001a00043488007005200c2000c01f0046001c00b86bf059200342a58657001e21f400580270cea0114038809d0001009e32b854b0c8207f42af81750452029c01583de80030004008401f8046324c346867b0d061a2c00b8167038a20a4006854b0cae190412681ff003e19cc333800519fe) (ReplayFast.packedGroup 1 0x3000e201c18980008007000418788768003229401186410002196400280090c5a18ac33d889d01f200fc03681c50cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29935 : (runProg 6 (evenMask 217) (s29935,get4 s29935 0) p29935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h63 h64 h69 h76 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4465 u32 32) u63 63) u96 96) u127 127)
  have u67 := (R (R (R (R Z4466 u32 32) u63 63) u96 96) u127 127)
  have u5 := (R (R (R (R Z4467 u32 32) u63 63) u96 96) u127 127)
  have u12 := (R (R (R (R (R Z4837 u32 32) u63 63) u76 76) u96 96) u127 127)
  have u45 := (R (R (R (R (R Z5631 u32 32) u63 63) u96 96) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5649 u32 32) u63 63) u96 96) u117 117) u127 127)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s29935 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5122 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u67 67),Z6160,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1924,Z7784,Z1924,Z1924⟩,Z2897⟩,⟨⟨(R u71 Z322 71),Z5380,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z6457,Z1129,Z1129⟩,Z2175,(R u126 Z3202 126)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z5622 u32 32) u96 96),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1385,(R Z6912 u104 104),Z1385,Z1385⟩,(R u62 Z2364 62),Z3595⟩,⟨⟨(R u71 Z749 71),(R (R Z5842 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z7290 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2635,Z3863⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5209 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z6232,Z982,Z982⟩,⟨(R Z1976 u104 104),Z7837,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5440 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z6524,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2222,Z3322⟩,⟨⟨(R u45 Z609 45),(R (R (R (R Z5651 u32 32) u63 63) u96 96) u127 127),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1447,Z7038,Z1447,Z1447⟩,(R (R Z2450 u109 109) u127 127),Z3671⟩,⟨⟨(R u1 Z817 1),Z5918,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z7439 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2671,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5265,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6300,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z440,(R (R Z5515 u32 32) u96 96),Z440,Z440⟩,⟨Z1221,(R Z6636 u104 104),Z1221,Z1221⟩,Z2248,Z3380⟩,⟨⟨Z675,Z5745,Z675,Z675⟩,⟨(R u62 Z1510 62),Z7177,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2506 u104 104),Z3738⟩,⟨⟨Z895,(R Z6012 u104 104),Z895,Z895⟩,⟨(R u100 Z1792 100),(R (R Z7481 u104 104) u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u62 (R u53 Z2774 53) 62),(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5312 u63 63) u127 127),Z289,Z289⟩,⟨Z1081,Z6380,Z1081,Z1081⟩,(R u121 Z2112 121),(R Z3092 u64 64)⟩,⟨⟨(R Z492 u76 76),(R (R Z5585 u63 63) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1331,(R Z6712 u116 116),Z1331,Z1331⟩,(R Z2291 u76 76),Z3456⟩,⟨⟨(R u7 Z710 7),Z5781,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z7244,Z1591,Z1591⟩,Z2586,Z3808⟩,⟨⟨Z914,Z6076,Z914,Z914⟩,⟨(R (R u100 Z1868 100) u116 116),Z7682,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2825,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5142,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),Z6180,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1937,Z7795,Z1937,Z1937⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5411 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1139 7),Z6472,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2186,(R u126 Z3207 126)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R (R Z5633 u32 32) u96 96),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6935,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u126 Z2386 126),Z3610⟩,⟨⟨(R u12 Z771 12),(R (R Z5852 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1704 65),Z7299,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2655,Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5224,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z988 28),Z6248,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1986 7),Z7850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z366 71),Z5457,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z6576,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2230,Z3328⟩,⟨⟨Z628,Z5712,Z628,Z628⟩,⟨Z1461,Z7064,Z1461,Z1461⟩,Z2454,Z3690⟩,⟨⟨(R u65 Z847 65),Z5956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z7461,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2681,Z4955⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5271,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1051,Z6320,Z1051,Z1051⟩,(R Z2051 u36 36),(R u57 Z3032 57)⟩,⟨⟨Z472,(R (R (R (R Z5520 u32 32) u63 63) u96 96) u127 127),Z472,Z472⟩,⟨(R Z1230 u96 96),(R Z6656 u104 104),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u12 Z2255 12),Z3386⟩,⟨⟨Z683,(R (R Z5752 u63 63) u127 127),Z683,Z683⟩,⟨(R u126 Z1533 126),Z7191,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 (R u53 Z2518 53) 57),Z3763⟩,⟨⟨Z902,Z6028,Z902,Z902⟩,⟨(R u100 Z1797 100),Z7487,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 Z2783 62),Z5005⟩⟩,⟨⟨⟨Z293,(R (R Z5341 u32 32) u96 96),Z293,Z293⟩,⟨Z1101,Z6404,Z1101,Z1101⟩,(R u121 Z2125 121),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z531,(R (R Z5603 u32 32) u96 96),Z531,Z531⟩,⟨(R Z1340 u92 92),Z6749,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u45 Z2310 45),Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z5788 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7263 u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2608 u116 116),Z3828⟩,⟨⟨Z926,Z6100,Z926,Z926⟩,⟨(R u45 Z1876 45),Z7714,(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R u53 Z2837 53),(R (R Z5075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5151,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z6200,Z973,Z973⟩,⟨Z1956,Z7807,Z1956,Z1956⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u7 Z337 7),Z5422,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z6488 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2194,(R u126 Z3301 126)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z5638 u32 32) u96 96),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 Z1398 28),(R Z6957 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2393 126),Z3632⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5862 u63 63) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1734 u36 36),Z7303,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2660 u116 116),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5238 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z6268,Z999,Z999⟩,(R u7 Z1993 7),(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u1 Z398 1),Z5491,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),Z6592,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2238,Z3341⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R Z5724 u63 63) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1487,Z7078,Z1487,Z1487⟩,Z2472,Z3707⟩,⟨⟨(R Z859 u89 89),Z5972,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1758,Z7468,Z1758,Z1758⟩,(R u53 Z2731 53),Z4968⟩⟩,⟨⟨⟨Z247,(R (R Z5284 u63 63) u127 127),Z247,Z247⟩,⟨(R (R Z1073 u69 69) u117 117),Z6340,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R Z2055 u36 36),(R u121 Z3047 121)⟩,⟨⟨Z484,Z5545,Z484,Z484⟩,⟨(R Z1234 u96 96),Z6672,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u100 Z2270 100),Z3425⟩,⟨⟨Z699,(R (R Z5760 u63 63) u127 127),Z699,Z699⟩,⟨(R u126 Z1545 126),Z7199,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2547 121),Z3780⟩,⟨⟨Z906,Z6041,Z906,Z906⟩,⟨(R Z1817 u67 67),Z7521,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u62 Z2790 62),Z5014⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5347 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1107,Z6424,Z1107,Z1107⟩,Z2159,(R u62 Z3193 62)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5608 u32 32) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u28 Z1347 28),Z6789,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R u45 Z2320 45) u61 61),Z3522⟩,⟨⟨(R u71 Z733 71),(R (R Z5801 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),(R Z7273 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2613,Z3835⟩,⟨⟨(R Z943 u3 3),Z6116,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R Z7724 u104 104),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5101 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5192 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z978 28),(R Z6216 u104 104),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1972 u104 104),(R Z7818 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z5432 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z6508,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2216,Z3317⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z5644 u32 32) u96 96),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z6991,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2432,Z3645⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5890,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1741 100),(R Z7432 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2664 u116 116),Z4914⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5244 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6284,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z5510 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,(R Z6612 u104 104),Z1209,Z1209⟩,Z2242,Z3372⟩,⟨⟨Z653,Z5738,Z653,Z653⟩,⟨(R Z1499 u89 89),(R Z7163 u104 104),(R Z1499 u89 89),(R Z1499 u89 89)⟩,(R Z2501 u104 104),Z3713⟩,⟨⟨Z882,Z5988,Z882,Z882⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z7474 u104 104),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5301,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1077,Z6356,Z1077,Z1077⟩,(R u57 (R u45 Z2089 45) 57),(R u121 Z3060 121)⟩,⟨⟨(R Z488 u76 76),Z5575,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1288,Z6692,Z1288,Z1288⟩,(R u100 Z2276 100),Z3443⟩,⟨⟨Z703,Z5772,Z703,Z703⟩,⟨(R (R Z1577 u32 32) u63 63),Z7240,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,Z2576,Z3801⟩,⟨⟨Z910,Z6056,Z910,Z910⟩,⟨(R u100 Z1859 100),Z7657,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2813 126),Z5036⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5370,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,Z6440,Z1124,Z1124⟩,Z2163,(R u126 Z3198 126)⟩,⟨⟨(R u12 Z548 12),(R (R Z5614 u32 32) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1358,Z6894,Z1358,Z1358⟩,(R u62 (R u45 Z2356 45) 62),Z3545⟩,⟨⟨(R u71 Z742 71),(R (R Z5810 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z7283 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2626,Z3854⟩,⟨⟨Z950,Z6136,Z950,Z950⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7730 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2878,(R (R Z5114 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5124 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z966 u67 67),Z6168,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1925,(R Z7785 u116 116),Z1925,Z1925⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z5381 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z6460,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2177,(R u126 Z3203 126)⟩,⟨⟨(R u12 Z553 12),(R (R Z5623 u32 32) u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1387,(R Z6915 u116 116),Z1387,Z1387⟩,(R u62 Z2365 62),Z3596⟩,⟨⟨(R u71 Z751 71),(R (R Z5846 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z7291,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2637,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z6236,Z983,Z983⟩,⟨Z1977,(R (R Z7844 u104 104) u116 116),Z1977,Z1977⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5441 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z6528 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2223,Z3323⟩,⟨⟨(R u45 Z615 45),(R (R (R (R Z5652 u32 32) u63 63) u96 96) u127 127),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1450,Z7049,Z1450,Z1450⟩,(R (R Z2451 u109 109) u127 127),Z3675⟩,⟨⟨(R u1 Z823 1),Z5926,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z7440,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2675,Z4942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5266,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z6304,Z1023,Z1023⟩,(R u71 Z2023 71),(R u57 Z3020 57)⟩,⟨⟨(R u12 Z453 12),(R (R Z5516 u32 32) u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1224,Z6644,Z1224,Z1224⟩,(R u12 Z2249 12),Z3382⟩,⟨⟨Z678,(R (R Z5746 u63 63) u127 127),Z678,Z678⟩,⟨(R u62 Z1518 62),(R Z7183 u104 104),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2507,Z3739⟩,⟨⟨Z897,Z6016,Z897,Z897⟩,⟨(R u100 Z1793 100),(R Z7482 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,(R (R Z5327 u32 32) u96 96),Z290,Z290⟩,⟨Z1082,(R Z6384 u104 104),Z1082,Z1082⟩,(R u121 Z2117 121),(R Z3118 u116 116)⟩,⟨⟨Z493,(R (R Z5586 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1336 u89 89) u92 92),Z6731,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,(R u45 Z2299 45),Z3469⟩,⟨⟨(R u7 Z713 7),(R (R Z5782 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7245,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2596,Z3823⟩,⟨⟨Z915,Z6080,Z915,Z915⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7686,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u53 Z2826 53),(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5145,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,Z6184,Z970,Z970⟩,⟨Z1945,(R Z7796 u116 116),Z1945,Z1945⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨Z334,(R (R Z5417 u63 63) u127 127),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z6476 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2187,(R u126 Z3208 126)⟩,⟨⟨(R u12 Z557 12),(R (R Z5635 u32 32) u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6939,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u126 Z2388 126),Z3611⟩,⟨⟨(R Z782 u32 32),Z5855,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1706,Z7300,Z1706,Z1706⟩,Z2657,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z6252,Z989,Z989⟩,⟨(R u7 Z1987 7),(R Z7851 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z368 71),Z5459,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,Z6580,Z1177,Z1177⟩,Z2233,Z3333⟩,⟨⟨Z631,Z5714,Z631,Z631⟩,⟨Z1464,Z7075,Z1464,Z1464⟩,Z2459,Z3691⟩,⟨⟨(R u65 Z849 65),Z5960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R Z7463 u104 104),Z1755,Z1755⟩,Z2684,Z4959⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5274,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1054,Z6324,Z1054,Z1054⟩,(R Z2052 u36 36),(R u57 Z3033 57)⟩,⟨⟨Z473,Z5539,Z473,Z473⟩,⟨Z1231,Z6660,Z1231,Z1231⟩,(R u12 Z2258 12),Z3388⟩,⟨⟨Z685,Z5754,Z685,Z685⟩,⟨(R u126 Z1535 126),Z7195,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2535 121),Z3775⟩,⟨⟨Z903,Z6032,Z903,Z903⟩,⟨(R u100 Z1799 100),(R Z7488 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2786 62),Z5006⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5342 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1102,Z6408,Z1102,Z1102⟩,(R Z2131 u109 109),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z535,(R (R Z5605 u32 32) u96 96),Z535,Z535⟩,⟨Z1341,Z6760,Z1341,Z1341⟩,(R u45 Z2313 45),Z3505⟩,⟨⟨(R u7 Z722 7),Z5796,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),Z7266,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2610 u116 116),Z3829⟩,⟨⟨(R Z938 u3 3),Z6104,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u53 Z1877 53),Z7717,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R Z2850 u63 63),Z5088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z6204,Z974,Z974⟩,⟨Z1957,(R Z7809 u104 104),Z1957,Z1957⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z338 7),Z5426,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z6492,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2198,(R u126 Z3302 126)⟩,⟨⟨(R u12 Z561 12),(R (R Z5640 u32 32) u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z6980 u116 116),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R u126 Z2394 126),Z3633⟩,⟨⟨(R Z806 u76 76),(R (R Z5867 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1735 u36 36),Z7304,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2661 u116 116),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5240 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,Z6272,Z1002,Z1002⟩,(R u7 Z1995 7),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z415 65),Z5500,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R Z6596 u116 116),Z1205,Z1205⟩,Z2239,Z3351⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5732,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1495 u89 89),Z7079,(R Z1495 u89 89),(R Z1495 u89 89)⟩,(R Z2475 u64 64),Z3708⟩,⟨⟨Z864,Z5976,Z864,Z864⟩,⟨Z1763,(R Z7469 u104 104),Z1763,Z1763⟩,(R u53 Z2735 53),Z4972⟩⟩,⟨⟨⟨Z259,Z5295,Z259,Z259⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6344 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2056 u36 36),(R u121 Z3048 121)⟩,⟨⟨Z485,Z5549,Z485,Z485⟩,⟨(R u57 Z1239 57),(R Z6680 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2271,Z3427⟩,⟨⟨Z700,Z5768,Z700,Z700⟩,⟨(R u126 Z1546 126),(R Z7200 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2548 121),Z3782⟩,⟨⟨Z907,Z6044,Z907,Z907⟩,⟨(R u100 Z1846 100),Z7587,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u62 Z2792 62),Z5015⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5349 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1108,Z6428,Z1108,Z1108⟩,Z2160,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5610 u32 32) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u28 Z1349 28),Z6790,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2348,Z3525⟩,⟨⟨(R u71 Z736 71),Z5804,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z7276 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2619,Z3837⟩,⟨⟨Z945,Z6120,Z945,Z945⟩,⟨Z1898,Z7727,Z1898,Z1898⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5102 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5193,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z979 28),Z6220,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1973 u104 104),Z7822,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z342 7),(R (R Z5433 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z6512,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2217,Z3318⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z5645 u32 32) u96 96),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1409 28),Z7016,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2434,Z3647⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5902,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1744,Z7436,Z1744,Z1744⟩,Z2665,Z4918⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5245 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1019 u116 116),(R Z6288 u116 116),(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u71 Z2018 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5511 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z6620,Z1212,Z1212⟩,Z2243,Z3373⟩,⟨⟨Z654,Z5740,Z654,Z654⟩,⟨Z1500,(R Z7164 u104 104),Z1500,Z1500⟩,(R Z2502 u104 104),Z3733⟩,⟨⟨Z891,Z5996,Z891,Z891⟩,⟨(R (R Z1789 u3 3) u36 36),Z7478,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R (R u53 Z2743 53) u61 61),(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5302 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1078,Z6360,Z1078,Z1078⟩,(R u57 Z2093 57),(R Z3069 u127 127)⟩,⟨⟨(R Z489 u76 76),(R (R Z5576 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1289 28),Z6700,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u100 Z2279 100),Z3445⟩,⟨⟨Z704,(R (R Z5773 u63 63) u127 127),Z704,Z704⟩,⟨(R (R Z1578 u32 32) u63 63),Z7241,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2581,Z3803⟩,⟨⟨Z911,Z6060,Z911,Z911⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7658 u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u126 Z2815 126),Z5040⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5372 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1126,(R Z6444 u116 116),Z1126,Z1126⟩,Z2164,(R u126 Z3199 126)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z5615 u32 32) u96 96),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1359,Z6897,Z1359,Z1359⟩,(R u62 (R u45 Z2358 45) 62),Z3546⟩,⟨⟨(R u71 Z745 71),Z5814,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R (R Z7285 u104 104) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2631,Z3859⟩,⟨⟨Z952,Z6144,Z952,Z952⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z7732 u116 116),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2884,(R (R Z5117 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5125 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z967 u67 67),Z6172,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1928,(R Z7788 u104 104),Z1928,Z1928⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5389 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z6464,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2183,(R u126 Z3204 126)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R (R (R Z5624 u32 32) u63 63) u96 96) u127 127),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6925,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u62 Z2367 62),Z3608⟩,⟨⟨Z754,Z5850,Z754,Z754⟩,⟨(R u65 Z1701 65),(R Z7292 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2651,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5221 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z6240,Z986,Z986⟩,⟨(R u7 Z1981 7),(R Z7845 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5442 u32 32) u63 63) u96 96) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z6532,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2224,Z3325⟩,⟨⟨(R u45 Z618 45),Z5710,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1455,(R Z7051 u116 116),Z1455,Z1455⟩,(R Z2452 u127 127),Z3677⟩,⟨⟨(R u65 Z840 65),Z5930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1752 100),(R Z7442 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2677,Z4946⟩⟩,⟨⟨⟨Z141,(R (R Z5267 u63 63) u127 127),Z141,Z141⟩,⟨(R u53 Z1032 53),Z6308,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2024 u104 104),(R u57 Z3021 57)⟩,⟨⟨(R u12 Z456 12),(R (R Z5518 u32 32) u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1227,(R Z6648 u116 116),Z1227,Z1227⟩,(R u12 Z2252 12),Z3384⟩,⟨⟨Z679,Z5750,Z679,Z679⟩,⟨(R u62 Z1519 62),Z7184,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2509 57),Z3756⟩,⟨⟨Z899,Z6020,Z899,Z899⟩,⟨(R u100 Z1794 100),(R Z7484 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z4990 u32 32) u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨Z291,Z5330,Z291,Z291⟩,⟨Z1087,Z6392,Z1087,Z1087⟩,(R u121 Z2119 121),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u12 Z503 12),(R (R Z5601 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1337 u89 89) u92 92),Z6733,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,(R u45 Z2304 45),Z3472⟩,⟨⟨(R u7 Z716 7),Z5786,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7246 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2605,Z3824⟩,⟨⟨Z916,(R Z6084 u104 104),Z916,Z916⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7705,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u53 Z2828 53),(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5148,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z971,Z6188,Z971,Z971⟩,⟨Z1949,(R Z7801 u116 116),Z1949,Z1949⟩,(R Z2928 u104 104)⟩,⟨⟨(R u7 Z335 7),(R (R Z5418 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z6480,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2188,(R u126 Z3209 126)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z5636 u32 32) u96 96),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R Z1393 u89 89),(R Z6941 u104 104),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u126 Z2390 126),Z3613⟩,⟨⟨Z788,(R (R Z5856 u63 63) u127 127),Z788,Z788⟩,⟨Z1712,Z7301,Z1712,Z1712⟩,Z2658,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5236 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z990 28),Z6260,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),(R Z7852 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z387,(R (R Z5463 u63 63) u127 127),Z387,Z387⟩,⟨Z1182,(R Z6584 u104 104),Z1182,Z1182⟩,Z2236,Z3335⟩,⟨⟨(R Z646 u69 69),Z5715,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1472 u61 61),Z7076,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2461,Z3694⟩,⟨⟨(R u65 Z853 65),Z5964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z7464,Z1756,Z1756⟩,(R u53 Z2722 53),Z4961⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5275,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1070 u69 69),Z6328,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2053 u36 36),(R u57 Z3034 57)⟩,⟨⟨Z476,(R (R Z5541 u63 63) u127 127),Z476,Z476⟩,⟨(R Z1232 u96 96),Z6664,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u12 Z2261 12),Z3390⟩,⟨⟨Z689,Z5758,Z689,Z689⟩,⟨(R u126 Z1536 126),(R Z7197 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨Z904,Z6036,Z904,Z904⟩,⟨Z1805,(R Z7510 u116 116),Z1805,Z1805⟩,(R u62 Z2787 62),Z5007⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5343 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1103,Z6416,Z1103,Z1103⟩,Z2151,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z538,(R (R Z5606 u32 32) u96 96),Z538,Z538⟩,⟨(R u28 Z1342 28),Z6761,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R (R u45 Z2316 45) u61 61),Z3517⟩,⟨⟨(R u7 Z723 7),Z5799,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z7267 u104 104),Z1659,Z1659⟩,Z2611,Z3830⟩,⟨⟨(R Z940 u3 3),Z6108,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z7719,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,Z2857,(R (R Z5089 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5186 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),Z6208,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1960,Z7812,Z1960,Z1960⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z339 7),Z5428,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z6500,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2206,(R u126 Z3304 126)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z5641 u32 32) u96 96),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1403 28),Z6985,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2401,Z3642⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5868 u63 63) u127 127),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1739 100),(R Z7305 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2662 u116 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5241 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z6276 u104 104),Z1008,Z1008⟩,(R u7 Z1996 7),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z5502 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),Z6600,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2240,Z3352⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5735,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1496 u89 89),(R Z7080 u116 116),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2477 u64 64),Z3710⟩,⟨⟨Z877,Z5980,Z877,Z877⟩,⟨Z1765,(R Z7472 u116 116),Z1765,Z1765⟩,(R u53 Z2738 53),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z5296,Z267,Z267⟩,⟨(R (R Z1075 u69 69) u117 117),Z6348,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z2083,(R u121 Z3058 121)⟩,⟨⟨Z486,(R (R Z5558 u63 63) u127 127),Z486,Z486⟩,⟨(R u57 Z1242 57),(R (R Z6684 u104 104) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2273 100),Z3428⟩,⟨⟨Z701,Z5769,Z701,Z701⟩,⟨Z1553,Z7201,Z1553,Z1553⟩,(R Z2556 u117 117),Z3784⟩,⟨⟨Z908,Z6048,Z908,Z908⟩,⟨(R u100 Z1848 100),(R Z7641 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2809 126),Z5016⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5350 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,(R Z6432 u104 104),Z1109,Z1109⟩,Z2161,(R u126 Z3195 126)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5611 u32 32) u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1352,(R Z6791 u116 116),Z1352,Z1352⟩,(R u62 (R u45 Z2351 45) 62),Z3527⟩,⟨⟨(R u71 Z739 71),Z5805,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R Z7278 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2620,Z3839⟩,⟨⟨Z947,Z6124,Z947,Z947⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z7728 u116 116),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R (R Z2875 u117 117) u127 127),Z5110⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5195 u32 32) u96 96),Z35,Z35⟩,⟨Z980,Z6224,Z980,Z980⟩,⟨(R Z1974 u104 104),(R Z7828 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z5434 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z6516 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2219,Z3319⟩,⟨⟨Z599,(R (R (R (R Z5646 u32 32) u63 63) u96 96) u127 127),Z599,Z599⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z7017 u104 104),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R (R Z2448 u109 109) u127 127),Z3649⟩,⟨⟨Z811,Z5906,Z811,Z811⟩,⟨Z1746,Z7437,Z1746,Z1746⟩,Z2667,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5246 u32 32) u63 63) u96 96) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6292,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u71 Z2019 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5512 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1215,Z6628,Z1215,Z1215⟩,Z2245,Z3375⟩,⟨⟨Z657,Z5741,Z657,Z657⟩,⟨(R u62 Z1507 62),(R (R Z7165 u104 104) u116 116),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2504 u104 104),Z3735⟩,⟨⟨Z892,Z6004,Z892,Z892⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z7479 u104 104),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5306 u63 63) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1079,Z6368,Z1079,Z1079⟩,(R u57 (R u45 Z2095 45) 57),Z3071⟩,⟨⟨(R Z490 u76 76),Z5578,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1299 28),(R Z6704 u116 116),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u100 Z2282 100),Z3452⟩,⟨⟨Z705,Z5777,Z705,Z705⟩,⟨(R Z1579 u63 63),Z7242,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2582,Z3805⟩,⟨⟨Z912,Z6068,Z912,Z912⟩,⟨(R (R u100 Z1866 100) u104 104),Z7659,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u126 Z2816 126),Z5045⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5376,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z6448,Z1127,Z1127⟩,Z2166,(R u126 Z3200 126)⟩,⟨⟨(R u12 Z550 12),(R (R (R (R Z5616 u32 32) u63 63) u96 96) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1360,Z6909,Z1360,Z1360⟩,(R u62 Z2360 62),Z3550⟩,⟨⟨(R u71 Z746 71),(R (R Z5815 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z7286 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2632,Z3860⟩,⟨⟨Z958,Z6148,Z958,Z958⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7773,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2885,(R (R Z5120 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5126 u32 32) u63 63) u96 96) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u67 67),Z6176,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1931,(R Z7794 u116 116),Z1931,Z1931⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z332 71),(R (R Z5407 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z6468,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2185,(R u126 Z3205 126)⟩,⟨⟨(R u12 Z555 12),(R (R Z5632 u32 32) u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6928,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u62 Z2368 62),Z3609⟩,⟨⟨Z758,(R (R Z5851 u63 63) u127 127),Z758,Z758⟩,⟨(R u65 Z1703 65),Z7296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2652,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5222 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z987 28),Z6244,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),(R (R Z7846 u104 104) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z365 71),Z5455,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),Z6572,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2226,Z3326⟩,⟨⟨(R Z620 u5 5),Z5711,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1459,Z7061,Z1459,Z1459⟩,(R (R Z2453 u109 109) u127 127),Z3689⟩,⟨⟨(R u65 Z843 65),Z5942,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1753 100),Z7443,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2679,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z5270,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R Z1044 u5 5),Z6316,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2044,(R u57 Z3022 57)⟩,⟨⟨Z459,(R (R Z5519 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1229 u96 96),Z6652,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2254,Z3385⟩,⟨⟨Z680,(R (R Z5751 u63 63) u127 127),Z680,Z680⟩,⟨(R u62 Z1520 62),(R Z7186 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 (R u53 Z2512 53) 57),Z3759⟩,⟨⟨Z901,(R Z6024 u116 116),Z901,Z901⟩,⟨(R u100 Z1796 100),Z7485,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u62 (R u53 Z2781 53) 62),Z5002⟩⟩,⟨⟨⟨Z292,Z5334,Z292,Z292⟩,⟨Z1088,Z6400,Z1088,Z1088⟩,(R u121 Z2123 121),(R Z3120 u92 92)⟩,⟨⟨(R Z519 u3 3),(R (R Z5602 u32 32) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1338 u89 89) u92 92),Z6744,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,(R u45 Z2308 45),Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z5787 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7247,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2607 u116 116),Z3827⟩,⟨⟨Z917,Z6092,Z917,Z917⟩,⟨Z1871,(R Z7713 u104 104),Z1871,Z1871⟩,(R u53 Z2829 53),(R (R Z5060 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5150,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z972 28),Z6192,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1955,(R Z7806 u116 116),Z1955,Z1955⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u7 Z336 7),Z5420,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z6484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2189,(R u126 Z3210 126)⟩,⟨⟨(R u12 Z559 12),(R (R (R (R Z5637 u32 32) u63 63) u96 96) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6942,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R u126 Z2391 126),Z3620⟩,⟨⟨Z799,(R (R Z5861 u63 63) u127 127),Z799,Z799⟩,⟨Z1729,(R Z7302 u104 104),Z1729,Z1729⟩,Z2659,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5237 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,Z6264,Z997,Z997⟩,(R u7 Z1992 7),(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5480 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1195,Z6588,Z1195,Z1195⟩,Z2237,Z3337⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5716 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1475,(R Z7077 u104 104),Z1475,Z1475⟩,Z2463,Z3696⟩,⟨⟨(R u65 Z856 65),Z5968,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,Z7465,Z1757,Z1757⟩,(R u53 Z2723 53),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z5276 u63 63) u127 127),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z6332 u104 104),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2054,(R u121 Z3046 121)⟩,⟨⟨Z483,Z5544,Z483,Z483⟩,⟨(R Z1233 u96 96),(R Z6668 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2269,Z3424⟩,⟨⟨Z692,Z5759,Z692,Z692⟩,⟨(R u126 Z1544 126),Z7198,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨Z905,Z6040,Z905,Z905⟩,⟨Z1808,(R Z7520 u116 116),Z1808,Z1808⟩,(R u62 Z2789 62),Z5010⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5346 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z6420,Z1105,Z1105⟩,Z2157,(R u62 Z3192 62)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R (R Z5607 u32 32) u63 63) u96 96) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u28 Z1346 28),(R Z6762 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R u45 Z2318 45) u61 61),Z3519⟩,⟨⟨(R u7 Z725 7),Z5800,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R Z7270 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2612 u116 116),Z3833⟩,⟨⟨(R Z942 u3 3),Z6112,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z7723 u104 104),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,Z2858,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5191 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z6212,Z976,Z976⟩,⟨(R Z1971 u104 104),(R Z7817 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5430 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z6504,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2207,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R (R (R (R Z5642 u32 32) u63 63) u96 96) u127 127),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z6990 u116 116),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R u45 Z2402 45),Z3644⟩,⟨⟨(R Z808 u96 96),(R (R Z5872 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1740 100),Z7306,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2663 u116 116),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5242 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1017 u92 92),Z6280,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u7 Z1997 7),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z5507 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z6604,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2241,Z3353⟩,⟨⟨Z652,Z5736,Z652,Z652⟩,⟨(R Z1498 u89 89),(R Z7156 u116 116),(R Z1498 u89 89),(R Z1498 u89 89)⟩,Z2487,Z3712⟩,⟨⟨Z879,Z5984,Z879,Z879⟩,⟨(R (R Z1787 u3 3) u36 36),Z7473,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5300,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1076,Z6352,Z1076,Z1076⟩,(R u57 Z2086 57),(R u121 Z3059 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z5571 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1248 57),(R Z6688 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2274,Z3430⟩,⟨⟨Z702,Z5771,Z702,Z702⟩,⟨(R Z1574 u32 32),(R Z7236 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2560,Z3789⟩,⟨⟨Z909,Z6052,Z909,Z909⟩,⟨(R u100 Z1853 100),Z7642,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2812 126),Z5019⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R (R (R Z5351 u32 32) u63 63) u96 96) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z6436,Z1114,Z1114⟩,Z2162,(R u126 Z3197 126)⟩,⟨⟨(R u12 Z547 12),(R (R Z5612 u32 32) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1353,Z6853,Z1353,Z1353⟩,(R u62 (R u45 Z2354 45) 62),Z3531⟩,⟨⟨(R u71 Z740 71),(R (R Z5806 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R Z7281 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2623,Z3840⟩,⟨⟨Z948,Z6128,Z948,Z948⟩,⟨(R (R Z1919 u69 69) u109 109),Z7729,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z2877 u117 117) u127 127),Z5112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5207 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z981 28),(R Z6228 u116 116),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1975,(R Z7832 u116 116),Z1975,Z1975⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5437 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z6520,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2220,Z3321⟩,⟨⟨(R u45 Z606 45),(R (R Z5650 u32 32) u96 96),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z7020 u116 116),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R Z2449 u109 109),Z3651⟩,⟨⟨(R u1 Z814 1),Z5910,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z7438,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2668,Z4934⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6296,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u71 Z2021 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z436 u89 89),(R (R Z5514 u32 32) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1220,Z6632,Z1220,Z1220⟩,(R u12 Z2246 12),Z3378⟩,⟨⟨Z663,Z5744,Z663,Z663⟩,⟨(R u62 Z1509 62),(R Z7168 u116 116),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2505 u104 104),Z3737⟩,⟨⟨Z894,Z6008,Z894,Z894⟩,⟨(R Z1791 u3 3),(R Z7480 u104 104),(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2772,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z5311 u63 63) u127 127),Z288,Z288⟩,⟨Z1080,Z6376,Z1080,Z1080⟩,(R u57 (R u45 Z2102 45) 57),(R u28 Z3091 28)⟩,⟨⟨Z491,(R (R Z5580 u63 63) u127 127),Z491,Z491⟩,⟨(R u28 Z1302 28),Z6708,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u100 Z2285 100),Z3454⟩,⟨⟨(R u7 Z707 7),(R (R Z5778 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R Z7243 u104 104),Z1590,Z1590⟩,Z2585,Z3806⟩,⟨⟨Z913,Z6072,Z913,Z913⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7665 u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u126 Z2818 126),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5377,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z6452,Z1128,Z1128⟩,Z2171,(R u126 Z3201 126)⟩,⟨⟨(R u12 Z551 12),(R (R Z5619 u32 32) u96 96),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1384,Z6911,Z1384,Z1384⟩,(R u62 Z2362 62),Z3551⟩,⟨⟨(R u71 Z748 71),(R (R Z5816 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z7289,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2634,Z3861⟩,⟨⟨Z961,(R Z6152 u104 104),Z961,Z961⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7779,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2888,(R (R Z5121 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29935 ok29935)
