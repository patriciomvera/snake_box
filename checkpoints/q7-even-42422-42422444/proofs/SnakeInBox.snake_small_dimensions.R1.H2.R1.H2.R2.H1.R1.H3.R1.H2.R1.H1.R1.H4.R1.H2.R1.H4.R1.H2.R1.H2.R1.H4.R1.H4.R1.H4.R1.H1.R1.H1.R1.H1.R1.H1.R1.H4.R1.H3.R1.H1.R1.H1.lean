import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s19607 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 6494001601647080685604) (lf 548869) (lf 548869)) (lf 6912663591) (lf 5436448841) (lf 3244363)) (node (node (lf 5435957261) (lf 1044957171689521246) (lf 5435957261) (lf 5435957261)) (lf 16040468655) (lf 6241755165) (lf 1409068)) (node (lf 1253401) (lf 4228341791) (lf 9076870068535266394278) (lf 112162668904506)) (node (lf 720662262378037388) (lf 119311039013001) (lf 1859763) (lf 972891877848776712))) (node (node (node (lf 4630814725) (lf 101166210383910) (lf 4630814725) (lf 4630814725)) (lf 3288637449) (lf 14698569923) (lf 85772107743256)) (node (node (lf 14027202705) (lf 1044957173837004894) (lf 14027202705) (lf 14027202705)) (lf 1466419) (lf 6174670880) (lf 112162400469046)) (node (lf 119309428007063) (lf 1597507) (lf 15638241481) (lf 8486529206778466173004)) (node (lf 10805829787) (lf 129206509478091) (lf 3211529) (lf 972891878654083092))) (node (node (node (lf 109961364447364) (lf 855785096081817648) (lf 109961364447364) (lf 109961364447364)) (lf 837765199746654370) (lf 6308905030) (lf 7822338305145354944536)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 57731139264581) (lf 128656283091016)) (node (lf 7969822190145161560200) (lf 97926681079912863791333380) (lf 7315693645) (lf 128658296356966)) (node (lf 88521223381137) (lf 51132727140421) (lf 3227925) (lf 7453277321781414592534))) (node (node (node (lf 918820095555379332) (lf 114361557975108) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768634470540) (lf 122610245066907) (lf 8412634117704157593628)) (node (lf 954846693886673028) (lf 12416630936) (lf 61029808136231) (lf 128658162139236)) (node (lf 120409073868947) (lf 57729796874311) (lf 16040927441) (lf 972868788104249352)) (node (lf 12013854883) (lf 7449731147) (lf 3326251) (lf 118759605092378)))) (node (node (node (node (lf 1597573) (lf 828759099465662500) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 14027432137) (lf 3211601)) (node (node (lf 3288604689) (lf 118760543928388) (lf 3288604689) (lf 3288604689)) (lf 12819226791) (lf 6376087583) (lf 109962706092076)) (node (lf 18143619751945) (lf 105015911309487) (lf 9076870067985174806694) (lf 125356808634426)) (node (lf 87971467526284) (lf 972891882211819656) (lf 16577773750) (lf 855785093665898508))) (node (node (node (lf 10000375941) (lf 118759605190694) (lf 10000375941) (lf 10000375941)) (lf 1400875) (lf 51132995625029) (lf 8633778871607937433624)) (node (lf 1812111379) (lf 12282388643) (lf 7181492323) (lf 126456051843126)) (node (lf 101715094446217) (lf 5033746499) (lf 4501501009324950700074) (lf 128656551526476)) (node (lf 10671579287) (lf 129207314800843) (lf 3195149) (lf 828750302432985110))) (node (node (node (lf 9887797112474236461060) (lf 972886382974910512) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053944579064422562) (lf 119311307448473) (lf 8486529178191163850776)) (node (lf 10182728842672787832836) (lf 105015642841255) (lf 57731139018789) (lf 125358016593996)) (node (lf 10404368998033204142098) (lf 12027736546106405347394) (lf 61030076833839) (lf 828743704423596040)) (node (lf 88521290514576) (lf 13960323274) (lf 3293463) (lf 1044936278686892054))) (node (node (node (lf 1216014783430770704) (lf 936857586492899398) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 3288719399) (lf 122060489244826) (lf 125354795368476)) (node (lf 2080579607) (lf 549473243359494186) (lf 131407277777095) (lf 1917034)) (node (lf 981886983818403986) (lf 44535120437257) (lf 1908945) (lf 972874285662470152)) (node (lf 8338730055520019054755) (lf 14027448523) (lf 3350935) (lf 828759099197227040)))) (node (node (node (node (lf 106663500726404) (lf 118759605174308) (lf 106663500726404) (lf 106663500726404)) (lf 126456052375714) (lf 941365585509941392) (lf 3318163)) (node (node (lf 10805715085) (lf 972891882009526342) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 122610177917086) (lf 116559775957036)) (node (lf 84122774184073) (lf 105015844126878) (lf 7047274569) (lf 8486529204579442917448)) (node (lf 4228128799) (lf 1044953874766045320) (lf 1007725) (lf 1044953870201847820))) (node (node (node (lf 1122313) (lf 1044953871946678310) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 119311307530389) (lf 109961363914776)) (node (lf 10403094675) (lf 1499191) (lf 15369789635) (lf 119859250413626)) (node (lf 119307817394313) (lf 14161633475) (lf 129207851638955) (lf 126458065109076)) (node (lf 14966579351) (lf 1053962173398221003) (lf 3326221) (lf 8781370837496880168982))) (node (node (node (lf 95118293082253) (lf 104465953226814) (lf 95118293082253) (lf 95118293082253)) (lf 24741897609229) (lf 14564262040) (lf 109961632350236)) (node (lf 117108525670547) (lf 135801968320663) (lf 15571132642) (lf 125358553464916)) (node (lf 102815008792731) (lf 1035941177416278210) (lf 16040943847) (lf 6125057697579801018376)) (node (lf 2617548835) (lf 13960323212) (lf 3244315) (lf 972886381230080022))) (node (node (node (lf 1433759) (lf 1071965575314260038) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 761947) (lf 102266124582956)) (node (lf 100615582834835) (lf 102816351084699) (lf 131407143526599) (lf 112162400469046)) (node (lf 18143888236557) (lf 468414498119122952) (lf 130857454665904) (lf 891813890416492552)) (node (lf 125905692565667) (lf 13893198023) (lf 3342661) (lf 1071957877122252832)))) (node (node (node (node (lf 1409392645) (lf 828759099599880230) (lf 1409392645) (lf 1409392645)) (lf 7046750245) (lf 745555) (lf 3252619)) (node (node (lf 11879456905) (lf 1071975471858434118) (lf 11879456905) (lf 11879456905)) (lf 3288702993) (lf 6376005665) (lf 125355869110316)) (node (lf 101715631349911) (lf 507952) (lf 860233) (lf 8412670172889455689804)) (node (lf 6375596059) (lf 12175328513094859710530) (lf 3195139) (lf 972865490374623252))) (node (node (node (lf 110511187435657) (lf 118758664863786) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 14295908500) (lf 7527091320773662916632)) (node (lf 12013723795) (lf 34088551858214) (lf 15504007331) (lf 1523770)) (node (lf 7969714099905612644488) (lf 55530505183301) (lf 129207784521898) (lf 128657491050586)) (node (lf 270367) (lf 44535388921925) (lf 3260687) (lf 7305676347593705472022))) (node (node (node (lf 112710479093893) (lf 999903583229689918) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292621) (lf 4501428942933745877066) (lf 126454307012636)) (node (lf 117108525670533) (lf 9076626847213796245654) (lf 1892455) (lf 125358956118106)) (node (lf 120409073885339) (lf 1646665) (lf 16040911023) (lf 8560027915313891016712)) (node (lf 11476967587) (lf 6376005711) (lf 3326245) (lf 972865490777276442))) (node (node (node (lf 1187857) (lf 1044949475108126800) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 761933) (lf 119858310889516)) (node (lf 86871620378770) (lf 102816283967642) (lf 135805726941351) (lf 126456051843126)) (node (lf 414348759850500108) (lf 128107668906183) (lf 2023651) (lf 1044936277747367944)) (node (lf 1026915284114751620) (lf 16040714439) (lf 3293511) (lf 999917875270238240))))) (node (node (node (node (node (lf 1161964990027153412) (lf 828753601907441700) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 10847144912193109418018) (lf 12396576851988690042896) (lf 3293515)) (node (node (lf 2214731785) (lf 909831583300091966) (lf 2214731785) (lf 2214731785)) (lf 11745452199) (lf 1826911) (lf 8412535047308448284716)) (node (lf 18143619768341) (lf 4228309039) (lf 8781695141208057757862) (lf 116560715481146)) (node (lf 87971467575444) (lf 128107132035209) (lf 1728691) (lf 999917873659625480))) (node (node (node (lf 9463472261) (lf 891813892429758502) (lf 9463472261) (lf 9463472261)) (lf 7046832165) (lf 14698569875) (lf 7526974227183351070744)) (node (node (lf 7674638256168252833928) (lf 1071978771601277022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 1859683) (lf 116560447045686)) (node (lf 88520954912905) (lf 4765294659) (lf 128108541542600) (lf 8634103159368411021388)) (node (lf 10805829783) (lf 120410282221763) (lf 3227913) (lf 999917874464931860))) (node (node (node (lf 109961364504713) (lf 118759605272624) (lf 109961364504713) (lf 109961364504713)) (lf 1053937981860438178) (lf 6308904982) (lf 8486421091800106762264)) (node (lf 1220629) (lf 105015777091735) (lf 59930162520133) (lf 1638472)) (node (lf 1269787) (lf 97926681115943860034904068) (lf 7315693613) (lf 101165137092630)) (node (lf 725166411895472272) (lf 59928820162629) (lf 3162391) (lf 8781442895090918227990))) (node (node (node (lf 918828891648401540) (lf 14497022020) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119165653132) (lf 122610245001371) (lf 112160655638556)) (node (lf 954848892909928580) (lf 1515672) (lf 468430992672604198) (lf 1867876)) (node (lf 837756402579759250) (lf 44535120453641) (lf 1958097) (lf 8560036922513145774088)) (node (lf 15235080355) (lf 6375989319) (lf 3211583) (lf 999900282681540634)))) (node (node (node (node (lf 1335443) (lf 972874287541518372) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 114912724066449) (lf 3244369)) (node (node (lf 5436088337) (lf 118761215098948) (lf 5436088337) (lf 5436088337)) (lf 16040452263) (lf 778271) (lf 8412634126500250615852)) (node (lf 17593863946260) (lf 105015911309471) (lf 1908841) (lf 126456320278586)) (node (lf 1302559) (lf 1044949476249747592) (lf 1007723) (lf 118759604977676))) (node (node (node (lf 11074117765) (lf 999900283486847014) (lf 11074117765) (lf 11074117765)) (lf 58827831877675) (lf 46734814781461) (lf 85772107743256)) (node (lf 1812127763) (lf 12282388627) (lf 6913024035) (lf 1490998)) (node (lf 119307280490633) (lf 13624729795) (lf 4501492001575335968810) (lf 119860995244116)) (node (lf 12819095707) (lf 129207314768067) (lf 3244301) (lf 7305631311597431685142))) (node (node (node (lf 9887797121270329483268) (lf 999917876343980080) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 14564360392) (lf 94568469331996)) (node (lf 83418980732527781374738436) (lf 105015642841239) (lf 486445941139456068) (lf 126457528238156)) (node (lf 10404369013426501156891) (lf 127007083520195) (lf 13503516619794991923246) (lf 828744803935240200)) (node (lf 88521290481808) (lf 114362968260748) (lf 3326231) (lf 1071957876451164182))) (node (node (node (lf 1302673) (lf 118760544862278) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 122060489179290) (lf 126454307012636)) (node (lf 3691192343) (lf 549473243359494170) (lf 131407277777063) (lf 8043618185729653817398)) (node (lf 981886983952621714) (lf 57729259970569) (lf 1908913) (lf 8560081958509419560968)) (node (lf 1351717) (lf 14027448519) (lf 3178821) (lf 118759605141536)))) (node (node (node (node (lf 872488965) (lf 1044936279626416164) (lf 872488965) (lf 872488965)) (lf 126456052433063) (lf 1728595) (lf 3285391)) (node (node (lf 11879456909) (lf 8191291226307494019142) (lf 11879456909) (lf 11879456909)) (lf 3288719405) (lf 14967062686) (lf 8412697176895033917484)) (node (lf 101715094462613) (lf 105015575691422) (lf 860263) (lf 125357748158536)) (node (lf 6375612447) (lf 1663051) (lf 893021) (lf 8560289126291302236172))) (node (node (node (lf 9740205143287027277828) (lf 855785095679164458) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 129204361732267) (lf 14497259730) (lf 112160387203096)) (node (lf 12013707411) (lf 34638307680295) (lf 15369789603) (lf 125356808634426)) (node (lf 119309428072601) (lf 15235375299) (lf 130857656139978) (lf 128657088397396)) (node (lf 14966841503) (lf 1053962173263995074) (lf 3162383) (lf 828752501456273430))) (node (node (node (lf 112710479126669) (lf 909831590682116158) (lf 112710479126669) (lf 112710479126669)) (lf 26941055082509) (lf 119311240331416) (lf 112160655638556)) (node (lf 86321931657349) (lf 7010591510958326464662) (lf 127558718603428) (lf 126458065109076)) (node (lf 120407194837147) (lf 126457260597442) (lf 16040943823) (lf 6493992579054663139336)) (node (lf 2885984291) (lf 1695823) (lf 3277083) (lf 8560199059796312801302))) (node (node (node (lf 1695903) (lf 118760813297738) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 6241869909) (lf 109962706092076)) (node (lf 100615985504407) (lf 104466155454634) (lf 131407143526567) (lf 119858981978166)) (node (lf 15944730714125) (lf 119311039013063) (lf 1007715) (lf 936849886690279432)) (node (lf 125905692565637) (lf 14966972619) (lf 3162439) (lf 118757993775136)))) (node (node (node (node (lf 2483134469) (lf 972874287675736102) (lf 2483134469) (lf 2483134469)) (lf 3288653833) (lf 14698586323) (lf 3187075)) (node (node (lf 14026940553) (lf 999917878088810570) (lf 14026940553) (lf 14026940553)) (lf 11879702701) (lf 6308986960) (lf 126455380754476)) (node (lf 119307817394327) (lf 507936) (lf 15638257893) (lf 8486457149184428113996)) (node (lf 4228112407) (lf 12175328519692063694914) (lf 3318163) (lf 828753600833699860))) (node (node (node (lf 83572548509828) (lf 972886382572257322) (lf 83572548509828) (lf 83572548509828)) (lf 129204361715875) (lf 14497259668) (lf 100065759117336)) (node (lf 14161207443) (lf 34088551858198) (lf 15772442819) (lf 112163608428616)) (node (lf 7969822190145161576596) (lf 55531042054213) (lf 7315742821) (lf 8634112179761805312100)) (node (lf 270365) (lf 44535388921869) (lf 3293455) (lf 7453250300183650320406))) (node (node (node (lf 112711552835717) (lf 1044939579503476798) (lf 112711552835717) (lf 112711552835717)) (lf 95119232770189) (lf 4501428942933745877018) (lf 128653330300956)) (node (lf 702645114753925252) (lf 9076653869361651826838) (lf 61029942616135) (lf 126458467762266)) (node (lf 102815008776339) (lf 44535120453701) (lf 131407411994831) (lf 6494001586253917896712)) (node (lf 12013838499) (lf 7449747535) (lf 3309863) (lf 828753601236353050))) (node (node (node (lf 1140957193) (lf 122060287705182) (lf 1140957193) (lf 1140957193)) (lf 11879702699) (lf 761885) (lf 125355869110316)) (node (lf 100065759912082) (lf 1564735) (lf 131407143297191) (lf 128655075131446)) (node (lf 88521223397517) (lf 119310502125705) (lf 2023635) (lf 1071957875511640072)) (node (lf 125355399856260) (lf 16040845519) (lf 3342663) (lf 1044953871544025120))))) (node (node (node (node (node (lf 1204357) (lf 972868789983297572) (lf 1204357) (lf 1204357)) (lf 100617059360931) (lf 14027448525) (lf 3342667)) (node (node (lf 3288473609) (lf 999917877283504190) (lf 3288473609) (lf 3288473609)) (lf 12819226795) (lf 778331) (lf 100067101294636)) (node (lf 13745439023113) (lf 34638576148527) (lf 9076843046387410583718) (lf 8634058113476532584506)) (node (lf 87971467575436) (lf 128107668906121) (lf 135255098540210) (lf 1044953869933412360))) (node (node (node (lf 10000343173) (lf 909828290939273254) (lf 10000343173) (lf 10000343173)) (lf 7046733833) (lf 981901281160872082) (lf 8043483061248158040088)) (node (node (lf 1204243) (lf 1071984269159415912) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 6913040483) (lf 119858981978166)) (node (lf 101715631349909) (lf 5033730115) (lf 1925227) (lf 125358016593996)) (node (lf 12819112095) (lf 129206375243971) (lf 3326217) (lf 8560289130689348747284))) (node (node (node (lf 1155085) (lf 1044936280431722544) (lf 1155085) (lf 1155085)) (lf 1053944579064430763) (lf 5503500310) (lf 112160387203096)) (node (lf 46731190509587) (lf 135802505339063) (lf 59930430971973) (lf 116561923440716)) (node (lf 50031738724379) (lf 1630279) (lf 7315497005) (lf 101166210834470)) (node (lf 725166411895472272) (lf 44535388872717) (lf 3211543) (lf 118759605059606))) (node (node (node (lf 253969) (lf 122058139484228) (lf 253969) (lf 253969)) (lf 96768634421388) (lf 120410684874907) (lf 8043735265026314502172)) (node (lf 954848893111279748) (lf 1531963) (lf 128108608643271) (lf 128658296356966)) (node (lf 981871590655615122) (lf 57729259986953) (lf 1958065) (lf 7674611221371986198536)) (node (lf 12013887651) (lf 7449731143) (lf 3277119) (lf 828752502127362080)))) (node (node (node (node (lf 1597587) (lf 8560081973902582349860) (lf 1597587) (lf 1597587)) (lf 100067236438178) (lf 14027432081) (lf 3293521)) (node (node (lf 5436219409) (lf 122060286967876) (lf 5436219409) (lf 5436219409)) (lf 16040583343) (lf 6376087631) (lf 8633995055385167888428)) (node (lf 17593863946248) (lf 105015844192430) (lf 7047274597) (lf 112163608428616)) (node (lf 2214846491) (lf 1044953874296258696) (lf 1007707) (lf 999900281742016524))) (node (node (node (lf 11074183301) (lf 1044936279760633894) (lf 11074183301) (lf 11074183301)) (lf 10994520702001000833058) (lf 50583239802948) (lf 94568200896536)) (node (lf 5570224147) (lf 12550824099) (lf 15504023779) (lf 112162668904506)) (node (lf 119309428007061) (lf 14161600707) (lf 131407411962059) (lf 8634103163766457532500)) (node (lf 14966579355) (lf 981897982156300482) (lf 3260685) (lf 7453205264187376533526))) (node (node (node (lf 9887797121271134814221) (lf 1044953872617766960) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26941055131685) (lf 119311240331416) (lf 94568469331996)) (node (lf 86321931657363) (lf 100617327796375) (lf 486445941139456036) (lf 1671244)) (node (lf 10404369013426501148690) (lf 127007486189767) (lf 1648378493627121710) (lf 7674539163777948139528)) (node (lf 88521156264080) (lf 114362968260748) (lf 3162395) (lf 8191210135125922136086))) (node (node (node (lf 1433745) (lf 999907981276201030) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 120410617757850) (lf 128653330300956)) (node (lf 10256632915856673923090) (lf 549471593488007194) (lf 135805324288199) (lf 8043699250522946633782)) (node (lf 1286173) (lf 57729796874249) (lf 15638077617) (lf 855785093397463048)) (node (lf 6778363941) (lf 14966989007) (lf 3195205) (lf 999900283084193824)))) (node (node (node (node (lf 1409359877) (lf 1044953871812460580) (lf 1409359877) (lf 1409359877)) (lf 3288653861) (lf 696403) (lf 3309935)) (node (node (lf 14026940557) (lf 999917877820375110) (lf 14026940557) (lf 14026940557)) (lf 401453) (lf 122610177917086) (lf 119858310889516)) (node (lf 119307280507029) (lf 860289795624386718) (lf 7047258185) (lf 126457259802696)) (node (lf 2080595991) (lf 58829979623499) (lf 8188166236) (lf 828744804740546580))) (node (node (node (lf 110510650499205) (lf 118759605223466) (lf 110510650499205) (lf 110510650499205)) (lf 102815948431523) (lf 118761551708308) (lf 126454038577176)) (node (lf 14161191059) (lf 30239992635415) (lf 15772475619) (lf 126456320278586)) (node (lf 119309428007049) (lf 1017928978064261315) (lf 130857656139946) (lf 125358956118106)) (node (lf 8191210140627843104918) (lf 1053962173398212802) (lf 3211535) (lf 828753600967917590))) (node (node (node (lf 112711552868493) (lf 936853188446388286) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416781) (lf 1794139) (lf 119857237147676)) (node (lf 117108525703317) (lf 9076653869361651925158) (lf 15369781412) (lf 128657088397396)) (node (lf 102814874558611) (lf 126457663258823) (lf 16040943791) (lf 828752500516749320)) (node (lf 2886000675) (lf 5436465227) (lf 3293467) (lf 1071975468637208598))) (node (node (node (lf 1695919) (lf 999910180299456586) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 6241869901) (lf 112161729380396)) (node (lf 100615985488019) (lf 104466155454618) (lf 127008828350631) (lf 8634103147273783115830)) (node (lf 18143888187405) (lf 128107132035271) (lf 811091) (lf 118759604944904)) (node (lf 94569074278532) (lf 16040714443) (lf 3211591) (lf 1044923081460056096)))) (node (node (node (node (lf 4630618117) (lf 8560081975002093977638) (lf 4630618117) (lf 4630618117)) (lf 7046832167) (lf 14295916739) (lf 3219847)) (node (node (lf 11879587985) (lf 999917878491463760) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 6308986912) (lf 128654404042796)) (node (lf 101715094462601) (lf 4161142816) (lf 128108608659657) (lf 116561923440716)) (node (lf 6375596055) (lf 113813212455107) (lf 3350935) (lf 118759605043220))) (node (node (node (lf 900803498022609028) (lf 972891880130478122) (lf 900803498022609028) (lf 900803498022609028)) (lf 129205167055019) (lf 5570617367) (lf 102264782405656)) (node (lf 12013756563) (lf 105015777091763) (lf 15772442787) (lf 116561655005256)) (node (lf 7969822186296669536392) (lf 55531042086981) (lf 7315742797) (lf 126459138850916)) (node (lf 270361) (lf 59928551710789) (lf 3326223) (lf 8560054944608236683286))) (node (node (node (lf 112711552966797) (lf 1071961177267748926) (lf 112711552966797) (lf 112711552966797)) (lf 97318390243469) (lf 4501419935184131276826) (lf 1277980)) (node (lf 7822122132367603810436) (lf 9076653868811560468630) (lf 61029942616103) (lf 128657491050586)) (node (lf 120407194820755) (lf 57729259987013) (lf 1076488969238724782) (lf 828753600028393480)) (node (lf 15235063971) (lf 5302214727) (lf 3260715) (lf 972874286870429722))) (node (node (node (lf 2214731789) (lf 127557845844072) (lf 2214731789) (lf 2214731789)) (lf 11879702695) (lf 6241820749) (lf 126455380754476)) (node (lf 100066162573463) (lf 4228341815) (lf 135805189808295) (lf 109963645616186)) (node (lf 86322065875085) (lf 128106595147913) (lf 2023603) (lf 118756383162376)) (node (lf 1026915284114751620) (lf 8781650092566125297862) (lf 3162443) (lf 1071975469308297248))))) (node (node (node (node (node (lf 1335429) (lf 8560036937906308562980) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 14027448521) (lf 3178833)) (node (node (lf 5435957257) (lf 1071975471321563198) (lf 5435957257) (lf 5435957257)) (lf 16040452267) (lf 6376087631) (lf 102266124582956)) (node (lf 18143619768329) (lf 11732412989545260630046) (lf 9076870068535266164902) (lf 119859250413626)) (node (lf 86321998758028) (lf 1044953874766045382) (lf 16577781943) (lf 828753600296828940))) (node (node (node (lf 11074084997) (lf 936849888703545382) (lf 11074084997) (lf 11074084997)) (lf 7046832137) (lf 1744981) (lf 8412417942723020161048)) (node (lf 1543675923) (lf 12550856883) (lf 7181475939) (lf 125356540198966)) (node (lf 119307817394325) (lf 5570601027) (lf 61030076604459) (lf 126457528238156)) (node (lf 14966595743) (lf 129207314784459) (lf 3178765) (lf 6272613643467817746454))) (node (node (node (lf 9887652997286160605188) (lf 118759067516976) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1053944578930204834) (lf 6308806678) (lf 119856968712216)) (node (lf 46731190542357) (lf 135802102669479) (lf 59930430971941) (lf 119860458373196)) (node (lf 10404224882845128286226) (lf 6912811079) (lf 61030076833871) (lf 14497022075)) (node (lf 88521290514584) (lf 114912724082829) (lf 3277079) (lf 999900282413105174))) (node (node (node (lf 385041) (lf 127555697705028) (lf 385041) (lf 385041)) (lf 1433647) (lf 122060489244874) (lf 116558702215196)) (node (lf 1237015) (lf 34638576050203) (lf 128108608643239) (lf 1884262)) (node (lf 981886983952629915) (lf 57729796874309) (lf 16040730801) (lf 828759097586614280)) (node (lf 15235113123) (lf 7449862223) (lf 3309887) (lf 828753601639006240)))) (node (node (node (node (lf 1597603) (lf 855785095276511268) (lf 1597603) (lf 1597603)) (lf 126455515504802) (lf 14027399313) (lf 3342673)) (node (node (lf 9731940489) (lf 127557845188676) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 14967062734) (lf 112161729380396)) (node (lf 88520954929301) (lf 105015844192414) (lf 7047274597) (lf 119860189937736)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 1007675) (lf 1044936278015803404))) (node (node (node (lf 738671712145571973) (lf 1071957877524906022) (lf 738671712145571973) (lf 738671712145571973)) (lf 10994736874783114616866) (lf 50583239802900) (lf 102264782405656)) (node (lf 10134659219) (lf 12550824083) (lf 15772459235) (lf 116560715481146)) (node (lf 101715631349897) (lf 15235342531) (lf 131407411765419) (lf 125358553464916)) (node (lf 12819095703) (lf 1053955576194228418) (lf 3293453) (lf 8560009908611962896406))) (node (node (node (lf 112709673787525) (lf 1071975470382039088) (lf 112709673787525) (lf 112709673787525)) (lf 26941055131661) (lf 14564360344) (lf 100066027552796)) (node (lf 117108257235091) (lf 105015642742935) (lf 128108474425509) (lf 119860995244116)) (node (lf 87421711769747) (lf 113263121064130) (lf 1648378493358686254) (lf 828750301493461000)) (node (lf 1335331) (lf 13758972044) (lf 3195163) (lf 909809593067536406))) (node (node (node (lf 1695889) (lf 1044943977549987910) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 999919527894007962) (lf 100067101294636)) (node (lf 87421443301523) (lf 105015911211163) (lf 128108608413863) (lf 8486421108292781178934)) (node (lf 18143888236565) (lf 468418346611163204) (lf 1712305) (lf 101164197117960)) (node (lf 10773348923200854310916) (lf 16040730831) (lf 3227973) (lf 1044936279357980704)))) (node (node (node (node (lf 4630585349) (lf 828755801064947750) (lf 4630585349) (lf 4630585349)) (lf 2617548809) (lf 6107603027) (lf 3342703)) (node (node (lf 10805715081) (lf 1044953874094161990) (lf 10805715081) (lf 10805715081)) (lf 3288702993) (lf 14966964382) (lf 8634103141776224976940)) (node (lf 88520954929289) (lf 4228259873) (lf 860261) (lf 128656283091016)) (node (lf 4228112411) (lf 12175256455500821782594) (lf 3187075) (lf 828750302298767380))) (node (node (node (lf 110511187370117) (lf 1044936280029069354) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 118761551708308) (lf 1245208)) (node (lf 10403111059) (lf 34638307581975) (lf 15504007363) (lf 128655343566906)) (node (lf 6789122479188201341064) (lf 46734412161093) (lf 130857655943338) (lf 126458467762266)) (node (lf 1318945) (lf 1679437) (lf 3244303) (lf 6494019608349008805910))) (node (node (node (lf 95118293049477) (lf 118760007991358) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 52232909840411) (lf 125354795368476)) (node (lf 117108257235077) (lf 9076653869361651925142) (lf 15571132580) (lf 1736788)) (node (lf 120407060603027) (lf 126457663250626) (lf 16040911055) (lf 972867688592605192)) (node (lf 11208532131) (lf 5436465223) (lf 3326235) (lf 8560289131788860375062))) (node (node (node (lf 113261375897744) (lf 118761215950928) (lf 113261375897744) (lf 113261375897744)) (lf 7449468967) (lf 761941) (lf 116559775957036)) (node (lf 819742003801809042) (lf 104466155389082) (lf 135805726941383) (lf 125356540198966)) (node (lf 414348759850500116) (lf 114912455614601) (lf 67076786634802) (lf 999900281473581064)) (node (lf 125355869642914) (lf 14966972615) (lf 3227975) (lf 972886381901168672)))) (node (node (node (node (lf 4630683653) (lf 855785095410728998) (lf 4630683653) (lf 4630683653)) (lf 7046750217) (lf 14295916691) (lf 6346382606463792283672)) (node (node (lf 14027071633) (lf 1044953874765250640) (lf 14027071633) (lf 14027071633)) (lf 97318457409680) (lf 6308888608) (lf 102266795671606)) (node (lf 119307280507017) (lf 393248) (lf 15638257865) (lf 119860458373196)) (node (lf 6375858207) (lf 120410416455883) (lf 3178761) (lf 1044936278552674324))) (node (node (node (lf 109960827576452) (lf 1044953872215113770) (lf 109960827576452) (lf 109960827576452)) (lf 129205167022243) (lf 6375923735) (lf 109961363914776)) (node (lf 14161240211) (lf 101717107957927) (lf 1876069) (lf 126457259802696)) (node (lf 7969822190145161576584) (lf 97926090784102505085681668) (lf 7315742765) (lf 128658162139236)) (node (lf 88521357631641) (lf 42336231399437) (lf 3195157) (lf 828759098526138390))) (node (node (node (lf 774704907479523460) (lf 108863999754308) (lf 774704907479523460) (lf 774704907479523460)) (lf 96768634470564) (lf 122610245066955) (lf 7822338307344378200092)) (node (lf 954848893111279762) (lf 1515702) (lf 57731273252903) (lf 1785946)) (node (lf 120409073901723) (lf 40136939708425) (lf 1958121) (lf 7674593206973476683784)) (node (lf 11476983971) (lf 6375989323) (lf 3309867) (lf 855785094605422618))) (node (node (node (lf 3288473613) (lf 130856380727406) (lf 3288473613) (lf 3288473613)) (lf 12819243183) (lf 6241820701) (lf 128654404042796)) (node (lf 100066162565266) (lf 4228341807) (lf 9076870068535266394310) (lf 8486421110491804434490)) (node (lf 88521223348365) (lf 128107668971721) (lf 1859795) (lf 972886380290555912)) (node (lf 125355869642884) (lf 1712209) (lf 3195211) (lf 8560289137286418513952))))))
set_option maxRecDepth 524288 in
private def p19607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1220a3c1950156051a49dc93b080527fe142807693fb14d446649fb800616824fcc097026200f24fbc4b70b0e16124fac3e509b60d224f9c07500de083c003803e81ff06a405b80fe93cb0fc44f249f18126018a4f7c4a5099927b620a842e81cb02c40b140df81ca001406f49eb93b210ca4f4c2850625279e20d843293cb0cac1a849e3812a018a4f0c471093915d626585750859277e25789dd8a4213424edc41b087127662bf84d093af05644eac3a708d9274e11c82f893a3120c23449cf895e14ca4e6c3a708cd272e0ac8468939314fc29549c7850a0c424e2c1bd0941270e0ab80109383036421c49bf896612c400849bd885e030c0c483d1036e0ffc25049bb8836119a4a0c29b12811176239845c937308e429a49b784720bca4dac1d9048526ce0dd81789363129c295445d882e117218ac28505de0c524d7c09100ed26b600281f4860f0b9c18349ab803201f44d586130b86169a4d5c175008d26a625a8532934f01fc1df801d1229165e00b835f0692165c01949a5804601824d1c1a9016e058a230c4611155268613f829e933f020400e83c5009526760138385007d266e0bf81c693330e040214997835e03e247ec4bd11f9265622a849093270fb424b4991801a02cc05a8357131f13c427b8584931b257c0c0432f865e0cb42c248e384fe238a4c5c37b007926261ec8610930f06bc03b498580260da41e28033125724ac0244983836203da4c0c3c5080525fe002803a92fb12bc268497b85020a7a4bcc2730b6d25de1738197028d230e0d988c28aa7154c03b495d835e2572461c28d118525d61fb835492e717042d548f9802601ec47c4971878a012245fc09b117d25be00781fa92db0fac1a7496b89d20d5a4b4c3eb082115362f6854c92cf0b940a341fd83ba07f24b2c0270075258e191834892c30fac1ab4953835e03f247cc0470b5e08ba464c1990c2118761ed84028c370a341894123812e048c4834619813e104230bc0af01f10b6e08388f885a70b4c2be82da8b6702342d945bf815216fa30ac02d1191184e0c789528a57162c29545298b1614a222cc58d08b111762c6845c88b7163422d42ed8b1e0bb2175c58f05d5170630c85c08c23186c30945fd8c3617f22f4c5e90c2d183e2f4860e8be317a42f845ed8c221852001c61d0005166630e85ec8007166400148f9815623e24abc18d12ad257e0478023007524a62c68928918f0cac46348bb804e22ea4aec28d1225256e080891c92b312c419a4957815205bc0a348fd897600422dcc023011e23f2246c48d0b720c1a2eec1a7092d174e2ee85d28c0b17a43024947804a251a4aac4090791173630d85cc92a7029c08180ec92a3068c03b494f83ae07ea4a6c0f10181252e143855c9293009c01f41cd804e073248ac9090095045e08b80f9000a24524a3c111007516ce1b184028b2f17cc2cf406980d2165c2d94945919a14222dac0690b6a17fe30e85fe928709ec03b4941853a01da49fc09304fa01da2ddc0130095153e03485bb0c2218542a7493d8a3607ea49dc5a30c15184e2d980688b7316e403445e5802e0dac01945b98b72184c2f24939815e24de0d880f88bdf18642f745fb83b209822f3c5e90bf517562f386110ba924264848068926b00ac12d893383b207d2498c5b500d116fe00a808302de00cc2df80c8925f024c14f4125824a0b8a496c07b008e00cc495c5a30b5508b6173822c925311c420c848508b5249e13f8310924b0a5418f45dd8c2617722efc60f0bd216c22d7c5df0c2216ba491c09304ba0a7a485c09304ba242a490c27d0419247e0358906923b02bc07d491b84fa23c248cc5bb00d10c560d58314922f14342664901812224022dfc5bf0c3a168248ac097022e00ea489c3ef00ed24461fd84948b7b023c2de490f80d623d2467c027119d168e30c85a2921b027c0e545c7804a171a2d4c61d0b51242e015805e921316cc30d85a68b7b008c02f459d8bf601a42ce85bc8b6f16dc03445f78c3217da483c025007524161f4807689db01a42dc84ed01d9240e01581f4920305fc47a45c38c36170a47fc34b0a3e13fa47ec101007523de03488f70b3d23ee30985d291f3065407645cf8c3a173a2f9c61b0be5176e035829e8b37170c30d859e83ff166c2ed41f783ee001c0ff48f78c3616ca47ac02900bd23ce14488f183ae0832187c009001e07d2186c30f00e20c32477c1e103c61612303c05307a1165e2cb8607080523b61a3844091d706cc1888075092d23a60ee801091cf06ec18d48e581d60aea471c09d053d238617a82f7055a090a46fc0eb08852376142824091b70a0c12148d9874e0f2246bc415085923560ed81d905f1234e17a82f903b223461428242919f0e1402048b9865622e2466c3f106560ed2465c0af01b5232606d800b03f5171e04b8123007913b630985c689cb1394276858483bb076c0ee8584918f0fc41a748c587e60ed2461c3fb00ed23060d38490839b025c097803a838f073403581c6917f0e0c01f48bd80e2072245dc099007d22e61f883ac8927069c0e1448f892601cc24748b787da125245ac3eb06ee0d3a459c287048922c60ef8240915f160c2bd81a903560b5a456c58d08ea0e5422e48ab817e0592454c41d083e0042174c58f05460bf417448a788e21634242841908b10dbe200834706dd) (ReplayFast.packedGroup 6 0x150434646978d2e1514391468b8a7e14f43454531866629ea070c0e10a622ac40ac866788ee199a298cadd073e03842988afd0ccf11ec3334afd88ee038257dc02b00c12b7656e80e10cbf11dc23d84790cbd2be60dd831e95ef1b3429e8594863b06ec17c82f302860bec4d9831d008a0a441304af58a7a14ec3304af3889620a2578c4010941038607086e895df12b428d84d095db12b428d84d281c303843668aeb8a7a2b5a574c42302c211a2573c3e9075d2b9619583f1075d2b760ac84691562108c1988235075e01bc039801100ae061c0c280d3039503860708ab315b92b8e29d859495c306840d282f695bb2b7454c4adf85e606ac0b24add81c20e7c558815f0286250413080451366197256dc3e90866107420d83b495b322a42194ad78b16165256ac0db08712b4e1da840507a12b460398312959f0bf418d4acd886610e422480da959706ac1884ac980ba26f2563c1bf00ed2b0619983b4957f162c2548576957b079c0ec84d2957706a405b816481c3038454c4ab984b20f4254cc393114e1b7a540c25b0fe928ee0468068941715bc1e849ff89a21fd62b483d08f43282c3ba433b801207ea070c33b073e0e8c3d0853100ba061c0c28469016a03840038abb01a60924370c0710395038600880e1037e1b823d0c3a3073e14c402e82290726055c0a986e10492004413d826503e62b1a370c1d912820992298c05d02b2061423485830a6228ec17a433b867611a4211857f0dd20e8c11483930f42196c00881d909a91b5607384428d83102c1e8465b83e61352318c4090a420e2a298c055157514460d08076867714c419d865b15822af41cf8abf13fe2b144d183d10ac610242b785691502099426885810af212b44a482dd13ca112c16f8a99027a18d428886308677196c55f83d104520e4c204856915021b541c987a10dc21b0428a833a8cb70f441cf840d15710cee32d86e10d8206ec19d87f4958f1ba43d0c7a10dc505de0dd817695870dfc5614ac583be0a0c1244ac386e6140a560c007000a09240388162957f01b403582490016058a55ec0b101c52aee20683d08a630e7c1d1805b00aa14c255cc23102be01da4ffc285136306ac03b46d58da21e8436a47a3846a00423d0c53b136114c612d8ab909ae14c426a47998f321e8424c87a28a63079c2bc858108ca00440b080b702ba14c44ff828305ba0724058852105be00fc09b844b153218da35bc58f0b161ada55ccab70b2a1b8c29d86e8956f162c3744a8183420722301c3e10c0529a62868a80945b144c516430784e20c1a4c8c3f9132116ce1ed85b28097006c025476b8ed629a24b8c08112e1284e13f8a12930b02044c2422d84e208b22dfc1090b7d24b6009892c955307845544a8d87aa2a32544c1ad151129d600c8a74821f068c0874a4f816e293a2f4c47713d916ee03d85ba8047008c2f44461835a1182458c28311612ad60ac846a95670564558c4690b060be2557c3fb050e01da556c159152127be15382d48a1f143c0f6854313dd2aae005800503f52aa615f8210954f075c1084aa58b0e0b64551c5810a092a862c182d8953f06cc24a420383aa080a54ec02d01c52a6e20a844495331e543ba4a978b0e12b427f4a9585f2095c4694a93823e0e0452549a5811e2692548c41b08d103960d680e4951f12e40084a8d864a0ee41cb48db83be236a298ca1b0b0a14c41244a8b80420d9c264834095130fcc5324a8789760e94299464b8c9607b432b4a85813a072a168c2d1059a23bc2c2833300212a0e11c825e84fb09f41074a81894a132a53fc473082e10b253ec5510a0529ee0fa84d494f315ec2c182dc8edf0d6c3b74a77882a110253ac17500fa0122539c5c10ba125ce00c807d12e529c62688a6f8afe10e2025c253009529b611582e894d706ec2504a6991120dac44b476b86be0d944474763894e14ec26645078ed61d8a281c5070af2140a430c35f10c125ce0ba897294cf0e9c2994a6588c61252531c05d07a116d62da839692e701244b980ca94c3217c3b84a5f88ee127252ec0c3036e04da52dc01700660d042cc85a091db1054476485f86c60da442f45978646165a3b4c215042e1da252cc599067d1e5e081874a8f2b1e5c08381090f291e5e3cb81050f51295e08387ec8ed708543b54a558436085c4044a538a5e14c427f4a51854e0bd2527c1a9149b047c07c4a4b8046023c01e4a4987f20d42523c55b096a13fa522c06f00da1572521c26d00fe16da520c8ef0419180e1cc854b0bda180a48cc3330b09043e08780f8840709bc10145e9811e00fa14bc52703aa0a5c2f0c22f0bc217a42a54297852e24642a54a3f837a0c6a296c3f50a5a0ccc1d74961871a25841c84a3d894e132a51dc1a513fd28e619d8574946f0e9c1e74a2b895a28aa51ac4af046614d2519c3a1079928c602e8260945f1d74410835f104528b6100882c945714742684a2987c2153a48cc5ed1231289e20b842e944b163c2ca4a238b2a28862b984cc943f0a0c0ef820e8b3717942cd80ec943b09f450c4a1b83ca079c2c24a1983ae083a50bc3df0c212856113882c80c7024c12c806294270274508c1a500ed283e04e8a0d834e01da505c86306d221da504c3f906a9281e13d825703b20902288c511114a20c42708896940b115c1cb4a03805a0382500c8fb0b5a)) (q (ReplayFast.packedGroup 6 0x15e42c08247089623ac24b868100e206c45cf820f05ba0b7a37ecb51165e0ebc1f4844b17761bf2597c46709062cba5aecb5d17b200ac5eb8a7b066e07d425984d100a615a41e483b5118a01d414f8bdb17bb06dc492868097b70a5417d844b166a2f3a5aecbd7066e2d725ecc4d50966135c5eb8a7b066e2bbc5ae805317b215b414f83c900ea2b025ecc5810af22d7402c8011048e15a41e48ac100ea01cc188820f08961a0434d82df173d2f5e25784d509a224d45eac55f0a690a5618c82950d0129ee19b8a7a97a70e8c1e44bd18756273a5e7c7f9110a0c5c4254bcd8ad20f225e5c35d0efd2f262b48b9c978f108c0ab8bc716ee11b25e3c9c308d12e762258b9d0dad2ede0a98468866f017419b4b9d8d862e743664337866e2eda5e2c43501a2055406081830236234a5e1c7751086086c4144a5582a20c2c0df80f303691cce2c38bb90b091c7638e853d0e651c5628987148ecf1d9c3aa8a5510052f0616c8bbf817616125dec06d00d60c425dbc6d708ee235a5cfc8431022093441a477196a22adc5db436186c20db43b8469b973e0b7417180b71231100634d840097730aa45dc4bbb8b1e2ede4708594912703c409c469b890a1a52200c6890d1e1a6c20088928ecf2edc3b34bb98556004214bc3ed08210a2e145820e84ef09dc14b4b2f8d9a238459786c295e311e45784bb7844208543ae4bb58ef2211410d882c9767053c06681bf030110d6454801101a210d25d8c189030e06fc0b54baf81e604e25d6c1bf03690cde36686d7066e1b0a5d5c05d07992ea642b8843062e1faa5d3c2fd0c792e9624286468ecf206452a8766974701bc03981ca973f0aac16a41c1807e07040204ac783822b1a582c1a506211c0e5cf8819043e1d9a380cb050dbd1bf637e8701173a1c0a449c34711252e762008b9c960b1b0c3668b050dad2e86211846896cb0b8c5b24b9f843a089c3ae4b9d866e222a5cdc4af04722e6629a855f09a114ae114852a972f05642364b958af610ca295c3930a552e4e17182d2971701b40358312955b03ac3e2464d8b0e1402026c5a9009915162a28b8b0e7e2e2c2a2864d08e22e4c5568734972711dc5c585450e5d19362c58b8b0a8a19342ca4a8f896e2a3a5c8c08b00d12e2e3748b8b0a762e3e2388b8d8b1a16525c5cb8b155a1b7a5c5c6e90dae11dc571c58b15c52e260468402970f17f42d34b85881e15c259dc2a7167627ba5c1c05903112e060a1818296ff11dc23886ce8a53129c2944919822604640c1468d87ea24641da468b8d161a325bec32f06ad2dee1458a4096f301cc2084b05866e29fa46fc419090a237a581cb6108d927a617c89e905e9238623c84770d891516470854502b22c14581858308da14c45bbc3f3075d2d763958b5c96eb0ffc241849a96e706f418f472b88ee1caa588cb510b291516470854516222d765a886dd0b292c0e5ae8b028a8b151436b4b71896607d25b7c2ad05e52d762c084b311a123865ae8b0502b223845b6c49716d70fb41cf83c896d3227c3fd849911412d9e5ad82f296bb123c5ae4b6581f20b4a53dc00f001212c453d4b5d8a8a03841e783c900b215a426884b309622d7236ec58d0b161b725b1cb4308651516556854496c30fcc24b4b35890a1b7a469cb5905ea22b60d281828a8b151434bc5210cff134433ac57f096612c421c80d101b200422a2c48f166a19d42288545086519d62478b3501aa10e42a2c4130afe160c26a88d302862cc455b85950cea1a5c2a246758cfe19d44568678966b2a6459a4b5f96b60bd25aecb5b002205544684b5b855a0abc0084b598306061c04881ca96af11e423886ec95a72b4c1e74b5587d20ed25a9c27b04852ab620d8aad02b211b41f988e1092d2d4634b869d0a8b15143944b4f81aa2d36224843a966b0f241e7856909a2135c2bf8581166a234a470c071036623825a5c1dd03e92d260f981f100212d1e26b8b458ad609920bbc47b02ed29a62a18a68968710e45a0c0d508a12cfe2c384b90b092cf6014809300bd2cee46d82f2965715fc2bd8b2a967311c436d4b3780b20f4259ac17d0871234617c88d105e92c6e0aa801095332c6c54c4ad180ea2b4232ac47108f61952599c4790de12cc623884790e3d2cbe200849a8d2714fc3494b2d8972161c595c2090a112ca62c082f2964f231c2814b1b963603845568b2496370384556865d01c2106c234814316352c9623d865c96470a9c18482f29643112421a4b1f87ea15c2330c47908f6198258ec4790e492c6e0bb80c30871194e23c847b0ca52c6620d802d08712c5e24085948e571cac23a871c962b14f429d87188ccb11c423d8664947b14ec51e4b138a861652588c47308fa1b1a587c5ed0bf113062608576961b15bc5314ac988ee105c5644575867a15d2585c40914c52c26063863681c3038454c4b078a7e1a0257ec53d0d99245e25289168cf714ec326c53f0cf511fe23d859481c31b5c0708afd160a11fc326866d08ee162c5584b0582b211a42bf85831607234c26a4b018b0e0b6257fc58109a111fe57f86e90a7e2adc23f859495ff038434041c3813a0a7c03881c295fb1ba455b86e30a7611dc2ca4add836e0c7a558c53f0b29246619889188e47146c57685030ae22a5c48d468b8a761a2a298c00f001214c234bc53f0a7a19d2346c6970a86) (q (ReplayFast.packedGroup 6 0xca45dc02711d111d623a8594807b009401e47958502283a3c5c1bb08f612723b5c79d0eea04143e247018a6a22c428446e18ed61df45e587848d3715642b844f98b0215e416b44538b9e1682200c4f90b0906e62c385048283149c3a040e196b6114a029c40100a606e44bb81f101c207cc0a04269841e0b4a0dcc0e1080209a40dc82a7062a135c26881f30962114e4548bc500210c5625981f109a506e613484011736014c26b81b909a207cc0f882610962265c118831484d3014c20080e10ad6098413281f3046a05020eecac5024a14020e0cabd0491038657780e0824b15442ac824881c31004029812501c207044bb869b03e22c3413082690dc10706200805303822d1c34d81dd04c21c0420681cb02a206940c382f50166280a0eec25715c22a12070c12505c6100402980e112ee07c434d8ba303ba098422986e1849201b43704453824a038425784d100a610044bb81f30d362e8c0f8855f139e114c5e880110bba055a229c69b075a0034501818702d706840b541dd880207cc020824b00a605b412b8a1d0ad615940ee883b08a5038609282e30802014c0b68b9b168e07cc02080e104c2287c171878a8d3706240c280b1140503860f980410496095c50e856b0aca114c07083f31075114e229869a8f17114c5e1469b906a21cc414878b0eea21fc13781d50a4e23e2134c4af13fd06e60f881f3135904962008053037209a44bb81f303e21a6c1308a1f079e0f441f4844b024a27fc25884af13862b02380cbab0ae22464297894a8d3706e40298a0a8b8f101451942698802014c5cd844b0d3607cc0f8826904c2287c0928795163504960c38185024a171c5e142698ade22ec1348baa8d3710040e084d684d303845448124838315a453141b98802014c0dc897703e607c42258bc912fa0704130829b143a22ec16f8125159613442c0857909621a6c00841c1940e09240368075050e10442b841b982021004125805308962d1c0f987010f1622ec1308843143e20a413481b9043a21f20dcc07f02da15a42af887710c621fc1ed801d078a261448a8775038206e43f548bb8ad622ec50e887d13c71dd410f88288e03014c09281590e0126b62b584d1096226b218ac315062606940c249c9896613524d6cb5b0022055454a4997802205545af497784c6099426a829b096612bc1244971819a25323cbc26304ca0a6c1244795896227fa3b8c1a513d11d263ca874f0f2e1d22298c24d06311006577877100a610042988b510a8a1adc499c6cd0feb11e42ca440180a612bc26887f5095e134426a877100a615a42af8535139e24cc4f280d91632061c0c48a89036e2494200484d8b1e1ae2383c58d0b1e1c1a41fc41d087120f62a885348a630f3c1e8853115b62b4c20d8b42902b0d7c52d4799948a15c224ac49515121e460d982f48ee31dc441e85450f32014c3d08681089621343c88253049e2054162883e9233101458f477180a61dc448c83ce8ee320f43b84919907a151428d8393107104960c28125030d20f641e897c91e711dc250483d895e014c476855f107a14d4016893291db12bc26a483d97ba062241dc3af0fb312c4268479995de1f6402983cf0f320e4c2a288398d721b9c3748681095208ac4e447dd8ade0f323ecc7990ee11e8628c86c282af055c5d045d580ea175213dc27b050214d23ccc4af0ad6134237ec06b16f119d60d480f88bb701c42ed45d580de0a7a19bc01d12e10b160ec824681ef06a405b80f6852b002c4d64139850a0922029c13900a60b1402b829503e20502161c2d9132e0b5209cc053052a04e42c18b62852b19d426a41dd895e2e6209cc053027207c4015814082f722a421c414191522d8a09cc02b00a607d400581d702820774011817b02fa05ac21c843b035606a42bd8451027204da0eec053005607d425984d103ba0bec14a41dd83ba114406a8bdd0305077621d817f01aa0b8c2b58ba88283106c5b1413983ba0b7a029c053058a050409c844b058a05042b5856902f605fc01182c310c61dd443b87a11086005c04383370442204219bc17f0f3a05ec3f080a900ae07c412d82f905ee2b8441a82af054e2d6447981011052004401981d5064227ea161c05705c60b7c48c82a705f2096c11a84d50afe12c406080108283015c26884d70b0212c4259825b16360be209cc56900a60b14577813909aa160425884b30896015c01182c30f4205040be82f90ad6287c3b341418fd605043ba42c380460b8c16f82c3019a0042161c893002104e602982c515de112c12d8023058604e43ba87eb0f4205060a0879d021218fa161c02304ba096c0be82f9054e0b7c5538bc282730b8c16f8139054e0b0c17942c597ae1512147c2d503bb048416e41138512083a029cb5d066e2bbc37e802b03ea12cc26889e300a62f341e3839f0ad6279401581f503ae076c49a802302da23b40ee857b08ca112c0894119851a1572089c6c30f420b8c16f828f05620a5417d82dd022604645e7819f0baa0b143cc45d58fba0c5c3ec42c5815225dc2ea8306851f20ec41c835b107907760eb802303ba11a40a980770abe0a3c2c482c508962f0a476c4830d861b5c47686e693c700ac4f18b9c8dfb2bbc19b8bd716ba29ec26a84b30afe1bf402980590022055c2368469073e2cbc14f8071092d2cbe2bf815708d2) (ReplayFast.packedGroup 6 0xdcc6234b8188922e022d6c12b0b592fc60d18bf09197068c5ff41118222232a590c07b1641280e0b78a02812305fc0484c178702305a24ac3f309292f061558bc0978f00145e34b3f85522cfa625c52515311b0602786c098930cb421c4c4787d61862474c02d11d13116108820f0562099c2764bdd88c62312550c2870a5e26d2444c35d17b9153e2bd8aa0833f067c2a7477f880e155c1a687228e171c2c3bf888894c329844344c1f8af2160460f4c4381b2034454742138512084a396c5170e59310606a8b4d00a51fc62bf89dc8ae70bf43f8410b81d6042a051c03900a2028a265c5950ae6132a36ac4130daa303261fc5e712c530f620d842e9703035c21b4a27943e0bca448c20903d11fc615188e488b7105c513845b01862e022bac47d0ae91f2e1f785d68eff1dfc44844cd899a164c4f6477b8fe21f2c083877a849312d425c8248987712bc4ee805294770f6c51d4c3985ae0b6414488ee986f0c3442b4c358fce1ed4083875c9867163c151857698630f5c2014c2f803a0cfc2d88048985b28442bf89d48c0b18142804c2b83ee17ec0fd498b91fa14e2229c10908a5039620d83a701ca10e231ac4af142223b451b81d90056096c4c5432f865e0d3a063c6590da6031c31a4c2987d20eb2502c3df1409309e0c2802903053096016802b030d252e4a5811905e5308e2a0853d0e7d0596058816481230244610c02900c1307e19783528e27145c3894c1d8c56071c3f54c1b801e09041238287150d306625e8a108b3b2f741f2859c9403007403e81711402052260bc12b17ad3056013804094a708e4131433386660eca36cc6d90cf2143c36d4555974220f445c8a528aa715542a94c1388120f42608c00d0012036a506c3f31419303e041859a981b15ec2c182d68eff1c2c1b4877e981719d416b4b5d96ba1faa604c2a713952e5e0aa82f904b606025b0c415067a11f421649cb93962e5c3728b60980f08e429c4a11874e14e24c5c05f00da025446c824291f70f241e7809500bd016602c83ce8c0b16042bc82d48baf0a3450845ad804a262a000c3d901020eec22b81490bae23ec30285ad072e0004024498981162622602c059132d300e036820c98030fb42ee4bff823603e22f0c5270bc127ce141891b04c523be477820e89df0df427789f306a9258e1eb835b12c52ff61b289f4942f064c50b49138142244a460c3f311812fee2978b9c97f30fec24b4bf7817a02fc27e4bf588d20ed227ec4f509fa1612200c4f308012fce1ba896c92270a044894bf1823624325f7c02703f612b458743e186e6231a1ccc3d5064a0e6213bc3e104ed2efe05c8bbe97db06cc24b4beb89ea16125f4c09900ed2f9e0c8826b0c212f9613885b697c70fbc24b48b5865e22d25f0c32b116926564ca8a8c950b069454241178346045a2f0c2730bc1117e1f9845e8e171c2c3be836311151c2e1ad835f0f011c162c587048d1f150c2a0868e8df31c2c17e86f897bf1bdc17e8708974f1a1417e86868c772e9c31d47058b1a163c3824bdd864627d24c0c3d7130113ee1fc891509f6003c1ab4bdb800e01825ecc3e70c212ed620186090bfe0e62554c3b915512c261fc83568bbf177c2014a6f8dca2a62400c55114dd085e3aa8813105a085c3bc47559002087c10c87549003200c112875c8eb70be40d582f28e071c0c5da4753961219723a8c0bd02c5141e283875b10021d44283875b10021d4a5ebc09b00791d6e2838223044a08643ad4751843a1d425e8c50b09ad2f3e17182d6979b15f42c084fe9003087c113822510012a8e2be8aa2963f162c29e8b1693630034210846d163e119a13fc25904fe26c417c4bcb979208d45b34bc9802205845af4a8384722a0c131809300c12f1625981f109a9230623188c0978707b433b45eb8be617aa47cc08711f12ad62c382dc903b20b43e482b710b52036028826488bf0cc422f83b4900f0b5416c81af178203e2072c46d01ca119a3cac23505f11e461fd87948eb30e9c55a46e5835a1e42283c6e50a0e1d62372c6e50436085c40646e5900e088440e422b8cfa1ad411586e49777001c5b3483d896a20f25d1c0b1016a11a25d0c55113512e7e1d18334973b0a1c1244b9b87d60d525ccc8091026211410a882c90132024111821910312026404821d10052de64b68009007d2d2e0138b4a96bb1dd408387c4858f084c10782c711dd2d6600580da968f02ac0a44b4394360902597c32907ba0d22590c01300650bae15182ea963f06b40b14b1b836203f22d8c5f10b61266604d8998961f009c26881fa961b068c0e5428383be0a0c10648f191e2009c036803a95c32d640d181828ceb02dc33a48cb804a232a56dc3f106560d5a315c1bd037618aa55ecb0f0a95278624289e095530f542014a7b8afe11a4236833316ed29be25a850094af115c3ed4a33847a08c42a241a1834226ba507c8ef0421114e00a80a902de020c0a484530065282e554835716fa003c1638210940f0a0c03b4a03815206340a441e7848a09040f3853293ff12bc29a49fb8f8e295c3bb49cf828a24a2217c0d5164102b605680a7085d270e22489e685730a8c17e82b8936f0a9c4db49ad94de13524bbc56504c9245627d828a860f065c183466580ba0f3a294c53b0a5101fe23b8664809701fc025410f815e043a47cc369002e)))) (q (q (ReplayFast.packedGroup 6 0x1c4c2078409089e161c28582e304ee12d441e8551174220042aa8a0709fe2f84431847d0e5a160c5db8c1c8e5b1dd42c3850b09fe0d140c5820b0562161420988af0fc2149c1678b050f8a1fac5ae86038156303a293c5870fae0b5a23ec2a702be0ef618582f484ef113c171887b0e26103c20483590b0e28d413b89c704162b1403b8835077a13ec435847d059a10fc3e2447d889e0b8c43d8585115e1eec59a43bd8e8e1364285887f09fe09cc572887310c6149c192872d0c0611f41de8594938f161c28585010372159c1bb870284ef13642c084b715ce21cc1ef8277158a13d4279883510d621fc1398527157a2cba13bc58709b20b5416c88290cea06bc4ae87e1124e271c43f8199108609dc41a4a358b0e28d410588f1148f0c2c03b4a35854e0b5416c8309130d28a61d9805b15a5286e4af838a941710cc20e89b9989a10ea4cec4b9133926ae2478497135306b4236499d8afe12dc0cb494f85c60b5c0d887ac927b034c5c1491588d6054c03b840d009f0f34233804f18f123c61538c0b05e908be12f822f04c1230e0dd8af48e27146438948bd861625042a248ad83563152455c67b0dd1228e58a872c9133161c1668bea910f1a2c2ca488591d210e2427c46708d22a64565484b8aae0d34281432f87d60cba424c1b300ed211e2c78b128fff160c4e08bb88ffb034447447f795960c4458281b3027e11a401b8c788fe7161c209857f0b0606e416e83450faf039c22247d581b210d23e9c0d102f51c6623c84770e311f462c5873e898703cc03b4417882e130a3e7c283164d156e2ad8a4707e226a23dcc7b91351091e50d82468f7f2aec16e47118a261c423d9c4510fd51d2e03688bc830f1efc3d982210e9505ae0b581868f9b2ee416c47c380ba2ec207bc0f715c11f062bf858318c11ef60d588ac8f7711ac2108ae68f73231c2844701896a1c02261cc33098629fa3dbc05d04c51ebe0af87af0aa508f64ea815f074e236420685e30aa608f429b47b193aa05844e683a705de262c29b88c30f5f103402783cc8b5f08e45948c0684a300a421c422d91fa16120e9c00500ae098c612802d02d705ac0c4401b803609440e980470b5e08b2326c2090c991eb65df80f88f570c8c19f47a78a8211d224fc1bd093d14c617e853105d111d62c68474898301741324473898210b222dc47308b51e9622787ea8f27299c2bf89cc8ec308843b0478d8472274c17b8581054e06cc30d89b88bd7106c45542f18b0a0bc45a145e78bce1a2a282c5810afa160c2828b7b1799179e2998539050e2d0a2f1c405081a01da277c4b303ae134a183c3bb0b7505063eb87ff0f2626ac3d2403f804e075c0a0803f00da286418384ef17dd0c1e01381d7028200fc0368a1911e20c1a145c28b0c2514761e2801d06b60c8c4b185eb06810c1e0138141007e01b450c81d718062a5c0138141007e01b450c81d712790a2e61f85ca84fb14cc63e41cd8fda1e340b887e28283050407381d7004e178c553820f022601b401d81cd133a04d43d341cd83ae178c1458aa7004e083c036803b03f6040403a80710562044c13e814101ce0c1c3d381cd161e26fc50580a50a3a213c44388990ffa066c0448c4507c6125c451451d841e099c03a807102260d6424b851d0bce22544258885111a1fe40cd87c28bcf06741f38c4501da172c2f387ab0112212444488468f571fdc44487f28a3b228421f88968283075c28e830702822fbc0eb8027154e03c40fd89bf161d1e9e27c8b0e8bc70c1c63b4141860e075c0a0838117de075c63a4141860e075c5f7851d060e178c1bb84070812075c13e8aa7143e083c089828b00e2125c1338359004e07d40fd8b0f146a315c1308aff0afe12c427c89a5075e073409481570182050c3db87af0f4e1eac3d887ad09b605023dbc7d50f9a1f043de87b70f721eec26d808914511f360c881930f991f063e887c10e711f0e044859c8f831f0429380890fa616743e7473992521ce22f1c30703ae0e1c48a857117de2872183c521129d065e62684368297065c18382e70bc6173c0a547c18f6e1f0c29387c098fb2b141304c7b8b0a31e62118421002131de0eb8bee97ef0d2c5fb801098ab15fc62a451d804e00ec0368a1903ae1474478c4eb09e62c3a28ec51d09de31da28ec8f1004e00ec0368a1903ae14740fd4c77804e00ec0368a1903ae13d4587404d809a182263ac27d051615c254bc1d7152e07ea4a7c027129d09be60383f5137108be01581fa83ab0754137822e98e701bc035849698e312f411b853498df08e4130451d8a3a2a5a5bac8d916ea2732636c485083224a44f08443028606dc07381b49807300c01f4c6b83da1a02634c30d16b627a2633c52118ad319611c89fe98c715f42c0850098c30cbc284494d8556253262fc14505d5317604b894898b7145c3344c5987ea0eb262bcc5709a11d4e3a986d681c7003400480e298af26fc0f984d686eb0dd42684289981a0a242a74c5581822a3a175c2fd05d530e62c08c3898a706ec32b427584ea09c440b4c5185c630e24e8c14313a107762c0857d0b06286c0ee40bd817a05a2627c419090a1102626c0cf01ae00422bac5410ae91f2e04f87ca88a706342294be383662f8a4d8c3a31361311e0d381ca97130f6c5c44bc780162f1a4d9c47b1365285610d8a1497ff) (ReplayFast.packedGroup 6 0x13fc16b857f096e19d407a8a91002227043158b3109410776389850b05c602fc10480ad06960dcc60e81d38faa10ea099c1c703461ffc16b40bf8b0e1812056c0ad0906136415880bf057e297c20a84770bd2235c221828b093504be1ff840911c2126a05fca77057d02f6203840f00ed02b605e850b017e02b42a8812e815b1c4c05f828f153210943898271015a02f416782c105f611f401c82bf063629742f4412f840615c205fc2710e2602b405e82cf0582082410585870a161024203840f08fa04bc25a8551017e1552097c2fb158a09dc2378318817f1fdc1b984fe817b09c418580ad0412082c2c3850b017e02f40e984b50ab620f42a88a67048215c41488941025e197c15f884d0265074e05f828e82af055c03b89150d820e8c0084133863e235c2ca81bb098a19a2097c0f3085902f605f830b015a082410585870a1602f441e85510aaa090455c8570817b02fc18580ad041209c438985870a1602f4097813300e6155c1a6842502ce15c45e684ff073a17542bf8a29002203c406082d7025a04a41c641338e2609c418580bd015a082c099807718da1b7a099c50b0072149c049c57101260f42097c0bd017e02b4562830b0e26161c285812f0aae0d342b885d50f6e2aac232412f817a02fc056871304e20c2c1058ac70c0e01dc07981b50286053c09782a1057e2dfc39c89ed0266030c3e14133882a050c38383c90726165422e84730d2504be105860700ee053c1048587025e1a341e4412f8a1615c4172829e817b02fc0568ac50e2609c418582090b0e142c0ee822f05220ccc4a081d301e604bc05e8add036904be079858704120b5c26181b5026604bc1c844c3958a08bc14e8169000a2aac03087968667155c1a68425066613fa0e9c71304e20c2c05f81dd015a0824562822f0416161c56380a301e606d40a782e50aca142c5e681d317ed0b96562822f05ca1594232c50b09fe074c54741dd8e0e077205fc30b015a082c38982710b0e0a9c05f84c30a1612d42a88ba109fe13f423282f48987142c54c82f5084a057c03b80390986149e27d838a8987142c3eb8570817f0a9c18580ad0e26161c28584c30a4e12d42a884ff05ca13f405f82f48a4f2a641e444c3854e0bd40a182bf12521c7c5b08734884b155c1a683fc81472b1c03b894101450c2e389840904e2101c056820b081e01dc079858707fe0c2c212842d0cbe12840dd865c88df0a44117442d82a62eb2212c50b0aaa1c14395859518da308c38f430b8e26101c056820b081e01dc20483ff04e2161c1538a550616057c17a430b8cbe142c2aa82f50dba050c15f87390b2a230c47942e58696109427e40ad8b0e142c40080ad051f1adc124c2bf082a11dc2ca842d098a1b8a101c2fb0509047616a811d05b907fe611872483bb1cac44340ad8e2609c4285884b03ba161c40082b1054e2a6412482fb08fa0c2403c8039051e0c2c18d82bf0716040426c8345131e104c2208445015a0f2447040ad833a0b9446b89ed015a166c30985c50b92173c0ff895709321d7c3a6820305de1d92185c8010a0215fc427428f8e2609c4285884b08fa00e4147838a857f145c397428f851e0f24389834b0a16161c40086dd04e2212c23e803906160a9c39582bf1282221a15fc50b131e10945558506851f142c2c388010dba1c4c425847d061615c44a08093117a01fc2ca83cb0d1509262858587054e1c4c138884b03ba27bc16e828f023a03cc1c782490fe6263a124c50b100214042b884b905e625045a941dd8e2609c4285884b0b0e2004204840f03ba11f426185590ace175c03b8acb057e06e42bf84b90a5a09242378872857f1adc204837706e62ebc06188e113da0afa261c50b0b0e2004389884b081e077423e86b705f6102428085030afe12e457284670e56092441a828585220c62124c28504910776389840f0a16212c138858703ba140c551855909860b720eec7130812142c2c3880115ca149c2c182a70552318c0ee856708ce21ce35b872b106b08bc44345278e261024285858710022b941a2840f04e2212c16e80e701e601dc2ac85010afe119c36e872b15360afe451859484e31c4c2c3850b04e2101c2ab834d109613fc227887284e309c438985870562142c293844f106a160416682bf05921f1424b81a7035a1f84055894f10ee0e1c15f87eb01160b2442b82cd0f8a066c158834b09f62ee443f83db04f213b45ae8103004a1e724a7c8570f8a066c285894f09fe159c5d4494f8fd61f141bb877516ba303c4314835889e149c1388713106a142c4398bed0b0e253a41ac527041609c43898587081e2fb403b81b1179d1f5e179894111b5149e1388bed092e06c45c942718e26161c285844f04e2101c2ab834d109621cc27f427791c21cb2138c277089e1c4c2c384d90a160b8c1388551100221fc29382c910ae09e44e34271889e0b8c13b871309b2142c3eb8527054e0774164883510ae09c445789c790ae21ec43b83d90a1615c443f8291033e022c18f45278a16149c457c4fb070d149e2c3850b10e61614209887710f613fc2b883450a4e284c24c87ea90e713d41c347d7889e0b8c13b887710f6161c28587d70a022f042ac8807054e12643f58b0505a6068c5b247d790f6161c2bf8581096e0b6433a8bf508de2cd2396c6b7110d11f61848a4684ef)) (q (ReplayFast.packedGroup 6 0x15e42bf850b12fa102426b8a2b15fe0b3c1c88387007e04745a583d104ba15c41fc8118859f2774204850b09ae28ac1678113026a18c416acadb07910b3e4ee84b30962102451580f1023e0044318802b15b60f2a166c1bb15e10b2605780db005a2f42160cb7715310af657d8260832f142c3ec84d10afe12cc0cb41138b02044a09ec7750f3a04243f541138af2044a063c2e301be1e7428980c6827704f462e813a82270b6408982d6851f0a2c147429f8fb229c426884b318990a3e28c8714822713bc089428b95de0092131c06f00e60722105c47708f21c6a0f3c5410fe9009601281b4827f04fc28b89c503cd07e6007800903f106d628b81b48407145c330859483cf144c32441b58a261cf20abc5130e4104fe28b866081e7145c28c8710817f079c29b40ad8eda089440740938b0e0b5416b820b01ea01da01cc47b0c9500be20d8584804b024c38980ad004a1124285802f017e22bc05f8713015a0094049802f0ab2155c224850b01e606d41c781b915462a3c01c80f1019e22b403b40f38e2602b4012813f01e60d2c05f84490b0e142c1c8803717720b64094843a827f02fc3898025015a024c101802e817f1c4c0568025012600bc2a885590aae11242858409081e1f2c4f383b1130e02fc10484f309f60b040da813b11520cd462640bf8e2602b401284490a1602fc0da81b9151e033c13140bf8e2602b40128093005e155c2078559130e11244f387cb0b0e0d142788377027e0af42c28413166a1102017c4490b0e142c01780f3034a055c4ce82710c9a02fa0abc4490b0e142c0ab82c9058204fc09d88b5006e033c54784fe82af11242858156805f1124145850b017a15c4147802f070d0a3e2858449051602f42b8884b17d20e42145c5870a16082c0abc99d0a01024e38980ad004a112428580930ac60a2c0798157070d0a2e38980ad004a024c2b182038aae1564224850b00ee00e41c841b5889200dc1c64157869613ec55a858317022ee205fc4ff069609da049c0250e2602b422485870a1602fc3898025015a024c1048449069626e205fc99d09fd00be104820b06960d3427a8c4d128224fc5f4827703ee00ba049c5870a161404631857f05ba2e040788a8e804b00942ab8093092e06cc05680250e26024c2ab8497091e06c417180bf05a613ec28589db024b247c1c5410d88f21b32049c713015a00942ac85570b0e142c04982fb021a04940da820909e60b2410181a5035610041c3838b0862257c0c081568407142c03b8585115200d41c541b5824a02b4012855901260bec171850b03722a9425c84b7035e03e4188800501c2055a092c5870e2602b401285570ab2024c17d82e3069613ec2788125177a261c16c87ff02af18ac18d4125854e201a086c0930e2602b401285590aae0b8c2c382b10a160ffc204840f0f9602f44c3818b03562a440da8aa509e60b242c2810d070210c43a48b31174a126a086c50b071a247c21d4093804a15442ab8713015a161c285809309e613ec05f810d083626ec2c282ab024a2edc56a8009075e0e2c099c95f07a1049638980ad004a161c2a882e3012623c4279810d0836161454885570ab21adc104812505161d440ab868b126504362c38713015a009405f82e3012613ec279850b0406107460687ad02660e1c0738675071610c4018895f03021b545d2862b0219080e2c38713015a00942ab8559017e024c104855105c623c4092820305ae0aac1478c6d0a2e1cd2147c07705160a3c30386c115990a3e598872c851725041174203859a100205fc5630049024e05682e30b0e142c16a82d31546039c33a834515222cd4223402585c61c4c05685870a1600940498571017e06cc10184ff0afe120c0d98bed124e123c1f98c0912aa18ac329849c84070d3424b40bf85c600942c3850b017e2f3427f82d70afe19d40d88b03091d02fe28582e3017e082438980ad004a024c2b882910b0e0d2c27a8203063e145c62940938b0e142c2038bed091e125c20d81b109f213fc1b98432804b1c4c17180ad0b0e142c012807500e6101c1a6855b084a2f345968a9906220b5c07c8005015e05ea012c50b004a0bec04982850ae1024e0128713015a0b8c04982cf0416161c158850b017a062c0d281ab152206d427f828b07022cd43e3877710ca1f8c3f689fb0c050a2e5488263123e2d745d2887a84c715fc21b41dd8afe310c21c41b586ee0dcc5ae8ba50f8e1ddc43287e30c061fb2049c5870a1620042808c630afe12e416c8675035e03e405780930ae2249c4a088d081272b0c21b40258e2602b417185870a1602fc10481dd0ae2024c5e684ff05ae15fc25a84b70cea23c435b8bf512aa06d43298887128203d4008838b004a10e20dacc4315c1024e2c38713015a142c17180bf03ba15c41488209069613d410181c70126176c131883d047208a414582d7036a0a840a182ed16e618ba131c713015a08241a584f504ee161c171820311e22b141458c0d08721854014826285170d1407388990826111213bc8a90e6509c61c880250875024e2c38713015a0b8c28580bf041207741a584f50406082c2b8807712821eb416b8c0d054e1d445a18a9113fa1c1c04985e70caa1652101c7ff0b0a0b5c45486750f5a068c61341dd8a160b8c05f820904161c4c056858707fe102405e81dd179a) (q (ReplayFast.packedGroup 6 0x123c097830d04fa014403b80ef00761c0a077c14f01de2eb2097c00d000a265c5c5812e806b00d42b281c082a30a0c10681e10eb500d60e085590aae04cc012803f05be01843d0821f006a05441ab830d02332104051c21d103d00d628580a300ee01441328c2b006a04620a8c0250a16054415f82f50a0a0d2c5ad8057184a099215fc7bd018617a415f421f850608340eb825e838304cc17680250a1600fc16f80610f4215c414d821f00e60d3442583130a0a0b9414182f306ae203c42884c90e32070210fc50b026615c43d080251282054c6318503069607fc1ab830d0666207c1bd821f0ed907fe3ad815104b20e34509818482a7142c2b8813312820a6c26c824b004a0a0c10681e1001e073c3ad83af06ae0c3442a885310ba20cc1ed85e0807f158c2858133007e0c5401287a100c2319c20382df15de0844002840f02a60a6c4a084d70303248c5d9803b089e278a0a9c50b026600fc18a80250f420184633840715de08442078bd1025e009416f87a10a160d941c08702825f0034002840102aa0abc63482f9034a096c0c2403f836a15bc09987a100c200fc2ac818102a6120c09741818f42103c203813300c200fc2ac80770e560c2c0c08025061a0d5c17682df03fe21420c0c02505be054446a812f045e07ec12d8027005a06040df81a3089e1dac5d2430b804a0b7c099825f04930a0c404403f8a16009416f8249007e0c2c1ab830d1082089c3b6430b8a1600fc203840f051607ec0eb8ac3071d0a2e0038c25051608bc519851084930094285825f05062b0c2818377071d00fe1bb803f0a050706212859480c304cc28587a100c2103c14e806f00da15c41b0855c80c309240e0850b0f420184078840712320f220e0c025049201cc03a850b0f420c4c5158557069a212c5e6828305e60c2a030c0250266142c3d0824900c210b4078c29115f203c2030c7a1026610dc633800500c2142c012824900ea10b4203857104c20fec0e08ae901e2110e59a878a886f04cc28587a1049200940da842d880e01d42ab884b0ae208345ed89f283ff165426281fe884b308c263872482bf057c212846b0b061b92212c15f08d90f2e4a082570eb5092609987a10492319c1b083cb08020bec47380f0880300340028b6716be08c40ad80768797009407881bb06360ec628986f886c32bbc124427d895a0ec42ac827d06c10ec60e0826084930bb4124438f9086089c3ba438d8a160e3463182f4871b0a0c5dd892086eb1b944f44365861a20a442b887f09ba1be2199c02506ae30da0b3c5170fea055a099c7a10266059c01b833316a223842a286b70b2900de4ee80c70afe00dc4df433382ce04cc3d0850b052b102426b8b3716e227720b3c295036904ce14a87a10a1606d4078847b02ce1024099416796a21654289816682670f4426b802b02650a5619985450f4228ac14a868b0d6e165428b8b1c852b0ccc2a28333052a1e842048607166e2d3c515802500760c341ab82e103ee02b214ac29514561e820a9c0bd02a61eec5db4295852a11dc15f42e58ae2246c2814295866615143d08a2b052a0b92185c30b18b50d86256850306ea15c214ac6b70b2a0a54589853b0d39067e1f3819e86af009428b8bde861700940dd8357159e0c2a1abc5170e110b9617682e515620d5a199caef0666145c23d8656866722ac1994357804a145c341433385da165208ec40912aa279c08e430b8a2e1bda176c5170fa10b9601285170de90b660dd8924857b0af412f42d787922f4c2478a9885930d843b9836510d10b1e374853f0ced0a5639f828f8d3229b4384428b805600b40c44285958e0622105c0710f59065e25184d082cf162c3a0411d919a0e1a08cc44f072103c6289866a818f00145e8850b0fb213442bf8579110900de0688438804b0a3c012850b006e046406389dd0fb215fc2bc87fd0871031e012850b12fa0a2c0788037004a0a3c08e844f05c61d1c0638b1118ce00345e3848f166a21ea078c037051e2d3c012850b12fa00dc1458025051e04742858aff02ce319c0068bc701e2033436e80c70b2a1fc4060814315fa1ce20b3c0c70a8a0b62063c513041500de145828f004a00dc06389dd0afe15e40b382c90871059e2858aff18a1031e01b828b089e031a01bc28f004a00dc089c449032d00de1458025051e044c08c803700ea2864037811d15f601cc2858aff09a215fc2bc84b1052a059c63380f101820b7417d831105de0a141304167880e17545a5857102432c241c540378516009414781130232101c28584d109620b5c01b81f307161754584857082332f440124113851e00940908c6701e20034002850b0516047457f84d112fa135c2bf857902260ebc14a80c1058e0b7408c81ab02ce25045c2847c858f0b1c172806d00c1059e0d5816711d6119a172ca1f143a098214ac12d02522582090c025051e0a2c17282ed0a162bfc26884d70afe15e42588295117625841ab81210716103c23e8a2705b90bb6012828f023a197c285897d05b10b96145850b004a0a3c57f811d09a225f426b857f0af212c414a8b7d11760e2c20782e508fa2cea172c65f05b31adc58842d78a16044c07889be859f1b3429e86e88267017c4858798823b04744ee85790afe142c2048a2b15fe3144167844f02660e42167c50b14e219fc164411d93ba) (ReplayFast.packedGroup 6 0x45e2548201068e138a089c1c705c218ac3d940ff81fe1484085800105c2071c31587ee821703fc0858545027a044c2a282e1030e114408b4187858a00042908a2b106e2a9c516822a827b04f407f410b81fe000408582e100a6148401f413d82ce014a085c0530a42059c633831503e61f4a07fc6e3030e03fc17081c70c561e9207fc53b0b160b840e3862b159e03fc23f862081ff18ac075810b0f52030c07d80ff12a62c6c4ed80b905ea1fb424286b0822f0b84556813d01fe247408b898c830f00040c38545022615cc0de89250ce1061e29d858b0b2a1d8c0f582e1039a03dc0c384790c65061e0758aad0f9211441c2856b030d080e31587fa83ff195c58f86c8839b14ec0e64181882a06020f0c347153507363b184a703d603c20c0c4a9157e0d1c27182b5153504f655680fd123a068c09e41678a42135a0adc4b90c99055e04f8c4682a700345e3415188ee26f20a7c47b063904fe1368a3a82670abc5cb41258b222882090c08917cd04660c9898881ef247407b41138c5a29b431740f18f6e14ac33240ef837606f431340e18af61f02063c85b01472f7c2a18ba680c3129c51e84290aed01361268528807f113c43e4037896e0d2c2108b9e806b09744f840018f4200040268037007e142c1768035018e018201ac03f0f4200040268037081200d41768166809b00fc00087a10a16013405180c7823a255422483d115b6286a051c03f0266142c02680010f42028c6338113000a03c43ec8571148a00ec09040a385da00fc030c03502cd01362b7804d004a0b7c030803f154e0462026c56f02661e84204840f004a0b7c0308afb080e000415e8235046202f40518c6713ba044c063815b14f62b040e3803b02f6123c48e804d015b2cd44fd40a38f42102401f803505da080a030c56f007e1e84207840907fe0004099850b04ca308426b843b089204fa01fc1330f4228ac01282df007e15640308357061a028a030c03f0ab204cc3d08a2b015a009428581510aca01840fd80e111aa06ac30d40e1985607ec12d8b6e80c30b7c0ab403f815a00fc0998061004a0b7c3d08a2b03020d5c18681cc815b000401f813300c2009416f87a1145603841ab830d03c2009409980610f42000401f80e1061a0b7c5158357101e053c01281330a1601843d08001007e038418682df14560d5c2b880ef053a0a6c141820d0f6e12e40a9834d09fe15ec21780ac81c3142c0c085570ab215944bb825f00ae014411a807701c222a41a58439085e04920c0c50b0ae20a6c0e081511096140c4a0834b03fd05460a88283041a0c4c5b7403f8266018401282df0f4228ac01f8357061a06040e681e18ab2028e2b28841043e028a0e6c8550a160d642b882e510ba0a6c14e892304ae0d341ed80770f1220cc0c5808104e601a41db83c507762b9444141818302009401f830d0f4228ac1ab82df101e1594111884083030094099850b00c200fc18680010f4228ac1ab82df101e15c414e80ef0302047422480ad807602b20c0c0250266142c030803f061a0b7c3d08a2b06ae15c414e842d02a6053a077c181101d00fe09987a1004a142c0e6803f1236212c1e580ef18c500fe0e68565007d03be2b281cc807f04cc0e6829b0a1601843d08025038203bc4aa82d7007d03be030850b0266009400081cd0536070414e82df0f4228ac21681531282140c3ad823503c222a4077803b042d0786138837b042d0736099806100021e8451580250a1615c42ac821f039a078408e895508922a6430a845f08710786555802503c204bc615800f046a2bec5c58b6683c3009416f850b02ad0736012813300c2142c2b88559043e0b7c40441c18b0615f45208c6280c31e840998001004a142c03081dd145615bc2b181b5043e0a0c103822e836b2b0c5ca850080c315bc0304181800e24840a7c219103d018601281330f4228ac16f8409081e142c0308afb057a30ac141815680c30094030830d0f4228ac1ab82df1082088c40740618f42101c2078001026628ac0a7856f0ac6018414581fb185623540eb817d158610ea030c5630ade077412f8265046208d402b80610179053e09987a1004a0b7c2b7840f081228ac28582bd050608d40a781fb02af009c381414f881e102412482bc825f22a407780db02f503be224843280c3142c07088a906960cd45e68a6e809b2e940e688750c4618941ca8628800300043d08061161604ca01fca9917ba0dd201ac51702ae14f4289873a800301840b6813304961e841ac80250a1600fc16f803501de319c18a8005001a2f1c1d9800100ea01cc1e98313132e04bc5e88923076221544298789077602040268402825f04cc285803501de01843d08c67001a0094000807500e60c4c18a8005132e0602000c0250266018401f803501de1e84633812f001a2f1c1d980a505be05b418681b5053625040c5814f0382248c0c281a70762215442988590fbe00043c441c18a16135c07741b58266142c3d0802500c2319c09783150303084416f8119804a0c3428986f9023104be006800502aa0abc5af82f91466142c2ae89e9171615c40d2827f030903be0da8035804a04cc285803f05be01843d0803518ce1dfc18a8aed000a00345e383af01de0a6c14e894112420602077caed0f4204cc63380050a160c543bf802505be01842b88559041a))))) (q (q (q (ReplayFast.packedGroup 6 0x265a0aec0d913b5053e1088a1f03c614d203fc51700fe09740ae8021045208e410a865d0376053c18f8b5b0522016c63742298dbe1ae432e8c5f0d550576010825d00fe0d3401086b904521aaa072c23902b901fe010825d00fe1a041b280e5083608f203fc02104ba0db420488d900fd0dbe11f8b6686db1a042a186d70d8611dc51c43658caa0d9203fc07f0d020d96589858d0dbd0d8e383859516261a443428687082e1a521b0c7070b290d5e02d8a36869b0e9c60385af0afe1ec2176c3a7083626ec4ea81ad16d9097636685170a8205440f586531445054610d86e30d9a11e412e85410cba16542c681510dbd097612e802505d90c4e25a873285db150432f82ed09950976366825d0902197212ec5410a2e132c19e8a230a8200841898c6b04ba1b5a189c6b9062619721a5cc6b14450ce62a0833909950cd636b85750d99091e25c8246842b12ec10a4333883a10ca049c2ab0125067e13c819e863b0d742ce4319831a2802189c4811449097611c8a8304ba001400489db0616160456f89d28617301c13783ac85db0cf436b41ef918e07ba157c2af08b61b62167c3a91531086e576816700a60b3c0b388ed17a2194c10d84d5139212c4185859505da1c9c3868347189e0b9438f430b85ca1b72176c53d078629ac336421b8ca60bb439487270cc61c34254834715f2138c10d837085db2bac3a0836f0e2d0b964f389db189a1142167c65f11da0b3c16bcab70b290b262bf8c3882d7001406c816a848f0aa444842458b0e236c12288b3048e01d43e042c7891e21ec43588770eea0d8c08542bf83622a4215dc58d0b1e1baa15bc09904c90ad63df82f484f709ec49742af8e620abc39742b38aa220f45d082831172140a157c50f0d210a8e4df8c7a83d316140f488a8853b10241c4428f896a1ee2145c3a100ed09fe28f8570806b00ac01a427d85460aea139cadb070d09c64df89dc80bf001c02f425d950600a4529424d80220eac4c54197832e0f22114c2eb05d208a40a18c2c849301c4121875a82bb0bcc3ad831281830574060423593260f22115cc7908d1088e0ac8421075611b210fc4bb1836085210ec58d0de502fe1a88a4913ca01d405f42199362004210ac3a50a7108365818468840f121439b4117822e081c1b383690f09081e3c0836b113d07fe2a88ba10f9e20f20f7c5510e010786079887c82ef05dc3ae41d183a2137426f887083a3208c26d882e830f21e443383c50f1d060641e89ff0a4505de4118363104d04ee47e8534822f223c445836d0ef9044e08987690eae086c405411390361d84402410b890a1c3a07fc2c901fd031653080c510c21dca07fc77910f20d8c43740c590be1dba034c2a713622ee2030c9f7151e1cca010c06100421bea030c0610042044c01080ff00d211ec327408d935a135406780d7137d01a606a89db08e21a92030c061021604ec01080ff076e04040e686a30c9e27b40dd878b018a23cc18d831f07b2122c577826b011a1aa427681e100d10186010858b0216165429f866f004203fc09d8bc5040e05dc03081171359018606184310c9e06ec03089e10d4905de06a866514c620fc4ed8b54821700842c5810b0b2904ee0108b330042162c2ca853d0d41008601086e8826726b45e2811783e605ea073c0230eb9038e4a0880d00ed00e66338052804305dc01c8133022e0084071858b0cce1654577818081c7277420481670966240c1e84021822e0edc0998177007200042c580ff0496061c22582df10fa146c4318021154e20a407180c30276039c0e882010cb21afc0dd8a9b06b623ca0e8c2010da5038e225879d01c60d4c43585e90d7a0d1c36940219022146c25f84d510c615fc2bc8c1f0042283c4358829064607440f785d90be20d041ad88770ada08544214187800203fc2908a2b13ba059c16f84a310ce319c553887d105a061c3cf81ff085615dc15982b506321f2410d811f0ef107fe51686d2830f02bc09587c90ef20adc10d8318822f04cc0bb80390002162c32f8b1103fe112c16f887d0a36061c29e8b17022e19420ffc0390a4204cc0bb865f062a2bbc16f858b0422165429e8a2d0d9504ce01c8133039b07340294181800214fc163867d030219ca0e6c9dd0812059c2598b3714c607d2099c0390266014a0c3c6c50d7606043654133807205dc47081cd0b1614842ca853d16a21b1436385e918ce061c4f080c3054606dc26b81330d5907360a980530b1616546338b5082ef00e407f8c4102ed045e08b865882ef197422181518836276c06180618f1627440bb4039807201843338ae30cae07fc62986d10f162b3c47984830d660ffc62583c880c3018401c86d1082a073429e867b02a21b220e6c47715ad018601c858b0a761654000858b11c207342a2820d054629b40308676841b11dc357416581aa05946264039841a00042c580ff043200e4455847f0cad00e62c5853b0ec600e42ca4219969e1514147858b0a7608642ca420d8dc6000407f820d164a2b8a106c6e301aa073451e820d169e2d8c4ed8413166a110424d835b0d85086606a84a716c6276c2098c3308e21ac2106c9db1661081e5e28a0a832f2b6c1c44165855a08d417c875b02c9061e20a81970aed054602e815081ff03fc374411388ee1a8a085c53b0d4d03fe355810b01fe044a09ec8c51531) (ReplayFast.packedGroup 6 0x27c413882306b62082147c18d031e1f6c52787b48517047c3da4283809629d4401879b0256233a04fc09f049b158c4174191832606444158be3103d02860808c35021224e43cd409f849a027c3f38193012a1e1c04d875d07ce028440c826d1052208452185a3044e20b41bf806b050628bc3b38bf3118e20944d3824b061d0a0e3ae87e7164209760808c350212185c3cd424d98e620aa123c52100a508a602e8a3682b3056411c8228807f0b8c01f424583e207cc15142298f1a2aca0ffc2e304b9077611882608373058412641b58d2e014a0c3c325077e28145c3804883030fb4424416b800e2d620adc455091d03d60f98bca818303d40604107820e277429084b1095e2b9c1c5410795de27944ef8ae481c7041c47c405987ba16da01bc60f072900be28b802f0042161c02c8037005e276c36e8b310b2a14ec2a0872880b300bc01080590866107406a80d905c60974104843480b3034406c802f004210c402c8b3f1886004447f8b4080b300bc01080d901a210c40c080d505c6155c2ac8431097e0164114815b00d62ef4071861705a613ac635881282b7035406c803b0aca2d8c28f8779102608844224059886203646218732806f00bc02c841b138200840ad8733006e2d8a0adc0591886276a02cc1dd00b2056c2048b6282b712fc0178a630dd222ac3b1834b08e20a2a02cc02f097e160c02c8b37008222a4104815d12aa056a0aec68d1289056e59b88a91756151412281f7048d016620e8583005e10241978405076a01644548041165a08242b081b8805f12d441e815d0b0e056c11f82a70b0a00bc454816b0762102459b416b907a056c11f84b502ba161c1538585115208e40178ba10aa2231c27f8569166e2cc4347834a82b705745d0815b02d60cc41d583b116c505ae0ad8587096a05ac3ff802f076105ae0da85870aa2106c0c3816a82b712d42a88ba1107a299c1d2815b030e22c40da851f051d06d64e08312830f12d4638818682b72e841d284b50aa2299c157815b030f033413b415d896a0ecc41e855103fe0a0c020880118c606d4159857b0ae2057461e89cb047a018c170830d103a061c37843b38a3e154441e828316c60a3e2bd828e8763147c2aa858705650b160fb82c513be0eb2162c54505890eb602981f6842b274c2c08c06817f07c405f8c4d026503962578c650472196c10a8b6716b60a340724257896a14d412b81f6875313a4504439586b630c21c7c5fd15190e363b882f4856f257c15b8042871301dc4a881a518190dd654a892684bb15ec12e437188620e221b6c82307c620aa1b2c1bb11e50d8e2bf865b11510a2614480a286c325d456d8353065a119a1a8cadb17360f22188cc1f09a10b1e013811f0f990b0e2f183d083df161c0f742bf8b7a065a157c587107a22c4400428b83da19e213dc07101f109ce608883e84bb15fc2c18806847b19d415f820683a70ccc0e9421f918e0f3a109c47d080108464e68a671422275463981ad155d081e20d820c83df2c0405782c283c711dc36b41bf847a15120c0c2a700c105ae0f78ba0829f008c4a4809b07a103ce13983c8819b015c0b540c780e201cc2ae40bf842a0e9412d83ce81470c44606404180fe01040518409081a15a42b784c11462252414182df0e05028e03f8a630083008425f80410812028c28581ff01e5028e03f80210082102420680cd030215bc2b180a305c2010c3bc884505c212fc0fb82211025028e543823d081a101420480bf0146031c0a783510afe16045b184950896229444b88a11062138410341818ad20102066c04108121b0c28a80cd061a12fc16f81f710b6204c0f68ba6819b010420484bf00fe008420285610a46060414180cd01c22d8a066c0410ac2008425f84090a4612d45338362818f14cc29b8a33158e033449e88fc81470a2c0df825c8083145c020807f004212fc16f80a30422031c2918551150e20f411f823d03c630141e841e397422e2c021827a818f0b7c03f8021008208f40638b3706ca078a108c0a300fe00840208b3706ca078c5c589a10422154413f421180fe00840f184bf03ee0b7c5c58213007626843b340a3897e0b7c03f8021008208f405f80a30a46031c1088b3703c508460fb800f150e08442b28b98818f21e45688b8b153e268444085710932175c3f740a380fe008402080a3017f12d441e855117420a2c51983a1158d028e03f8b4f00fe008411e8b7f097e2cd424e81b7055d010605182e100fe008425f80c70d8602fc10f8ba1166e010413dc451118e0b1a10fc4bf0a460d82063c0a305c200841b68021096a154428f857104f6304a051c4bf018e1b0c01082df014602fe10f83a7079a2e840118523017d028e03f802105be031c051883d0aa20a0c147857b16c60d8e5bf8362818f01fc5a782df06e2008425a85510a3e299c063437185be00841b6c8d901470c342478b35014621621b2c3a507910d86186885b01471c1c25f80a3174e0db41b28594818f12fc18680c706c108ce1198a3086df0e94008436d8b2a245c59c423d93ae15fc11e436588e21a9429886b0851724f4066828a86c32dfc1b0433b8816181a07fc50906f21402066c155019a060a05fc0bf01fd08b6454822c85172a1c29a823f0021097629a853314660a2a11ec3a714ce1d640af8bf88453003c19d41e386de)) (q (ReplayFast.packedGroup 6 0xdfc1b9875d020e20b44118225100602d46148ae714fa00b4218801300da08f43da843f10562fb440f82d30b1223a40fe84010c7502d64148c170eba007403683e908220dfc4168225100600b4083896e813b004c2478ba51055011e4d48992803b0edc00e8829024e1f9c2138c170eba2084023836b0ad220b2023c083008e005c00980330b4216643d5833f10460c844b64047802e004c1ac83730066208c2d085990f5500762048bd70ad215bc3814013802620a200dc5671031004e00d87e70202071c05c816d013a1e1c05a875d002601ec00e882700361f9c08080ff0ac215b4417881904da040c02385a7121a055c0c58bd91055040e1258253075a200a07fc0b900361f9c00e8827013a03fc081821f17fd040e417882d013a1e1c05a875d00f60074413801b0fce04040e88703150a207c0cf8157105503fe05a875d003a209c2b38a15103102e605a801d104e0dfc1b980b901f7159c38140e9849602ee1278253102e0b1440140b9803a209c2048821104620b40b6809d0f0e02d43ae801300f6006c3f3882f03a20f9444485f50bf216a42f68049008e28541df824b10321d5441288e3058a041c40f827503f2152c2928ae6816b00744138101133220a2059c0df01b602d4219409d80361f9c04e817f0f3602cc3ae81050f6a20a400e8bf1104d02ce00e88270202292c04fc3811051027600d87e7020201b40e285b90eba006c3f3810103461ed4082899b0f35007600d87e70202071c00e801b0fce0404036817f0f3602743ae8105161a1ed204ec5b90039023e5098570803b0074410404b8cea1ed2013c0810bbe012200ec10100da00741ac836900861d7200ec787003a006c3f38097078a0204013824b0bbe267a013c01b0fce025c1e28081004e05b42ef8336804f040400d81c30fcd0076013875d0f0e206402585ef004e1d7440c8787003a012e1e285ab0c02182c2dd804b1712092c1278803105e205c0ec8aa1050e090c41285250731007640c875d078a007400d87e70bee285411387670442023c3cd809d1046043c3da882906f203a409f83a9105d027619183d706921eac1a084a50999023e00d87e7020a20a43da808f10460de405c88cb001a02ec2728352811f0c8c1a084bf1556232a013c787013a00140138803013e20b4264808f173202cc411837b1051023e080808e8167006c3f383450a3a20a40e88791105610fc050c8cb0f69027e080806d00860e14414409d8202027204bc3db07b220bc3c8882a80370404036801b0eba025c3da8103120e1e6a04ec06d0075025e00d875d020201b404b8828813301b404bc97f126e20ac047838100f1023e0368042803706dc0808031021230d43cd8829015e0284415801b011e03ec07c81ef00e60d541b98078811f006c01881b7014220ac084879b186a02bc04181011046023c3ed8099012e037c2138a91104228bc00b832301b63044014878702e2061c61783c5104a0edc6148826812f06bc17a80af01f60ac43ed882b036e06140b681af103e01c40c980830062027404b803103b21d9c12c85da813300c40db825c811f00c40db80991869006e01881b71052028441581090f3630d404181010b0615f42c0808f0f0e004c04f82b105960a9c154881f1042006c1b6820b0506004c4158193010605c40c38825103e004c415809d04822fec125882f008e09e4484401b815e19d43ed8171030e20941958adb118e23a407f880317f6006c40b409f806206dc084879b12b630d2047c031036e0284084879b186a020c080808f123a06a43ed81af103e01c4014882b032602bc15882a70552036c0b68097013b205c13a82e7091a052a04bc24104b2096c3b3408f8b0215f4157406d98e620ac03687e7013e01e624c882680db31cc415807900de01ac03689af013a1e1c40c80b30f36023c2e880970496093c15188170fb606640f2824102e602a44b34097811e16ac035806d00de26bc3c3809f104e267c410408f81661e6c035806d00de26bc3c380970eba01e404785a3164204143da80b9105102ce035806d00de26bc3c380970eba004c03c857d0b06023c04f882701660c3419781db11d20c840fd81f5097e092c41083c5133e16c41a0432f812e02743b3430d813a025c0168766817302e44654307893220aa0a4c14901561ed2178c4530fb50abe08087ad18690a8e03c85810afa160c036824b049e0bc440b40e18bba1f9a050c7e701421d7203ccc73013e209c037882b09321f9c4148097013a1d7440c8079104628541bc83a906aa0384272407980d601b4037809f104e20ac24c87e7135e1e1c15182af104a01ac036806f013e209c24c87e7135e1e1c04b875d013a20641ec80790496094c1278803102e2a844da882f0a4a09b42d9854d0c1901e6035806d00de027c41384990fce26bc3c380970eba0f6404780790bbe16ea157c09f104e12643f3809d103201ac036806f135e1e1c04b875d07b20ca41dd82af060e169c2fe82b3890a0e5a157c09f104e0eec047807900da092c129824f1006205c4da852517690a8e1e28820850719d43ed4099820219d2047c829013e209c047882d06ce2082047c2a306b20ea4417809f104e0f6c151835900f201bc03588c7104220941a7836907720034004875d13f202640478a4d0fce20643c387b5050609b40c789088547) (q (ReplayFast.packedGroup 6 0x1d74043806d011e207c0cd869b012e250c5f28816811f0a3404740638236068c01280fc8093004c41080b50eba23e42d2860f0b46021c01e8787105202943da88cb0092068c00287db00c6066441583f30bb9018e1eb882100da16dc133807707ea20bc4bc826d102e0e5440c83b700c502961eb8013104202d43ae88f90b46021c036843f10562a2450687db04ce06542db40a180061e6c05280a7014102d601e8787105204c44af403d9052000c3cd803d0fb605cc00c8081016a0d644638a2e816b000c414879b007a1f6c0b9801901021d74410801f0026005c1db80b4810304c44cc403d905201243da88c1105600f4040843f104502061f08828807b20a402487b5118220ac0ce806d104e0064040816d087e0f6441183f1118e14441ac837b06f2099c47b803c809302dc465402780061e6c0d181a905e21f9a00cc8290172209c04080030f360064013882306f6231c41283bb0092169c2fe80ba81a70c1c3f340bb86f6231c412882710422a3422a848f090a20aa013c82700061e6c00c83d710420f141ad80268173209c009875d130a208205ac0030f361f6c0b9875d002620844c2882710520fa41f08619104628bc1bf8323164220b42cf85f317fa093204ec06d03950246001879b02ea006400987b5014e02442e080cb084e20a41c0844a8123000c3cd85ab14ea0efc410404b876e0e4c1e388210f0e02443ed8be100950246001879b0152229c18c404b809606b423188b68097208c025882a805b0fa4036802d013a1d72016c0b5104602e42cf85f307d201b4410841106fe20b4444882f0ace024440c8905062e00b205cc08300061e6c00a8031002628bc01940b5816a1d74001879b0fb60fa41c9806d08220d644538452816b0fa4036809d87021042048c281051a206418b881e809710fc025807b887e0a2c414404386f604c4021403b87ee2992016c1ab103d006e417826d1031005e590807b1255000e00b816d000600ec1ac801300361e1c01683830ada1d7440c80e9125900b6416800300361e1c00b816d104200ec1ac8013003a208c1918829182e1d74590892d0b3e092c2f989f5105e159c05d8818803b0dcc414401b802e000c410803b02fe05f43f385690ade1f6c0c6882d0ac62064417808904da089c18e809c802f005c001806d00360f1c610401b8006006c3ae8c171051006e00185690f0e006c01d835900262c842cf800d105a17cc0188003002e0fa44108703042e10240838567075e20bc12b888915b6208a00dc031003a2a7410b4017800600ec00e806d003602bc4a3882906fe045400b80dd005a085a00bc82100da006c4a3875d002e209401d8359002605b40488787164201ec1df892a8123006c4148825000600ec1b9882307ba0dfc416806d128e1d74410801302fe1f9c041859701f6074200dc0030076006c1bf882880371ed44128829000600ec1b9882307ba305c3ae882d104210fc41583ed003605b4070804787da208c009806d0106063c2f285970b3e07442e6861117c6099c40f807705fe06b40a387da8037000c01d837310460f7460b882d06b201b401e859f0be62cbc0e88be3103e011c3f381210035011e0938492807b1d740098b210e06085c4858786800720a4413803b002600f4093812b022a1f9c3ae87b50122208c1bc8821105a23e42cf85fd093220ac02380030fb5011e1fb8a89035a26544124003802623e42d085990b3e005c411818f011602ac05a81190c220f6c1ea882f104a264419580b90006073c008802d01a6200c0238a8a81730c9c22040b5802623e42cf85c305b601b41338303103e126441583f71091024601e81150f6a049c3f3882702561d7421f882b07ae022c01d8359002601b43a28821002e23e419185970b3e16842d285c30c1e26043c380910fb605f454483c91841024621e80ab05b6000c15284ab0aed011e03683b7078a30843c3403d803a113a01dcaf3003b20a400e8827084e01b42188821007a112401d83b7008e241c3ae4047808e004c043801711f216842d285990c1e1eac19f834310460c841928379104a20b456d861d099220bc401899109ee23a201ec03d076e02d201ec01d104e20840238427002600f40958090807b00744138821008e109c009806d007a02463ae801711f216842cc87ab067e208c19288c71049011e036835b06d2208c2d6875c8077208400e8827084e004c05a83590172208c191803b01221d7400b804711f10246224806d120d00ee41080b91046112403683c1078a0ee43c38091005230843f3816d02fa1f6c071803b0eb9038e0c6801311f2167c2e68499105624e43da843d08b22d1a05cc44906b220842188427002601b41bd83790eba20b4043801711f2167c2d085a50b9a166430780b9078a0ee43c38825012200a461088b906562b9456d87e702da05f4068845506261f6c5488983031a052205cc01306861874000850d105e154432140b5904200744138427002601b405a88230b5a231c3ae882506d2005c47c83b9064a011a05ac821003a209c213806d06b60c8c22880d5022a049c0958c210f6a1f9c3ae8787002e038c1e2804794b2168200ec06d003a02d40238969052e20ac4dd8829182e28bc0854047808e20a204ec82306ee1d72023c0b50862112404e8047137502d600e806d07d210444148c170892) (ReplayFast.packedGroup 6 0xe9c1cf83a317ba2fb45af4027874e009c3c9815f047e158c0278552804f0e9c6168c190a6e1ebc0dc401f88c62a6200cc0270032007c018805d00b600b423089aa80632dac00f402d88da160c3ca8c78804f0e7c00f8463074e009c4a081b314a20082013c0270746007c231802d11aa2d24008805b163208bc1e88231081215a420685e30ac606043728a510382112c16f81e0805b099412f805b0f45009e00f83a3073e002c0028bed1791007e1a68a990792119c210801900b62f2c02a834d080a006e23e80208033057c1e687dd03ba178a00bc1450f1606ec4d9845d090e122418d831f05fe09544d34015805202c40be80da80270fe41f78386800720a4001835900321d7400a8017104a004c1b98827004e2082001c01500360d3c1968003006a20a200dc82100321d7400a8017104a004c1f583f7104e20ac47c859f090a0e3a00cc829002a006c3f3806d0085005600d87e7002a068c414811b003602743f340159046006c3f3806d0f6a005421f882b105204c4249816d12be006c3f387870102006200ec2ef027100563ae801d0f6a208c00d87e7087e20ac0d38015132605da00ac0030f36005400b882510460f74009801f104e021c49d8032804f23e4043803c803f006c60087e6803b1ed4411801b0fce0074413843f180220aa00ec017104a0ee4410401b805a01e40168193002e2094001879b0026208400f801b105200741ac838106e61d7441180830066168c02c401d803a109c579401d80061e6c410801f005a005c4128013004e1f6c054816f08ae007406540279042005c41280030f36004c01381a90dfa1ed4053803b0f0e011c1db801b002e20944108325005a0f7c0c989310bfe0aca013c829004e00c422540478106039a018c0030bd610e2013c829036e005c0018031004e10e42bf81891526158c2a78533004100c6410801700da1d74023836b145e20b44b4856d12da19941878766804f20a44108017104a004c013840500461e1c1df8091023e1902013c01700da104401183ce803b29cc501401b80da006c3ae809f003a2de4411401d805a10fc03d80631051006e0338821002e209401683df0026006c1ac801d1046165c21f88290f6a0dfc0248027105a206448981d080372084018836b003500c6018882904ce000c410802d036e01b4025882307d625b403b8027026e20fc226404b8026019c00b882507be0d142cb843f0f6a012440c856703a2006a013c017104a06a452b8026809301b4135826d103e2574417401b905a15b42b0801a808f005c412802d07be000c3cd801300da005404180330b3e17cc2fe8a1704ce01dc1f783eb105e208c1948b2f090a15241cd403b877e25ca016c829105600b401d804700be0124025817680bf011c415803b002e2094016882307ba000c3cd806d07da10441db8821145e0d74147882d0ada158440c882f011209b449885a914ea012e0118786808f011c415404980061e6c0ba8018808f00ec023807d0106039c3c3404780920fb400b8825005a208c1ee83290076208402385c50b42000c3cd801f002601b4019875d051e24c4133804b0f6a029c07681810606207a025c1b100ed012600b8825005a208c1ee8329007620840238609104e022c55440478bfe005c412806d008e209c1f68411076e056c1cb40478bfe056c546403b802e2094016882307ba000c3cd801300da208401d83ed07020dfc3ae882d0106165c2f281d10b3e0644308826700ee06b40d887db0f6a05bc023403b9042005c412802d1046004c413808b077200ec1c2875d11f200dc2d2403b9042005c41288270772022c411882d00761f6c0d683950c1618242fb85ff12c62a340e88455122100ee413808b00061e6c009803b02de02a400f860b0b82032201dc017104a0ee41ca402d802e20940018013104200b4413808b00760d641bd875d11f200f62d2860f155100ee1fb834f065a000c01ac439089500b61fb8373069e3124225401780061e6c41480350fce00ec3c3817500320f8401d8787006a1f9c001879b02ea0064410801f1052004c01683b700961d745178016807700f41e38827006a1f9c1838049104600d43f3882900061e6c463803b06b20dec3ed875d02b6114a01dc1ad0075012601a87e7007a0f1c41383b7104202143ed818d011e025c032804900da099c03b81b3103e09e413a826b105e2064297825900be090a04bc003006a02140c1408f86b60f5c5c84085809201940d68a6480cb00f41e38827006a034a024c03d078e209c01a87e707e60c1a01ec03d0eba2694032803500062a240c1403d807a209c0248065006a1f9c001879b151216fc3ed4065806a1f9c01e8307104d018e04c87b4809320841ac835b118e208a01ec0350fce20a41f0802c806b20844148013007a1e1c02483e9078e2ffc30c882307020dfc3ae882d00c6099c2b1882f03a222241f2859700ca1d742fb85b7010a206401a875480c720a402483e9007a1e1c1e38bff104601b45068951105610fc3da4049904220a4009806d104e02d43ae808711f2167c2e680a10092208c1f8832b118e0de441680630f6a023c03b8a0d0a22062c0d2882b0fb6166c40f83d9119209e413a8305105e14bc0a684550769023e0098829104e02d4024882307e22b6c4638379105a018c3da88210eba23e42d18071104e)))) (q (q (ReplayFast.packedGroup 6 0x22fc1be8195015603b443b886b0b96022c01b40678812065a02ec58304a22ee202cc37305a900d620d88eb006a2a445d18162805b00b44aa40578c2e03e420f843880a31b0c1e488c700fd00f6001897c806b2fb40d58468804700f4529401d80ba304c01185c7003a114402e80230b8e007460986c303a631c403b8523006a159c08b404987f225aa01ec05100ae26dc153847d13a609bc0aa88fc807327ac14f845080470a6c119401d81aa0a1200dc8dd116229e200cc0130045005e0018315002e01c40d981b100320084577820f05ba15e426840178032004c001831511d6123c24b899300ea0fdc1fd87230076083c00b857f0af208344d182dd004100662c080168027004c24780070006276400c803d08da058400d85810af2091426b401b82c2000c26987d9169100664ec883b1355004e001801309a1005e00184d08027005c2c0801305e608c425684b10af215fc47780210032001c07a821a802f1604009803905e9004e00d8ad100e601bc00b83ef0026014c0e48003003a0094024829f089501260018b68803b1144012820280272b4400184d707f20fbc0378075095a12c42bc8a190716004c4b28135058d005e2bf8a9908ce006c56882b100e601bc03a8581095a000c125801706220fac633857102ce0dd449180b702aa02c40e48025166a050200bc57f08ce2b440378003062a0ff42b78407080a014c15e801d09ae000c4a480168037160425685790afe2a64001831512962df4233801b128215c4010830908fa02f404a809b04ca098400e8017802e1b8402c401b80d6006a011c6b70ca62bdc374401783e2112c2288363010e05940424003848e000c29086c30cba0b34366400380462a040018023099e2f52001c0230006005c0e681f103e6148428d806713620b941b08219029e2ee40f1844b18f20124036808105c6037c03d408186c2224c5d1848309360ffc38586c280db06dc3a58263094217741ff846903420f42024c44b03c6030c024820d134601b42418467073e1d4c449874b135e0b0a036c49d093606dc1ff889305c601b2033c51b0046005c0e685210112123c1db81f1097e04cc1b18433029e0d442288101024e31340968b3506421ddc3f6886510da020c40a4017800607341db80230a42146c25f8007054e024404b8949011e005c225808108a1005e2478b350f0621ec44d888d0ff2020c17183250202296c1b4835f00cd000e0108099039a146c31a80030d521b6c35a8c5f0cb1000e290802303e602640e686350a362a9c16f80030402005c05f8451009d005e15d81e30b2a1a7c351864f002e1a9204cc0e50041025e20683c88123001c0168a99073a1b94248408f8e96098c28881c9077a0e32011cb450a42008c28d856b011a044c50f825e811b1144046844a8113078c03e86df0dae1ae432e8017802e29fa01dc1cd007500e60aa8038810f10744ac407f80fe1c2a042c94d1691018e031801f01dd02061e48569053d01fe09680c480f7113c3ce4079804e10ea02cc10b091e0004450403b82a600e2007c07f0042010401d807b001e01e400f803b0d1211e428a8338801f2d8c2bf841f08361074007830b019a0042026c929009a229a01dc059008201fc010807b007602145ab807f00822d3c04086ed0c7206f44f040818a8208742ca405980fe01ec01d8021003e0204043823900b1020601d807f02860204010807b010a0104494871e810301fc010807b007602142a0847901122d3c11c82e101ee021c0a189290102191a044c07f004201ec01d8085003e01640a189290d2901660428087047e022402c88df0cf1022606c89c10b062d3c469408785f2021c2c189c0810f0bdc17c82fb05420ab44728058807700ec2a080870b1e1fd2043c69f007611e42a0807f00f62d3c170863d01ee020607587430b2900ee02080810d5a1294010852500fe05b4020801f0de20bf417482eb057230cc13e81d50832174c01d408180f6010403f802f0dfe1bbc5a785730c8901ee28b81e300f215042658a23067a02042c6807b004201fc5e181590d9d01ee2a084cb067a01ea040c1e30b2901ee51286ae80f30104366404d82860e4c10a401f80f2020400f80d5169e1b0c01786e7068e313c4ed86de803f021c03c83b70102150c1258637147e2dcc14c8293005e1b9c534807b08e21b7c0df801f0d721ba441c804d0602151c19285b480f301e432e408780f2197404085430496043436688470d72151404284750dbd021620d8223139627045ad40818496078c03c85430cba1b5c2ca858d0b1e1b7c35c8b61037e1b32026c6e9009a017a03cc1ed00f101ee03d807d971a1b7a03dc41b0b2a162c5ba86e880f305b403f80250a8611ec51140778bf60992007c00f097a08dc29a8c590a7101b606287490c7d019e44a8b9b1139019628f82be80c706f40dd861e80bf1ba4000876280b3009c56c404f816610ea025c3a713562732016c02d0581012621180c0808f15e41644043855625c201ec3f3059d00ee0ca8b46806b305415b40338aa231c2018c0bd04fd00b6003813c804f112431b401f946e106c4ed801513a9006615382b4800f0064013802d0042001c15388d1003e009c0168007003200841538249037e0f241e785690ade178c2de802b1646236c2834027874e009c0af8234805b00640df88fb1532) (ReplayFast.packedGroup 5 0x6c00a8041001600441d38007003a2e841ab806918f227544e682110096268c475857900ea23bc16e4011802a006c00586df009a004200ec2371831006e0058015097e08a436f8ac90dae00bc00e401580be07ac374853b0016129c078858b08fe1972008c65d139e1ae2006c84d0b29002e00f86808013002436f89550726229a004c2ed0042102400483d10062298c4af800d032e009c02d83c9001605ec0978015015e0b8c0e38037073e001c103803500e209a2005c03100120f444af800d032e01641c580270792298c0b589db02d6002c139805b12be0b8c0e3874901f201cc1da836f0abe31c2006c00d00120f4402d83c914c600c4139805d002212d401982768023013c4af88cd076a0e2c03983f500ae004421c8b2b02f5004621882e31602139c399400d80120f4402a805b0792298c01889db08362f4c1cf8b3f0022084c1718035012500260048bd313b6304c0148bb912aa0e7c480803112be279c01388d908360edc1ac801517ea120c49c82070316243c068806105c6031c3bd8b73027e127a004c031003600ac0048c1312aa23341da829d071618c4037802703ee0034014843111ea0344023400d8062006c4aa8009076a01cc02b8439005a0b8c1444009907e304c1998027083a0024006802b003600c44aa8271119a07e41c5804785c624042b5803705a21d9a01bc48f015900ae018895f1825006e00d83c9074a00c41e8895f005610cc21c8029062601641c5855f027614d405782e3008d00ae00d83c9074a00c41e8895f0afe14d40158431009100ae01883d1006e00ac0bd81d703fd00de1e8857f003614d41e483a500ba0e8426a806500620f444af81c700c60b8c2b2803680cb15fc03c857b00620f444af833b166e05ec4bd81e905c608141c481bd006f1f943a782210fd1006e01b8439083e15ec1e483a1006201940bd86c100ce006c17188f08037090413d801a80cf11f446e406583be07fa01bc3c907a20e94018895f005200dc219831300b20e2c50f803112be24d42b582e30ecd00de1e8803112be10c40cb851f072100c62248b4f169a033c21980d70af6160c032822d08120f441e48037047614bc11b85bd121e2cf40188196806f019420483d1169a035c22483330866033c5a7813b006e16f4024c37100920e4201bc0650812112441e80f30a1600da032c40900ce2d3c2248c1300ca0472033c449169e10cc1998b4d1386059403384090792065c1da8129022201d403980a280cf11244e18a0b0866160c2bf857b041205744aa4037969e2d3406789c308920ccc0b2816901ae040415883b700ce04a4088812310fa1f8443187c50fd6)) (q (ReplayFast.packedGroup 3 0x2240bc81430455002600480030071004e00c8b508023001c0068013001f2c1c3744001801a001c00081cd036a1c72000c00d048e014c0038001052a2d42000c00d084e091c0298021000200ec63386df0fe200fc02181431251001e006800705ae06d40f14007800e194c16b4007801e01f42ca80070d6d003e0f18b8f0dbe0034004841b086610e40468451029e0a7c2b48050801b1b8c005c01b002a002c20d800c8017003c008801d02a2002c00d8c09001b1e9c36f400b8016006c35b81e68017002c00e801102a2008c00d854108f2003200ec025003607ac09281e6803700443664015801e004401283348023) (q (ReplayFast.packedGroup 1 0x2c3718001007a1a0416c865c80030034003859300020044009800f0012000c18a80170dae197462b81bb06ca001418f83ff052215c45ce8261008a) (ReplayFast.packedGroup 0 0x6000461d800c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19607 : (runProg 6 (evenMask 217) (s19607,get4 s19607 0) p19607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h44 h48 h63 h64 h84 h90 h98 h107 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u32 := (R (R (R (R (R Z5351 u26 26) u63 63) u90 90) u96 96) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u60 := (R (R (R (R (R Z5417 u26 26) u63 63) u90 90) u124 124) u127 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u59 := (R u60 (R u57 (R u43 Z3021 43) 57) 60)
  have u188 := (R (R u60 (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s19607 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z7490,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u20 Z926 20),(R u48 Z2041 48),Z3665⟩,⟨⟨(R u7 Z338 7),(R Z7766 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1165 71),(R u62 Z2368 62),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z546,(R u32 Z1556 32),Z2661,(R (R Z5541 u63 63) u127 127)⟩,⟨(R Z700 u110 110),Z1862,(R u121 Z2962 121),(R Z6874 u44 44)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7589 u28 28) u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z982 20),(R u121 Z2126 121),(R (R Z4735 u26 26) u90 90)⟩,⟨⟨(R u71 Z370 71),(R Z7849 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1235,(R (R (R u48 (R Z2480 u44 44) 48) u64 64) u176 176),(R (R Z5316 u26 26) u90 90)⟩,⟨Z582,Z1659,(R u120 Z2704 120),Z5738⟩,⟨(R u71 Z733 71),Z1900,Z3352,(R Z7163 u44 44)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z7688 u28 28),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R Z1070 u69 69),(R (R (R (R u43 Z2210 43) u44 44) u59 59) u171 171),Z4849⟩,⟨Z436,Z1372,Z2563,(R (R Z5359 u26 26) u90 90)⟩,⟨Z598,Z1735,(R u62 Z2789 62),(R (R Z5865 u63 63) u127 127)⟩,⟨Z795,Z1935,Z3415,Z7242⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z7743 u28 28) u98 98),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1126 u94 94) u118 118),Z2334,Z5006⟩,⟨(R Z490 u90 90),(R (R (R Z1445 u84 84) u96 96) u124 124),Z2632,(R (R Z5404 u26 26) u90 90)⟩,⟨Z644,Z1824,(R u120 Z2910 120),(R Z6814 u44 44)⟩,⟨(R u65 Z851 65),(R u7 Z1993 7),Z3525,(R (R Z7358 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7512 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u120 Z2068 120),Z3690⟩,⟨⟨(R u7 Z342 7),(R (R Z7799 u44 44) u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1172 71),(R u48 Z2405 48),(R (R Z5257 u63 63) u127 127)⟩,⟨Z557,Z1590,Z2665,(R (R Z5576 u63 63) u127 127)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z1866 u98 98),(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7593 u28 28) u44 44),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1023,Z2141,Z4747⟩,⟨(R u1 Z392 1),(R u121 Z1276 121),(R u57 Z2518 57),(R (R Z5322 u26 26) u90 90)⟩,⟨Z586,(R u1 Z1672 1),(R Z2741 u181 181),(R (R Z5749 u63 63) u127 127)⟩,⟨(R u71 Z742 71),Z1911,Z3373,(R Z7192 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7714 u44 44),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1075 u69 69),Z2283,Z4889⟩,⟨(R Z461 u26 26),Z1378,Z2576,(R (R Z5367 u26 26) u90 90)⟩,⟨(R Z621 u5 5),(R Z1788 u3 3),Z2838,(R Z6738 u28 28)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z1971 u98 98) u110 110) u118 118),Z3428,(R Z7255 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7749 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1135 7),(R (R Z2344 u110 110) u125 125),(R (R Z5046 u63 63) u127 127)⟩,⟨(R u43 Z500 43),(R (R Z1469 u30 30) u157 157),Z2645,(R (R (R (R Z5414 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R Z650 u69 69),Z1831,(R u128 (R u120 Z2921 120) 128),(R Z6835 u44 44)⟩,⟨Z859,(R u71 Z2007 71),Z3613,(R Z7434 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z7527 u28 28) u44 44),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z967 u67 67) u84 84),(R Z2078 u112 112),Z3756⟩,⟨⟨(R u71 Z362 71),(R Z7823 u44 44),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R (R Z2449 u107 107) u112 112),(R (R Z5276 u63 63) u127 127)⟩,⟨Z574,(R (R Z1603 u96 96) u127 127),(R u60 Z2674 60),Z5693⟩,⟨(R u7 Z713 7),(R Z1870 u98 98),(R u62 Z3181 62),(R Z7032 u44 44)⟩⟩,⟨⟨⟨Z141,(R Z7628 u44 44),Z141,Z141⟩,Z1051,Z2166,(R (R Z4787 u26 26) u90 90)⟩,⟨(R u65 Z418 65),Z1341,(R u121 Z2541 121),(R (R Z5332 u26 26) u90 90)⟩,⟨Z590,(R u65 Z1703 65),Z2764,(R (R Z5782 u63 63) u127 127)⟩,⟨(R u71 Z749 71),(R Z1921 u69 69),Z3380,Z7201⟩⟩,⟨⟨⟨Z287,(R (R Z7733 u28 28) u98 98),Z287,Z287⟩,Z1082,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z4940 u26 26) u90 90)⟩,⟨Z473,Z1387,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z5376 u26 26) u90 90)⟩,⟨Z628,(R Z1814 u67 67),(R u120 Z2852 120),Z6793⟩,⟨(R u1 Z814 1),(R (R (R Z1976 u98 98) u110 110) u118 118),Z3445,(R Z7274 u44 44)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7753 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R u62 (R u48 Z2351 48) 62),(R (R Z5194 u26 26) u90 90)⟩,⟨Z522,Z1490,Z2651,(R (R Z5463 u63 63) u127 127)⟩,⟨Z654,(R (R Z1842 u44 44) u164 164),(R u120 (R Z2927 u118 118) 120),(R Z6841 u28 28)⟩,⟨Z897,(R u71 Z2016 71),Z3641,(R Z7452 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7578 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z974 20),(R u57 (R u43 Z2095 43) 57),Z3854⟩,⟨⟨(R u71 Z366 71),(R Z7829 u44 44),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1196 32),(R u48 Z2463 48),(R (R Z5302 u63 63) u127 127)⟩,⟨Z578,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u60 (R u20 Z2686 20) 60),Z5711⟩,⟨(R u7 Z720 7),(R Z1894 u5 5),Z3319,(R Z7078 u44 44)⟩⟩,⟨⟨⟨Z185,(R (R Z7663 u44 44) u98 98),Z185,Z185⟩,Z1058,(R (R (R Z2187 u98 98) u110 110) u122 122),Z4802⟩,⟨(R u65 Z427 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2548 121),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z594,Z1724,(R (R Z2770 u118 118) u125 125),(R (R Z5834 u63 63) u127 127)⟩,⟨(R u48 (R u32 Z768 32) 48),Z1925,Z3386,Z7231⟩⟩,⟨⟨⟨Z291,(R Z7738 u28 28),Z291,Z291⟩,Z1105,(R Z2316 u173 173),(R (R Z4947 u26 26) u90 90)⟩,⟨Z484,Z1391,Z2613,(R (R Z5391 u26 26) u90 90)⟩,⟨Z635,Z1818,(R u120 Z2858 120),Z6804⟩,⟨(R u65 Z843 65),(R u7 Z1986 7),Z3496,(R Z7303 u44 44)⟩⟩,⟨⟨⟨Z334,(R Z7761 u28 28),Z334,Z334⟩,(R u7 Z1149 7),(R u62 (R u48 Z2362 48) 62),(R (R Z5200 u26 26) u90 90)⟩,⟨(R (R Z541 u67 67) u107 107),(R (R Z1498 u94 94) u125 125),Z2657,(R (R Z5502 u63 63) u127 127)⟩,⟨(R (R Z676 u30 30) u142 142),Z1852,(R u121 Z2955 121),(R Z6846 u28 28)⟩,⟨(R Z913 u84 84),(R u71 Z2022 71),Z3649,(R Z7483 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z7491 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z943 u3 3),(R Z2053 u56 56),Z3668⟩,⟨⟨(R u7 Z339 7),(R Z7770 u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1167 71),Z2401,Z5216⟩,⟨Z547,(R u32 Z1558 32),Z2662,(R (R Z5550 u63 63) u127 127)⟩,⟨(R (R Z701 u94 94) u110 110),Z1863,(R u121 Z2963 121),(R Z6878 u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7590 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z983 20),(R u121 Z2128 121),Z4740⟩,⟨⟨Z386,(R Z7850 u44 44),Z386,Z386⟩,(R u57 Z1248 57),Z2507,(R (R Z5317 u26 26) u90 90)⟩,⟨Z583,(R u1 Z1663 1),(R (R Z2716 u84 84) u124 124),Z5739⟩,⟨(R u71 Z736 71),Z1902,Z3353,(R Z7167 u44 44)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z7693 u28 28) u44 44),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,(R Z1072 u69 69),(R (R (R (R u43 Z2212 43) u44 44) u59 59) u171 171),Z4854⟩,⟨Z440,Z1373,Z2566,(R (R (R (R Z5362 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z599,Z1738,(R u62 Z2790 62),(R Z6195 u28 28)⟩,⟨(R Z805 u96 96),Z1936,Z3422,Z7247⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R (R Z7744 u28 28) u44 44) u98 98),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1127 u94 94) u118 118),Z2336,(R (R Z5011 u63 63) u127 127)⟩,⟨(R Z491 u90 90),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z2637 u59 59) u179 179),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R Z646 u69 69),Z1825,(R u128 (R u120 Z2912 120) 128),Z6816⟩,⟨(R u65 Z853 65),(R u7 Z1995 7),Z3608,(R Z7359 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7518 u44 44),(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z2069,Z3691⟩,⟨⟨(R u7 Z343 7),(R (R Z7808 u44 44) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1174 71),(R u48 (R u43 Z2408 43) 48),Z5262⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1591,Z2666,(R (R Z5580 u63 63) u127 127)⟩,⟨Z705,(R Z1867 u98 98),(R u62 (R u57 Z3129 57) 62),(R (R Z6997 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7594 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1032,Z2145,(R (R Z4750 u63 63) u127 127)⟩,⟨(R u1 Z398 1),(R u121 Z1277 121),(R u57 Z2522 57),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z587,(R u65 Z1698 65),(R Z2744 u181 181),(R (R Z5767 u63 63) u127 127)⟩,⟨(R u71 Z745 71),Z1914,Z3375,Z7195⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7727 u44 44),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R Z4921 u26 26) u90 90)⟩,⟨Z462,Z1379,(R (R Z2581 u58 58) u178 178),(R (R Z5368 u26 26) u90 90)⟩,⟨(R Z623 u5 5),Z1794,(R Z2848 u56 56),(R Z6754 u28 28)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z1973 u98 98) u118 118),Z3430,(R Z7256 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z7750 u28 28) u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R (R Z2345 u110 110) u125 125),(R (R Z5050 u63 63) u127 127)⟩,⟨(R u43 Z503 43),(R (R Z1470 u30 30) u157 157),Z2646,Z5423⟩,⟨(R Z651 u69 69),Z1834,(R u128 (R u120 Z2922 120) 128),Z6837⟩,⟨Z864,(R u71 Z2010 71),Z3632,(R (R Z7449 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7529 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z968 u67 67) u84 84),Z2083,Z3823⟩,⟨⟨(R u71 Z363 71),Z7824,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 Z1184 32),(R (R (R Z2450 u107 107) u112 112) u127 127),Z5286⟩,⟨Z575,(R (R Z1604 u96 96) u127 127),(R u60 (R u20 Z2675 20) 60),(R (R Z5697 u63 63) u127 127)⟩,⟨(R u7 Z714 7),Z1871,(R u62 Z3191 62),Z7034⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z7643 u28 28),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1053,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R Z4788 u26 26) u90 90)⟩,⟨(R u65 Z421 65),Z1352,(R u121 Z2542 121),(R (R Z5334 u26 26) u90 90)⟩,⟨Z591,(R u65 Z1704 65),(R (R Z2766 u118 118) u125 125),(R (R Z5785 u63 63) u127 127)⟩,⟨(R u71 Z751 71),(R Z1922 u69 69),Z3382,(R Z7205 u28 28)⟩⟩,⟨⟨⟨Z288,(R Z7735 u28 28),Z288,Z288⟩,Z1088,(R (R Z2294 u112 112) u124 124),(R (R Z4941 u26 26) u90 90)⟩,⟨Z477,Z1388,(R (R Z2608 u118 118) u122 122),(R (R Z5377 u26 26) u90 90)⟩,⟨Z629,(R (R Z1815 u67 67) u107 107),(R u120 Z2854 120),Z6795⟩,⟨(R u1 Z817 1),Z1977,Z3446,Z7281⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7755 u28 28) u44 44),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R u62 Z2354 62),(R (R Z5196 u26 26) u90 90)⟩,⟨Z525,(R (R Z1495 u94 94) u125 125),Z2652,(R (R Z5487 u63 63) u127 127)⟩,⟨Z657,Z1849,(R u57 Z2942 57),(R Z6843 u28 28)⟩,⟨Z909,(R u71 Z2018 71),Z3642,(R (R Z7464 u44 44) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7584 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u20 Z976 20),(R u121 Z2115 121),Z3866⟩,⟨⟨(R u71 Z367 71),(R Z7837 u44 44),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1212 120),(R (R (R u48 (R Z2475 u44 44) 48) u64 64) u176 176),(R (R Z5306 u63 63) u127 127)⟩,⟨Z579,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R u120 Z2693 120),Z5712⟩,⟨(R u7 Z722 7),(R Z1897 u5 5),Z3326,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z7669 u44 44),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1062,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R Z4812 u63 63) u127 127)⟩,⟨(R u65 Z428 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2550 121),(R (R Z5352 u26 26) u90 90)⟩,⟨Z595,Z1726,(R u62 Z2777 62),Z5853⟩,⟨(R u48 (R u32 Z774 32) 48),Z1928,Z3388,Z7232⟩⟩,⟨⟨⟨Z292,(R Z7739 u28 28),Z292,Z292⟩,Z1108,(R Z2318 u173 173),(R (R Z4948 u26 26) u90 90)⟩,⟨(R Z487 u90 90),Z1392,Z2619,(R (R Z5392 u26 26) u90 90)⟩,⟨Z637,Z1819,Z2863,Z6807⟩,⟨(R u65 Z845 65),(R u7 Z1987 7),Z3505,(R Z7322 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7763 u28 28) u44 44),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1158 71),(R u62 (R u48 Z2364 48) 62),(R (R Z5202 u26 26) u90 90)⟩,⟨(R (R Z543 u67 67) u107 107),Z1553,Z2658,(R (R Z5505 u63 63) u127 127)⟩,⟨Z680,Z1853,(R u121 Z2956 121),(R Z6847 u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),(R u71 Z2023 71),Z3651,(R Z7484 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7497 u44 44),(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u120 Z2059 120),Z3670⟩,⟨⟨(R u7 Z340 7),(R Z7791 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1169 71),(R u48 (R u43 Z2402 43) 48),(R (R Z5221 u63 63) u127 127)⟩,⟨Z548,Z1564,Z2663,Z5562⟩,⟨(R (R Z702 u94 94) u110 110),Z1864,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6879 u44 44)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7591 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z986 20),(R Z2131 u107 107),Z4743⟩,⟨⟨Z387,(R Z7851 u44 44),Z387,Z387⟩,(R u57 Z1250 57),(R u57 Z2509 57),(R (R Z5319 u26 26) u90 90)⟩,⟨Z584,(R u1 Z1666 1),Z2719,(R (R Z5742 u63 63) u127 127)⟩,⟨(R u71 Z739 71),Z1903,Z3359,Z7170⟩⟩,⟨⟨⟨Z247,(R Z7695 u28 28),Z247,Z247⟩,(R Z1073 u69 69),(R (R (R (R u43 Z2213 43) u44 44) u59 59) u171 171),(R (R Z4858 u63 63) u127 127)⟩,⟨Z447,Z1374,Z2572,(R (R Z5363 u26 26) u90 90)⟩,⟨Z609,Z1765,(R u62 Z2792 62),(R Z6411 u28 28)⟩,⟨(R Z806 u112 112),Z1937,Z3424,(R (R Z7253 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z7745 u28 28) u98 98),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1128 u94 94) u118 118),Z2339,Z5013⟩,⟨(R Z492 u90 90),Z1447,Z2642,(R (R Z5408 u26 26) u90 90)⟩,⟨(R Z647 u69 69),Z1828,(R u128 (R u120 Z2913 120) 128),Z6824⟩,⟨(R u65 Z854 65),(R u7 Z1996 7),Z3610,(R Z7401 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7520,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z964 u67 67) u84 84),(R u120 Z2072 120),Z3694⟩,⟨⟨(R u7 Z344 7),(R (R Z7812 u44 44) u98 98),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1175 71),(R u43 Z2412 43),Z5264⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1601 u96 96) u127 127),(R u60 Z2668 60),(R (R Z5662 u63 63) u127 127)⟩,⟨(R u7 Z707 7),(R Z1868 u98 98),(R u62 (R u57 Z3130 57) 62),(R Z6998 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7595 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1044 u5 5),(R (R (R Z2157 u44 44) u58 58) u170 170),(R (R Z4768 u26 26) u90 90)⟩,⟨(R u1 Z402 1),(R u121 Z1279 121),(R u121 Z2535 121),(R (R Z5329 u26 26) u90 90)⟩,⟨Z588,(R u65 Z1700 65),Z2757,Z5775⟩,⟨(R u71 Z746 71),(R Z1919 u69 69),Z3376,Z7196⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z7728 u44 44),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1077,(R (R Z2290 u107 107) u112 112),(R (R Z4936 u63 63) u127 127)⟩,⟨Z467,Z1381,(R (R Z2582 u58 58) u178 178),(R (R (R (R Z5372 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R Z625 u5 5),Z1797,(R (R Z2849 u56 56) u63 63),Z6774⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z1974 u110 110) u118 118),Z3441,Z7262⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7751 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),(R (R Z2346 u110 110) u125 125),(R (R Z5053 u63 63) u127 127)⟩,⟨(R Z514 u3 3),(R (R Z1472 u30 30) u157 157),Z2647,Z5456⟩,⟨Z652,Z1837,(R u120 Z2923 120),(R Z6839 u28 28)⟩,⟨(R u20 Z877 20),(R u71 Z2012 71),Z3633,(R Z7450 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7562 u44 44),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z971 20),(R u57 (R u43 Z2086 43) 57),Z3824⟩,⟨⟨(R u71 Z364 71),(R Z7827 u44 44),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u32 (R u20 Z1193 20) 32),(R (R Z2451 u112 112) u127 127),(R (R Z5291 u63 63) u127 127)⟩,⟨Z576,(R Z1605 u127 127),(R u60 Z2680 60),(R (R Z5701 u63 63) u127 127)⟩,⟨(R u7 Z716 7),Z1879,(R (R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64) u190 190),(R Z7043 u28 28)⟩⟩,⟨⟨⟨Z180,(R (R Z7648 u28 28) u44 44),Z180,Z180⟩,Z1054,(R (R Z2185 u110 110) u122 122),(R (R Z4794 u26 26) u90 90)⟩,⟨(R u65 Z422 65),Z1355,(R u121 Z2544 121),(R (R Z5335 u26 26) u90 90)⟩,⟨Z592,(R Z1706 u98 98),(R (R Z2767 u118 118) u125 125),(R (R Z5827 u63 63) u127 127)⟩,⟨Z754,(R Z1923 u69 69),Z3384,(R Z7217 u28 28)⟩⟩,⟨⟨⟨Z289,(R Z7736 u28 28),Z289,Z289⟩,Z1092,Z2295,(R (R Z4944 u26 26) u90 90)⟩,⟨Z479,Z1389,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z5378 u26 26) u90 90)⟩,⟨Z631,(R (R Z1816 u67 67) u107 107),(R u120 Z2855 120),(R Z6796 u28 28)⟩,⟨(R u1 Z823 1),(R u7 Z1981 7),Z3447,(R Z7289 u44 44)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7756 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R u62 Z2356 62),(R (R Z5197 u26 26) u90 90)⟩,⟨Z531,(R (R Z1496 u94 94) u125 125),Z2655,Z5495⟩,⟨Z663,Z1850,(R u57 Z2945 57),(R (R Z6844 u28 28) u44 44)⟩,⟨(R (R Z911 u84 84) u90 90),(R u71 Z2019 71),Z3644,(R Z7466 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7586,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z977 20),(R u121 Z2117 121),Z3868⟩,⟨⟨(R u71 Z368 71),(R Z7843 u44 44),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1224 120),(R (R (R u48 (R Z2477 u44 44) 48) u64 64) u176 176),(R (R Z5309 u63 63) u127 127)⟩,⟨Z580,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2695,(R (R Z5716 u63 63) u127 127)⟩,⟨(R u7 Z723 7),Z1898,Z3328,(R (R Z7133 u28 28) u44 44)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7678 u44 44),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1064,(R u43 Z2204 43),(R (R Z4825 u63 63) u127 127)⟩,⟨(R u65 Z430 65),Z1368,(R u121 Z2551 121),(R (R Z5353 u26 26) u90 90)⟩,⟨Z596,Z1729,(R u62 Z2780 62),(R (R Z5856 u63 63) u127 127)⟩,⟨(R u48 (R u32 Z777 32) 48),Z1930,Z3390,Z7236⟩⟩,⟨⟨⟨Z293,(R Z7740 u28 28),Z293,Z293⟩,Z1114,(R Z2320 u173 173),(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z488,Z1393,Z2620,(R (R Z5393 u26 26) u90 90)⟩,⟨Z638,Z1821,(R Z2877 u127 127),(R Z6808 u28 28)⟩,⟨(R u65 Z847 65),(R u7 Z1990 7),Z3522,(R Z7349 u44 44)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7764 u28 28) u44 44),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1161 71),(R u62 Z2365 62),(R (R Z5203 u26 26) u90 90)⟩,⟨(R (R Z544 u67 67) u107 107),(R u32 Z1554 32),Z2659,(R (R Z5531 u63 63) u127 127)⟩,⟨Z683,Z1854,(R u121 Z2957 121),(R (R Z6859 u44 44) u98 98)⟩,⟨(R Z915 u90 90),Z2024,Z3661,(R Z7485 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7499,(R u65 Z22 65),(R u65 Z22 65)⟩,Z956,(R u120 Z2062 120),Z3689⟩,⟨⟨(R u7 Z341 7),(R Z7793 u44 44),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1171 71),(R u48 Z2403 48),(R (R Z5234 u63 63) u127 127)⟩,⟨Z551,(R Z1579 u63 63),Z2664,(R (R Z5565 u63 63) u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z1865 u98 98),(R u121 Z3059 121),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7592 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z989 20),Z2136,Z4745⟩,⟨(R u1 Z389 1),(R u121 Z1274 121),(R u57 Z2512 57),(R (R Z5321 u26 26) u90 90)⟩,⟨Z585,(R u1 Z1668 1),Z2735,(R (R Z5746 u63 63) u127 127)⟩,⟨(R u71 Z740 71),Z1905,Z3372,Z7190⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z7708 u44 44) u98 98),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1074 u69 69),(R (R (R (R u43 Z2214 43) u44 44) u59 59) u171 171),(R (R Z4882 u63 63) u127 127)⟩,⟨Z453,Z1376,Z2573,(R (R Z5365 u26 26) u90 90)⟩,⟨(R Z620 u5 5),(R u43 Z1773 43),Z2837,(R (R Z6555 u28 28) u44 44)⟩,⟨(R (R Z807 u96 96) u112 112),Z1954,Z3427,(R Z7254 u28 28)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z7746 u28 28) u98 98),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1129,(R (R Z2342 u110 110) u125 125),(R (R Z5020 u63 63) u127 127)⟩,⟨Z493,Z1461,Z2643,(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R Z649 u69 69),Z1830,(R u120 Z2914 120),(R Z6829 u28 28)⟩,⟨(R u65 Z856 65),(R u7 Z1997 7),Z3611,(R Z7413 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7522 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z966 u67 67) u84 84),(R u120 Z2075 120),Z3696⟩,⟨⟨(R u71 Z361 71),(R (R Z7813 u44 44) u98 98),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z5267 u63 63) u127 127)⟩,⟨Z573,(R (R Z1602 u96 96) u127 127),(R u20 Z2670 20),(R (R Z5686 u63 63) u127 127)⟩,⟨(R u7 Z710 7),Z1869,(R u62 (R u57 Z3131 57) 62),(R Z6999 u28 28)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z7596 u28 28),(R Z87 u98 98),(R Z87 u98 98)⟩,(R Z1046 u5 5),(R (R (R Z2159 u44 44) u58 58) u170 170),(R (R Z4785 u26 26) u90 90)⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),(R u121 Z2538 121),(R (R Z5330 u26 26) u90 90)⟩,⟨Z589,(R u65 Z1701 65),Z2761,(R (R Z5778 u63 63) u127 127)⟩,⟨(R u71 Z748 71),(R Z1920 u69 69),Z3378,Z7200⟩⟩,⟨⟨⟨Z286,(R Z7729 u44 44),Z286,Z286⟩,Z1079,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z4937 u26 26) u90 90)⟩,⟨Z470,Z1384,Z2590,(R (R Z5374 u26 26) u90 90)⟩,⟨Z626,(R (R Z1813 u67 67) u107 107),(R (R Z2850 u56 56) u63 63),(R Z6783 u28 28)⟩,⟨Z811,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3443,(R Z7266 u98 98)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7752 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1141 7),(R Z2347 u125 125),(R (R Z5193 u26 26) u90 90)⟩,⟨Z520,Z1487,Z2649,Z5459⟩,⟨Z653,(R (R Z1839 u44 44) u164 164),(R u128 (R u120 Z2924 120) 128),(R (R Z6840 u28 28) u98 98)⟩,⟨(R Z889 u26 26),(R u71 Z2013 71),Z3635,(R Z7451 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7568 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z973 20),(R u57 Z2089 57),Z3825⟩,⟨⟨(R u71 Z365 71),(R Z7828 u44 44),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u20 Z1194 20),(R (R (R Z2452 u107 107) u112 112) u127 127),Z5299⟩,⟨Z577,(R u32 Z1614 32),(R u60 (R u20 Z2681 20) 60),(R (R Z5704 u63 63) u127 127)⟩,⟨(R u7 Z719 7),(R Z1893 u5 5),Z3318,(R Z7072 u28 28)⟩⟩,⟨⟨⟨Z182,(R Z7650 u28 28),Z182,Z182⟩,Z1056,(R (R Z2186 u98 98) u122 122),(R (R (R (R Z4798 u26 26) u63 63) u90 90) u127 127)⟩,⟨(R u65 Z424 65),Z1358,(R u121 Z2547 121),(R (R Z5336 u26 26) u90 90)⟩,⟨Z593,Z1723,(R (R Z2769 u118 118) u125 125),(R (R Z5831 u63 63) u127 127)⟩,⟨Z758,Z1924,Z3385,Z7227⟩⟩,⟨⟨⟨Z290,(R (R Z7737 u28 28) u44 44),Z290,Z290⟩,Z1103,Z2310,(R (R Z4946 u26 26) u90 90)⟩,⟨Z481,Z1390,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z632,(R (R Z1817 u67 67) u107 107),(R u120 Z2857 120),(R Z6802 u44 44)⟩,⟨(R u65 Z840 65),(R u7 Z1984 7),Z3449,Z7290⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7759 u28 28) u44 44),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u7 Z1148 7),(R u62 (R u48 Z2360 48) 62),(R (R Z5198 u26 26) u90 90)⟩,⟨(R Z540 u67 67),(R (R Z1497 u94 94) u125 125),Z2656,(R (R Z5498 u63 63) u127 127)⟩,⟨(R (R Z675 u30 30) u142 142),Z1851,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u185 185),(R Z6845 u28 28)⟩,⟨(R (R Z912 u84 84) u90 90),(R u71 Z2021 71),Z3645,(R Z7470 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7588 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z980 20),(R u121 Z2119 121),Z4734⟩,⟨⟨(R u71 Z369 71),(R Z7844 u44 44),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1229 u84 84) u96 96),(R (R (R u48 (R Z2479 u44 44) 48) u64 64) u176 176),(R (R Z5313 u26 26) u90 90)⟩,⟨Z581,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u120 Z2698 120),(R (R Z5731 u63 63) u127 127)⟩,⟨(R u7 Z725 7),Z1899,Z3351,(R Z7135 u28 28)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z7683 u44 44),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1067,(R u43 Z2207 43),(R (R Z4848 u63 63) u127 127)⟩,⟨(R u65 Z431 65),Z1369,Z2560,(R (R Z5358 u26 26) u90 90)⟩,⟨Z597,Z1734,(R u62 Z2781 62),(R (R Z5859 u63 63) u127 127)⟩,⟨Z785,Z1931,Z3413,(R Z7238 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7741 u28 28) u98 98),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R Z1124 u94 94) u118 118),Z2332,Z5002⟩,⟨(R Z489 u90 90),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z2623,(R (R (R (R Z5396 u26 26) u63 63) u90 90) u127 127)⟩,⟨Z641,Z1822,(R u128 (R u120 Z2909 120) 128),Z6813⟩,⟨(R u65 Z849 65),(R u7 Z1992 7),Z3524,(R Z7353 u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z7765 u28 28) u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1163 71),(R u62 Z2367 62),(R (R Z5204 u26 26) u90 90)⟩,⟨(R (R Z545 u67 67) u107 107),(R u32 Z1555 32),Z2660,Z5537⟩,⟨Z689,Z1861,(R u121 Z2961 121),(R Z6865 u44 44)⟩,⟨(R (R Z916 u84 84) u90 90),Z2030,Z3663,Z7486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19607 ok19607)
