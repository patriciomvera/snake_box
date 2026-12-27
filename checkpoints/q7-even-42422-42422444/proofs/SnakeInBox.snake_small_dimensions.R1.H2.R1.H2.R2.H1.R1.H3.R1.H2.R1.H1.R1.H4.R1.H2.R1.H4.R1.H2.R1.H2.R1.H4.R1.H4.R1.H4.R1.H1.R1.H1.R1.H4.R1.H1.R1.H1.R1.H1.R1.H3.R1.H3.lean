import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7969732112650693017622) (lf 155653)) (node (lf 6375596059) (lf 8486204919017992585240) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272048) (lf 1026919677798334516) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195679) (lf 1103473177297993736) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 352267) (lf 3383707) (lf 13959299104) (lf 352267)) (node (lf 8412526040113556504708) (lf 8265096191712208519192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477224662940811272) (lf 1026920777309962294) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1108016365720617126) (lf 1103490773510832196) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3422724115) (lf 819754091852234763) (lf 972888582535184458) (lf 3422724115)) (node (lf 4228243495) (lf 981870486714007580) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 981901273039798330) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 7305658325498614562824) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 105562445103168) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 7822239236948668891180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401685) (lf 954875276960628812) (lf 5973401685) (lf 5973401685)) (node (lf 3227925) (lf 909804095509102604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3318163) (lf 7674737329858134196246) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 8855211858086892765208) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 918833285802065972) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961617) (lf 1103496267310956556) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95118293049477) (lf 864774700399067160) (lf 96768163708966) (lf 95118293049477)) (node (lf 12416589991) (lf 1008889886529028120) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 918834386655871030) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 5460866824533992112136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 98965107064884) (lf 111063828348996) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 7822338307344378200092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353741) (lf 1035953265466703930) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 1035940073541779532) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 1080958476085575724) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 9150666036628746534988) (lf 6510288921) (lf 6510288921)) (node (lf 3211553) (lf 8191246158425383026700) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 891813891624452122) (lf 2483200005)) (node (lf 12013854883) (lf 7822239225953552613400) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1008905279020646452) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 134700509429786) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 85771235573788) (lf 891813892698193962) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 8486276978811053899804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 9150566945342316298294) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 7305577260705321746440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339658901) (lf 100062672109575) (lf 130855172161606) (lf 99516339658901)) (node (lf 132504104607889) (lf 1080949679992782876) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 9150503900445091135552) (lf 14295916739) (lf 14295916739)) (node (lf 16040845503) (lf 7969885227341442498568) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590831888008332066826) (lf 126450683002891) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 8043735273822407524396) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 1117012562409111638) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 7969687075554907602964) (lf 3211569) (lf 3211569)))) (node (node (node (lf 319495) (lf 3359091) (lf 108863999754272) (lf 319495)) (node (lf 11611185315) (lf 7822284261949826400280) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 8486529193584326639668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820014244) (lf 16443031590) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5435957261) (lf 864785695783780396) (lf 8191246178216592326704) (lf 5435957261)) (node (lf 130303739125925) (lf 9150395794262824747036) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 981890277923356730) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 747672307484590088) (lf 811091) (lf 811091))) (node (node (lf 47830433718291) (lf 125351036928011) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187621) (lf 6715425585324827770924) (lf 3557187621) (lf 3557187621)) (node (lf 121510330671253) (lf 8265123235300205346880) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 7969660049559096819724) (lf 3227913) (lf 3227913))) (node (node (lf 2214830101) (lf 1080990363466727526) (lf 2214830101) (lf 2214830101)) (node (lf 1564735) (lf 7527091336166825705524) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1080983764853407834) (lf 14832853149) (lf 14832853149)) (node (lf 3408201) (lf 107762072190996) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 882806692101259286) (lf 286731)) (node (lf 10671579287) (lf 6641602569237720039448) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 1116991671687921716) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 1103489669972656136) (lf 14967070879) (lf 14967070879))) (node (node (lf 1400971) (lf 112159246352395) (lf 93469494558756) (lf 1400971)) (node (lf 56628540203047) (lf 8855392002071987912728) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1116992771199549494) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1103492972668338246) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10134659219) (lf 864790088797028363) (lf 14497022040) (lf 10134659219)) (node (lf 12819243183) (lf 85769020981276) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1080980466318344250) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 6494019600652427411464) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346069) (lf 1026926274868150283) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 8486322023603420708908) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 9150539935839179931724) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 9395503116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3440993) (lf 111060741341206) (lf 1335443)) (node (lf 1335331) (lf 7084360455804573614104) (lf 1335331) (lf 1335331)) (node (lf 6778560579) (lf 8486421107193269551156) (lf 6778560579) (lf 6778560579)) (node (lf 123709958062288) (lf 1103475377126588436) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 6346382602072256233604) (lf 981868290710913048) (lf 12349390886) (lf 6346382602072256233604)) (node (lf 11879620745) (lf 8855464059666025971736) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 8412670160794827784246) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 6493884492663606050824) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 1116991672695062580) (lf 8191327254005001420868) (lf 46732801155093)) (node (lf 12953460911) (lf 8855355975473992138780) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 126450951569466) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924184) (lf 7231979435594699227144) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715094446217) (lf 1117004867103031372) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 864785692227010604) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493337) (lf 116555346788436) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326241) (lf 118756651761676) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000343173) (lf 3457387) (lf 7674728324857902694426) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 864774695634288664) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1080962874132316212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 195719848542276) (lf 134703462531104) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695883) (lf 85767678558219) (lf 107763548586026) (lf 1695883)) (node (lf 95668988559498) (lf 6715425576528734748700) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301325) (lf 9150593966940080570422) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792661942320) (lf 675614713043927048) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117110136316053) (lf 105557411708939) (lf 118761215164496) (lf 117110136316053)) (node (lf 3959857203) (lf 8412724189696705167388) (lf 3959857203) (lf 3959857203)) (node (lf 981901281160872082) (lf 8412670166292385923136) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 15973728446) (lf 7674755336560062316552) (lf 15973728446) (lf 15973728446))) (node (node (lf 711654513434574986) (lf 1008926172358901850) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 32439015923739) (lf 1026915279752052780) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287405265141786) (lf 1117015860944044118) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522869) (lf 882786895388737556) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1507360) (lf 1368199)) (node (lf 125905692565667) (lf 8412580072309605793816) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399685) (lf 1035926877456089140) (lf 5436399685) (lf 5436399685)) (node (lf 65427854647335) (lf 16443064362) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288604689) (lf 94563771711499) (lf 909831590682116158) (lf 3288604689)) (node (lf 130303739076749) (lf 7822239228152575868956) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 105560230330426) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 882780298318970888) (lf 2023669) (lf 2023669))) (node (node (lf 47832446984211) (lf 9329000506) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740181) (lf 7822230229749414133804) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 8412724209487914467392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 131948912394251) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 8264961099116549947444) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1080987063388291168) (lf 14832804045) (lf 14832804045)) (node (lf 3162443) (lf 7674755343157132083220) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 999900282413105174) (lf 1106053)) (node (lf 14966579351) (lf 7527046284777389129752) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8043645206227906461748) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1103503963624030216) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 126452897726475) (lf 107763145932836) (lf 42334217805837)) (node (lf 15503515811) (lf 1026904284635775000) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 8265006136212335362102) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 1103496271471706186) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 98961818288139) (lf 108864402407486) (lf 10403111059)) (node (lf 16040452267) (lf 7822284264148849655836) (lf 16040452267) (lf 16040452267)) (node (lf 7583965261) (lf 7114244154) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 828759097586614280) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 105560230330375) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669463) (lf 918828887084318764) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882073) (lf 9150566957436944203852) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 93467883945996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3375461) (lf 122055857782806) (lf 1089541)) (node (lf 2886000675) (lf 8043591147639215128600) (lf 2886000675) (lf 2886000675)) (node (lf 6778691653) (lf 954862082821095476) (lf 6778691653) (lf 6778691653)) (node (lf 7181475939) (lf 1103490770289606676) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980775231620) (lf 1035911486239457304) (lf 8191246172719034187814) (lf 7527046286980775231620)) (node (lf 101166882275492) (lf 6715389547731715719196) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920055308) (lf 9150539923744552026166) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503516619794991923246) (lf 7453115184498247565320) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980840616371454885892) (lf 100064618299446) (lf 130855037943876) (lf 83418980840616371454885892)) (node (lf 11879686289) (lf 8412670146501176623132) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898653840) (lf 1117024657037197370) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1121531563521802424) (lf 7305793433487435923464) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 828746454143238280) (lf 1026937272333533268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 864785693569187884) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866671256) (lf 8412724220483030745172) (lf 123159866671256) (lf 123159866671256)) (node (lf 3309861) (lf 7674521155976508391444) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 8191246166121964421146) (lf 11074117765)) (node (lf 55528894341157) (lf 981868287690752024) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 981883681927544884) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 1103475378200330276) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 118758665027626) (lf 1433759)) (node (lf 26941055131661) (lf 7822230220953321111580) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 9150611981338590085174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 7969669054559328321544) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136283269) (lf 112159514787898) (lf 130856782774366) (lf 117110136283269)) (node (lf 3959840787) (lf 8486529180390187106332) (lf 3959840787) (lf 3959840787)) (node (lf 1531270608053633044) (lf 9150539929242110165056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 114358336749576) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 1035951066443415563) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483373) (lf 9150593961442522431532) (lf 483373) (lf 483373)) (node (lf 120410684874907) (lf 1117018059967332438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506487) (lf 9932374036) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 972885277557686304) (lf 1677860873)) (node (lf 15369347237) (lf 9150449835259330035736) (lf 15369347237) (lf 15369347237)) (node (lf 5436399625) (lf 1116991671688314932) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526599) (lf 16443113520) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 1008900883859898412) (lf 972885284000301124) (lf 11879456909)) (node (lf 1062944631225090188) (lf 8486322014807327686684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 112155958018106) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 972852292208558088) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546408279848181766) (lf 136348770959418) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319124) (lf 8412526040109193527340) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 6641530511643681980440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 8855256909476329340980) (lf 12819292319) (lf 12819292319)) (node (lf 53332690034775) (lf 1080989262411546724) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391821) (lf 8191291198819703324692) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 7674728322658879438870) (lf 1597573)) (node (lf 53330676293661) (lf 8264916047727113371672) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 864790091615698996) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1103472078054785036) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 81000834017453136196747268) (lf 774702708119928856) (lf 7674755351953225105444) (lf 81000834017453136196747268)) (node (lf 8486322024707295297670) (lf 8265123213309972791320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 8855301946572114755638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 16443441240) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1026919677798285323) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 1450033) (lf 8486367050803601473564) (lf 1450033) (lf 1450033)) (node (lf 6510223377) (lf 1117012562409111610) (lf 6510223377) (lf 6510223377)) (node (lf 16712130743) (lf 96766150443016) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454868) (lf 954875280248963148) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653869361651925142) (lf 1008900880973905964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 1026932872340865100) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 12349177868) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 891797393312579610) (lf 4630585349)) (node (lf 11476967587) (lf 810731502924365848) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 954862084163272756) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459523) (lf 1103489670912180246) (lf 7181459523) (lf 7181459523))) (node (node (lf 81605370723245044590002182) (lf 810733698323546119) (lf 114360350015526) (lf 81605370723245044590002182)) (node (lf 101166882259080) (lf 7822194192156302082076) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 100062672371766) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 5682263782215928414216) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339626131) (lf 954863182198259719) (lf 114362497499206) (lf 99516339626131)) (node (lf 132503030833297) (lf 1008892084881113116) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 8412634137495366893632) (lf 6107619411) (lf 6107619411)) (node (lf 16376496348) (lf 8191237149027105013768) (lf 16376496348) (lf 16376496348))) (node (node (lf 972878684850651272) (lf 119855827861590) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614280857) (lf 8043699245025388494892) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454554264) (lf 9150621005030519259220) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309863) (lf 7010456383720266088468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 11140382752) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 83569997725720) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6912860231) (lf 8486511179185817124916) (lf 6912860231) (lf 6912860231)) (node (lf 1099008066820260036) (lf 1103496268921569316) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187857) (lf 819749699509993516) (lf 999900284157935664) (lf 1187857)) (node (lf 26941055082509) (lf 8412526031313100505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 9150666024534118629430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124760752) (lf 7231817306008113594376) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7822230218758660702340) (lf 119852807700491) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 8855473069064303984668) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1035933474257289280) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 130851011411976) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1035953265466703883) (lf 15944730714125) (lf 15944730714125)) (node (lf 532509) (lf 1035922479409578028) (lf 532509) (lf 532509)) (node (lf 990912328639266970) (lf 136347495776342) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3350935) (lf 972878684514615316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 684626317392527492) (lf 3539321) (lf 972886377069330464) (lf 684626317392527492)) (node (lf 99517413499013) (lf 8486421091800106762264) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973254153) (lf 954863182198292534) (lf 5973254153) (lf 5973254153)) (node (lf 1108016365720846534) (lf 1103490773108179006) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027202705) (lf 1080958476085461003) (lf 972886383511928902) (lf 14027202705)) (node (lf 3288719399) (lf 864776894657544220) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 112157300195386) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7969732104954111623176) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 954868679756480519) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 9150611986836148224064) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293455) (lf 101164465258508) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 7526974227183351070744) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 954862082686664756) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 1103458883646619656) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178833) (lf 828747003898052630) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 90170020102166) (lf 286725)) (node (lf 4228112407) (lf 702645111867277336) (lf 4228112407) (lf 4228112407)) (node (lf 12953567416) (lf 1035926877187293236) (lf 12953567416) (lf 12953567416)) (node (lf 15101321423) (lf 1103478674856214536) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 83571943604235) (lf 14496235552) (lf 614411)) (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 1477229060987322376) (lf 1035927976698921014) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 9076870067985174806694) (lf 1103496271069052996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812127763) (lf 819754097556504628) (lf 13557497930) (lf 1812127763)) (node (lf 7449468967) (lf 1008892084880883740) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1008922871206674490) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 7453232278088559411208) (lf 2007253) (lf 2007253))) (node (node (lf 1253401) (lf 981890277923356679) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 819749695953223724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 8265096220299510841420) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 936825693675978764) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7969885235038023893014) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 9150359763266782461976) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 8043699249423435006004) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764496) (lf 16442818572) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 918817895927611416) (lf 936849888703545382) (lf 112710479093893)) (node (lf 11879637129) (lf 8855446045267516456984) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 8855355989767643299894) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 5682227753418909384712) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46731190542357) (lf 98963160465419) (lf 7969930296323065118788) (lf 46731190542357)) (node (lf 11879702701) (lf 918820091662532636) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 125351439925306) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 972878683709308936) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280507029) (lf 1035940071326973963) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526455) (lf 1116987273641410604) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769369) (lf 1008922871206690900) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 108861046964236) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3359083) (lf 909828290133966874) (lf 4630683653)) (node (lf 15235080355) (lf 8264961083723387158552) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1026919677798563892) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1103490770692259866) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 864776899690758172) (lf 909828291207708714) (lf 1695889)) (node (lf 96218878664867) (lf 774704904928591900) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301381) (lf 8486511180285328752694) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317723713616) (lf 7674512142180183867400) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117108525703317) (lf 100064618692662) (lf 114362765934666) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 1116978477548617756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 954868679890862144) (lf 14295916691) (lf 14295916691)) (node (lf 16510730462) (lf 8191246156226359771144) (lf 16510730462) (lf 16510730462))) (node (node (lf 120407194837147) (lf 131950455947350) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405433594008) (lf 8265096202707324796972) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224275482) (lf 1026943867054456918) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 84672327663636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 581639) (lf 3391859) (lf 114361557975072) (lf 581639)) (node (lf 12148056227) (lf 864774697110732824) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 1026919678201331764) (lf 126457193447558) (lf 126457193447558)) (node (lf 1892455) (lf 1103478677137915946) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 918828887084204043) (lf 108863462883376) (lf 2214731785)) (node (lf 130303739125901) (lf 819740897981153308) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 1008911876090232890) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 792708304429383688) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 125353654517818) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 810742494819418156) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406084) (lf 8412697187890150195264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 81373255860236) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 1080990361923141643) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 7822239241346715402292) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1117012562409242714) (lf 15101305045) (lf 15101305045)) (node (lf 3424585) (lf 7674737328758622568468) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 891813891356016662) (lf 286739)) (node (lf 12819095707) (lf 6715389545532692463640) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 7527136372163099492404) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926708908190) (lf 1103490769484300296) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 116557292929035) (lf 96768029491236) (lf 1663115)) (node (lf 10846928735012479320070) (lf 9150539907251877609496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 7527136373262611120182) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 1103496271203270726) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403094675) (lf 918833285130780683) (lf 14899675230) (lf 10403094675)) (node (lf 16040468655) (lf 1080949679992553500) (lf 16040468655) (lf 16040468655)) (node (lf 6510223439) (lf 1117009263874179130) (lf 6510223439) (lf 6510223439)) (node (lf 8121147479) (lf 7231889363602151653384) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768329) (lf 1026926277485690944) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 819749697295401004) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1026932871938097228) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 90169349013516) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3473761) (lf 7969930271034297679894) (lf 1597587)) (node (lf 2617548835) (lf 7527082313574408159256) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 918833287144243252) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823844560) (lf 1103478675661520916) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 7526974222789667537028) (lf 981868287690473483) (lf 7674728331454972461094) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 1035911484293300248) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104516) (lf 8486457137089800208438) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 61030076833839) (lf 828739306377019400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801187861) (lf 1116991671687872523) (lf 118760409858116) (lf 46732801187861)) (node (lf 16174686383) (lf 9150503880653881835548) (lf 16174686383) (lf 16174686383)) (node (lf 1080978823360118928) (lf 1117019159478976570) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905775325369) (lf 7305766411889671651336) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 119307280490633) (lf 116557292945492) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (node (lf 136903762026649) (lf 1080980466318360660) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178789) (lf 122055186694156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 7969876230037792391194) (lf 11074084997)) (node (lf 1351717) (lf 918817891968040984) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1116991671688151092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 195719848542244) (lf 134704133701664) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1302663) (lf 981870486713761803) (lf 108863060230186) (lf 1302663)) (node (lf 1417261) (lf 810733698726395932) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 8486529194683838267446) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723467824) (lf 828744803935240200) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 99516339626117) (lf 105562444922938) (lf 122059750096976) (lf 99516339626117)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8486457142587358347328) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 111059801817096) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 1035947767908483083) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11584834533905444192282) (lf 1116987273641639980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610379350171) (lf 1035953265466703958) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359031) (lf 891794094777696276) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3252619) (lf 12751192096) (lf 1630343)) (node (lf 125906229436579) (lf 8486367048604578218008) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973270597) (lf 8855473082258443518004) (lf 5973270597) (lf 5973270597)) (node (lf 13208400242012121219142) (lf 1103490772168654896) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436088337) (lf 94567328825388) (lf 12752191550) (lf 5436088337)) (node (lf 792728653582860428) (lf 819740899860201500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 1080969471201902650) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 891787497707929608) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 131950724382778) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 810742496698466348) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 8486511185782886891584) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 86321998758028) (lf 136348770959466) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575599) (lf 8412535051706494795828) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1117015860944126048) (lf 14832803997) (lf 14832803997)) (node (lf 3195211) (lf 7969903248337021779988) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 12349259798) (lf 1138821)) (node (lf 14966841503) (lf 7822194189957278826520) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 8265006135112823734324) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 16442785800) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 131950455947275) (lf 7674737337554715590692) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 1035911484024733720) (lf 12282355879) (lf 12282355879)) (node (lf 120410282221763) (lf 8412580088802280210486) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 16443326538) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 981883680853491723) (lf 7969903271426765963326) (lf 12013723795)) (node (lf 12819226791) (lf 864776896133988380) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 131948912230458) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 7231916385199915925512) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 105560230330379) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841255) (lf 954857684640153644) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 8412724216084984234060) (lf 6510288981) (lf 6510288981)) (node (lf 3490073) (lf 96766418878476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3391845) (lf 101165404782618) (lf 872488965)) (node (lf 3422871587) (lf 8264952076524132401176) (lf 3422871587) (lf 3422871587)) (node (lf 5704818693) (lf 8265096207105371308084) (lf 5704818693) (lf 5704818693)) (node (lf 6778806339) (lf 1103496267847827476) (lf 6778806339) (lf 6778806339))) (node (node (lf 647185) (lf 1080947482513244184) (lf 108862791794726) (lf 647185)) (node (lf 96768164659336) (lf 774704901707366428) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 981884780365398070) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 8190984947447971807240) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 100059450884107) (lf 111063962566726) (lf 86321931657363)) (node (lf 16174686381) (lf 8486457122796149047324) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7822338327135587500096) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 7453367386077380771848) (lf 2007277) (lf 2007277))) (node (node (lf 972861642219094152) (lf 1035944469373550603) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 136902151184565) (lf 8855301941074556616748) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454554264) (lf 9150593983432754987092) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162407) (lf 7969669061156398088212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 108861986488346) (lf 13221601413)) (node (lf 55528357404677) (lf 1008889885857628184) (lf 55528357404677) (lf 55528357404677)) (node (lf 5839052867) (lf 8855419039062914973748) (lf 5839052867) (lf 5839052867)) (node (lf 130307497681061) (lf 1103478676735262756) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 122057199960106) (lf 1695903)) (node (lf 3020251173) (lf 810733700605444124) (lf 3020251173) (lf 3020251173)) (node (lf 8117504253868195217548) (lf 1035927976967716918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507124990160) (lf 82472499068936) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6641530511650192507012) (lf 116553870163979) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 1026906484061798428) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 981890277923536960) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 8191327221019652587528) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 1080987064931844192) (lf 1286173) (lf 1286173)) (node (lf 483357) (lf 8486529189186280128556) (lf 483357) (lf 483357)) (node (lf 999920078253867210) (lf 126450951569494) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522871) (lf 91269397528596) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 999906875724562464) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 7822338305145354944536) (lf 12148056197) (lf 12148056197)) (node (lf 5973270537) (lf 9150666023434607001652) (lf 5973270537) (lf 5973270537)) (node (lf 131407143526567) (lf 134703463465030) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940557) (lf 1026915279751708683) (lf 13154844740) (lf 14026940557)) (node (lf 1062946280693858444) (lf 819740901202378780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 981896874993221690) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 999873890375434248) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279781031942) (lf 918839882200645639) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 8486313016404165951532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8486529200181396406336) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211535) (lf 7674539165976971395084) (lf 3211535) (lf 3211535))) (node (node (lf 120956816359564) (lf 6715317487938654404632) (lf 120956816359564) (lf 120956816359564)) (node (lf 864796144030826654) (lf 9150404814656219037748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001999) (lf 1117018059967381604) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440973) (lf 114359142055956) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 7969876227838769135638) (lf 1138823)) (node (lf 53328528744465) (lf 8412490000317058220056) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 8855301945472603127860) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 1103475376589717516) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 95118293082253) (lf 810731504870522904) (lf 114360215797796) (lf 95118293082253)) (node (lf 11879637157) (lf 8486484142194890063896) (lf 11879637157) (lf 11879637157)) (node (lf 981897982156300426) (lf 9150449851752004452406) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 1103512765085892696) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1026919680415924276) (lf 8191246189211708604484) (lf 1220629)) (node (lf 62126769446957) (lf 864776897476165660) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 1026943867054456890) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023655) (lf 882806691161735176) (lf 2023655) (lf 2023655))) (node (node (lf 10330573011789929414664) (lf 1008918475777507404) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 1026915279751823404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 8855464088253328293964) (lf 5973385241) (lf 5973385241)) (node (lf 3293467) (lf 7969876222341210996748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 936833390257373210) (lf 1409392645)) (node (lf 12013838499) (lf 8855247886883911794712) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 8855392017465150701620) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1103496267982045206) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 810733698323546123) (lf 118758396592166) (lf 1187979)) (node (lf 1400875) (lf 774704903586414620) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1080963973643943990) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 666607513789169672) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 954863182198259723) (lf 8191327255104513048646) (lf 117108525670547)) (node (lf 12953460881) (lf 1026906483659030556) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 8486421113790339317824) (lf 5839151171) (lf 5839151171)) (node (lf 16577847519) (lf 107761266884616) (lf 16577847519) (lf 16577847519))) (node (node (lf 1269787) (lf 123154362794070) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 918828889097732140) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 1117009263874359380) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3457393) (lf 11408850976) (lf 1105927)) (node (lf 10773348923200854310916) (lf 1080947480969297944) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912925767) (lf 1008905279691817012) (lf 6912925767) (lf 6912925767)) (node (lf 1099008066820260004) (lf 1103500666968145956) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1140957193) (lf 94561892663307) (lf 12349472816) (lf 1140957193)) (node (lf 3288702989) (lf 8486313007608072929308) (lf 3288702989) (lf 3288702989)) (node (lf 8707854109071898083468) (lf 918839882200645690) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506990543024) (lf 7305604282303086018568) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7822230220957683957892) (lf 119856096297018) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 9150620974244193681436) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 105560230510656) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 1946378261) (lf 1080989263955099748) (lf 1946378261) (lf 1946378261)) (node (lf 434221) (lf 1116987273641803820) (lf 434221) (lf 434221)) (node (lf 15101305051) (lf 1117024657037197398) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 12349243412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3187075) (lf 999907975236206624) (lf 1138699)) (node (lf 125906229502117) (lf 918817893981454360) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352457) (lf 100061329965110) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720846502) (lf 1103496270666399806) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 936845489248239752) (lf 1116987273641295883) (lf 999907981276201030) (lf 936845489248239752)) (node (lf 4228259887) (lf 918820090991296540) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1080976068271767610) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 90169080578056) (lf 1728691) (lf 1728691))) (node (node (lf 711652314142883974) (lf 954868679756480523) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 30239992635415) (lf 819749694074175532) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 1035933474525855808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326223) (lf 855760899175350284) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 702645110525100056) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 98961818337332) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393488019486) (lf 1103463281693196296) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342673) (lf 101165136347158) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 91269531746326) (lf 548869)) (node (lf 6375596055) (lf 8855139800492854706200) (lf 6375596055) (lf 6375596055)) (node (lf 12953567408) (lf 98963160514612) (lf 12953567408) (lf 12953567408)) (node (lf 15101321375) (lf 134702523547656) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155211) (lf 98965106622475) (lf 14898937888) (lf 1155211)) (node (lf 30239724199971) (lf 8486457120597125791768) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477229061658427400) (lf 100062672142390) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 61030076801099) (lf 1103500669115629636) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3422740499) (lf 98959939239947) (lf 972891881070067792) (lf 3422740499)) (node (lf 11879702699) (lf 1026906483658801180) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1026937269984591930) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 7674593206973476683784) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768341) (lf 981890281211904064) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 8264961094718503436332) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106603545) (lf 8486457149184428113996) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293461) (lf 972854491231813644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3375457) (lf 8191246163922941165590) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 6715425574329711493144) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 8265060178308352278580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095064) (lf 134700106776596) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552835717) (lf 83571944112152) (lf 972878685722574886) (lf 112711552835717)) (node (lf 12416508041) (lf 9150593950447406153752) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 9150503894947532996662) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 630578716770140168) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 29138736029701) (lf 98965375500340) (lf 8191291225207982391364) (lf 29138736029701)) (node (lf 106114751783085) (lf 8412634117704157593628) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353681) (lf 1080989262411497530) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 999900281473581064) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715094462601) (lf 1080976069815566412) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 1026937269984608340) (lf 8120901657) (lf 8120901657)) (node (lf 3277089) (lf 111060070252556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3391851) (lf 936849887898239002) (lf 4630814725)) (node (lf 12013887651) (lf 8486322012608304431128) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 1035926877187522612) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1035953273856082082) (lf 16442933274) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1302667) (lf 954848888546885643) (lf 936849888971980842) (lf 1302667)) (node (lf 783720904639398026) (lf 8855211860285916020764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 1008906379203444790) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723713584) (lf 7969660047360073564168) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516071190661) (lf 100062672109579) (lf 118760812511306) (lf 99516071190661)) (node (lf 1466419) (lf 8412697168098940895260) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8043735284817523802176) (lf 14698569923) (lf 14698569923)) (node (lf 16510730430) (lf 108860778528776) (lf 16510730430) (lf 16510730430))) (node (node (lf 120407060603027) (lf 136348502523990) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341803) (lf 9150539918246993887276) (lf 4228341803) (lf 4228341803)) (node (lf 1558297154224209946) (lf 1035951066443415638) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 101165002129428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3424627) (lf 118759604551712) (lf 1122439)) (node (lf 15369281699) (lf 8043645190834743672856) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 8855464075059188760628) (lf 126457663250566) (lf 126457663250566)) (node (lf 56631493189671) (lf 1103496269324222506) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 114361021104176) (lf 3288473609)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1026926274868150330) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 101164196823048) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 126450682773515) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557072917) (lf 7084360466799689891884) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406036) (lf 8855419045659984740416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 828744804203675660) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 1117019159478976523) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356211743) (lf 819754093999734836) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 9150666044325327929434) (lf 15101305037) (lf 15101305037)) (node (lf 3457353) (lf 7969885233938512265236) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3473751) (lf 936849887629803542) (lf 548883)) (node (lf 14966579355) (lf 774702702684110872) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 7822284277342989189172) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1103492968507588616) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 9060401163) (lf 7305793448880598712356) (lf 1155085)) (node (lf 10847144907794593103878) (lf 981868287690981400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 7822284278442500816950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545428901930) (lf 1103500669249847366) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013707411) (lf 954862082686615563) (lf 15973417070) (lf 12013707411)) (node (lf 11745452199) (lf 1116978477548388380) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 123151745466426) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 1035933476472012864) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 9150404810258172526636) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 1035940071327055948) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 91268860657676) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3490145) (lf 114359276273686) (lf 1597603)) (node (lf 2885984291) (lf 7822230218754297856024) (lf 2885984291) (lf 2885984291)) (node (lf 5704884293) (lf 8855355988668131672116) (lf 5704884293) (lf 5704884293)) (node (lf 1859683) (lf 1103486372243030036) (lf 1859683) (lf 1859683))) (node (node (lf 7527046280383705464964) (lf 1008889888475185176) (lf 7969876236634862157862) (lf 7527046280383705464964)) (node (lf 12416589961) (lf 9150666008041444212760) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104460) (lf 954863183674900534) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503521126143666798638) (lf 7231754255613330292744) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 83417800140907063963435012) (lf 1116991672963498036) (lf 8781623064364780814404) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 954848888681562140) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906966672) (lf 131948912394298) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905708437720) (lf 7674701293364533772296) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119309428007061) (lf 116554004594699) (lf 119309428007061) (lf 119309428007061)) (node (lf 136901614297241) (lf 8412580083304722071596) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930329) (lf 1117009263874195540) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195173) (lf 675621310113693716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3539307) (lf 107762474844186) (lf 13221568645)) (node (lf 55528357404707) (lf 954846689523875864) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172895966150788) (lf 8412697181293080428596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 134704670638112) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433735) (lf 1008892087498440732) (lf 7969903260431649685546) (lf 1433735)) (node (lf 26941055131685) (lf 7084360458003596869660) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1026920777712959542) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107217) (lf 7305586267904576503816) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 112159246352442) (lf 122060286967896) (lf 117108525670533)) (node (lf 3691405347) (lf 1008892085552283676) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522516036) (lf 954868681233039424) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 7969930263337716285448) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655615114) (lf 1117012563684425818) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532539) (lf 8486484153190006341676) (lf 532539) (lf 532539)) (node (lf 122610245066907) (lf 125351439925334) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408183) (lf 936830091722489876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3375481) (lf 891820483057057824) (lf 1122313)) (node (lf 12148121765) (lf 864774698452910104) (lf 12148121765) (lf 12148121765)) (node (lf 4765294601) (lf 9150620987438333214772) (lf 4765294601) (lf 4765294601)) (node (lf 13208400242012121219110) (lf 1103496269726875696) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5436219409) (lf 981879286095626284) (lf 891820490707484740) (lf 5436219409)) (node (lf 1062946280693907620) (lf 8264961085922410414108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 1116998268757737530) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 909801896485847048) (lf 2007251) (lf 2007251))) (node (node (lf 84022336846697872777953286) (lf 136348502523962) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 8043591158634331406380) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1008911876761583680) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 7010456379322219577356) (lf 3260685) (lf 3260685))) (node (node (lf 120956816408724) (lf 1117024658043895920) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953575583) (lf 8486322028001467220020) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 9150666047623862812768) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 111060607123476) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7305793441184017317910) (lf 1204357)) (node (lf 35736342732825) (lf 774702704563159064) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 8412580087702768582708) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1103466580496564236) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000833945388945089052676) (lf 702645106632753163) (lf 8191246171619522560036) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 83569997955096) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 8486367065097252634678) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 1103500669920936016) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 114361960628286) (lf 14161207443)) (node (lf 16040452263) (lf 8265006121918684200988) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 136347495612474) (lf 62127843418129) (lf 62127843418129)) (node (lf 2040055) (lf 7453277314084833198088) (lf 2040055) (lf 2040055))) (node (node (lf 48929945329673) (lf 105562445267008) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 94563771826220) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162395) (lf 882806691430170636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 855768595756744730) (lf 1409359877)) (node (lf 6644097059) (lf 8412526029114077249560) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 8412670159695316156468) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 1103500665894404116) (lf 6778806307) (lf 6778806307))) (node (node (lf 385055) (lf 1116976279532273688) (lf 7674755353052736733222) (lf 385055)) (node (lf 101166211170440) (lf 7084324429206577840156) (lf 101166211170440) (lf 101166211170440)) (node (lf 121510062301387) (lf 1026920777310191670) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194319) (lf 76974940848136) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 100064886734902) (lf 7969930297422576746566) (lf 99516071190675)) (node (lf 106114751766673) (lf 954848890023739420) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 918839882871832640) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 7674728314962298044424) (lf 2007261) (lf 2007261))) (node (node (lf 972878684850667668) (lf 1117009264881107028) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622745) (lf 9150449846254446313516) (lf 12416622745) (lf 12416622745)) (node (lf 136354006204568) (lf 9150611997831264501844) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211559) (lf 82473304375316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 118757591285786) (lf 11074183301)) (node (lf 55528894275589) (lf 1026904284635545624) (lf 55528894275589) (lf 55528894275589)) (node (lf 6912794691) (lf 9150566944242804670516) (lf 6912794691) (lf 6912794691)) (node (lf 125909316706469) (lf 1103489671851704356) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695919) (lf 810742494416699403) (lf 882806693846089776) (lf 1695919)) (node (lf 24741897609229) (lf 8043591149838238384156) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1080963973644107830) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507124990128) (lf 693629111553441800) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7822122132367603810436) (lf 5771837451) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 8855464061865049227292) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1008911876090413120) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 118756383326216) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 532533) (lf 1026915280154820652) (lf 532533) (lf 532533)) (node (lf 999920078253867162) (lf 1117019159478976598) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506491) (lf 891813891221798932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731907717) (lf 3473785) (lf 13153894432) (lf 9731907717)) (node (lf 15369412773) (lf 918817892639277080) (lf 15369412773) (lf 15369412773)) (node (lf 5973352517) (lf 864791188308705334) (lf 5973352517) (lf 5973352517)) (node (lf 135805726941351) (lf 134704671424600) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 909835988728627270) (lf 11879456905)) (node (lf 1433647) (lf 8855256896282189807644) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1008918473160097850) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 9127067656) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 918839882200645643) (lf 100615582834835) (lf 100615582834835)) (node (lf 1098977826827436180) (lf 810742498040643628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103367511432038939215151174) (lf 1026926275271098432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 702645108646051864) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 864790088797077556) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 9150666049822886068324) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457357) (lf 118757188632596) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 8191237156723686408214) (lf 1204359)) (node (lf 53330676293657) (lf 8486276976612030644248) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 9150449850652492824628) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 1103478675124649996) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112710479126669) (lf 819738704125280280) (lf 118758262374436) (lf 112710479126669)) (node (lf 12416508069) (lf 8412724187497681911832) (lf 12416508069) (lf 12416508069)) (node (lf 981896882577490058) (lf 7822338321638029361206) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1080994217999302828) (lf 16443490398) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29138736029715) (lf 1035926877187244043) (lf 108864805060676) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 8855301932278463594524) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 123152416636986) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023607) (lf 891813890416492552) (lf 2023607) (lf 2023607))) (node (node (lf 10330573015638421454856) (lf 1026932874287022156) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115288719541) (lf 1035922479140782124) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865689) (lf 9150611993433217990732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 107761535320076) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 972862187813208090) (lf 2483134469)) (node (lf 15235063971) (lf 9150395792063801491480) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 9150539922645040398388) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1103500666028621846) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 810733704162213916) (lf 122056931524646) (lf 1187975)) (node (lf 58827831877675) (lf 8264916049926136627228) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1116992771199778870) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317645164718) (lf 828743704423596040) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 1008906381149601846) (lf 118760544075846) (lf 117110136283283)) (node (lf 16174817457) (lf 1035913683047989276) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 918839884214009920) (lf 5839151123) (lf 5839151123)) (node (lf 16577847487) (lf 7453376393276635529224) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738724379) (lf 123154631229526) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 9150503889449974857772) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 9150666041026793046100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 7305604288900155785236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3482023) (lf 11811553312) (lf 73735)) (node (lf 10773348927598900822020) (lf 1116976278525132824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 8855446060660679245876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 16443015204) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731789) (lf 94567328596012) (lf 7969876242132420296752) (lf 2214731789)) (node (lf 97318390292621) (lf 810733701947621404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 954868679756480570) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7674539163777948139528) (lf 974947) (lf 974947))) (node (node (lf 7822230220957885309060) (lf 123151745237003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 819754100241744018) (lf 1116978477548781596) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 121510599237781) (lf 1080969471202082880) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 1946378253) (lf 1080989262411497483) (lf 1946378253) (lf 1946378253)) (node (lf 434205) (lf 819754092120686644) (lf 434205) (lf 434205)) (node (lf 14832853205) (lf 8412724223781565628506) (lf 14832853205) (lf 14832853205)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106507) (lf 3219847) (lf 13288128544) (lf 106507)) (node (lf 125905692565637) (lf 8855355973274968883224) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061658427460) (lf 981884780365168694) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1071983720075411622) (lf 1103500668712976446) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 13289062470) (lf 1543675923)) (node (lf 7449485359) (lf 954848888547131420) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1117004865827602490) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 6494001586253917896712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 819738705199775878) (lf 105562176667712) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307581975) (lf 7084369473998944649260) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1080969471202246720) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 882782497342226444) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 8264843990133075312664) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 981883680853540916) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 134699301470216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375445) (lf 972859988789952534) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286727) (lf 3359063) (lf 96767089967126) (lf 286727)) (node (lf 6375858207) (lf 9150287705672744402968) (lf 6375858207) (lf 6375858207)) (node (lf 12953518256) (lf 1080962874132086836) (lf 12953518256) (lf 12953518256)) (node (lf 14967070927) (lf 1103486371437723656) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 105562176487435) (lf 91270471270436) (lf 1269899)) (node (lf 56628540137507) (lf 954846691000483864) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477229061658411016) (lf 1080963973643714614) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 61030076604459) (lf 16443277380) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570224147) (lf 98965375107124) (lf 13960151120) (lf 5570224147)) (node (lf 11879702695) (lf 1035913683047759900) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 116555346772026) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 1026926274868150279) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 954875278302806092) (lf 6510288983) (lf 6510288983)) (node (lf 3162391) (lf 999876089398689804) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3408225) (lf 108861718052886) (lf 1597579)) (node (lf 87046201075363972785569808) (lf 810731499703140376) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 1103472078591655956) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552966797) (lf 83568655269899) (lf 999900283486847014) (lf 112711552966797)) (node (lf 12416589989) (lf 8486529178191163850776) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 954863182332723254) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897103) (lf 6124949611188743929864) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074117) (lf 1080962874132037643) (lf 114362363281476) (lf 46730922074117)) (node (lf 132503030849709) (lf 8486421093999130017820) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898670284) (lf 1117018059967332410) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 206716307161176) (lf 12349145096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119309428007063) (lf 1080976068271767563) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184567) (lf 7822284272944942678060) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 1035944469373567060) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 114358605185036) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9463472261) (lf 3441003) (lf 12349292570) (lf 9463472261)) (node (lf 15235113123) (lf 819738702179123224) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 98963160743988) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 134701180551200) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 85770967367708) (lf 12349423658) (lf 1433739)) (node (lf 95669055742090) (lf 9150359765465805717532) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 8855446061760190873654) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 81372987424776) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117108257235077) (lf 100064887128118) (lf 122059347443786) (lf 117108257235077)) (node (lf 3691421747) (lf 9150566931048665137180) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8265096213702441074752) (lf 14698569875) (lf 14698569875)) (node (lf 16510599358) (lf 8781541966586139164680) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407194820755) (lf 136348770959446) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 1008900880974135340) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 1080987063388209238) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 855765297221861396) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3473779) (lf 122058139484192) (lf 1237127)) (node (lf 99517413499043) (lf 8265006119719660945432) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 9150611980239078457396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029808136231) (lf 1103500667370799146) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 954857688331354156) (lf 118759067680816) (lf 5435957257)) (node (lf 130304007577741) (lf 7527091322972686172188) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1035933474257109050) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 855758700152094728) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832447000599) (lf 7114014731) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 7527082324569524437036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9002984002601856041108) (lf 9150566950839874437184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 82472767504396) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 131950455947370) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 8043600170231632674868) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 9150612004428334268512) (lf 15101304989) (lf 15101304989)) (node (lf 3490121) (lf 108861583835156) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 972878684648833046) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 7084324427007554584600) (lf 12819095703) (lf 12819095703)) (node (lf 5570601027) (lf 864790090273521716) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018337) (lf 1103500665089097736) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217707533) (lf 123154362793995) (lf 7674728330355460833316) (lf 42334217707533)) (node (lf 10847144912193109417990) (lf 1008889885857857560) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 864791189785149494) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 16443293766) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161191059) (lf 98961818288135) (lf 107764890763326) (lf 14161191059)) (node (lf 12819226795) (lf 7527136358968959959068) (lf 12819226795) (lf 12819226795)) (node (lf 6510223437) (lf 125351037157434) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 93467615510536) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 1035933474257109003) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 864785690750566444) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401625) (lf 1117004865827684428) (lf 5973401625) (lf 5973401625)) (node (lf 3293463) (lf 7453250294686092181516) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 118757322850326) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 810731501582188568) (lf 3422855203) (lf 3422855203)) (node (lf 6778626117) (lf 9150503893848021368884) (lf 6778626117) (lf 6778626117)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046286980976582794) (lf 1008889888743620632) (lf 107763280150566) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 6641602571436743295004) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 8855392018564662329398) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503521126143398363182) (lf 7305541231908302716936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980732527781374738436) (lf 100059450884103) (lf 122058944790596) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 8265096193911231774748) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898670224) (lf 136347495776314) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905708437688) (lf 104462731952136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 119309428007049) (lf 1008922873824018516) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 8486367059599694495788) (lf 12953526453) (lf 12953526453)) (node (lf 136354476007636) (lf 9150566961834990714964) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227941) (lf 828744804740546580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7969885237237047148570) (lf 10000375941)) (node (lf 55528894275619) (lf 83568655548440) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276964839556) (lf 8486484157588052852788) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 195719848296484) (lf 2007072) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 114360618450986) (lf 1695879)) (node (lf 3288703019) (lf 7527082315773431414812) (lf 3288703019) (lf 3288703019)) (node (lf 130305886822541) (lf 8855464076158700388406) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 7674521149379438624776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136348821) (lf 112155286781963) (lf 130856380121176) (lf 117110136348821)) (node (lf 3691405331) (lf 8855446047466539712540) (lf 3691405331) (lf 3691405331)) (node (lf 1531272257522515988) (lf 8855392024062220468288) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 8191291192222633558024) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 1035951068658057312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 483381) (lf 8412724198492798189612) (lf 483381) (lf 483381)) (node (lf 122610245001371) (lf 1080989262411497558) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 972858889278324756) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795333) (lf 3408249) (lf 936856480001851424) (lf 1677795333)) (node (lf 11611185285) (lf 8855301930079440338968) (lf 11611185285) (lf 11611185285)) (node (lf 5973352519) (lf 1080962874132480052) (lf 5973352519) (lf 5973352519)) (node (lf 13208400238163494748198) (lf 1103500667773452336) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 936856486981271620) (lf 9731940489)) (node (lf 1062946280693907596) (lf 8412535038512355262492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 954875276826345530) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 936823494652723208) (lf 2007219) (lf 2007219))) (node (node (lf 84023517438318590189256710) (lf 136347495383051) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319140) (lf 8264952087519248678956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7231817308207136849932) (lf 3293453) (lf 3293453))) (node (node (lf 120956816408716) (lf 6346382606463792283672) (lf 120956816408716) (lf 120956816408716)) (node (lf 12819292335) (lf 819754095341912116) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 3375437) (lf 7969930269934786052116) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7453367393773962166294) (lf 1335429)) (node (lf 53328528777241) (lf 8043555118842196099096) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 8486367063997741006900) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 134699569905676) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017446539126980612) (lf 702645114081869848) (lf 108862657576996) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 1116976278525362200) (lf 15503646887) (lf 15503646887)) (node (lf 8043708269824413548682) (lf 864791191127326774) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 16443375696) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 1008905279020367883) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 16040583343) (lf 8412580074508629049372) (lf 16040583343) (lf 16040583343)) (node (lf 7584096337) (lf 1026940568519524410) (lf 7584096337) (lf 7584096337)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 1116998270033264704) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361651925158) (lf 981879282807029804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 8486529206778466173004) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 891813890684928012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 882790193923620890) (lf 2483101701)) (node (lf 11208532131) (lf 8486313005409049673752) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 8486457135990288580660) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 16442884116) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 774704907143184412) (lf 8191291208715307974694) (lf 647215)) (node (lf 101166882275464) (lf 7527046286976412385308) (lf 101166882275464) (lf 101166882275464)) (node (lf 130306155323595) (lf 1035927976699150390) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194287) (lf 5534689829625983565832) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108257235091) (lf 864791193073483830) (lf 8191291226307494019142) (lf 117108257235091)) (node (lf 132504104607917) (lf 9150539909450900865052) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 8265060184905422045248) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 7969876220142187741192) (lf 1941725) (lf 1941725))) (node (node (lf 972878684850667656) (lf 1117009265149542484) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16711622837) (lf 7822338316140471222316) (lf 16711622837) (lf 16711622837)) (node (lf 136354476007576) (lf 1035944469642133588) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227943) (lf 828747003763834900) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 11006148640) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 1035911484024504344) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839118407) (lf 8412724202890844700724) (lf 5839118407) (lf 5839118407)) (node (lf 130307497435301) (lf 1103490771363348516) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842271574581133446) (lf 810742500255236140) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 3288703013) (lf 8264952078723155656732) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132620) (lf 1116992771199942710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919390896) (lf 828747002958528520) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7822230220957885309074) (lf 9328836666) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 9150611967044938924060) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 1026926274868330560) (lf 119311307530389) (lf 119311307530389)) (node (lf 3482023) (lf 122054918258696) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 532525) (lf 9150611975841031946284) (lf 532525) (lf 532525)) (node (lf 999920078253801626) (lf 131948912394326) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522875) (lf 936849887495585812) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10268778629) (lf 3506553) (lf 936857579513495584) (lf 10268778629)) (node (lf 15369281669) (lf 8265060162915189489688) (lf 15369281669) (lf 15369281669)) (node (lf 5436383241) (lf 918834384642457654) (lf 5436383241) (lf 5436383241)) (node (lf 131407143297191) (lf 2007224) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 94565113888779) (lf 936857586492899398) (lf 14026940553)) (node (lf 3288719403) (lf 9150404801462079504412) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1026932871938015290) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 7453223270889304653832) (lf 1859795) (lf 1859795))) (node (node (lf 100615985504407) (lf 918839886428602432) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296204436) (lf 8855247897879028072492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103367511432038939215151126) (lf 8855464081656258527296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 792710503452639244) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 7084252369413516525592) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 918833285130829876) (lf 4362592289) (lf 4362592289)) (node (lf 12913153249393756520478) (lf 1117024657037197418) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3490125) (lf 122055723565076) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3244383) (lf 107762206408726) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 774702705905336344) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235342531) (lf 7822338320538517733428) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179345) (lf 1103490769752735756) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 83572212318232) (lf 122056797306916) (lf 112711552868493)) (node (lf 11208532105) (lf 8486511163792654336024) (lf 11208532105) (lf 11208532105)) (node (lf 981897982089117834) (lf 8486421108292781178934) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 16443621486) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 98963160465415) (lf 7674755369545411149892) (lf 46730922074131)) (node (lf 11216124826914795126800) (lf 9150449837458353291292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 1117015860944044090) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 909828288926007304) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1026932871938015243) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 94565114003500) (lf 12416639157) (lf 12416639157)) (node (lf 8120967257) (lf 1117004865827848268) (lf 8120967257) (lf 8120967257)) (node (lf 3178785) (lf 7969885229540465754124) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 882806692369694746) (lf 4630618117)) (node (lf 11476983971) (lf 7084369463003828371480) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 981883680853770292) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 16442900502) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 85765799510027) (lf 96768432144426) (lf 1302673)) (node (lf 90067113590792198824411146) (lf 8412490002516081475612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 981884781439172662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7231790284410349322248) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 1035927976698888203) (lf 122059079008326) (lf 86321931657349)) (node (lf 16174686353) (lf 85769021210652) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 8855355995265201438784) (lf 14698586323) (lf 14698586323)) (node (lf 16577716415) (lf 7674737322161552801800) (lf 16577716415) (lf 16577716415))) (node (node (lf 85231410240267290920763402) (lf 125353654517846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184537) (lf 954857684774584364) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033349713947) (lf 1026940568519524438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 7674539170375017906196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3506545) (lf 107764488110112) (lf 188423)) (node (lf 88255274414894044026257412) (lf 7527136356769936703512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113263053914246) (lf 9150593965840568942644) (lf 113263053914246) (lf 113263053914246)) (node (lf 9003074083391570215076) (lf 1103500667102363686) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 864785690750451723) (lf 107763951239216) (lf 3288473613)) (node (lf 95119232770189) (lf 8855247889082935050268) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 105558888153146) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 84671522357256) (lf 974931) (lf 974931))) (node (node (lf 30238247673875) (lf 123154631229498) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482805) (lf 9150666010240467468316) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1116998268757917760) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 126450951569419) (lf 18143888187405) (lf 18143888187405)) (node (lf 368669) (lf 7084369478396991160372) (lf 368669) (lf 368669)) (node (lf 14832853197) (lf 9150612001129799385178) (lf 14832853197) (lf 14832853197)) (node (lf 3342663) (lf 7969876226739257507860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3416479) (lf 13556596768) (lf 221195)) (node (lf 125906229436549) (lf 954846689658306584) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101460473105837752328) (lf 1008906378532044854) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 1108012517094375590) (lf 16443228222) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 819754091852234759) (lf 936859785516154954) (lf 1812111379)) (node (lf 3154468903) (lf 85767678803996) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 116554004594746) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 7231871349203642138632) (lf 2040053) (lf 2040053))) (node (node (lf 819742003801809030) (lf 105558888153099) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503578662) (lf 7527091331768779194412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1116998268758081600) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 891789696731185164) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 8412417942723020161048) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 1008905279020417076) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321435) (lf 1103472077786349576) (lf 15101321435) (lf 15101321435)) (node (lf 3391829) (lf 10066591766) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p32441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb22924c1f524e146de04491b6a34f02248d3518180d646028c3c0f7230d125e04584968163021405840ad810a02b232dc7010cb50dce382837286eb1c141ba44998116126224ec08b09390a6603482988593022416442c581120b12163c089058d1596381856482f3019c0bc418180ce0602055c085015502a604280a8815f0214057417b80ce05ea32cc7010cb1198638086608cbb1c0432e465f8e02197a2b5c7030ad5159e38185668ac71c0c2b145698e0615a21b8c70506e10dde382837686df1c141b747318dfe1cc20e5c0870395072604381c8839f021c0e7446380d6118a232c06b08c906860d09248a4f71c5c396519f8836467a8aec06922b949e618b922ea4ef1e8c10f52758d2e1ce2939c1a124dd491e9238072a4e301fc07f81d5037d49be084817d80ce05f2912c0e5244905fe033817ea4db1a6c176526b8bda07b2909c2fb01d20fe418e47bba4261eea911c69b09a147be023806523dd119e03584668fdb1f643f6479590f61e528fbc2f901be47dc1689222a46b01f406f82d9007a024a3dcc00f246a1ee2934c0fd030a05b28c2c02b002a112a8bcc08922f10c860269184817302e43608320a4cf0b6406f91f4851b0184146526587a22be203cc06500f1498e07c926189ee035a910d221012d497e19480d6a4bb0cac06b4783909e1e0a92dc66b10c620fa3c6c78d01711fae43e87ea8937022c24d43398672035a3e2c0b90f8a05ba24fc08b093d496612b83d5063948161be9204a4af00cc04b477b8ef602e28f8c05d031605ba3b8c77101710c868f88320a4ab0cf420251fba3f60a32431c87f10c61b9a911c09324461ee2929c05d006e01ca928c18b01c60be4902524f80ba216a90cc3f90641481602e921910421ee4145800b0006481290cc05d0eca1e3c90c478d8f1a0a3a3cbc78b0f2d483600780b9241a1d323dec8210f79483e044920ea49b0354297524b80ce08440bd5249821248b23efc7d90fbd488691080b88ee71dcc05c430d81120c32923d22b043d49163b0876a857f0f1c15f52438a7217c42e1524181020afa91fc3d5247b0f34602523b879e48e61ea8ce8a46f1ef4911c8210edd2cd604280f105ca488a186c23f061a0b22543ca87147230e40918adc950f2a1c090812916692a1e543812b140548d64108752a3c714dc2ce91e28eb31d6440252338a62185a409c87f102521c643988708ef31de405c47ff90fe1ffa918c5210dad48be27c80d6a43b03bc90e522d80ce083c1c681788f6f21ac3db522b8f461d864358760a44b0184912417380be02e43e28172a453199c2b88dd2a44f1eec909831ea44b00d4039476990fa1da28f9d1f3063d480637392011061488e02880a88f1b1e343db52218ee221ec3b3521f81be0b6418f521d810a011c05447758eea02e290dc0d7004605ea90cc073000205b290bc093063a48563b4921390fa1f023bbc77701711e2e435878a8f8b1e2c3c6c86b0ee91dde3bb878d02d91d563aa87c48f0f21ec3c3485b80e602e442d875c8f33213c3cc47b390f61eca908c089061e483e11c82c88fbb21ec3ee520d90fa1dca905c79f044148260749207843e02e442d879e839b021c0e6520582da01cc901c78710f61d723bfc87d0efd48064408860a3ff0e8c20351f9811247e28cec08b233947f63aa87b8908b21fc42251fb8f7202e43aa8778a3f30c3c16341d1810e07428fbc2310515074608881d0a3eb0c748f9c0b923e31efc42dc87b0ee11d5e3ab885aa3df03bc03c51ed84ea46928f5c08703a147a635987448fa7167c28b91b28eb71d6c3e942438482090c37e51e78e2a1cbe37f83bd0e5d47961e98abea3c7153c8f0c8050e4e1d663ac8876a3bf1c2439147c790fe1f1a8ecc70523b1477638c86ff074e1cba8edc70f08b615d28ecc35306e1475e5d683cd1735475637f872e8e5b1bfc39651d3847600ba8e8c8010a9d1f2e44087caa39f177c39c51cd82ce0e028e5c6ff077a1cc2432c8650dcd20064398800a3931c543a247938eb21e4a3eac819105e1f528e3c7fd1023220440851c58aea470e3fe88079102201a8e0d1bd0df946fe202832d86820cb406b51bd805200ac32251bb8bda02740f751b98e26162c0b38576a36f0c3416251b58de21bac2d3872ca3671c8c8d8c6150a6321c443988288a4f149c0618530a35f16048d6c5350a9946ae00a802b088d46a60448239234f0c3c16251a58e0a0ebc1b751a3817e030c30551a188de3d1222fc06b08bd1e36427878c847b0324067802e847708ec11e86fca33f01ac27d845ea33b13f424f519b8da61b6c18591998a0a035a8cbc5e509ad465626f851a903b21ec40e51938bca136a8c8c69b0e71463e37f87150e61463630e8738a3171c1413a8660a307022c20a9182a31313d4230c06b082611828c3c4f50a5d461603280f700f1460e25984f3092d460627a845ea2ff09fc135802ea2fb1c342d18726a2f717b439c517986220b1a8bbc7250c9645d6437883390fe20ca8b9c6ed22e31a6c8b7c5e50e710e6637d86f30412082c1cc516d8916171a8b5c10f22d304640f651678e16164439351658e1a1c9a8b1d163079a0f645855163963a0f4c67551618a82150c017515f86361b2a8aec23f061a0a628adc5f10a7217028acc5870a1e454a8abc58d0b3e35528aac5110a2e36528a9c45b08f9) (ReplayFast.packedGroup 6 0x2134448807b0a8a27942eb849925f3148431349e58de61d0c3a3820b260d278e03f808313ca26cc97a89cb25f2233c1e5881b13a21724426889100f617540e193070e861ba44f153078d6e1ad406b93038a4a189a980c6b701ad4be64f1870507ba24724f2c70313c70f2c40d89d1109a4c0c39c49c1829e0dd23ebc1430ac9172603f80830bde17fc4e589c10a7217221e5c9e310362744426808300fa020497c89cb0bfe4c1c4d183cb0ba61bcc3a1869f13be1a3442587f726250f2e98089b3103627442ff80830102277c1e5869f09fe1a3435e8847062e21c43a387070e2a27044f285830e4d0f2e03f808301021d0c3a487070e2a0f844e089e50b064c643eb872710de211434786e307954c6643c8722a60f206c4e885ff260e174c98d93190e854c6e40d89d10bfe4c1c2e984910d7a0c5c3a393198dd21c1c38a931b13c94c1e40d89d10bfe1bcc3a38743062e4c1c24886bca60f206c4e885ff0de61d1c3a183170d3e14cc98089b3010602044ef86bd0d1a13e44238623100215f42a68427260e1342980c81b13a217fc4f187030a7e174c98087070e2a2794392886f0fd24c644d1931b903627442ff89df2636211c4388739096e188c2be8722a6374c2493a89d8a633020c03e93138a2212b2980c81b13a217fc29f85d30e8e1d0c18b84ff0d794be603f80830b8e14e44e0484d80fe020c2ed85e3109925961dd8406909b272c97a89b290374c0498a92f900fe020c040881b109a212c3eb87f7103225944e585c50b8e17bc372874707c20f2a4b2c08300fa177c98989a29037277c97c807f01060204346868f0d3e1b8c3a187450bde0f8498c89cb0b8a206c3eb83cb8796259298cc5e1119e0f4c4b25317835a07b298ac7390e0a24741e78964a627143c25653118fea205a987c3370dad4c0698089e326071a549815301a6024c2a986c08300fa4bfa985d30b13b21a64981530b93be4c26041808125ed4c06041807d10961fdc98093078d364c0e47a83d112c94bf64388846a5f34bf44e0871513ca1624383808300fa2594393886f0fd2211497c83d12606278a982c32f08014c0e47a869b2603268c97fc51309594bf64e0871513ca162438386e900fe4bf44e5893fa48624fc40a52fd92ca1ce42f083d3119d24fe43887268fab01fc04180810e861d142f785ff07c20fa44e589c1127e259429c834b07961f542e452fb89ee149406b52f98106020434889d913be4bde318868ea5eb14dc2e340098eea002414652f38bda46ec06b92f1810a07ba977c05301554bb624d849f082a464a975c1df01254ba62f381f29f034ba477680db1f014ba607180dd1d614b9e02380aaa5cb0c2c36792e389f21af2970c0870c0617fc06b801d03954b7e34d84d8a5bb045c0e452db87f207e492352d984060df40b652d78392073408c85d285830b3411682c0872305f41c89180a5ab083c0bd52d38c421ce2968c6cf0a5d4b3e2dd860aa59b17a4965c7030e714b262f58738a58f1c743a1439187120e4420fc41f083a1bf2962d1fb088d4b0e1d483f2a44f0b9c91352c1905e20542e052bf8d6a1d0a95ec35306dd4aee20991808f571eac12b520b8f0e482a95cc6d10e714ade06d803300e54ad610983f2a5671a4c39c52b18612084c931519984264662957c0f500f14ab60aa815d021a0dba955c10903014aa63ab8860a4f3083c03392788f43088404a87690f414a9e8fd844aa54b00cc0eb9246a3330c5c8cc52a38a021192950c7810ed548ae9158220a53f104c94ec50108bd4a6e2258697232d4a66209845ea52f195c39c52958826111a949c02d08914a4634b84d0a51f1bfc39c479782de1e5c0e0528da4d20fca3a8c7830ea14a2e1c69289841e05fa943c2e90e714a162f48738a50708ec14044618a061182940c7050dfe0f0a93fc04b00f149a618b8742a4cf13d4233525781aa0fca913c4cb01590b0617b92270581494693580ac901f203c37352218ec201ca90cc0f3098e02b290bc4130895480e9018072a3f7106420b86fca3ef17ac0f751f185f2468606f803d05b221fa440c3cf025921fe03e921690fb01f48fb487b80fa499a439c07d244121ae03091fa8f1b01843c64869809201e215fc081057d219e17d921890cb07dc934485d83ee47c2429c1f724a1214603e9256909f11ec8d0407380ba01ca0dfc07f037d0a2e030828a812f01f404b409980fa0262160c0810581070603f81c0812701f4049445d80c61172147c061051d05be02f816e82e3017c0b8416d80be05b2246c0830919025603e8094906b144c255482f90e62192405c87310151f8e43987e28f9f21cc3e747f190e620d23f4c87f0fe11d3e435874e8f5f21ac3d7478190d61e023b8c87b0ee11d2e43d874a8fb721ec3f447d78fb61f5a3e4c7db0f9120b6417882c903320bc40c480f905e203a402c82f10091fde41787f68fcf20bc3f3484990ba2122420c85d10811fd642e87f48fcb21743f2483790ba20da3a9c8810ea5210e4408842907b220441e47d98fb2214a411c7d910451fee3ec87fa9043208442847b190421ec23d2c84f0f491d3643e874c8f5b21f43d646e790d21b9a430c8670dcd1d4e43086e6801f1d4c00747518ea2003a3a7c74f001d1d363a6800e8e971d2c007524781c60174923527d80ba07d40728191006a07549235271861e)) (q (ReplayFast.packedGroup 6 0x24a91bc2f7246d4fae21186fca7d3015c224479783c60572081c1fd020607540c28796a7cf1c148c853e58a46189a9f1c1ef25d24f8608591eaa7bf13fc21184989a271c2c38693df1aba0f3468948179092205a9efccbb27bb0fa41d1840296634f749ef89ff02522cc29efc12102562a0a9eeca3515b2048c61a53db80ce01940d9521b80ce486a9ecc86f106619229ebc6b327ab1c6c3a153d38a8211229e8c71907561cc29e7c6e306cd4f3621893cb8c6219229e4c5e70c4d4f1e1d091d8a78b1c741f48746a78710bc32453c188624c629dfc737277b07bc0f6804f01594eee32484ab27731fdc41c53278c624c9c34453b386ae04f41ba53b18c6220c44218688a7371a8431b868892c71a6c05382ee926b16a498d48c180a602c241dc7f110b11f2649a801b010a0224043939b04960cbc136827105de241c4b18737068e25a4318864b10761f241b383dd023607c4460539b80360214044939aa54b257c00d496b810a022434c827b05e1257e0428089065e256e13682ea92af09b41bb49518b561cc243cc4270acd006e43c92a512e2208449a870d0e4a23741ef88c1272a257c43b882d12d6167c00d895b12ad006e9ca895f0192031c062801b010e185428992f312a1208619e8821080d256e2f785f12722256a94dc08b010a009c009929b09a521e643c92a5274d47a638d91e8925b24b409588d2a18b0af486253a18236153a9c9c5110d854e4604580870bc2175a952c82122fb1c548ea41f583ea4a927fcc71723a921e61e888789f7317948be4fb78dce3d6e402854c91db1a4439c48eb8916456a473c5ed09ad236613a86f9234921e646c88eb11ce23b443c49039f8a3edc0eb8f5a91e3176c9d848ed8e1a4e5447885950e4e21bc3ff8fb891d72364410939112064e4c9d188ed010e22649d088b7037a3fe40b388eaa743021404381f1029e4e829c9c903010a021c1e988b7028607c2481c5eb10f30f4c45b4821877a4e4c410887912060ebc9d0c3cf11ad45f634993b29f73021404381ef03d6178408d93a911d9240e197808501120bbc175869904960ebc481872510de20cc1e789251eda246a481c70d120521e641088dd077a4e4c49a88791f72230281ac08501120cdc81a4fb9875e3ee243cd3952742257c12593b702360db4483834706ce1f2443c917d0776227a9dbc085010e07aa9dac73705dd20861e883af07b6241a275c4eb0d5e20843bc53b38116021429084d6a763022c04385ff0bad4ebe37c8374a75b122c2e053ab8b2e4ea629b854ea747022c04385dd2745473638991cca7274e4c4b853a787a223f29d2c48b0d1d4e4e1d79392a74714fc2ec53a1810a022404382f1273f1cdc0f7539d8a7245b29cdc32f05d540d634a82ee9f8f1cdc04480851f8d1d6e1c0875b0e493f1e19782ee9edb18c43254f5d9eba3db27bdc70d27353d767ae8fc703b23dea7b6cf6d20694e6e1c087270eb71d6c43c53998552101a9cbc52f09ad240e1e78902a72b021404385e703dd265e1e68996a7270f3c4965391804603140c04f7383be07547b946c786321b1a7dcc3dd120d3db67dc81df1ed93d760ea81d71eb93e160ec8f84848b091412386fca71f0184115874a8c27037c0748ea48c1f183c3098f4ea71b08ac12b538b876205141bb53898416072225ec5e5097a1ce29c3c50308c94e167cc803b1fb52f4e1eb8bd2a70718c48bb53818c9e4dfe8ba8724a6fb18c4326537ba2ba0aca953c059254d2676216843113394de697e868aa6ef1b149bac75710e94dce4008846a6e32fbc1ea8c9685831b0434382c0a6df16f4246523785a248da920c05502b148de049923724814db633b8298a6d70c241f95369a4421daa9b3c089061e035a9b2c4cb263d4d8e08b91eaa6c31d343af47c580be1f129afc059005d4d7619a869b013e0bba3ddc2f7063a1eec920535b841204440c0441b89f6106a9acc20b061e0fca9abc2e726ab03c405653538bda47429a8c52b0c4d4d1e2019347080d4d3e1ed8b98a69b116c89c534b877e4d262d5918ea653178c9945347a56218aa9a2cafd07b233729a1c62f0c954d0629a857f0a9d4cfe2d6918ea67b179c312533b865e101a99cc3bd231d4cde136836ea66b05041da8370a66705241d88370a663178c39c532f8bc6158a0aec10b0391055e0ae801502ad4cb629f8562a6570efc398441b8836119a994c62b0c4a101c9588402a64f1924992c7f1108d113e34886da888b111400c844ea6470edc1bb5321897e113a98fc0f301594c7637c865ea637177429f8564a6331ffc41986490dc2153298ac53f0ad14c4e3808738a61709ec1ba51d1814e07ca4f2c3b106ed278e19e86d493bf09d41bb49d9887a197a4e8c7050e71272e4138614936718fc01749a380fe020c97a853723a220524c7c33d080d2476437872691eb1c0493a48cf904e20a43ff88710a9e1b7c393484d829a15a240dc63f0c7a00ba3eac5950a9e046c0f945c98a7e174a1e5c6f30ba50ce619c93150796205c424930a86730ce41e588170fea206c4e8808300fa1cdc2f385e50bc6233c4d189b3095e109c21a89d9103627441ec83df07ba263c47a891d0faa09ec378865e86730f2c40b88490d3e277c04180810d190c9e1938338879701fc04189e30a660f2c2e389ca87970f2c40d89d10b92278c37987430d6a) (ReplayFast.packedGroup 6 0x16844da88b50292050c49483dd11a1276e06780bd08e6276c8a449a1913626840d685b90e0615747a9846d1e7a449a7a9c89b0b721c0c0358f43a2723cf6767873893b75024297450b9e7a276c1818f430a153d1e1da815a8a17226c285806b22723b3c747889b227a06b4a0285b89e873cf44ed83031136033c05e846d08e63d0c8958e87224e06b42948ecf250a16e27a1c4731136276c79e89a1019e02f418191490a52130c7678e990e713cf618180cf017a1a042368edb1fe63f84795c5291d9e500a340c06b1fcd19f634086f10cf93c068d887289db7008400887030e02112c71749e18066216a4edcfdb1136019c4ed81830b424ffc23689e10b72157c757d0090316417a4f0d00f031641924edc89b00ce01944ed81b7116a167c88449db913601ac4e1c5af0abe228687986af88da43f230bd0f708da43ba181c89b00d6019430b83031e3a11eca0f90f90d5e3f542af85ae8d5f0c0c0328067023606c43574783825e152c2d746af8c2e019403583031e3a11ec4e190f88607185c035806706061abc81243038c2e276c03583031fcd1466019936901290c0e44d85190a1e185c18188a113c216bc2a5818308ee032c05e806b003a004401a80fd0d5e41ec88d85550ab61dd47d0878303a607540559051097e174c0e5478380d201ac8588035025e1e0c3b19253244a425415390e08eeb077c95046af8606226c28b850f0c2e276c4f085af0e0611dc23d80cf0196182c29f85dd0ad21dd421e86ae8eeb00840088775089127b64f6903903b23dfa4f6c1df03aa3dc24f0c47b1349276e181847b114206b430b89a580d644f2357c6af0e712286181847b0c2e143c44d80cf019601ac2db8e8d1ea6505c30588a32842473a449c18b20d91dd638087390d2e1a444d246af8d2622844f689db0d5b18c49ec87288607226c181850b8b3e161c4e243038a2e143c30b806500d63d0c44980691e02019c766850b0a32226c06780cb00b600847a089e1030606b47608eeb01fa07dc76d85af0c1616ec29f85dd0ad20c0c3bb87750ee61dec1bd837d0fd61f6479587411e8e1ab43578637050e4fcc29d874f091a00ec79e8eaf097e1262181c06900d601941818f009db7019403580671d9a07dc07e80691e021f14181c30306023d1c3a08f2a912701940358e0b010601fc44488931e7a3b6c34985cf1da92786035861700ca3d044e1c89b0b6d223634d80a709b5185e44d8517111a27b4237872910ee20b423484710a161464032941d1e4e3d54a168f3b13423b1c07e861700ca01a42388f07285a224c03581831386504422d81f713c2505438d8681060250c2a19c89b0b5d2236238850b0a1e146444d8065283a223479354318e823cbaa17c02100221a4c3488448934306b42af85b8911b019403484711e0e50b42378f550a1216dc0c181ad1d8e504407e81f72812223479787411eb21b4c33386931341223602d837d06021ddc446845b1121502638d9408a82b01940348f0700b61ddc3bd837d0fb23cbc35787411eb149260d685b69dab032c00e917b0395220629b854d0ffa20442e181d51102492275cc5dd0e713a867518ebb1d42075c75c4ea39d463a940ec8ed49d47077c0ea8ea28c2f50540c28616a5430254950812ea8571a4c24c488d911a1f12a05c0651e4d24de0328ec687570eac4c6489ba3ce226c49e871523aa50aca08940b285a059c1d58936a85b019c0328ed2a85701ac0338471204e279e0c5907c9137226c8be48a18d26279a44dc3c123ce22841db889aa8531a4432c54278c5e1922a12c53523b5508e19b8406a84322b4a0a850f0d26228a906c06b241a11c423b8fdca41b01ac0328ec108d23afa765c06700ca3b2a0afc16302be4832a0fc47108ee43b2a0ec06b00ca44fca0dc4711ead506634c8738a27704a42a94f5380d601947a984712275505e035806708e2408c0c59078a82b22b428b88b2a8270f048c7540f8b2616044dd4fc59f8a163c2d089ba9f8b22b42c388a49f5f1c54396493d8e2a24f43964ecb9f5e3f1475e806700ca06147654fc580ce3ebc0328ee49f5f3f140c581911f5d3f167e281871ff5501e06780bd0a523b3c8e754058aba1ce2767c0cf017a14bc3498528931b1c648ea493d8e2a4fec8be83b70e5e503ca09940722fa0eac38a872f126e24f410e8715019e02f4035806700ca26ec0b38ecf1d9a14bc22d9409139d24f638a917d0e5e0eaca098937280e24f44c6806b00ce01944be8167280924f68be87150e5e0eaca0989372812033c05e806712fa14bc0b3902c926f24f410e8936a827501ca08c0651de9501e9fd94070b61503e450889b87aa226aa03d3fb017a1c548be83ab0dfe033ca03852f0a5250363499284a81726ec10e897ca81301ac03486b30d01501e035806900ce452c85c9139205a42040c5889d11620df4340874122294fde9fb844aa80b116c766540389861ce2a00c5e10e714ffe035806700ca402c78e818b20c122c6458845b11494ff634c827b263a0dba9fdc71527f30f048ea53f780d601a49fac63b0cfd4fce387880f23b5209629a91db0c2a201c41253f185f221aa9f7c117021a07b29f6c5e103e548de59d858916911ef6115830305191e6e2818466857f1c743a241bf8b9a47aa000c3c705a20afc0df8001001648da15fc79b0f321ef43b682bf0006))) (q (q (ReplayFast.packedGroup 6 0xee433284c3088e178c294466580d601943328f1d08f243b2332c47308d63c6a1dcc2350c1e224c03580651fb23c8c87c89d508da43c211ac8930042007400882350bca179c2f18447077219940ad83b502a9233e38587268773007400888cf02b605541dc89b5135616644e248cf80d601944678ec108f23f72467c47308d63afa11ac60f1126033c05e806700ca14a426182350cca06cc7e2466580d601947628fe508da3f7a11ac8930e6e183c06780bd0a521cd4a038ed5099217b42f484c309421424285806700ca0074008877902b6060c1dc83b10cca08d446785711da211b480d48cf937626ac46389c512fa233c10c86188ccb503c4da89aa846b01ac0328f4120f23e7c82780e30469183e449850b0bde01ac010801d00223be433286291e9e183c828913520f211dca0b8611223222b42b084470bda3d1a828c06b00ce503c23c847b222e40842b0856d13553f8e70287388ccb01ac33290511fca11ec7f1505188e63fbe2388fee8ccb01ac03286651d813be60358ef920a211cc2389104a0a343e423d90f69e9f019487090729127224c2854edba23a11e489e489380d6224c7028f4f1d9b245474684791d01245623684732255224e2f787390c4a3b3c30e460f8bde01ac03380651dd63d043078ecd0ada26ea30ec06b00ca1874427889320ee3cfa449c4731ea1187680490b120ed142e76d89150a16224c846847108da11cc87790512252187489150ef91264234285846d08e643ec87790e0a1f7381474250ef88e611b439c908f2255438623990b188e24522846c50b112601ac795850b00d6423489e50958c3a424a846c89308f22454846861d00d6447474790938e72423e06780bd098a50bc29549b58b1a16044da508d80d644fa83bc06b1e55224e285806b00ca224c7a2806520e73d54032846f1ea1414601080110ac240762f284469df301ac0328f1d1e4611bc7904893922a142c4498ef92012414480e47c18f5a1f02828ce05017a033c295942f2319405680a8f44a073004498f90258d2a1ce277cc50b00ca3d5477c901d80d601947a28065202b11ac79d4f4f80d601947078e0b08d6382277cc915112613148c68e0580420044381870108952756010801109861584223489380ca3d5a285c91500ca142c449861f1ead26762af8ef89127142c76d806500420044449899d1e9e3c9423481ad13aa3ce24cecedb122a142c44980650c3626742349015035a16a47028f1b20333d0c39c4ef99df21de280ac06513863cec77cc55f1e8526c600e80110e0a26c24e1c9d1003a0044965815893631c0c0ac499d8a1626660328f50915326744cc842f1361224e285861780ca01ac7a2450b8afa245476d850b00d6019c449847708da185c2d485a7138644dc8109077031622d4452870b0e4621b440385750a7217fc45449c380d6270a30bc46d08ee109c03586171387187c89f461780d6019c00e80110c2e40840d6815902aa41dc1b681d301c6062c0fb89a52125224e48a8edb0a1601ac01080111386187c30d8893035a16a477c844b1e864c4a449c9150a163b6c4e1861f00d60084008889313aa3be6a0f90ee91273b6c48a850b1386187c77c861b112640542af912700d611c488e501581c601ac033801d002205640aa870506da074c39c8f43203211c480a901d2119406607180672032423c80ec1f713493d0e010801108961a5c2234ef980d600840088ef913b6418c23890609df341b4238906e9387008400889c320e63be44eac55f089627542234ef9835a419a4edc55f0896111c0d689d58d2e1de24e1c89300d6019c00e801101c6270c88d90fb204a157c0d681f702b205541b681d3134a42524e1c471229618844e1855f225d270e89788f58042004422588f5088d269691592529127008400e80110306224c2af844b088e05544d0c7010d2e45ea449c06b00ce26842388893202926864d09019031641ba4d0c61f203a062c83949159db6269448a89a1113601949248f269343226c03584711342270a48ac9a50a1624544d7c47113aa276c4e74915935e019448a8f5493ab116c4dd49af8a16226c4ea8065135e16647aa850b113627544d78599134a11b44d78ef90e512696285889b13aa01ac4d289af0b3250cc89e49a5a0a23b6c81c855d0e0626947a1507b80d644e27a1c06b223a11dc7a150519db640e444d806b00ca492478e503980d640e24d2c50b1136275482889af0b3216bc4d250519db601ac2af9039a27a2456285889b13aa3b6c2d288ad0286052446683dd12293cae89c847b22793be643787ff0aa53b6e34080cf017a24dc238846d08e63b6c7fa8ff31fc23fdc30f8f2a846b075c28c4233846a08cc3a948d18ea621b2332cec508de3b0a285c60d0a1624dc306889b11a20c0c28586652072414444d80651df216e42ae8f511d9e4b2a77cc0cf017a019400e8f4d1c1e3be42948ecf06da4a149205051a072226c28580650b6e3c8a81cc50b00ca3c9c0d6850b201301947aa4fa18e5222d2332c50b0cc93d4e31d865a8ccb199476780cf017a14a4125806900ca0ad40328f531ee3384c39c4f53803a00442f485ed1e8e1de600e801102b20554334c70522f5199603283031ea1041617c805b0ee61de49f8874d23fa19a43328105020e0a2c3a9815f10da1c8c45a492986024812468c59f0b26) (ReplayFast.packedGroup 6 0x11cc8a6461d807e15bc0c382e10e9e18744d785710f4126be30e856f007e061c08d806700ca226c0d988b48c3b0b8430e89af0add187606780bd0c3a14a425082e10ade11cc23690fb007e061c238811b00d2016c3948877105a245485d89c9127a45147d484e7082205b430c49d5905a18623d0c9c5078222922b7c03f20120b840c4856f0236019c03287a08e9f00fc08d8ecb0e9d1e162d488a48e9f01943c28f2682db00ec03e80fd03ee227406e876b0ece1e2c3a78771050a05b249ed08f019e02f426385290ef21ce23c2c93d01c641a212dc0bd0042004422480ad0c2e191c16587850f62096a49ec03f006a01cc03588a10eba1e1c3af803f006a0b84239811b00d2019c032805b0362220c4ed893d20ca403c85289c910ca07dc07e910109ce10444ea49db80ca00fc08d80670362220c3ae87870ebe0b84238803500d2016c831900d214621940fb80fd02de114c22b89d593aa1d3249ec065007e046c03381b11c0a1d7c3b482e108e200d423980cf017a423c9698529115a12842638e4313b617bc49e91b11f41390e7fd889d1ec9276e032803f0236019c0d888830eba1e1c17080fd13b6419c6fdc2050ae205ba4edc03f01fa1d743c3875f006a0b84034805b10ba21940fb84530ae2115c3a690a713ab0a143b84617817a008400880ab088e074c30b49c98042004425991832636111a4e1d11d08ee44e24dac2a70cb524a6101892885c30b84035907c8c2f152c09742e185c20c0c30b89c9007e038c01a89c313690c0e3068302935707dc92342e1939226ac30b803f00d643dc033806b204207dc07e819101c600d430e807305c21d7c306877f025e152c2d883c10b5d272600e81d3019600fc0e481d500d6414a4e1c1f705c1233618188cc937307dc07182e0935726ac0fb89b580ce01ac81349ab8c2e00fc01a80cf017a01ac4d58529094226d44dc876b113a3e8a4dcc19101c600d491049b5819e02f4767852900d6131c26487390e061bfc74084790b5e3a324d5c617007e06440718035136226aa0aac62102a926c691087a29357183430b803f0322038c110806b007e185c4d581df1f4526ae0ea81d300d6032c05e801d002202ac2f284c71356072c4d88e8102a926c605e8011015612e42f2806b08f226c43768e8d0c3e174a4d8c0bd002202ac2f28154935701ac721815486071844181489d83be22724cec08104621d324bec03b113b037404a47a1836622923bcc0210022178c80e42878bca4aca11ac1df0f4105ce06e877482d31bdc2b4403f846a05a401f8287113a05cc06780bd0a523b3c0328ec7035a1de244ec16928150a1e14381690fbd208e03580651dd23bbc2348eea8fbf01ac0328f450d033cec2348f508a1711a478243b99e2611a478b403f82d250440b480651e4e05a40358065007e3d120aac6810e7100fe11a816902e60a1c0aa850b077217bc313803f0d03033c05e84cb207214aa01fc16900ca00fc75a460f80ca016c307877b0c260374754460f85f2183a25dc4ed03f6183425d425d819e02f429586911151055600e80110c42178c2f3825d035a05521dcc23502d205cc39c425d80ca4834761417380ca007400887050e0637ec0d68158820b4dd4361403f82d208d4032801d002200fc2d685a7076e0564763403f850e05a40328f3b01ba01f4285823502d20ee40fd942d0ae213b42be806500b6102c01f825d054e3c6476382f9035a1dec08287df02e5097601f846901ba13b40fd80cf019a02f4034806500b6007c7098ec71ea20acc77d81ad04ba4ae439c852b09421a6c1628f0f05fe0b54439460f85fe3c221dcc16900d20194783416980d601a41dc90b3077208d403581690c1e1a0431088231ce61ce2411c62100d6208c7188738904706b44e146818c1e05a41dc8287046a01ac450806b1fce033c05e8529035a26c43bc460f904611dc1dc907a8abb0df442942e1831648ac039425d803a00442ae81550bce16e20b4c3b904ba1a040b4823104560334035801f2196425c17082c484bb0a1c3074169904600e423b83b9046a142c035806700b6007400881ad204e44e41028ecf0c1a41f4071818b110601cc3af87630f5a1e9411081d302a60d7c1b6839f114a425c44e816904ba10a43a6493785b2025a3bcd4050ef123d634888938c761962411c287077201ac88e479190ea1ca21dcc3b908da0a1c03390750ccb062c80f460f80d622821dcc28700d6228411a828708da0ee40d68fe08773142c143846d077217ee2b888a48773019c80f4287846a142c06780bd00ce008400885fb050e111c2af83b908e23ed47f985710a5216a4452818b1fa10ee60108011088e157c49b4287877208d414381ad13390a1e307866482e71174005828702e519967028ff3211e500a307c5fb00ca11c476345fb80d63f9c1dc8235004200444ed43b99c0a0ee4849823500d601942fd855f1d7a3f542388fd68bf70ee447a455b8f2212ee41185fa8773381411a850b00d6008400887370ab6111c2f284c30bbe12ec76a860f077243dc87a90410b7a272430890608c1f019439b80210022156c2238e050bbe3b5425d84c30bca3c8478f8ed70b7a27243088ee487731cdc0108011046a156c2238e050bbe3b5425d84c30a16019c238900d21fe41142b885bd137108d606780bd00420044449860f046a)) (q (ReplayFast.packedGroup 6 0x1e0c3be87870e960a14432401d84ba381421381830f421284261843d02aa00ec2be80fd00d2019400e8ee11e060374081401d811a019402d816d1dc63bb430982f909ce00741028ef30c3e50ca00ec05b02da00ec046807d01fa019400e877708ae0df43b48ee7012a074c9c48ea282db00ec03e80fd03ee03740b6889c84bb060c07e80cf019601a4032805b133211543d08eb11d4a3a9c250808309ce10440fb825b1d5203a417c84bb08ae15c43f58eb3091a187c967425b8f42130c7028155a572096a059c0cf004212642b7801f016600240c1803f01fa0b84034806500b6128425f877302aa09747828eef03ee077c06e897d02db1dac3b4878b08ae05bc05b845302d9097601f803b0012060c070941103ee0c0c11a41558012142a066c1f3039502ce25987a0803f00242b78183007e03f417080cf017a01a4032805b0eea0ee43c4801f282207dc0668529094212e40598eff1e263ab417c80e903be25f43b484568167033c05e8529097212840fb80fd00ca016c205804302aa02dc05984570ed2227475a4155819e02f429484b900ca3ad406780bd0a521284034806500b605b478340cd83061e24a0880fd0c1a187c2d480cd0816010c0aa88a90e020974969415583ee019425084b902aa02cc27682351d650556034806500b6055477e816d1d5105560fb80fd00d2019407482351d4e1e9475940cd83ee01a40328eff1e263ce417c80e90ae213b43e2401f85c215bc00483b90f121dd40c1803f01fa0334034806500b6007c0aa8eed1e063ccc78a81f70816010c07482f908ae1da43a6899d04563c3477b82c505960b7c9758eb0897707dc07487c482ab0b842b7800907721e243ba8183007e033c05e806502aa12ec2948ecf09b21cd42f685df0bd23b5475184c9113615c446344c98b5e15ba25dc78903060194310861f0b5212ec0fb82051de512ee2648739019a019400f87b909424b7c1628ef500d20194783841109ce019402d816d0c1e3acc2b884ba8f73019412e8f3a8993019439987011c121364454415589ce03f403480650992187c0aa8e111bfa380470187a5840a15c407482f90f89132606780bd0a523b3c26487a48f6701a40328f1905f23c1a3d2c0651ee11e8e38187958dfe16ba3c4c773010601943c484c90972132c70687388f13033c05e80650a5222242d48155111610b4704477380fa142e0328eb488af1e2422b877287730b84004850b00ca1dd41dc82f90e9e208c07481f7030600fc07e805b0f2a1e8c18182250efe0eec44347a38a160be441180e903ee060c07e80cb00ca00743d292d90f161e8c10f81d303aa072476e47a580ca208c0c18f2d077607dc07e805b110e1dfc3d2821e8f2b0194004877505c20ee43a7882307f20fd428582f901d207dc0c1803f019600743ca846906063ca43d9822103a607540e48ed88f6707dc07e806500b61e8c3bf878b010201fc4328f0b1db20de49ac479590460fe403287951e591e96032801d03a607549c48edc8f2b0fd406680cb25851e0e07e87710efa1e0a3bfc7a30f3e1e2c3b8845788ae05ba3bac0090ade1d3c170803f0eea1f7a285c06900ca142c77f477580ca384c12d86cf1eb201a4035867d00ca03f4034805b054e3c1c79d8efb0cce102c021822b11221ee43de425b819e02f4295852f016a18848c840b5819a02f41dd834280130b84236800904b602d422a9074816b096c034905904b60b8401f80350e9e03f43ba818300b63e2406d80b5054e415a3bac25b001215bc170803f0eea1dfc06d80e51eed1dfe3d084a1030603f406780bd20ba48943ae87871bf61dfc3ca8f870d7e187c29747a1819e02f401080110a5216a4223477fa44a1d7c3b480350efe025a3cad22505f21d943aa831f1f121dfe16580fd244a1d743c392d9003e0b4483591a720b51dd612d82e10a3311b483a425b80120b84236803f030615bc06780bd04b6188429484a10986132428c425b80120b84236803f030615bc12d8ecf0eea115474387388eeb033c05e8529094211b43ba851981c63e740ef85188eeb381479e425b83ee038c01a818301fa0084008860d0c3e16a43b18617088e128411a825b1bf63eaa30bc1f701fa185c3c587a30442077c7ce476381c6115490186179bf644ba22ace051279096e0719202820722743ba84e708221dac3b387810f161e543ed8dfb11021232004c2e1007e00d42b7874f0306040c22a80e30ec60024039847108da01a4855803501fa033c065875d0ebe1e1c3ed877f1bf6217430b90b708a6115c25084bf0c1642d42dd848c80130024071847108da00d407e805b224e426c039822b0eba1d7c12d8787097e21748a1845301061d32004c05b001211c415390e4801307dc07180fd244a0be43ae87610f0e1ecc42e845b08ae00223b1c4711f4e038c01a807303be07dc07180350ebe1d8c3b487a501260f5c10f40b580fa02d222ac471210102d611580b524a6114c9b040b5845601f406d92530eba1e1c3d9938f02de115405a828c820711c423680cf0196008400e87a10bb617943bc85e70c36072c24b906f224a412488f85710b7a040a3d0c5a908e211b48938e97203118762a486fc8adf0b847a7856f05c211b4239912b05c2187401f856f030e019408d8067036617ec3d0847308da43ec84a49af83be07547ba47a185c2) (q (ReplayFast.packedGroup 6 0x8440c04391834e0e423fdc0df10fd1fde030887c8fdf083497047eb81ee21a2205c70b08150976284825c8fbf00f449b47c580c226723dec9151db51ee62f2929a8f6700dc9c647a981d2219a3d2c03b11391e862f6888c8f130efc4a84785862a4db23c1c3af13bd1dfe07992268ef3036c42841bf841a06fa3bac141278d1dce24d84990a7e171620a8568852b171414a807a8bf7141418880d6852b0f6c3b985fb010601f43ba88f90d220a5447947758bf6020c03e86990d2a0a544ee477393d21a5447b476387c210123a7c5130c291b1e1ea83cf1291171603d85c5079e259a346c749080a1a7c36346438eb2459a2e2c3cf07b6171434c88da8b8b0f3c2fd808300fa0204321868f10961fdc40c930d095a14242e2895d0e6e189a2e2c3cf00fe020c2f785c512ba17fc4ac4681865e1012321c63112c1184e8ea867b0cf2140494c829d0cb917ee2fd86990d2e190a2fdc5fb133e1a6c1ed88f28bf717ec30986810d260f6c47c46818c26190e1ed88e28c271a5434d89a68bf70f6c2fd869b11ee4c243188847108a21c43f88857279a19241ea88e5084e237c30988fb077a190c2d388ef0a2e1b2c18c84068c871cdc34646138e4a1c2c47445fb879e253a03dc07b0bf62354309890b0d2e246434089228c27020c03e8613124e144425687ef1086204403d85fb11aa0c6c484807f0102248c34786e122da190c48945fb810601f434c869b0bf51a362b186f30e611a069848631108e0b5c3f8864a8c87184c493807b010601f4040868d27361a7c3608339095a4f5438d87f50bde17fc397882b122e244449585890c29184e041807d0c2501ee041807d00f6249c309c6930d2217ee491890b12320a56984884b0fee10bc257407b910a01ec041807d0102248c2fd83390c261a34984868f0d3e2464316871b27aa1a6433d86790e8a0a5409785010426035c85f80f11f21184e2fd833900fe020c42588451032215c362869f27aa17bc2e289130bfe245c309890b0d36190a2fdc92301061a842fd939a8c8723541e889048c2f1c5c39746138a264c3436587f710bd183e1f482be8bf7211442b86c48ae74bf4393456f8df219fa28dc6cb26ea1ca2285c191006a4b6a270c17f255606e2264c3cf079a28a222bc05502b511569a283cd07a62c42229c3cd07a62c4a208d103221a1a1c863440b8b0614d42bc43b987ba0f7c5bc4303935e3e1481e42e18bc61592142c0f90c51097623889c284b718ec33c4237846a3d444278f54846b438479541bf823206fa112c0ef25cd088655b8abf086a2ae20b9c5db02db14fc2ea41558c8600ba097c23f236d040e96383f281bb044491640cf8bce409205ec237053102ce02980a880cf16142c585911b6500fe026807880431c2431793d90e49004646887248013019c1708009002250b4239902e80230044033800905c200842368471007e02cc05e8f3d205902f603380bd0986407a05ec067205902ce2388067019e02f4294902c808317b40f9401180120b84008802108da00fc31080670e72423c80f403f80ce381471c4021801250b2008c009285a0b84004806708e240b2004c2e1004211b42388011224e002401f8021030e0b842b780b3008102d62f48568816700fc010818705c211b401a80110ade03f4306861f20ea038c3b18616804300fc010818528210086004856f05c20084020c0b50b6d008600880090ade0b840328681114a187c2b88f56803f1a5c380916e803b14dc2a64011807e0104008818728210046004856f05c2007400885a7016900463a7856f003a1cac00482e100420044059401d801215bc2da8009116a010400e856f0afa007c4568fa113aa21da020c0090ade010430685b70082183401f818500120b8405ac5fb1135010601f8185001215bc3a782e10042004445680410e56169c059d3f71161010601f8185001222b42b788b50b6a007e00e80090ade15f4170806b00d21e1445885730cfa1a7c39188750eae502436188b2803b3814004803f003e061418188ad0ef200744518511116650bc39c401d807e007c0c280090606220c07581f705c211c43a7806900ca12840598eb51e0e12fc7a5801d1e3202d402082a71df500760c282f9003902d6170841100ca11c40348f07007e06140fb80eb0606002444180fd0e9e3c641538efb271e1e7c0f08220816700ec11a405b8f6a0a3200fc2e108e25042004c01f0ade00242d48f430ef23f8a00ec0eb03ee03f402d877f07f60892004c009282200fc170874f0ade002400f80b3003a0c0c4dd845b139e02d4288940913a502d6170803f0e9e15bc004801f01660074181888f030603f402d80b50f66037205ac03f05c21d3c2b78009003e02cc00e8303133603ac0fb84e10306046c0f088cd04424d4c3d480b50ff61afc28d40dd81d607dc3bf822507b2088200ec01d1331032e8fe828c803b060c00e80210022112c2d480dd0206112425080fd019e032c032805b08aa3ac4752808309ce104412d81f71d5203a417c84bb08ae15c43f58eb3259e1232081c06900ca3c1422a8ea681bb004401084490942112c2a580fd00d2019401d80dd02e63b8206ec01100421124250805b02da504200ec18301fa01a4032805b0042004412e807d007600747a48f051dde139c20881f703be03740b684a1088e152c2d485ab025e) (ReplayFast.packedGroup 6 0x3eda8a6c70b22994d862f78576927f1c2c49f534588b644f2309c63b0c254c9606a83110c161d2208ac11502f94c6e83d915aa61f13f424d52f784ea1972975c489084e1342973c14b04fe0dd2970c5b1231d4b2e1de898ea58f14e42f891b8a587122c9cd52ab86361b1242ac83d10a91d4627e8498869f10b48d7434d869e0d343a8812ca54304a49d5529b8c761972942c6911ea549763488660a49314dc2458593085a143c2a684ab247b1fd4401522b885a0072913c53722d9489600b802d088d488602682b2a41b09dc33052058872197a7bbd3790e493dd67bb8f749fbb35441ea8c3c9e2b3c547ee8c0ca407167c6a351e3a3c6317c2c98c3ca3c7167c2cc8c32a39f199c9f851c7810a022c05d80c9272d453631b86a11365368e6d185930b3e471a6d9d149210618448a640679b46164c2cf8a8b00ce36b26d1cda30b32473a6d1cda30b1a36ca8e7c5811b91471e2c38daca36f18fc132865e9397490c2f889caa363126c8d3c4fd09fe3caa7a7cf4f16cd460e31b86a10d15450e386870b17c944de1eb8b60a2532dac1eb8c0ea24b14440825105a20a28cc2c88c40a23f2ddc1eb8c1aa237100c1538404a20b168c2c48a2ea207288c2c58bcaa20316942c68a8ea1f7021c04281f0a1f31c343858c8ea0b717ac82d8562a1ef145c8af4a75952a122c53a50b5891642d226dc4db09b143d6279849ea1e30c1416250ef8a0a1d12476c70111d943b621e90e1882a126285bc29d23a942d62f889cb22b542c60a181f2a1571bcc2aa872ca14b14cc2b150a38cfe19ec84ac50308bd21661ed83d51755171e0dd85c69003200442c442388461962849c815101646e2847c415093942362ba907b90162052785c3d51e1541de349928ea0e718dc6f7506f854619f27bacf75183941ae07880a8a0b715a40a185b6a0a3078c2b4504f8a1e18525d7c3db175d41269198726a08b0ee45705041a2ea1c8a81ec5dd0a7e158c98d841527d140e61ed8ab6a04318fc132865aa03b016402a8568a0371a44369501987b62f12804c539177d3fee34a930e9fc74dfc9e54fdd87ae2da279ccf3916e93f5629a8fc588623e869e68f5b9eb620e2794c5371e4314d46e04f059e0a0f541ee8f289e270f747894f059e0a3c824aec43512b93b2e76587229f3f305c1eb8b729eef0f547bb4f719ee2304a7c3c34710c624727c2c43526313dde1ed8bb49eeb0f5c5bc4f7187ae2dba7b2cb6907be2b42779cef310713d3e1eb8c0a9e930f7c56c49b388b616343938875108219aa388c3470e221d4a19fc33f0db51106330865b088226ca7a3c71f07353d0e5ed83db18e13cf61ea8ad8897703f425d4f3987ae3062799c33d0dad3cb619f925c9e571c543a14f2987b62ad2790caaf07ae2b3278fc05101613c6e1ed8ac68f5f160c55d442188424faa12bc7af04ad3c161ec8f049e2f0f6c55c4f1587aa0f6c5d34f1387b62afa786c4ff01ad3c2e1ed8bb09e131bcc2ea4f0587be2d92781c4470cbd3bfe02880aa9dfb14d45894efb86663b6a77cc3d515ad3bde07980aa9de720142a94eef87ba2cda776c22505e53bae1ea8b189dd32b3c1ec8c0a926f13cc49b4ee789e61262771c3330db53b866f3857f1ba13b7621a91ac9db709c41764ed99dae22fe1ee83cf117d3b5e45d83d3120923161ee88c49dab04ac4d14ecfa4762452765c86f1026456a761c219042a2a724ddc32f05620acc1dd8078935f26ec4d744db893e13cc26d45c5811600bc0a985c4918f231c58b4ec18b3e169454e4ebf8432280a426c5e9087e213275ec3cf1a39272e40989ca922f0f3c48b4eb3805600640ac4eb1879a2ff2756c0a71d5316543ea87289d4f2ffc47dc3cd182523e647c83cf11f53a961ea8ea3879e338a739c3d51c870f3c6704e3990924bda708c02923d538161ea8d789c030d1c1b349e98f420c64284851a93bf0ccc17949dd8a121e823eac5ed10de1ffc3ea49db864e1b5a4eac5090d85004631b870900211a0e38d863b0d05274e4028838848f091c11c865a8ae71c242b9939a939f2b6c1ec8c169393082408881ca9387109c32f49bb87ba0f5458f49af95c20f6460e49999332238a4d3c3dd16b9267e2c18c46933b21bc39448b1a6e6153a43fc87f1161266e42288570d85233619788cc93330f741ea8b1c92fb1c5495f495d8a6e4bd48e3854c92a34c64437494f80b2112a4a4c3dd15c924f609191e2926f13fc36b4927a3c2154a48bc3d519d9138627081b6922b48f460c490b866a0bca47dc3d519b923e65fc83cd181914c630c85310e5123de22d866a91e720bc423868e91df10c48d7485191062142474c32f05e52396402870b10ee1c8a471cadf07b2306a46fc44104fa197a468d3250c95233613882f290cf220443348c7842e29a245acc1507b22b62459c8b307ba0f5458848b395a20f6460648b195ba0f6460c48ad843a27c2454c3110da922961e78d149147301c1e98ade913b030405f82c90052072244dc7150e8d2246085815a911f0f042d8488d879e27d2445c33105e5222644483dd079e2c0a444cbff07a62b5a443c3cf07ba2bf2442cad107a62fe2441c3dd079e2c22440c3d507ba0f3c57c487f87aa0f7458d487d98020f4c56c4867909e21961ec885d879a2b2a428cc0507a62b72427cacd07a62fd2425c5e727c5000617d80009047))))) (q (q (q (ReplayFast.packedGroup 6 0x5424a838402aa13180c31285e707a62bca931c71b0e8a1d1c1ff86bb0c0a498aa83c3ed29ce03dc27054f9948e4cfc66b8c9729f244242c68cb8aa0b4ac436a55038d2254063d591e8a9f34a442848a470afa187c2d48cad19721c2c391886f10ea1ffc3ab834f1942148466a915f17161a6c96986e90e861a7c36154eb99aa2fbc382915f23222e2a948ca47197253e4a7586270c5617fc2d485ad197e32b466b85390e164a4448e54ff8b5a1cc2a7ec057088d53ee1ab8370a9f332e42be862b0bc6160465652918ffe204ca7c86270bde17fc65f801d0b82109c2168431091232849488ccca9f317942a6842d194153de3028626a9eb325c1e68c84a82b4094a0a54f38d22196aa78c5a905c14c0635a9300a9df2bcc1ec8c96a9d7179ca7554ed8922174aa75caf307a63212a74c40329cf0fb41f580d6a9cb16a431254e38bfe189aa70c4f90e85537e17982f1064a0b22485c09b121552a600494a8a9bb002401754db810a022c26c54d98f7a3d52a6bc5b9046d53560ba839aa5e3021c97854d38e3e0a5c85140ef81de02b2a68c63d08761962000c0df0001533e330865b0c7a111a858c5eb2161533633a86fca99714dc2a854c9a3c635c61ea8d709e4b110c79254c78a7e150c8f554c58c7e09a432d4247848e0b22920c1f303de042c92054c380ae0562781c63f1e0552b613f94aca9830f345b1546d8b3251b2881d10317a152fe21d85410ad13c0e3488f029c23384416254b7811652daa5ec6f3214552160e29484a9770c14163417980b21962088c209022205e2a5cc20b23d551566e094551bb152de20a802ea96b167c2cc8d02a4fb127431e84150cbd3ece1ed83cf17313c0e00b802d1e053b467688fcf1d8a062c7d9416f81fa05ba838c33705e53ff62ca8a4c9da33bc476881911ff93bc60c281871de1412e8388f3721ba3f7c93e904aa837506c5bc54b38a424c7aa23c5e10a8e0714a2387510bb1511e2f0948d0baa12640e2823c9e43511c7908daea963070c2ea54af926e126a86cc6db21b21b52a56d17f214e52b2183c3070cf552b609c83709047208c0d851018b3e4402a0dcc09057a31c28a5d13f2836452aa55c65b0df20dbaa54c65b0df218f431f8375294f04e401750a786aa0d5c0174f2588763c921acc359214d48660299218a94b2f442c98bc4a1b313e429450a786b600ba833c4f70a51404676985711e89401e803857121c53c960a794a090a7429c79290d92022214c83354a38a1e1862a50d3b306ea0d54017549f829e0ddaa3cd46728f152762f59161005e04ec2b248e7814e239aa4dc14106ed52662ca8c789ae3480c6a885931ae1480e2cc9202a92f14448a9549586ba1bf2a49c5e7251d0436086810f0df952462f581f2a91f17b496f548d8bc2174aa45c349068e31faa41c50f2905522604d81eea90f035c04d884aa90b151c2ea5483885a164c89154818bce1ce2a3fc09b066a0bbaa3ed47d0b361604531547d9a86163c5305479a8f23542a33d4670b06519c2ce8a62a8f7151424c54679a8616445305465a8ce166ca32448f891e465aa3ccd5f0b0a29c2976c4d7091f4bb4247919ca8ef163462354758b3251ce2d28a7ea8e316342d28a14a89b008ca26546fa8de160c2ce8a14a8df2efc2c88a129b5316642c68da8a8db16346a1546b896e1ce2a34d35b0365519e6d6858f151551962c08a96a8c7325c53681671ab5518629c8f86a8bf18c49e1545d8af211b40cd545ba6b607b2347c2bb09121a3aa2cc41308c5515e3188688a8ab122c6c75453875e263a9fbc167201d447e88f93f6a8a350bc1b7544f8a6e14d46a9541d886a5072a26c01302b243ea9d0c5390ea523de35088f6a0f714d4389816720f615dc0dd880903da1ffc9d0544b877a101aa07c63104a20d1ca075343a4024d0a80bc167202d51262f393070e85402629b9008a88f14dc29c8dac859f1a8416754458a46147406b54438bd61592a20c5891b4950fe04681f2a87b169450c543b8dee150485141558c820552852c427214950e62f78748a86f10dc2b45435874a100aa19c69f0e851e463c8864a927f162449f4cb38e161c3465954318b6e1592a17c26304e600baa16c3bb131d4e3e385870d19691f6e1ea8bea8f571acc9eb86d525621b4a3b3c7db0ecd1e4641b879085a74e3c11587aa859f0b3c42b8833108a3db416993fea3e703b436082fd23e550861ed8c3c9f0f1c347c3541f87b62f2aa0ec7131f6d45d639191751ed9234641987ff1eda23442a75417900e21b283dc71320f550561eb8b8aa71b4e349be507b82ce41eaa08c713068e1b9a83dd07b0b854c4698884aaa6d31c4c9b4540f8ea620c47b64f718b623eba42cc8591ee120be1a38713105d502e0dd81eca80f1f9c41c54058afe3b72468c11b04960dd2167c6310d8a0b3c16b88d127fd447e1ea911e8c9b109c32653f7a7ee306aa01c1430b5615929ffc6310d154fde1ed8bb2a7e30c448e453eba392141444d53e38c0e12442eb507ba0f615da5e4c3d71791205e40b86888a9300b42a453d98aa2274c9e54f39891612aa785cf0b1e712f561eb8bd49437087450d53c78236154a9d5d1fb0891424e29c9092a72f0f5c50d50938be2424c921538d902220c29c4c9d30c9d3e8621a8fa0a6ff1444255537983da07bc9b9c04f02b14db638793698a6a) (ReplayFast.packedGroup 6 0x1ab434d83d114313fce98c891c915f552c51946ad915e2a94aa984272202553454e86ad154122beaa98a77115e2a8c29385112aaa015c02c8ff3264628ca7f9d09b06ca3fcaaaad54d2aa629dc2248413083222bc551954d153a1c6c55086790c621a7c41d5293802e4a4aaa9c8af2a9a2a7453b8aa30a4e10bcaa8c511224d494e0729252aa970f3c52948af801222bca8086952a95553e34c827b1ea5553631d95492a9728641e88a52aa9309c434c865a89ab135479555478bd210f42b151a187f20bec8d04eb98e063ae29d6cf2b256247220e5c70b0be246ca077c5db0bce072a023c04701dd49669e685992081471602b8562a06f46b429a91c4a06714e49d64f6ba06e40cc7b547ad8f6a1edc3d687c324b1551634b8660821f042c08785d4aa8717ac2b45541873e4af2931c73503d940de0ef8f6a9f9f1af4282874686230c441644fc1878e342a7dec4f508c93df6a7387469ef317a42b54e418dca15e270bc5a70e59385670b8e4103be385270bc1d903aa385a7b7cf6f03b207547be4f6f9ede077c81b4f5f9ef23d7a7b0cf611f82075c7e74f799f96075c7de4f6b9ef207547b5503383b240ca3d8d2630d951dbe3d8876eaa7f1c0c998553d8052054a049c0330125438625990e0936304340a942279362089aa9dc3f5248d54e67f984711fcd3ed60c58fb4aa6f3ed47fb85711fcd54d62399026aa6703e4295447f8a3e149423f5531817e034c29550e189e64382a97c1c92a530054a94552d96ee54ae1e78ba0842308440bf40b985fa02e202dc2ff00b554a60158448aa4f00b4015835d23f5549634c865896972d2c500821d1631548e0248158aa4305fc0be80bf002a01e2a8fd51f043a08644fd551f94c6085c5894751882a1d424f1c4f109ca18523e2c69113c5018602f80610705016e3e2805aaa3b47bc157551b8d2a0bb2a8cc5db0bfe1752a8bc3190d9554560a48376aa270f745b355118d6619e2a87c3cf1721543602c8280aa17429c017813506e1541e2f785d287430e84a7fc3e9080553d60a791d8a9d71784947483b8a2210bc361883b0c91538e25186c2a98b2af41ed8ad6a91f185c1de91dd22ba0ac2a42c39d23b150561ce92bca3db18c441b884923da192aa01c3370809266e4cd8688a7ff0164a5b523d8afe20d491e91aca4c303dc032821324c105b62ee816c8fc31ffc3f053e381fa14f42bb5375851219b23ebc5eb0fad4cb62369126a093165482441b7877606da931d3750e49061e0c381851de948ae1a48752a41b0d143a951eda7fe092c15d82eca0f31a5419b86d4a0db02ac1795023848a0b2273ac3a106e105be0c2816e93cf029ca4749d98bbe4f8a4d2c5eb2805251e348920c91bf1a6c46f49458d2e2762432c3d510c91f7e06f87de92871784a4249418d32531249ec5dd26590eb638c83ad29fd057e02f815e89d7020c275477780be1dda309c0e31349135638b861289a7135439b84d282df07dc0b7400380e6000c146480d83460442358c335064a035a0b2c1650fb232141e983cd079e0f445798c9717de2e2c2f393c913a21814301884b0d620b9c1f584048fb3176ca71477b80ae4b12358c947128632141e983d115e6521c5c5431b8e2a1d0c18b889a82cb53d418d871502ca3284291851d128e250ca73889b0c3e472a18dd26302ca328465c852119aa148c28e85e50a12251c4a18cd722ce21d43ab86cb06320c6c23fd4e708090c6e66b8cb922ce21d43ab8c9729d60f3c64241738e0616d473a416593ce128428492630306251c4a18cb9063614940b2858f26021acc3028cd308ca116c38781730e2a1cb48ea85a7195a14d4216834f10061ff43f2880708fe15e40c5818720da3f2c1db91ab298505ce9318cb90b1e060c89e913f20fa16d40b98111204e062c0c2901110d23f9a0b9d13f20a605cc65f849b0b7a44ca18dc1650d3e335465c89e709421424931852b0636030466b86bd0e2a475430b83b726e10c6e361937522cd05960b2926313ce060c4a389430a4a0c6c358861f0c4216d43a4870329ce505464b46b19972498c18d8cd70e161ac430286250bb6178c2f38cbf195a24f457946b1a4c6279c65c858f0636335c3858509030605fc358874923d217bc2ff8cd308ca32fc22d853920f2408c2ba818b101a1f9424246b18a4a279c4a3894329ce53d20b2c16506371c54795861f0e59059666a8cb913ce12842849263128a250466b870b0b221c8c437887510da204c3ab88070d861b2c17e831b0e8617bc2ff8cbf0a7215d42bb85c109ce05948f686b10fb21dec06c852aa3db201c8ed431b8e36334c37486f519aa142466b8cb90e16498c2c8872310ea1d5c36587e510de1ffc9159153085e33348f68c97063650645c551eda3da53e664283cf17dd279e28492630c0613e427984f50e863cac9ea8cb90de61c1c66b8cd30b1e116c391886f10ea21b43ff87e5100e48ac24285d3197e14e44f38578a5231c6c35d8744a4c74a449318c96a457176c2f18cbf245632b2931ca4724c60f541da8beea523498c1dd8a46a4c753e4523933f19ae4a4465c870b0b1a541c30f85a9195a498ca85851d19421c8c3ac834ea4c7163438589471286498c1f683eb0e4651144378ca10ffe0d3aa85c9471286542ca7380f9080d542e1ff9509a5ca1d22a83ca4729f2321494889471286)) (q (ReplayFast.packedGroup 6 0x528277bc04f1ded4eee20f84628ac309ec2b0531d885e18c49dd45618e6e158498e8374ab571804a5855a98dd24642820d0410c9d569e0d587eaa9370ed4a4d53cf842647a283bc5130d85192e41987c7279e192a4efc5e920ed26de34a826f13bd0cae19589b6ab4b1a5419b86daab47429c1ba55a1886a1922acfc43f0169066639481990f2621daacec11b261555061369540a1131a6c1794f9387b20f345804f0d805600640a94069811601a418a8f0c9f2313cc25c849a9f1742247c98f8b059a3e427a0cf4d08ee3d02a2dc6950d3614aa988c48b262240ca2b0c43b08861584a5052518d421b0a85fc6990cbd422e22488e780a607ca3f6c6e90e711e7692881ea8f330f445ff476d80da121a271d45b0361129613c815106e9123634d88e683831a641388f5281c3077c8d0400589c6038425285bd03821e743cc87ed0eda12340028094a113422485f82d52115422616c82d121110c7e10581ea85ef0bdc18f559b896614aa035c06b01ae009c233522f81f248ba8e7c231239d566627e85cf093d565e27b861f0c15533633994cca45f0c2c91755958e6e1b6a0c0c20f0301564e03280f501ad56460fc82fb0ee1563e20f9180a6bf47ec9af400b80160a2a18fc2cd063d563604d81f29f5b035c98092bf09ee1b5a7a6cf4d1e6e11c48914f4d88d211b47a64a818b3216942cf8a80976b2ed41e68ba29ed71a541999556920756141e883d717e9065e7b58902832b18bc337418f831e06540cb8facab170bac7825589879a2e4aac3d5872b122ae40948aaeab1304840918b68ab0f284c4f7812b141152c62f094b0ab0b0f541ed83cf171d560e6a28d332066350aac0c5ed09a113262648a4907aa289aabfc603257d199e74f8e8f0cce3982990c0530e021c0c990557980ae056aa88d57f05e143ee02992169f1f55a437e4b3394022ccc0948ada9ed3163c2cd8b2c86e750bc1b94f6188e211a479d4995805a112a470c63b0d661c6cabc867891af4a1414c82b2917b053c45e48c39186238245ec5eb21f522de45e83dd116d22f646b88bc930b1bdc379951092ef144c30c494b8a6a160c2a749078d2e241a46bc3df11ad230e4618995130a25dc4a582bd01160214044808701223e3c7b4848b037a25a2181c3031ec147de042808723ed22de1ed88b6920f17a421e94da919b1a6446648dd91ba235c1e8890691bb0f3c1ed88dcaaff004c012957ca8cf51bc1eb9466aafb0ccc14048178916205c2e0557b86661b52abcc0c9274f009c22f517b8d3645ea4cbc3b722f925c61db8ff892bf25c49d3895f132d4e9e9d38970aaef0eecab88406aaeb14e438851c7a5a61b6a7afc697238d27b64f68f5eaae71a4436a50b78c761c5c33f90b71ea555c6197801aaadf031c062801b07e515be37a856eaadb02ec0098078aad7157c22544418d2e1102ab4c02d00560d72326c5330dc21934aa155678d2e1962ab2d1ef05e5558e136949a905f14e4245882f108e1a220b4c5e9087a05a44a25561a0824f2aaafc14326a5557624885fd0ba50c9634d83250d6251142489196aab71a64989555981e202aaaabc26d05d951ce21a93caa48b384ca398e968ef349143bc5201a40230f23afc47108ee1d7aaaac4711cad28965128a41025627caaa6c3e910411d7e3af8e8ea8e711c47475201886a30ba073c0e701ca39b28c3c8330c9d24b625893b90c9d12ee49684bb230e04a42cc86ff152d47f625c80f309e614aa8c3c5992a9924b625d86ff0e0651cc6d6478fa40219223afce8700b2485a25dc75f00ee1e3c90b87030e02112c20a8e7703060ab415281a51d1e3a4c7388e4f1cc238fc04184e705f212ea3c7c75f125a15f439a8e77055a0a9415581a51d0e39c47278e611cba38fc235847505f208ac0b78e8f1d2e1e3c8c391fd0c4a0a3433192a28ebf384c3af926988f23a1a3d2c2f905191d7e93495570e061c0422284c70942109c0c18473257655547248e1f0ebe1da43d255578afa1cd437f87030c56368aaaac7010e0601cc23d847301b63a2c7408e1f2aa7131c2225269806a384a6b8c4c725dd271638086ff0e0a319c0958b56925b50b4a52857d02361cd437f87052aaa35c44968c4b138a554c93186250c56083497d4d71a4d252946b8811b0e6a1ba4381870528da00243a387450c0a4c0487d8864aaab0cac35b87330da949a69349505875239da934c57d294a5414aaa800924d1555606383f2aa0b1cd41098624a4d335c4399926923321b4c3999504a4d352946b8857d0e6a1ba4311851f24d2035aaa9c6ff0e0636b40958b42a94b1bfc3818da29ae315f46b887350a4a18aa770c7050dfe1c0c8f18701294a09447708db49ae31c1437f870323c650b46b854b5879e52d290bc7010e06485aaa6c6ff0e0a166c51e54e3966e04a457053ad87aa326a4dbc6b70da924b608d87350dfe1c0c38290fb125a26da53fca2f13f604ac53f40b981da02e27bbc69120364eb436a4a67a152404c1be90ea948718dc3508f76915f1a84a71939a8d5b1ab45218a67075e22ba8f6c31923d94c8e38192c88d5b1ab48be8aa4953b043401746ad8d5a2a8254cc33b080d290e1e68a5293fb0fa498246adaa9a2a7431886ad14a60f4c1e783cd13fa28cc533870529fe1ce43348a430bd6178453b870d06962a0454c84350a6e48049e546ad94a6) (ReplayFast.packedGroup 6 0x11d479f4923a22e11ec79849219db6446248fc6f10df24eea48ac14d0276055242fc85f042e087458d485f9d7e29b241ac4350b2a3fca298c3fb0a611f8e4a887288fab14d43ea476d86321424365408f811e2452321d40722b1076e34a9322820b0f8c7a040eb8bda23b2047c08f18b6311c0758c2b03b617c4628810518e217bc44d864310a1076e0478c5b03b631bc28987e30c2a20ac3ab876c8fc704146388715188e023c62d857d0b164cac51c476d820a31c40478c5b03b631bc28986cb0632512a321c10518e21784947808f18b6076c63780eb1856144c38a8c47124224942c3852713c21a64631842f0c8641dc365869f06321d0c2f78607209e539c414809b0fc61db407d4643885e023c62d851310ae217c3f493c1105a20d461c8615091214fca8340eb820a31c437f864315ba17b4075421f82ce0662082c1050c1e2fbc623870b011e316c2c481db18de0fd448f8923126e30ac289872310ea21b443b87570f9620b483b86cb0c2a18644f182fd01d217bc2fa87710e921e7c4cf8c0507a6087a49bc10503b631bc0478c5b188e162438585170fa6072c2f78c51126e1d0a082cc470e16023c62d858903b631bc34f8517020924de37485df01d5233e359860e90e348cc46741db93c2500c42889e10d2a0cdc490892503b631442f087390dda1ba443885ef291a24dc7be8743121651fc7d8c239062121c604789e10d2a53ac63895b11872074c62383f50086316a3c0c607257d076e62381db011e278462d85f10f02185428495a48f03311c29c808f18b617c40ed89e1105221c440583e917de46e451c942322ca0efc638412d8e2e3d4c14e93f481d746444f040438a6a1c2c2ca8727209221bc43688770ffe201c416894b235a15dc9f18615008607dc0c2812d01d61e0493b41db811e161c62d408f83b631c47d883bd011e21fa7d8cfb103b64754638408f988e023c2ff8c511f62179c0ed8c710bde0eac7d793fb1c2e2fbc2be8a3920f630e27d8c1db0e2a31c27a0c34b239931a62f393468feb16a43eb429385260a5c35e41db90a2023c2f785ff18a2311c29c870b13c21c9443788130b8606ec0ed8c390bc6180c3028921124a2454358840503de026ca7341db811e17fc6288c470a721c2c2f785830e4e21bc3ff88132752170c0ed8add0bce1fd260cc69b26452dd69bb872491cb179c31547f58a6e4ea42e1876b8236502a275c46925a1121621393c684af095c3b544338bc6189a047c08f18de13ac2be84330bc6179c2f285db0c4230e456e8c2b18a2239451c812327521ffc43787f50a221212472c57d0b5a31c462388e5069d12166288add187228e40ab81231fe23fa47e685bd042a3efc60c89c9278a3ec45f78167188d10ce275808f18de2484492843318e2169c44d831b1e5630e434f8c47090a189c5ba8c2b288a0fb448a4b75869e200c3ab86c290b707047854433886612162848626886710cc5f793c5122910ce27584330d3e1c340478c6f0afa0416082872288671c340478c6f09d615f448f89230e924f546238c6923be21d443687e50eae1f2c403899f147216a461c845b22a614d42428575081610cc10286c30d960bf435380e510b5267e62383e1239a0d2c60244eb89d61892408c59127ed1fd62f18c390bb617948d8849b18e256f4634899f23bd190e1e98c04811f30141e68c19011e4b2c63844eb8bce2142047cf41011e2484492864309d64f2439c851f0a4a1ba47be4643811e07f461593d718d21c242f185db187231442cc842d23c20072275c08f03fa2b74615808f27ae31a449089250c4e147c29294e72806311c7de8b75015e116c0488fa2895718bc21a8edd13a61922193c1230c86252a17ac5e329c907f62f292f8811f181497689250a3e248404783270a4a3d0498086d4811f2494976892125f60bd42908c2b2a0230e421694770c3e1494284901b18e217bc35f891f16ea17fc9808c51188e14e400e870b10061ff481b87f51022201c22d84b10956170c2bb8c69011e07f4a8184eb088a44b2a80c7031e8246349765477a03651dc63852ed9e821b4c7a08921124a181419f9300a0373d0449089252a02311c7d785a7187214d430f857d0bde31a48ed88090ffe0d3c61592ed203623bc63152ed8c36187c7a08921124a1b6c2ff8605260203c497652d18c5e19aa89ac5e50a4218aa7a0c69513c13b6e7a0913493c32dd41e88c04932b1a641978eda8fbb01644ca82808f0f11142258053232d117603e805d01b627820b8c4f925a1003606d803300e61d743c387dd00fa017410284ed1bf615c442d800d02e20a2422e47ad84560b6406f803d0f59572e96b85d6a8eb1634a3a55c98bd2158aab5c0572ad5571e02b855f23560562ae2c3130531016e118805a8e630dbc37a8730ab87011c0d855c1879e2e8aa66c34b10c5164e2c98587177d19d614b8675299a090c1ae49ab831626aaadfc617075656dc33e55bd8e36180c35c8742a4cb499455a83cd156549961eb9264ab770f7c1e98ba2ab7307240e7820d0ba5107e20f845eab6f0c4c95a4c37805200b4912844108952cce5998c37024604ac51b4c37950a048461b55b58e361d1a946d28d0e8d4dbe274936e809f07bc02781ecab670af48c14373876a178c0a485650df615042a18372ab631a5475c55af903609ec85f55ad84f6))) (q (q (ReplayFast.packedGroup 6 0x550aa06c14f13821bec2b2416382c6081c7bd53db86ea1bec17053158bba4c529bece170b4e1bcc17052ab8d424aaa999c6fb0ad14cb605681eaa5db1a649914f6184da27020c4cec903123aea7a6c591042a087a7a4c14f280d2dd63848b749e271a840474b758d422dd2438c58910e133ce053908897471a64a4945778a7215da3acc75912952b160a7954313cb1bec1b8496d88621e3a4a6c70d16e9188e2f186228f933c4c7a48b7081632b141ee8b76805f4ccc4f2894d06ae00bc004942e805f0eec4ab93330df63844a0b87c90b5600bc05883bb12ae4ccc37d8e11282e47644b68ab78e161c345c183df15d525b64f283bb12ae4ccc37d8e11282e1f242be802f049625b41e883d3156e10bc55f4b9987762a624b6c3d107a6410455f425d84ba3d449969138929b05241d891d925491f260a483b113ca101c15481b88f130c3c37740b187a64bb2017c149076247643e4802f185616a49ed402fa6661bd43c483570df605244f283b1005e15a4aa180b50bba073c4ab827504e602c44a68d2719fa2c345d1842f01223dbc7b1494d829227941d89333005e2e648ec87c904961bec0a480b50ace15f42b485dd04ea25b41ab8cf3129a33c47a6942e99e7143c7b0496d9a2e33cc287896c9e9b1c2c391886f10261be437d8f4d22b6114424484249ec325b468b81cb1a1d25b64b68c7b19e21c34a23496d8e16072ca238cf284bb09747b08f44925b143c28b8cfa805f0ec40a489570292279402c83b123b21f249998357281a00bca6e814926661bec708843b282e1fce5cd83df160900be0a489e500b2109c5cc83b123b21f2499986f50f12092c1ab86fb281a24b45d1896d005e3844a0b8cfd161a143c04884b10fe61fc49be8d2e925b05244f283b123b21f2499983570df65034496541782920ec48ec85eb126307b40f9935b2b8524b602c84270496167c498802f1c22512c2879417125a17aca1f4931a86e24c2a25cc77286f1c3482054178b3e41043868b7b07be2b8a5ccc3b1029247643e493330dea1e244f2824b06ae1beca06800918fe347ca0b870d084e0164017843b1a3650dc8208b990afa1f5c1ef8b02a86f05241d88956a82f0ec499986fb02920d5c00491d90f92279463f86f50f12347ca0b802f1c2233d4386824b0ace15f4a1b93fd1a36511e2179040a86f052499986fb2a862c0c1ef8b98a82f567c13f827900b2014467a8d1b1732550c2178b0301223e52a06c3552665502e108928911355026351850d0d85501e2f5856a9f9b1a84251c4a30d853e0e091894a926f1c0c0868559126d076687e910708e23c9a0eac1d503b2075c7e641d59ec607547c153f7861a0bb2000c1d7000113963818da31d3102e627280b8a7e7368c88453ed879e2e4a9f2c6971ea54f8e895913d08d245224aec48b12b94f1e2f1856aa77745842b453778dfa151c2a2802ea19b0ec41ff40818102020c86653478e4a21bc4228b75059a1a2a774c4cd25dd290e3848a4295433ba41ea8aa0a6570f4c1e78ae0a65302fc06085ff02061d22909c3dd18c9002e1be921305f6002c3e15011a0223d5a97ec61f0a4d17ee04485faa3bf082c96e4d97818203549a84d859b0a10c46cb5131817e034c29744a389461a22890d1df25fa460a864d13121921a1c89045938b32164a54ec1fb040a3ffa032c06500922a72992c5ff27a94c1e1ee8abaa5f30f4c1ef8b92a5db0f4456341d183a207aa96cc1eb03e61784a5c41d1a7da07425e1c0f90a5d164e2c98bc29eff038c06d8f7e873b0fa41ce8402a5971bec2a08543285e2702779c4351de6568293bc6f50df219ea8d7c0a70d36136a3f0c581235e1f8423e52338c5e4f0a90fc3ef25214856aa386f7128947ce2c385390be24fca8e9c4311f6d3ade28986ca8fbf1f7c90a921e98b709c4199925d089e316c179418d831a3ada8e0c22505d546e6015801902b509be130826f005d2a2e8d59578940f281ca718123024230f2503ca8b140e04ac51e51b19fa2061c7ff5153a5ba47040e4512d842e2c7288cc5210db5445e10e821516054236105928c969b0c341754aa187ba2c3a42fc85f1ada2d3410a8aa0a0f72a8c5378219140941c69ef85d2a09309c492e4b0b99ca0f6458246ef8dea1bbc37d90229147228c1e783dd1615044e0898180a0371be437a86fb048a0c34188867a9fe756e42ec4ff19fe22fec1e98ad29fe30f741e78afe9fd30f3c6884f4d8e1614e42f88723282e15d2120c24121453cfe1e78c549e6b1c0ca064f318a7242348194efb8be2143c9884ef188be1404231909527a9301609b8147005d0656384819497df00a46024add8dee2fba3d5c7ab23d107fe0688adc800307fc000491f8dd6247a0b8c0f902e13b6e2f295a89d7f06ac43449038596240a708c5e9286d35c62ed955c98e30ed4ab149fd874627f2637c3372a35318e34a90708b9317949f242098bba17220e8c20903a1316e0798d7098a3179c9834c4789ca47ca61cc70b136530ae2d49328980b0054a234bef8a8a52f23d5d4090f552b761f593249473062477849e1a8ea51924cfc6991df525468cf92bb09ad24de02a91d28f171794315400b8f161edc00592d881270b4404944bf80a6105425f8448924b13ccacd4923817e0304a5c8e1102165632490c9211e9a11cc237846b1e692486490892308f2) (ReplayFast.packedGroup 6 0x477c3a356678c765942b32c2752935598e5f88c87879e321ab30c2752a2924c62f581431261597e07982eeacbb0f0cb27d1ef057133ae34a86d493770c344dd4bb3abaa070c2ff928c97432ecc1e683d717412ece5d983d119d54f9613a93e495bf549c22340b18162593c56f4ff38bb63fca559cab307a20f4c1e78aae956759745b183dd156559761ef83db159558c65ee83db16f5366e2168d9aa3af475c1eb9630970f0f5c5c34b9b879e0f6c5cd47db8fb6324a838c6f70bfe41c4a3b4eed9dda0acab2dc4392acd596614b96552535595e028805503e5595631d93f50826428ab29c2b907160aca15fc3ef0d6e0afab28c43d2acd593e1af83db016159362a19640ac971fd482d564996e60f44601564787b60f3c5ce552baa5659165bb83d1180d2b7e1ef8adeac8730b4047848b18a554ae1ed952aac8309dc13294dc9ceb0d4c0a48e748c03176c30055479ae2551a300c6010c4d58fe1c492c4965f1664597563d9696085410c8a9eac771c842d74eff9dfe0bba791cf231fb206448325639867a113ab1bc4c311d946f68de810caba71c741f895d2ac1b2afcb06560198025802b1ac3d51f3d2afe1ec83d7157d58ce1e98b16a46f0f6491b563187a23392b17c3d9167558b63ba9264ac570f5462256298bb61ce2b13c015015958960b684fd2c41588e01682c4aa5f4c54a97816cac4314fc2ee8ff3021617621c6c38d0735587e1ec8afeac3b1c0c29f86fcac37109c8d65441a88236c2b0cc3ef01ad499693283d907be0f4c5c756178e661b6a1c6c353071a05ec08483709ae305446b84c058bd215048b08c05087e15aab0ac0d701de4c0ab09c693223203c42475595827a05528e2d1c50ac90a1614285252b2a1892910c0592441584635993d72c1f19ec33e86412539583658b83df1759582e1e78cdeac13084c06b55ffabfe581e1ea83cd180d57fe67583cf183553561ea8c489ae304f4a6e4b5587b22d52582d5ff15b20f3c58245fdac062c5a1adc35b29a912562fe85d31ae24f2424a8ee6ac0b0f9c0bd543587d250d2600c3d5079a30025b8cc0107a22dc2b00d60119c93cf679e8b16ac070f641ee8c14ac030f3c60a55ff87a60f746005213a4262d52afec3d916a157ee34e89d0abf30eec6344c2b877630aa88cc693223157de45e92caabeb053c45e92cb05c157ce0a083b5036957c6349866890f70bf443d55ef829224d2ae7d2cb0ac95246ae780a7292157b62f293e698d34e54634933c83e317b40f855eb806e26e2af4c6091136082c0b648f3857a23ca1b9c5a906e5579e7e78744805f052401755e58e6e0bcaa32c5e328c9578e38d81550df909e62b493330a86150413c826729b95786191833101ad577e0df95cdab9a1d1aaeec3e92ade539aaedc4cf20b557662ff87d9096e0822aebc6050d7a1d22aead4b923d6574e3028746aba34e5404e84cb2792180c30280d729ce0ca420255cf8bd615942b585412115573610494b8ab87540499e84050c061814ad7c3eb28f53e3e7c78498a3eb17ac0a7940d280e0b8402c93d28437086c8fa476d8eda1e82224d527089140f681e8208863f4a3418f8746ab5b0ad495782b0ab5319dc15955a3822207b2acdd569083d55ee9e480d72af303cc9745563a3de0b9c159555d8bd61fd40a185a90c4a06fc0f6525f8676497a49bc0c10a5502be07880ae8013002449b53bb80124eea2fdc0090bf54dde0049376a5970024965426f801209ba602c00918092456004891498d300246344f2d80123cb21b9c00906e5551e00495ac8ac300242b0551b8012568aa85c0092b5d30de0048c3682ab00240aa51bf801246fa9afc00926bd4ffe00493fea45f00249174fad80123eb2192c0090649206e004881aa4bf002492f4f7d80123df2a81c0092a053dde0048f768d63002435854e78012539aa5bc0092a154c060049300a95b0024a5b54a1801252b2a4ec0092939429e00490a69e4b0024792544580125112a43c00929410d660048358a8f70024a434441801211022e2c0090b894d9e00493669857002461552f380124bca628c00918a14bee00492faa33300248cc52b180124ac2196c0090659466e004919aa2ff00248bf40d78012035a8b0c00922c1512634a87aa907f211441f46d18bfe5464a3d85d688ff00242f085ff11e24f24a2487390da211fa1e5c3cb28ed512600488f10bfe1bb437495ab28914d0e317870f2685541e15d831912c554062ed94649eb7002438d95bd1ef920d60a093528dbb10d441a86dd0dbe3d6c324491d9f0a2472a75c42713ba1862a74c59d133947b68bd86e9066633cc4b182390b8f0b24188830f0e8907c605389e703e212242e34edd8496526a71cc69b014e0bc2362c75723da1b124edc0092afe4bec4ed495d8d2a55ea1e4c631091614dc21a895d1dba3edc40183c91c7153962459326a9c70ecc8be54bd865e0ebc20349d5a7aa1a7c4ea93c88a9300a42a4499d9f0a2672826c009153253a22dec5bd2099223e447917ca94f17742d39464a8ef17fc3a15451801251421ffc3bb07fd51962ff8624a3271a4c8c9544b8012052ca535125a24a1c8a47bc63711ed087e2c8821ea88f0ec4201543f8e024b4aa1bc1bb262d1d8e3b191cca86717944e8542f8e9e41dc2f79432a82f14d4a6641cb8b12072a999d33306e927060a789c10df6)) (q (ReplayFast.packedGroup 6 0x550463d872310de4f046a1419d9a12198c65981c12a822c5463d872310ee20b4436880710de1ffc1e6819d1a36341452a8c811a1e46b429a821d02ce15e42348618833b0f3463d872310ee20b43c9886d10de20cc4ee8cf9279623446818a4d18f208740b3861908ee0672468c63111a133e61e68d1d22c6296436e9319043a53ac67c49dd879a20cc6888a4f19fe34349e5821d1f0a109c30c89dd19e134263318cb30382550458a8c7b0e4621bc29d93c108a92c563908983029e16dca48498398f61c8c436880710de2114419853b2d824f2c7b693090c62109c0228d091b7e2c547c99117258e3c94b468982a22f31d41e98ae49f2727dc1e98a489e4b1c8c43b879310da21bc0b3821f0336085c02e969b15f12c5658a83d319c536fe2298cde9a130f641e68b0315c62bfc4fa92c7222e3e4cb46821e996732cc9328bb1174e34245c74ba78e3e0d4c14b839f23b20e5c1cd813925a92e3e9328b6518f61c8c437886d0ffe1f2c5c791d70c7609d497b842719d236fc5d383d119ba46b466f4ba7974e46b45d44dbf87ae0f345d391ad172933a645e8f24971f31ec391886d0f9621bc5b292652ac245d43188427049627046748b8f07a233744688cde971f2e9c5d49417171d33a69328c7b2ac2109c8ba824b138218c4391886d0f9621bc5b283d7079a2e9c5ca88d18a6a48344684bb19b7e2ec41e88ce89b7f0f5c1e68b9e94c716945314cb38e0a34248b88cb29a131c842be96bd2bea51e41e68d090b0616745274d09949a164467f4d0193ea164457f4cb3aa8231ec1369565038232cc98e872310de21d443688130eae201c9b0853b0bce3404b488dbf1a120f3469c4dbf98f61c8c43787ff085a0d3c00e8dbea6c331ec318936098f71c2c38690f9079a31ea9b0c72310de21d443688130eae201cb4b85e72d22340448e8d09079a322ca2794cc9a1331dc5258cf126c233ea680c5e72d22342468083cd2b0617bc4ea4d019a0231e2b4bcb0f123a115298ec1650e1a1c8c43791630ffe4f04b5f8d98a2c7341c1e68d4c996709b4ab2871b2a8207049d996972baa5b148b18cb30a75458e2f196c29967458c5878511085e4c74ab0848b19652c3eb5c8cdb07a62c3ab62c5e32d825b0e0a781ecad835aec58dcce907a62c6a684cd09079a353ab5fc34f1b995af62d2858d08a6293ab5dc3d9079a2c2254ac5a50b1a2a52b5cc3d9079a2beab5bc6952a7d222e34d809f11155ad6218842f193a29cc0b38d80ad6744bc89f846d1ead5ac68888f2f08da443ab12c69b04da255c99b83552c4a4ab4052962185e6588417856259c7233ccb10c3230591299637d836914c9095e99b826d055e47bc03c895b01821bba0aed6210932034c0ae96248133128416581d3014e3ea401e8257013159a637d96692a315abe188867cad5b47ec226c05708995aae218842f14e55aa62f492d309a25a9e8cf825caacb1a54199956520d954be069952eac9f09b4b27895aa7571c1425293aaa0370ae480d822512b55a964f096a38b6a4422b50d2cb1c222e6ab4fc431085e33ba531c58d14c55a7629784d29aa709cc02b837699c302740204a659c2235c24c1c70d1aa6338453289832d370d2ca6696998a7a0a32b4bc53f0bfe54648468746ab9f22f4ae74d7186aa35c4acf90a6ab2b167c2d286aca6c314d49b04d0199fe3404526853926c3059c9b089d4974f2e9c5c98bbf020a284a720c1671c824732a5bc3b5214e52da8d2c71b2d2a0ebc38291a506e21bf41399594ad2b0ebc37d85430a825142b49c3d107b6301a8b4c7370dfa04348b456359f3e4fb65b491e587a22fe27cfc3db27d92ebeb1a8baf1f3d2c2e21381f08fe71fcc1e891e48a7714ec58556339aae252c6a444e18d36138231cc3d9168114ee1e6963289c70eec271428d8f96059c8e6838304560c0414687b50e9a18e429d8752ad2356f438d85ff0da2070c94653778e364ddaa5bd4b700525142b37c14f1382550c13f966ead1f0ebc634538b8bfe4f229aac5e7075e101c19795faa09b0b949aa4b63875e083a270c3af0e0a09b4197933720360bb2107d5bd209906de1da944709c2083c0db4acb84e64e2a0eec1dd095d2abe5b18acb155d4dee112937a9e6317c4798568d82364c52b45cbe90b2a2f8aa84d50908095a2619789649dd713dca7049cf939e0f7477554d5a9aa3572673c3cf07aa339ab43c70d0e12332ab01cd170be2343a9fbc0a1136d3bb619986951ed645741368eec9e7b580c79e506da7ee0aca6e2c01704c241b254fcdc502ce2a7aac1d5831a9951062cc9440acf31c24b3c5685867a0ae415b80bd06261002b41c2130805477e8ef820b2d0305741b855cf829e573ab3fc3d119c558c6b1883d1079e2d82ac2c2a10db12e6ea25827304c62e6aa60c3d70b25512e1b783770296429a5cdd44b214e0dc25b8cb9b16e12d965b283d7079a2dea5b2cc7507a22df2481d585120653045b2567d974e0f4466e4acb87a22b2a5b1c3df07a62d8a78bc3dd1e2d23ce1a588f2acf71a547b5826d0666457417982b305620ed48f756798e161c3465b5677875e4992b3ac5eb11d941c62ed90709dff3bfc1764c5b8d2a316a838c6f120e159ceb239648ace3597c86c566f84d64582b36c5eb029e52fca0685650a8645fa498c3bb12614bfe24592feacd71a6c96656698bfe) (q (ReplayFast.packedGroup 6 0x15042314563994613ac64f44fb84da4ecc0be800f0e4259e439188750eae2104437883309f616dc841902f10be158c31ccacb1d86231c6b44563a796158c31c84eb1ade44b4537463994d62c6410b8a9e8ac758f4275907b043a059c6e344fb84da4ecc0be800f2cf21c8c43788330bc618e427d9109205e238431893cb084e158c299854110c6118c1bd94d9054a42ea470d3b302fa40bc2f194630efa059c555845b004244f42138463083a158a31cd6790e4621d442086390f5b1eb442dcd731aee04c46ab47adacf21c8c43a88412c5e2d5409895fc8c7335d41e68d2289f7178c136800f2cf21c8c43a884110de20cc27d93cb28be109c999811b10d618e469a8d3f026234ea31cc72310de20cca2f87ad10b618e2435c5e304da4ccc0a8870311161a6c03c96a890b72ca47a68a7c8f5b1c8c43788332796109ca2f85e310ee1e4c43a8757108213ac3d6885b27ce29e242dc70302ce087c0cd821500da2c9c34d96a88f5b4f9c6c644eb8d4213ac92844fb8bc64ecc0be96790e4621bc41996bb1ab635eca31845b004248cc81384271a7a119427d8fbd24451df61e68d108e971bec6b846dd8b5257e2220c5950db9024e06d8092846700941194395872a1102347cce90c65193637a96688c6722f4b374577917a59b22b0c20b0399152e29091928a1b17aca0643fb91c2540a1fbc02b17dd0e5631e965a82270e5408943838a82384212ac2f90f59089e0718226849f00dc96d4233802e30da100c0e92b2100161008004845f25ac2b0419992d6542a098c70f11ed0496a50944a80e318c49e58f6d28be4964213824b0202307a02fc3cd144d003e381800f13061c8424283c3221216dc0678902801f121400781c100be01c408ec3d501970f6c5be40718e420f0cb3381c1223e0f541ed8a0f17522e940b385112026441ca98817e80bf003cb3381c1090a1ca443a875700be2f7c5f88be1156e2d8202fc48522861c841e1800f221216dcb3381c1130617ac038911f0a224494883869f25fa4f52007c00f090a1ca44c1866300be58041ea90f910de2114419886d0c624f2c7b6945f26120954481842704960d8408088631916297c69a89732d31017e39485eb2286032c02f96008197450c39488770f2621b440387cb019631945f58a35188630540b3821f07ee066c1fd8e4108e2146a065c72910de2114419863127963db4a2f84270496240c06581011842302c0388a2b043e087461241019c721a3c4f3405f823621b4403886f108a20cc2a581d30c624f2c7b693090852109c02295430a661d4c117810102621df43a5805f00c615e448740cb97e227a45f040718e5221b440388750eae28ac8a18c2d18425a444ea8167184617bc2bb400f890a216c242808f0e5221b43e5886f1066260c39083c30cc60f5487c8d7d28c635d45368c97132610a41a3838300e2046c1b281250c9a08cc0074071868e3dec18082830e5221dc3c988750eae21bc3e38e010332066c125824f03f201b4038886b055e1434a8b400f8e5221b43e590f928c629b464b899313223dec1c1811d001e0c040654429885218cc32449e993d233ca4c1c48513062cb639083c32d452b2e58b89ff043a2d224f9caed043a27ca456c8ad159a28a410b8c12915b0f644568ad6930712144c18f04956f14448af4983890a198c0e0887f13061ca4437883303821c0c2f18f3d28be464455047f3a1e643f42349106890b1dd41cd83a10909138659785950b122cb2242c4850eea4a941cd802f0e422d8c6d1448587361dd401783af0e42121499a8141293633742d781b9036a0aa408990cc890b0e6c3ba8acb254a52dc320802f09c22adc63d8ce50e462c5443787f30ffe4bdc242878289c313843ba402f875e5984017439b96f60d4c38f8775075e0a5c1cd91d9021258141cb4b7b8eea32cc2be8ba7075e33e45bd8c69220132ce3ba83af19661c84b514cb399661dd4390814f117a17acb4a85650b6e053c3c188bd075e5a84a29935499672e9c3ba8cb31a0a1fcc6728b1518f534161d7863b04ea4bdc3c180572559339697c8afd07a22ae2659cba70eea0ebc3908cb319ca16dc5bd8cf9a4de53ec0be4b7b96f60f7c1e889f515c6204457f4b7b99f20f4c5068b9510222dea67ccab1157620444f74ce58eea32cc66ed2a516c532ce1d7871f06a60a5c8ec8397073604f4b024c7b98f60f7c1e88b0898f72e7c1e98ac2974f52f43ba44e1865e0ebc99b826d0e0a138480d4257875e255c0a8832f04ae0c34b274775823e1dd42be8ba724ca4cd437d87d70b3226225d3c3b504da31c4a8a8b8f8b321152229c4532c3e36fa3bac11f171e49945d896650eea526c8eb8b6504961c348ba4b8f823e0ed40e0826d18e25454b6084550a762c5692c86df1f8927761eb83cd14192626b3e83d72b11261e7c983d9079a27d208fc11f24ca2ec45d38b8f0afa519c146d1f7029e4b2ca21419d95ca0f7c5be412797520f7c589411f99664404aa08c7b04da070465986630e421c8c437886d0ffe201c58a85b31a1206744ee8d691aae29a46498989130e58cc6ba8d4919ca059c963811b024e047c1a58d63051a1784ad1900093bb067465986630382550458a8c7b0e4621bc422883310da277467c93cb1eda4c2431888d1008a33746468a6112f25a6a67ccc7b0e4621bc9e0916293bb) (ReplayFast.packedGroup 6 0x1a6c1ec8b41167a2cec35086c4915b0f5c1e68b9490ff36ac6d386372556290c5ba8bbf05760c64136926d2aae360434c8fcd2796369208ed16510ea1d5c437870d07b2281450089ff2556290c5ba91751f0a27bc15d831904960472408ca85151218dc9558a4316ea284c15d831904da49b4aab8a730d323f349e58a8288170f641eb8ab8824f1a448c540eda1f2003c390872310de20cc3ff85b501da323451f8c8f1f064f341a78ae51926322c2f68127191e43e439188751082325409888ed193103b600787210b6a03b4093c775102103b6007872121f21c8c43785b510ea1d5c42088330816350c6ac93cd1aae21fc1af8275024e3574076909c824f09d44c0869129e659ec37c822d024d21fe390881187864422205c00f21f21c8c436880710ea21044088a6114d614d41bdc6370022116c337837b0815204600787210b6a09660b386e104b11f066a581311a9d1b8681792732a423fd47aa8191210509663709521102108b697394a8820b05fc9ad926f017e4cb2076c637020a290c3508b7524a208b49a380ed063a1f0412c485b90da21bc6a788d11aed1b86408926f1e45159e436886f1a9635cc4688d588ac70f641e68ae286a30f641eb8ab084f30f541ec8ac8832b18dc388411da4da27e2082c6370d564dd2007c105032a003cb3c872310ea210439082790786159c370811d0ac6323c098845b06a232622b1c1050ace1b8400796790e4621d44208721032a09e41e1811d07aa2f94098845b17e20d4634894d108c643f208ed6790e46158c08e863710ea2104437883317ca240447f8beb16c2116c61c8f6d08520934129866f0d562f7414587b50e9a14f41a888628ac718dcb3c872310ea1d5c420886f108a20cc2b1885b07aa324ca2f91ed1915216e422883317d63db49e5945f0496109c0808be08ac759e44638f6d2796517c12584270202158a370c10504f24dc22b3c10504f2003c5f683d5192909e60ca85eb001e59e43918875108221bc41987212bee053c14195430aca109c2db81652796324c463890f170d04160828195001e59e413c86e10ace240a2bdcba907b6303a2b3c72310da201c3e5886f106657dc0a782832a86109c9e58a691ae6355c0b3863708b6273c4d9427984f20414481427984f2216c31b8105032a003cb3c872310de20cc43695f7029e0a0caa1842727962f2422d8c390d3e4e5c40387cb02ce39042b3857a90b709e40828195001e59e43918baf10de20ccafb814f0506550c21393cb17a509e60828195001e59e4391886d0f963c2cafb814f2a86109c4708279050709d4347427980422f52082c19503b61c8400796790e46065408286e104f20f0c436880710ea2104456834710b6004429982830262116c29c8a6f1aca059c2bd85ef291a52c44a1919f02f6402a141cd5d0cd60a0a42dc00f2cf21c8c43a8841032a0414370872104f2339c45642798bd621d4420886f106622f40a7826d121e09e434784272796216a370d6790e4621b440387cb14da518c6ad8d7b08b639042bc857b07c21b842f789b30d3e1d22082c19503b61c8400796790e4621bc419887510821d5c43687cb100e065447b8983020a26641ea887e93330414390800f2cf21c8c437883310ea21043ab886d0f96201c0ca88f713060f0c4f494d50cd626624f4c63710da201c3e5845b1872059c4e7ce410af61a7c2b3499985065352335ca432a0e2dd2141c6370e4621d43ab88410d424944141866b224a092c13884692702362a082c721001e59e4391886f106621d4420875710da1f2c403819511ee260c08283d5146d04164cc800f0e4259e4391886f106621d4420875710da1f2c403819511ee260c08283d518052666390800f2cf21c8c437883310ea21043ab886d0f96201c0ca88f72c56260e45e95f7029e3d84136890f2a86255c347842714ca4f2c4c189990262116c6928aa907c639024cccdcf1b161a849c94983954e372c0828d2091ef065439088f7247e243e2f595f7029e5adca1848f7832a003cb3c8723247e21b43e588750fca003c45e95f7029e3d84136954312ae1a3c2138a6511c200846cc8dcd292e37c2470cdd31556041469448ad981e305c0988c1a90ff28ec0988a2e8f5b2bd4575813115e106560ca92648acf0f84a1c4195801e1c840ca86950666159c13882f32cf659722b3c00f2cf21c8c43788330e421eb41e1887f0b6e419442f8639115a18c49e584270ace0f744f98ae48acf3e1c299856724de0f741ea900f1626059c4fb487fad6e06523d6c195001e59ea252cb1d043a2d3a0cac721094a0f0c0ca800f2cf221fc4cc82710e4621d442089cf050718dc52186a116ea0aec336831905d60a0ca8e44a5832a09c427d4199a766066485f86f9094913ee4b5869929a2250433084432a8d065600796790e4621d442084fb032a1eb45a9886b87ba023a0cac721001e13ec1e196790e4621d4420886f106621fc7b6824b10d6273ca6a845b032a43f41418463003256b2435c72310de20cc9e588750eae210427589ce89f7003c39096790e4621d43ab884110de20cc13684fb118e21ac2db908310be4f2ca2f84270ac6222c7bc95c902a2150403c846329b1231e6678ccb199a04c465a486b8bc609b4b3c872310ea1d5c420886f106605949e5945f084e4ccc0a88563111621ac03c932f29b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255a427c72510da21bc5898b1711a22c422fac5f504960d141ba47f58132220442747c18bde4f5a372c34707ba218c77e88b28c3321bc41983651ed917d6318883310c64f2c29988788b871a5c0fe85210bfe1814b09919a8af310e48534127a72a0dca074c5e703e602849a987f50b524f4ca03409981d2179c007870d0e4a21bc04c84bf0af251b447685c32cca179c0f988ed097e51b4481808d0fd21c3434c935304e2049c6ae8d35085a08b2093c7ff0a6a46b44e1862d024e218a2e1c70d0e4a21d43ab886f0ffe1f1c08d81411296249c6078d5d084e10b41ed8e011a6a2ea4125828a8af312fc386872510ea21042f38d4311da1f04b3281c11e2912fe9ca85e70fea050c2d481f303da501c9ad8443087a06cc8b08941008d0266386872510de204c41980e9001e12fc04c857928da15ec9a98b1523ad15eea3689388af31c34392886f108a1ffc419811b028258cc4a5863127963db421a8d3511fe15ea04cc00f01d21c34392886f1066204c25f88451a9251b404c890f131112fe2f387f5028616a449a853303e607b4a0381bb084e4f2c6b1916d0b8634e42f784c70c5103a625f92030e1a1c8c43787ff01d2351c6aa834f1a6e252c08d9353129103a642c870d097e480c3918877105a21b43e588750eae074c00781830bea15e42f688ed0c32029c75486e50a6a01844bf8d5d2812145c07486c28c3324ec0074579801e2164b3288c681d31b2c352861901d215e2463c70d097e480c391800f030621d43ab8877105a21642fa8903118e582c60748c78e1a1c8c436880710ea210443787ff069e0dec0e08d3a8beb074c6a1897b12f217d469985ed11da23846a745f592f225ec0e9850f2946413c0e585f50be635142f088ed1a9e41dc46386ca929359fc5d5493bacca240a43fd665001d216638684bf240621fc42c872310de24e63ff89391a92355c1a78d38927320cc58a809890ff1c34901872310de351c6aa8d690a6a18c4a668ce290b3480c391886d10de216448191d71312234466f83d117512166391886f108a243c0538d491aae14d475444bfa2ae12fa342c74b06e11a0e1258427138112fe2f5800f02861a0ca0384bf0aee23b421e86851d46304a25fc00f0e1a050c3419407084e558425f8d688d07003c0a1870d097e355443f86830bd652fc21e8633262a46bc42c46838e4621d442085eb11da35bc0988d6b0e36050ca5f886f102647dc69b85270a22449434f86831ac2127429c848b22da50dc87f46838bd6050ca5f87030a7e0fdc98a84431de25374121868290ff21fc6b444bf801e17ac0a184bf297e23b4342843d0c664c548d789028d0b1c343918877105a21d43ab886f0fd2074c0c1868512ea34d44b98d3f11c3502428b87d30d861b2c30c85f5118d1a162f581430e1a1c8428781f3011a12c425684270916592c3199315182214cc6b28f870d0a4492463c6a5241112fe38685eb028621fc6ab91d703b635dc28b87d3039617bc6b181f3262a12fc104487f8e1a1c8c43788330bd6050c390863122ea3f8ca2f824b084e592c4e093150a6615044818f87235e302a3b6c98319191d361ec8aea801f21fc3a6876d001e0f64408487f94c6003a408c58d13f51eb61ec8ef88edb1c84007857d0eda0a344f0477d945a1654519476d89921d362d2800e824f0d1c09346e18a665462355c217175519be10a84a48af318648d981fb240d14f656288bd087604921a8c5ff13a90c9e0a6813b10350a2e3b68cf2833b0d440ce425984f225245ef40cb9302032c5ef425385fa086a126cdb72466361a116c5110961058628b9250824f0d2c5fa411f8e1a4962076c6a120ed0266a2f8d32801f003c04c899901da32b45238cb9064e2bcc08f8b6504ea047208fc0ed013232e40078cad148e0c9c579916710de14d46668f8519422d940538ea902ca3312076c09901da1df46ad40ed801e026439085b504b229b41e68a58813302645b280ed1332047cb3c872310ea210443788450ffe026400786992cf6049c1168cbb02c232da116c275045a29147c1811d0f5908b61a785350d321c14098801119460d14985916f02364d04663416196ea460c18c82bb2aad03b60768999023e59e43918875108221bc4198099001e08b4b3d8161279a2e1a0b0d6790e4621b44038875108221bc4198a41127224ec6538ca919562e048ba8631085230e422d8253049a1aac337828b0f6a1d3429e81610af108b6b3c88c724b2049e6538cab229a32ba04cc0ed024e266408f809904590dee29a870d06f508b68b2887510820f341eb88ad174204c45ce409981321a644cc827510221c348c5865b084e1be4ace8926823b25ac34c865b0df208b204cc999023e049c40880ed22ca21d4420870d001e1c842da925910fe475c884835f22ca21d41368099023a23840b386e090ff111443f8d9b2255026684e8cf301320a8411590ba90ff1114895842d1b0a04c46c54127902203b48b2886f0ffe003c4cc89b310fe09d409394f3084e1be44e783d907ae46b455d49cf8d2223b497385ed299d21fe4d988110e1a49648eb481181da459443a875710de2114419800f0e4216d44cc811f139e21fc12c8810939f26cc00789889367266408f967a9333003c596498387b22ba24c0c3d5226d243e8ba86312ac223fe1258427020123de1ea8be291c3) (ReplayFast.packedGroup 6 0x3c04c8071038a15f40ee822f069a099cb32837284cf15f41a68c71171d08be007809900e207140ee826705c20dcc007809900e207140ee822f0bca15f40a081ed26b657ca170c83507b20f3422a858315fd099e117857d0e1a05247bc84271fc614f42be82e10a861bec3798f790e0a4f6c133935f0b1a26fa117c57d0e4208bc6d1834d829210f47bc422f845e5304386822f288218c48bb824b1fc6109c392886f108a04041ec84e0845f15f438681490dca3de20eec099038a0dec00780710afa08bc0ee834c86e70f641eb87af08150d361ec83d70b1a2aea117c37b038a0264a60834d038a15f4038800f0aee08ba1a6c37b038a15f4038870d01321c94437800f06e60d340ee840b10660f642bd41dd8bce050497481dd03d90dcea60857d0e1a1c94437814906e648dc31885f522ed0dce2be870d06e618cc286437b801e026403881c507ca31c40cc83cd0eea19ac1ec837a833305240cc43e580e207142be870d01321c944378833001e114c1f2834d07b20f3457e857b8b0615ec591434d82924f6c1a6863384964e0a2bdd4731675114e0e280710132003c1f283d910f213820e2c1c500e21a3c22992650e1a18ca29dc27b0af50dee386872510da201c43a884115fe0dec58344538a761c34392886d10de115446884528d1f01c400796650d1d1e2631d93768d1f003c04c8071038a31c4386872510da21bc4c491d711a222b2319c72510de1ffc13d845508a615ee2bd91ac8ad733dc6878d172c0640ca257c6f506221e243a241c580e2026400781c510f2052425785e30b5215ac21e870d084e3f8c29ec127157d12be38681490bc616a42b584271fc60d342f1856b27b6195ca9f434d829253c437d86f30bc616a42b5834d27562afa1a6c5a923e907760239468838b003c04c8071069a08bc0a481990e1a1c9443a875710de1fa445e853d0c6615dc34785eb262e109c21d843d22fe23b40e281f3079a02340ee84af07ae122c5cb434d869a01c4007814910b24992341c14926a50f960078c7100e10d36007870d00e20d3463891d6869b5584341917480e30f941a680710132003c3fa884f08571664215484f897e0f642c68ad28feb167c2c68c408cd7163467f405b81fe016a1a6c0710cd6007c1a645c39f72170a1a6c34d0e1a0264392886f0ffe1fd41f2884f15420f641a78ad2909f0f6456847f5869a1c34392886f0ffe0f943fa91291e2a0d3c7a747f580e219ac3e0c5e72ab51eb62f388ec8cd702643fa866b07ca1c343d6466b8f821fd41a6807101321c341f289030acf213c33581c10ace3162427cc5d189230ec29a8eac8f83240c3fa834d00e202641f281c10e1a2194392886f0ffe1f041a7884e8f83310461087c1189121966198c1f0f8230ea3fac9030fea316c03847f580e203ac1a680710fea240a427c70d0e4a21b440388751082307c610837b18511fd613887918d224fdca67434d813201c41a6800f097e21921a6c3e500e21c3404c800f069a1e443d6c7ad0ace238a3c8c791087a241c390814320b605a41c1964c8f83144c29847918e1a0f34b038bff125a14c21a6c071069a17a4476434d80e21a441f28099069a0f64386872510de204c56b8ad3159e3ae44758ad4869b59d403841dd99ea33ec5c8892d22bd01c604c800f03ba01c41ea834d1886160c61a434d8e1a1c9443788451066060c3188fe322ee4c242138045049610ac2c195a118420d34080912888571634618407183ba0264007818300e20f9445a870d0e4a21bc42286312ac245d49848045069b1c34392886f0ffe21b41ec88b311720d34569407180e258021a6c5350856252c1a6875280e3077438680990e4a21bc1ea8845106601c448146e5884e3f8c1b940e9828603a21f2c3d5013105ae1f2816b0701159e28b85318a621ec21b9c58d0b3e370a0eec1dd10ca02620eec099001e240c386872510de0f340a1935310660f54600945f17ed026604c856703ba1fd41b9800f0e1a1c94437946d24ca0ed43c840c78176031c1a145fd8e36193437e457b9296109c08d87c1217d0dce00785a92bde178c0a481990ad610f4461837283bb0264932870d0e4a21bc0ee85fd0e0a159c8b8857a83bb17f42b38099001e16a40a485e30aca15acaf7870d084e150429981490e4a3f8c437898b162e358c0ee843f180a583430cc2672a35077640987e91a72122c0ee916c8bfb213c04c870d0e4a21bc41985fd0c621b9430c93cd1819186638686190e491b963ff870d0dca303c4a58c0c909f159c04c884e8c9318c432490a50ea5216e318878e909f3c14386872510de20cc2fe945f15421a6ca9f47918ffe09ec9fe8377084e046c2a984548acf0264932809908a6159c3fa80990e1a1e4413d91570e4621bc3ff884f26161be422a961b217d213e8ab872310de1ffc08d894b08a91f0637c930a8f23003c117c14924ca0666117896b04f6066498594bf0886429a2b3c70d0fea455c3c8872310de20cc427887510821f0442d81310eea159a427cd57279a350a3e0c0990f221fd43869157109e1c8c436880710ea210443787ff118e35a4b198d4903c20dec43887c11ae5231e391886d10de234422a47918e1a1fd404c800f0292455c44087912c1922060078879829221623c8c72310de20cc3188fe30f22109c12593330bd2517c5874859876a)) (q (ReplayFast.packedGroup 6 0x40fa2b3c5e3010a5a542b48151153202a22b2c55f086f10dc3424255805e09542a9c5530b42161c54b4553954a163c6e445318a4e14c405d80c90a5d14c62f496952b92159421b813d0e96514212ac3af005e16dc884422b845609543d244e18d2e4b3222ad14f21ce1b048a4427ba5464e1c79541bd837a09ec2be82e113c109ee1d7827a875b4a24177c2110e8d09eea7196a284cf176c36841bd84f606f40dbc3b1080e511c18483a107da06dc154836f0dea4a9410795930c0618a49728742837b09eca2383ed07620bbc1d084e10afa0eb420381bd08aa099c8fc801b003e0fb4298922f2b762c345958ac70a224312298d3d50c36556c00d820e88ab0eb41d88407288e15f427083a107da0bbc0de801f063214c46d68dd51686363c35084550a2210b408d86c91002154a298c3ad0762101ca23857d09c20e841f682ef037a007c29892e50e82189c39b8275295514c61d083b10a6214d42b38af7161a2d6c5958713069618dc2bcc42d1f6d159e29a83b108aa046c2a78803108204c41e98d2a8a6336e4350910c837b06f429889c7041d14c62b385350a622bdc5868b570e260d2c318896c8a633f142984567966e0f4c685456396ae14c61e98d26837b411c2988dad1a2a37445a181bd1f8a1b846e045318a621a8422d910d270e43f2298cdb91faa37ba270c3ad09c1099e19a8266875b0ec420383ad0b5a1cc415481b684f709ec298454b8a1e3682298c3b10b5e4fca270cb5f07a634c2246cbc3080d09ee1d8917c84cf0ec49fe955b0d3209ec13392251dd2537a22ac37723be2cd40cb434d88624e24477427984f22c6a170c3b3231d09e6a5e8c7a84b310b43f041cb8c5e3bca0a6c443029a4c520cec5432bbd06662d2858d152105a6ae9871d0bb617fca3b95cb09fe126436880eb80560722074c833108a4f2c9759456819733cc71c8305204501c6065807129de003e065807102ca01c40658cb900e2032c66285890e161c8c0758ca1001e138407480a70d061f5465640eb80e2032c0758cd5198a325c65c85130e1616242984127879e023a075c0cb00e232e43858cc50b121c8c43787ff01d632b41a78ca12be253e2075c0cb00e232e4662800f028603ac650935301d103ae38585890e4621dc41688750fca143c82781cb0bde32fc98a93d7084e456466940e997160f4464240cb81d6032c0b480e900e206743b681270e9a1c2c2464127a1f2049c22a8c8e81d7032c43f80e8819703a4075807104b21f04065416981d203ac038800f097e06620a3c3150e89049e6468583191d03a6074812700e2003c2b1883516c903a603880e919260f3464040e9824e03a4038800f02d2051c385874d21f1051e0ce87251fc621bc41981470ace0f6421a8ae682d3049c007854b0c623b748bb412780e203a409387db04b2032c17090f907aa450a0a3cc8b28e63232093c7db024e166447b8c8c824f1ca458a886f193a20cca2f40e981d6003c074807110f2049c0ce40e9801e01c407582590b52050c074940713021f6c21390f91fc504de4838169128a04dc0a3881a84cf0d344b5827b27fa0dbc0a2857881d703ac1338071001e09e45b2834d0282158a13cc0eb04ce01c40078b65110209e42b385950af509e613c857b99220f646388aec8acf32341ec8c7115d109e6394886d10de09e42b3857b07b22bbc575870b11a115ee64990f911a2323a2b3c0a71d5a1f5436f82e1196909e66468ca9194e0f6438582e115d103ae2fa863304ce01c4481857b04f20f548a180ea84f319ac64740eb8be609e41ea80eb0acd19ae5ef8c8d07ba14d47568ae48c67003c03882670bea10f42f481991206050c4f387a1297e4c5487a45f58bea01c42cf857a8beb099c038872910de211441987db120618c49e58f6d084e092c080825884cf01c42b184e110fe099a2f9c57b2d1616541ea8c8c8af732441ea8be889c301c42708bdf079e31d20ccc19d033209622b1c563222d152e3ba967884cf152c038857b04ce06722bdc57b07b22bb45738aef08822ba22bdcc911916324c2208c8c84cf2204133454b80e22d940078c7104cd14f663c8c7f1902110463b453b97c62fa42208be084cf099c03884e187aa0f345ee426780e2322c6498c91191e43e42c4842f2ac101c60388bb100e2099cb60448d8b0611568f0853a84cf003c638826700e248fa1f2c51320ee25dc3a786cb13c60bf40fd920884cf01c4386800f1ab6099c9a9811b02861c943ac8d4c84cf01c46ad82671ada1f041f244538d3252021f2c0711a7a356c1338d6d0e1a003c6ba80e91a9a160c48e426780e2099c6be89931322074c386800f03061624391887510ee1d5c41683e51a7a029c3ea8d4d2abe003a1f2c9770a261d3c83b81fb0d9617cc17e920884cf1a54038800f1ab60f94133955d1aea35346d4840b1a7a029c290854b26a644d424684152ad5102e386891c87cb01c4386800f1ada162439183e51a7a029caaf87d51a990f9638680711ada1624391886f0ffe076c6a68441235a35d4213904886f74ea400e811b16150dce044808505e10d3613d869b06ea0d3437c9204869b09ec4b583752a361be446f42efa5ba5a02170c72510de211441986311fc623fc7b6422f8d2a0224042822e84cf1c04a40422faa220bba0eec3cf19b507167218c1081331a64380940080e3) (ReplayFast.packedGroup 6 0x225a335c46704ad0f9e3ac83e70cd51d663ac876d0e425a923d0c29b0da91e0e013844b29b51dd629085ae87cf1db41f347598cd60494b16421d843a1d621f3d4f507cd1dcea4c8c7e8edb04941cf80708eb3085455e4751aa723b1a3a6c41b254608223a5cd7f079a34ba398cd27079a35e2372c30d2d5d1b8615691c08dbf56ac06b46c98d920f341e98b1e8d932c341ec8cec8d5f13d4a9944a989525544262468f88da409a344d5e105651a1e58683cd163d1a166a883cd1a1519ae0928070898b13145564263a5a6187c25b85d2830f098c0c38ec68c47188c2989122851b16dc146459b8b362ed2334d3871f7a1b4a332c581166d18ce93f82a90a4a1b6a19fc04d06420cfc03c45f5a11e1d44a9787728b07160c67e45f38be607ca21bcee5086e417a2f9c0ad017e47aa2cdc3d107ae33b22c1c3cd1a81109637986f108491436888850d222915ee8f794d68aef011c0f9456585e207a44e84553a7c6154c893846f2239154e23a846b227114c62988db5085a10c46ce4531885e10c46c4448d891a2f12286c469221d131666c81671bb512361e88d0a887329c41e68a5c886f11b483043778e0a0ddc8f780f501820e72208c0d1017e0d0a200d63d14d50f9e0929264876333f41e98b2a875f515c8398688874310d46de4377a4fe01e40248376873b408c175439ba03e11a481342ff85fe08da1cacdb1085a364a1b8c42f08622eda1b7c42f0862360a1b5c085011602ec064969c86a7111412e42ff85fe112a170c62b0c4a03e495c827389ee14aa07fd14504e64342002cec71ea23ad476f8ea11e9603fc00242b59d4211cc4f6426ba10211c483e4263a36206447da42578bea536212ac9ed1d4211b47b78f6304aa075c7dd42559f9211b47e5423784ae08dc23c84751ea108de79d847b224d07d6a378bc50b36288a0a0d0750cca3cea09ecf55205e420c7d49055031607d2092c13d075e04949cc8376827b0ebc092813d0282052c54c8078846b4b642024125a9c6049409e8705075e08dc9ca85e7080e08d42da814f158a07cc6a994810aca4d5a11bc5af005e16da092c2e128a604f413182550bda0ebc634823708723d7c092423784c609ac02c813d04aa0ebc11b88bd029e10da135c13d04aa17b4a2983af18d20ddc09c826b1ebe0e52135c263075e354c09e850d04aa08de2258413046e1314334425584c604f412a857728a60ebc6348d530741095612a95cf0889097e01e82d9246a1dbc12f4263827a5a3c09e8f49046a278412b813d1e9208d44f09453075e123427a94d884af44ac8a484771ea909562f585ed088908d60a083b0827b0ebc09e4187830e3b4a0dbd12b29b209ac7aa417ba9ce542209ec1b7005e04f454c858282a318cc551851114ed04f609e82b5046a04f41b7825706aa505400d8403041e571209ed453027a06dc11a85e302a2195c4e84151836e04f412b823500b205442f189d10d3a131431541518bc6157ca4283710036429c2b289d108761a7209ec1b7046a095c09e932f073a006cb4a413d84ae08d40db85e30aa6054409e817b04ea098c12a84010736274212ac1b7046a178c2a9813d254a0dac8d2417b836e00bc09e8cf9046a178c2a9825706d6187c2038403053646a413a817b1f7a4b944e8869d096e1044854417ba54a46940db413d836e08d412b8255027a09d42f1825d233e134cafd413d836e08d42f1855304aa04f401783f5080e100c1f391df02f60a6c1a98fbd0af5095659a8406846b514c0db802f04aa1a14a7182790a6219ac7aa945904690e6eb5385f284ab06dc017839b04a9095e0db802f04ad1a160db802f29c616da335c279090918ce287851714f9154e4f2856884f344042a9425587ea095413c44a9a05a407c2548f668af715ec79386af1d5d15ee793857b08da41f482981f51f45188e8aa8da11b7a520c6f645a1a1063d540c5902e80af015c22541b7a8a606da1d8c3b10cd6100a208c41121fa404c88692292215159e23690b2837b435c86a846d1e2106dea5e8c7b037a1c840db89e10b6a0ebc8844485a2563d54a6c84771f7a45221d0c4470a4e0bfe209823684e71a1c8a7426b88ee46048a441b7837a09ac1d8827306ee06ac39081b684e70ec49cc426b876206f4135836f257a0d5424282b9056a0ca414c426b84ea09aa001c0e505f20c743e187610f6e000a135c1bd07621c8413581b7a21206dc6d1426b84da09cc0de83b10e4216bc2039447166a0a6c33591a9026a0bfc222826b2866179426286270e82104217fc3b10e4216bca23866b0346101c1948a99090a060c38283a1254a0fb4aee84dd0c06159c12e919f270e188c86485a10c6611dc54e845d219e0bfc85c4567a5a6511434e43978c4643242368566871b18dc350925a86a70d4c38f839707ce0d4c38f838c84d74ffc20a826b08951a0e9d88f6c8cd70dc408981b0806b00d40198f6288030adcae284008c673e9c23b8f9c8c473d2c78786871eb117d63de901484ab06f4a7183af04a917ce34e906b09a516868a890d30d0e451a2b3d14122661a1c865425584aa00bc12b85671532101c20195dd297613e427984108acf178c0178a990b06274412b81d9233e16842b384d30d3a236497b45a1805e095c209845f01921404311855f0aca1e0c34e4583a4fe01e40a883768af73e54757905f03ea))) (q (q (ReplayFast.packedGroup 6 0x49743489285067a0cac810829906460eec158425b816212a404b84c504b622dc61585a51021096e45b83df185651c2058c0970162096c04b855084b71ca412d809710ea21dc3ab882d05b61c6ca1794c507be0f745b742db90ea1d5c12d809705b615941ed964727261a845614565811e2b5c0b08ada85b712a404b83f507be0f7416d870916e50b6e43a875710de21142b282da84b7025c12d80b08ac731ac6298c4917e218dc29c94cd180d096e25480970e02158c38d929b2b7a1f6ca9396551182006c22f820f04b60a8434f87291f1621d43ab86c3155e1444a8745638952025cb3c872310de21d442288410eae158c2a885650afe0f6c55d8ac102622b0a2bfc08f115e2b6a2b2c3df07ba023c4578b728ac759e41fa82db0aa313ec81c8ace89f70f7ca8942db8e4621d43ab87e510de1fa48928511090e1b2c258803305fa0b6c3fd83dd011e49445b944c58b3e2222215c3d5085512be3bc92b68953025c433449b99de46b4678401d8b32007221cc42d206d0fc62a4824287cf177c95942498dfa09248b043c98296440a1dac3f12c310e7e30f944507de1d1a0a2c4f909ee1d2209ac135028a53721bbc6950e7e1d044ed43759a8235fc2458d6686db0d1438d836d0d720dd46708f7c86eb18242e691bb01ad0db63a187450c0e17348dd95dc86d3347c685857f1a29053e389814e86af014482643558b463ff2136cc7d18ee1dcc1368c84850718dc1414245848a171a1a2c3eb25210b862ce8a52851b1c341a5875a85071a842458513133509d629f90710bf909b62458572808717c4021414f901e4b1a0a5d43d0b46162450a414981f214a209cc3ed0391047606880d307da575a065c5ed235d025e04b897105c2025c38d814b023a04e41f381250e0a052436485e125e22e6c320854506aa1e9413681c118e2032c1b64149829e052409283e70272255c2cd414b82960f9c09286c918e2166a0a5c3e7024a158c0a7811d0272025c1f381250b360704b12814b0e61053e08e828d0d910476170811d2bda1e9208ec125012e04e41f387a504da4cdc0e083450d920474638949f0e620d5c21c874b079a18c468a8d0b19fa322429a858528390476ade871b023904e604b83e7024a1c141da871b0d9204e49f285ed029e1cc4978828d00ce1a143d2826d0d36029c6798e390196588415082bb0e9614cc37b8017005a186433d863102361a7c458868a829f04941f381390d921c14a40869b0b3504e6364839f076a025c1f38125029e04e41a284a900ce1a142c187a503821cc43a584350c6209d41e68c9b26d2357a13acd1526d232220a5c6850b0610d40338f290a9a470c13a4139829e1b2404b839f076a0f9c09287a504da07047b08375029604e43de815506aa17d213ac43906ae0f3468a8d191a3e4b1c644414f8d92025c1cf871b024a179c13a83e7029e09b4364839f0bce556c09280972b7a1c6c1da83751ec204e45d986d10e620a0c1abcc9b1a82357c6768d671afe51e46a8871307910a0e09283e7076a10e409283e7076a025c1cf86c90e0a179c0a7955b04da3d841ba871b02725ab42f395bd0e362ecc36885e72ab61cc4ade849b0e360eb43a583cd1a2a342c68c8cfd1912122c21a9016829f049404b839f0d92179c38d814f04eb0d5c1b48bb303d9053e3648125012e0e7c0a7870529021a741418275253618ec38d83b506ea45a427d861c86ab1c6c9eb91e90d6656dc33d414f8e364f5c8f486b32b6e583a08ec5ff0bb61b4484695b4812f265c04b40dba88a465a04bc14f0d920474250870506be1e94165826d18e21a6c0538cf32c4a45bc15682a10b66019c85d909d1eaa3ea43d9803d01b61dbc04b414f87ce047436488bd029e57dcacf8383290e09b43db433f9e521542191c33f05650b86aa087a4823b0b8408e81250c465504136933712ae31c426286fb0dea0d541bb84af028e0abc2b282e70646579c1f9820b273d1b8618d86bc8c471e9408e917c8beb111429380670b72188a2b1d5410b351316262933686db4b841b643b79b5a116c6dc43b18bea54a47f943a1874236821b6c4451b4616bc293862285c304748be86c8823b0ec41b682e10f5e04740a783b5076e0f9c40044fb829e1f0a1d8c7af04da0dd41d884c58d2a3dac19586ee87630f9c1cf83b7076a1ebc136837506ae05f41d882e10f5e09b41ba83550dea0e7c1da87050bce52040a3956303e512a61da83b705190b861f3839f076e0ed4b3b88350eb249cc17083b18b6e09e442784c5205d0b861da83b707ce13ec4008125073e0ed43ac83e7076e178c27d92730e0a261c1d88563095210bc15682e10abe0502254c39f09f659dc41a83b7076a09b43ac83e70bc61c1499892730762158c21784a90dc2256c0a0855f0fc112a62f1915d05c60acc3f5862b0abe12a227dd6770eb20da413687050d32552427d918b0de21dea427c5270b6e09e48aa9148900316d44004835873e3bb23acd67704da0e7c1da837506ae05f41aa81250eb212bc3704147853257140a34801888a2784298912a8fc33bdc31547dba2f247e43a247d587e6579a3e1c5b52a011b261f381250d911ef61f3895e8f6f04942cd47a5824a1e923d7c125076e1e961f3859a85df4a2c177476d839a082c106874687cf04941f3954100e11d660c389868c3b47ec30e425584aa) (ReplayFast.packedGroup 6 0x1bd6275945f164d1bbe41986ef07ba2d649198b288ddf31ac9198c2c89f703dc295429986760ca4ab880d684430a643e4899d0fc613ec11083db159d1b7e19e825f0d2a318cb4491ef20d91b466e283108d971ad43a093032bb91b2636c85250a3e1b0eaee84048b073ecc2c146a5810e585233ac0970ce91a8e04b92828d0b0fd4b1e463f934a592a272c6ff09c91586491856081d703ac77346238c4607ba173c84b05ce5202311c1f3021652e2282c6bd1f9e13fc28286f329191866b18894d2a5517f6079931f04e60054a5c45a1a74651322c2cf090e8515fe9ca93c90a4a15fa28dc7571a36349483b8cf68437144c394851b10ea21dc3ab882d07ca41dc3a789770d4a1a8c0fd821a8aef37a46eb893f1bc10ec69ca85e7092a1b7a114c3cf1a0505762f1853f02ba0ec4114456387ba2232271ca030b222cfa25fc83328be023a1cac9f107a6289a1b7cacf07a62fda1adc36f07290c9eab4842084db09740d787f282eb021c04585d6800f001c1368174845b1bc41ad881a8337011c0f54175864e12fc97687210336158c04b94c9064e12fc34c85770ac6001c390822d217e46dc31e83732c42138c2d7852708c605d48f7892082eb0ea40998175036908b625f86990aee066c04b92252c420234213872910de1ffc3f4822c8aef0c9c25f81db0f21158e19385e72ab612fa24dc74325c64f22116d5ff045a126a271c69909c504fe09f88e689c742fc31f881b0142588225fc19b043d126e24d83cf095b0f34605445387ba2bea193c19b09510b6e1d49108855f1bdc19395428337001c307871d07d2066c185833d04da3f3a148d62710950a0e2b1808e84e7179c9de426d8e3e596212fc097156508a60ae931483ff06ac2bb419d861a0aba0cdd1ff000d03b61d2840681631c04b14400781621c0400385eb0335003e379819c800f001c058809703fe003c07680992cc6070414183cf04da320a107c2bb1485003e0ff80b1001e1c043488f03280203b430c8c6e83ff02c438085e703375064076414d879e31fa076c007012e58c2003c0b10e02001c34c92c901da02c400780070d32066c4ca81ff059248948db40ed841e001e0cd870d0162074c04b800f07ea053411496752a561c94437887510ee1fa43ab882d01da198c94d84270a4e001c1e783db1f6617f45c8859f0d85001e04b80ed2536109c323808f0b0617d428b825f2812167c3e990771d6e08b4a51909b000e07ec43d4229833602c4007870d012e1c9443a88770eae20b416d82292a560f3c1ed8fb301da2e4c33185950c4508a6058800f05b6025c39085830bea5914076871b23c650ba0a6c19b0162003c00d83f50e1a074c04b86470bc20fdc4768273029a54ac392886f10ea1fa43ab80ed2536109c21d852729ba08a4148825f079e0f6c7d9892d1722167c28d84b1213647c485c425f8b0617d428b822d1d6e097c84d427381621784476819b0e1a025c139929b085754ac39288750eae03b621583cf07b63eccb238b9f01da2e42215c08f0b0617d4076964884e7025c0cd80b10bc2003c47683f70e42149c6d185af2292427488483bb29863fd4a9583650a2e160a10fc0971205066e05886c9033615f410f8699001e242c99e827311c90d46215946c843f066c2be80b1001e57e410f857d2bf2096e1ed9470843f025c12d83d128e1066e058870108a6066a107c0990161066e386872310da1f2c43787e90f8e02c40e98351041e066c1a3858509c612fc2d0811b079e0d9c1ed8b9717222e5450685110916473410f851b234212b22d0c7230bce4ba40f6804703764d6c1ed85a10d0a061c508468590de204c8b683cf0a722e522d0c187142d138e058870d0e4621bc00783510336161440987ff09c6046c1e783db172e4ea45c944e38bce4ba40f680470376138c1ed85a1201245b45db8a1102524ea22d0cbb90d0a2f022c2c19b0ac70f6c2fe419b81621c343918875041e0d4443b879310da201c420886f0fd2025c0478563097e161408d926f0d96066c2fa809709160f442b9937f0dde300a0cdc11b012e30fc51881670262066c627806d2536157c2d046cb8e1a2d9c5b68b6b1412122c0b3853928ba4dfa2c2c8130bce07b40dd858507a22ff45fd939d17ed16165b38b6d273a2daa2b1c09706a202c4386872310de204c3ff85e7011e158c36585f50b0a4792365c3d117f9138e2f384e28ac72da45b3858516d9083e1a880b1001e1c34391886f0d92025c368939510261ffc2f39643011e1b2c25f8a3b0ac63124107929b0e36059c177908f20510d4605886c90e1a1c8c43a8757012e1f64284952b06a21bd41e783db173e49445ce46f590ea1d5c04792512c911bbe213929a8da30f6ca9646cb98a630b461d8585011d1b263d680b08d87144ca178f390e362f32342c5850c830f3c5cb4623aa1e3eccb23871b285d18660ff82c88bfb0f3c5cf45f596ce0f445fb4585a44e1dac9d445838f322dba2bfc51f02f515961ee83cf15c515462cc829885072fa45f88be117da023c1418be681eb03d417943238e121c34661425b8b1a2fea0aecf0d02b902c625480b10d3223a44ca81c1065e4dea058c4a904b602c416dd25d0d2253cc781833d065618f446b804d088d0a6678b8f64816302c412d829907ba0f6c2cc8ab8853302c412d80970b323d9212dc4a904b6)) (q (ReplayFast.packedGroup 6 0x37439c821b013a577477587db0e421ca443780810d3e03a4141408187ea1d0c27e85010b663a340408e3d1c9a3a547378e9b00c607dc05c421b8bda0fd40e98721008207bc085952302b200c42dc8a811c1e38f44d58e4c829b018408f80030c8e101420185ed07ea074c390911b07760ab40a680a304361dfc39085b905fd086e39c87ed1c9e3974709803713560bbc71f414d8806101415683bb0bda01040f78eb30216530c0a680d3041a16ccada866a829b0a648f581450922134a06dc77d0b3a168c6194061823e000c2f6814d014e3b6c0f780db041a0184425414d823e058c2ff814c82c74e549e485c91eb614740bd414d8c06181414c84052bba027442540dba72a4f242e4851d1ef901862f680a703de083434d9395064a173c4b18405061e036a022c0a70d365a2492088e88007000c0308163023e0cbc4b2857d008a086c2cf82530e4a21bc2be814d1d79094eaca8322829b522c08f85eb1066053438687250c9221b20edc35503b5086e08f832f12ca15f40228a8083b70b84681416380c2047c001857d008a1c841ed816312620f220b1c57d008a164a0afc69f0c3101160228107865e041a030c0030afa047c030832f0fea041e9ca95c280c3047c001857d0fea011699e88e52a02180c3028299080a17f44254003808a1ca443687cb000601841979689080a0f841e78a4b18ee0d1c8e68cf080c3011400181db023e1ca4437883310ea1d5c43687cb02be0f6c43b882d0fd20fd40e981630e1a0d1c030821b020e0f3c12941078e9e3adc83b8977261a041a129c86f1066517c68e421b90660f3ca2f8d2c82c70f6c08f81d3190e0f3c499892f18fe086c642415f865e5a2420283e1079e4f0ca2f86e314b205948e68d10808b000c14881db0c8e047c00180450d3a4c8a022c729008a21ba083c15f07c901167c28f9e80071ca44378833023e0af4001832f011e18c47b693cb02c62f84386804526460b2c03d886d0f9621bc5fb834b299a103c20283e1051a0dfc08382d282c71ca425f886e8007000c2fa415f89e2058c1294003823e076c39482bd2c8a450c991807b10da1f2c43a87570fca21bc41983f52c6210a421793c3246614449c9847d090e410437186350f6213bc0728037063210141f08f7b06fe0b5c17e815f00050af6394886f10da1f2c15e832f2d1210141f0837108a62f821b8cf8517c62fe45168f4118610af62fa872910de3e149f6429187b6543a139d287248103760d080dd03d90936139829123d5076e323824d023e076c1bb8821285a1c8492a83710702440415e4381867a4f5c35986d92346419a1b8c5eb0e0614fc82d85b7252640f48e2949d0e7e549a15ed6310e1a1c8c4378833057a0f6c271945f2a1d0af6047945f0be9093615e851506ee50b4390806724aa0f8429d870d0e4621bc43688330f960dc41a38381049a5ad49e5424d8e42019c391886f0ffe20cc1268431123a44ec53d453b8c8e14f41e7853a857b1c841bb942d00ce16e492a91f905790dc6419808f28be4f0460f42bd8c8e111489590d106e210bcb4f8431057a361a1bbc11f067a1c842f3840506ee076c36586c889c72f649198bba88a72fdc5158f4118410dde19e840507da0fac9ca942d08a614541bb857e88a711fc1f6884b0bfa0f4e2da88e486df0a641ff42b197fe16545fc411f812e0dbc08f85e90e064644559411f856221442b2811f110d0ac642882b1023e2212158c56505610dbe04b836e803b10c400e436f89c6114c1e983dd02ba092c8a1836e87a7057412583d30aca1c341b743d395921c340ae824b06df1c944378833085e193a0aec09710ce001c0ae84a2812302442458fa485632f741e98ac882bb0574158825e82bb025c0ae836f1112168c1cac56307290dbe04b872910a221bc318883327860dbc229c3cf08a5052e0a583db2209145681a94488947025c58242b187760cbc15c82b1044a2d3213ac86f10ea21143ab84a284430e8ca11415d82ba50541109689156508860ae822102ba5054559422187460cbc9828a9905720cbc112807905d6005c938415d84420574b448097116e30aa0aec097000e05743e4938f065e1c9443687cb04ea0f744ff8aef16760d1c3b14275812e21f20aec51507ba0f3c0ae82210e0609d444185651602340457f863128c1145604b84e3a2861c944378833011e517c1b7440b96d60f7c56942319e82301a110c00704625a2404b8551044108c604b8007160a08c41e783dd0aca1b7c443840b15f508c604b836f072a53a4442415d8462097cb448097000e1454336815d2cf21c9443788450dde0f742718b5316a22c949618b4489c70f74b3c872510de20cc43685e30afa138c37b8f6c8ddf145433696790e4a21bc4228007012e097cb44815d011e1bbc6308c2725863132377c5152cf21c9443a8757108221bc419871e8cdb08c412f9689012e19b436fc8870b3a158a336c3950b3a221228ac0970dbe001c689872510de1bbc909423184be0b2c04b86df07ea001c37a96870e4621d44208757242614541e783dd16a22c945a992510d4208c228ac72310ea1d5c4208c61184e2b6404792510d420f4c118c63722422dd428a866d04621eea37ac6df012e1ca44378875106621043ab86ef2cf21c7c1ee88510dea3f8a38fd679012e023c7f184eb28be30a237bc3610c91) (q (ReplayFast.packedGroup 6 0x1d1a11ac407046a0efc0ac442b8e1210aa2adc4cb28b64c7a2a8c7a904021efa2a5c225019e011a29ec5bb093d075e07e85710ab637ea04ac1d7012914ee2699223243914b653a8a8c89fb0b64257417fa7ba05fa084c109023105be0ef920b02dd13be07b80f9056d135e38a8f2b256a1d12253ce370e7112961388006892f33cc7d8896288df1c0434c82712a8a250439c84cd2c411066252907a8803135c200440d8b025092201c32f10cd0f8e9b385fb0e890e6e2778ec486e3060c257433b814e1a644a082712c410ca60388d7f19ae0f8c69742a39a560f3c04b8c6c84df5a244748eb304dd08f627f93df092e50a401680192af906fe57b812b196100ee019803b1d8d06de2c791da833f17fc2f286ed0dd21754a3b874704160c5ca2287d8812b1034253936f0ece02520cdc4f72c1104662af94c2822f0e6c81640c58be6073a051c5550895022e29c837080ef005ca9e406b877606dc27e833d06520cec1dd852d00ee441c1dd806b21fa11bc1dd910880ef13f4194833d06760eec296807700d60aa4197906f018a034c0cd81190116034c2f691eb037e0112045c329065e0eec03b82a900d641bc06280d3067a0cec296819b023217b4014802b022e45ac04587330d2e067c201408b86520cbc1dd808b00ee0aa4035906f018a034c19e833b0a5a066c08c802b0bda4c4c99180a2823306ac0ff80470e6e1cd42f585cb299e100c9b192d9005200ac08c819f8c8a1cfc37e419b8552066c0cf81ab0f39067e0da85530266050c119823d0832067c9df865b0889067e63485ed03de133c2728738818b0ca419e833b077614b403b806b033e021c01380c5019247dc9db92f3088e06ac2a9406b85460ca419d83bb065e140420182130e8201aa27ec53b0a024e9c27e453b87760cf4194833b03b214b6201821325624e5429641b78e82100a035c06b24be49dc0439577033606da27ec3bb0a02067a045c3bb011613f40cfd68324bd066e0cf926b033e066a296c08701924bcc296451583ae3e62170c2e116f10bbe177904487830f049a4450798b60e061978271070113c61de942289df3fbc7f244ebab7a574c90f80d684fb0e141e1426984fa09a4a6e426b84d63bd201ac03500e5108e77390e10845138e0f981ef0216548a26bc18316961a1410b8d6a894b129410b866f1add028e2f684d72b02028c22544d9922a550a260c79b24ce1b4a25fc5891d9512d61ee8af6893b467c7de945909a11256acd845e8923030405f83f2890f134c91181ed0151064e2a4823a831f12d4a35418d9da2063c0c68a3903263b220c6c18f031a3aea20fd51f151d0ee620f958f077111f68e495b71e5510862108ee688ab4a8c7de8628842b0c248e441899da251f40c78f69042a06220eacea103aa11c44f644539f2e3aac2368f9488534a8c9c38742883b13e4795440f975a286c5e743fd940e3f621f2c4890d050ee62808626873f1b8479541d583aa40ec0ea8f731f7d0e6613782ea870333cc00342d385a6245c604437f8be220921bbc6ff22f50dc62f8881686db116c21c4355a546106c231841d0ba50c9690e80af1e3e0ae2191c63724b504de09b80068633085459c430fa95a135a17fc399298d0bbe1dc8f1a85c32f140958ac685af027c07d413b827607ca169c3cd079e307215ec2f90ff50ac6210849c852310bc3219232851b16049b642838a6a16047e24253a65630241ee8b0c848309045bc83d1181109061ed95c08437086c0b04231a33e254426c421b90aa04c20f1d1550a9637b20dbc2971e8d06762c88c0e82ef574c38e839e82c710c42178d3282bf004c3c1414d82ee06c20a5c19d05d903a62ca8ea511f60ac206ec0710173025c00140618de61252022c60729d9000e001811f008a30640228003023e4c8c03095d102c65764302884a80c3047c02287030006018420283190bda4acc05c871b02be1d1205cc11f008a1c0c0018061003617b495993230e4202e406880d32bce1af43798749041a576c0f740b9880a1c0c2f692b32646497c19480b92bce133c379905a80c3047c001804526460fb4030814b01ba1c6c001811f008a4c8c1f68061029603741f6801b26461c0c07494c7109a0534020813b122a578cab4824106b905362f684cf20a103a61f683eb0bda07b497989150d721d0c280867881bb0114381811f000617b4959872910de20cc99183ed00c20f8406e94272cf221d43ab8841050613ac43687cb10de54b41ed80e917e208c462440dd90da1f2cb238a3717da31147a08c02817317b402081ef0276531c8f5860709225232030c5ed028642c40f684cf298e02d2022c11f000601842f680448103181c35c93d480c30534030872101020ff4b1d93f2810305341f68061023e000c2f6872112ca020439986930172027426584c12bba0374033811f0e4206dc0f693791d6600a48b593ef2a5616cc0f186b908a9078e32386450dfa1cfc39e84630a0d06de8fc811f0e4206eca5c9363005200ac8b585b3036e1ae422a80ff0aed06de39085b323f2191c32286fd0e7e1cf422a80ff1b6637a2074c84507b6023c5138a3b2b6628da06ec09d2bba55bc4ec860703c65234379836d0a8a1d0c3cd87210af502e62f689650e4201040f78eb30216548ca6185b9150206da040c0610e42019c08f8003029a17b43f68061080e) (ReplayFast.packedGroup 6 0x28f402fd1e700bd04d626480dd06f627f450440eda5121012071c0ed0c3e04b40718742825b1c542da40ed82ae03ac0008445025a0734312813502de01c47d7815713c203b20b7c5250a3e0afc2d1921b004e0214ab6845f0312095209ac62500021114292851f204a57748f492a3026a168cab68256826b149441085cb26021b22096c6050c4903b61e183fc81d717fc28f8267017a082c3a480e38d9a1ce205ec0eb25ad02c622d8dd881570c8493f866080031a44058800081234f144334023875602f2000c0e308a21a440b781350b8603b484784270156024401180010e021834096818126fa073c0dc81d9030e0754808845b08e22aac54d8a792622122c2b8902883b346ac0be898d0e3258fa0eac1870a5a2a4c8a3907f205211640fd81d6837346ac8478fed1fb61cac96281d5030e06e20eac38902f9073e07685c30156008c096818126fa46ac0718451211e024400086250e5a179c04b871902fa063407e8fed037354dc29640fd9666116c53f40e38d22170c076908f015602440118001025a19a40c0913320fa3d147f3937d032246ac29680e30e5a44f438c817d0ad9038e2e180ed211e02ac348816f026a008c0968669226641f40c08fe71e8a06449be844701c6000489f81fb09d2020c87e80970e021cac962952706f20e241c28387204e444485980fd06021dda096c5c30d2249ec2d3812c830303b404880010b86025cae386250bce178c0ab416f8b8603b40558091236a46ac0b783ab02f905be0b780ed015646d42e187010df21bc496280530c7a53f431d891f0caa024401180010c1a061c29690112a6e06048428fab206206e484f4181953a06042b88fa320fa425c0dcc1df2bd506067b38fff2006077c309416f81561bc48ea80ed236a170c38086f9258a014c8d5863d29fa18ec48f908f0122008c000860d1f0206047f6914720fe44cc7d2818720522a740b74181a45a226a0b7c57102dd03b605586910e021964378872d25a61a4447a866900460972055c5c3015600040dc93c901da170c04b869103721b4c36d81cf012200049e480ab0c4e178c0c041cf8d2249f4847823c83731eb405581b90b8603b604b80ed039e21ac24583dd185d073e1ee8c5483731a442e184230156025c04881b90303281c4f0818083731a4438093308303055c2da8fea81db2d745a3848b165502ae2e1800704e21c04348948104bd024604880ab0d221bc40e780ab0e3a02442d485c30d2202ac378865b0cb246ac07680710b5a09c42cd40ed80461a4438081252902115c0d8833d07fe03b40c040ab812202ac0dc8691039f1c044da91c683731c0404885c30d2216a405580230cb204d4223841303674b4c0ec41138e8e044c37e40ab8122170c38086f90b5202ac962863b123e06ca0dac8a11e4d06ce04880230d221c04969825c82f30d1c14640ab928e1a443809481004602ac1dd863b29fe5a12055c0910b5a170c02c800700a618f42d494fd004602ac0d889c9032e1a1a055c5c300b2001c029863d012216a4a7e80150c76247c31686910b5a008c0bc86d30d3e02ac1d4844f039e07520bcc0910d2250fa048c691012204d400080190de2189400a85e30046170c0bc925d29fa06cc0dc83a903021d1a0bcc277012104d60bc865a81570064009801704fe04d49d7865a81231a4404886590b86000431285e3088e104c01382850bce02ac31484230046025ca09942d151606cc0dc89c9136a0ea436a80710d3e49e40da832907f60a8c31b844f056a0c0a0dacf5d0aba2d745a38b2b0916444a048c0010c4a170c2f18691299e008c31e863b0caa130412b40238002170c3488701064a008c32d925d0df21bc402682f52589008e34882a90db6149481082710b26170c023832505564cfc36a94af053e1eb44b2832b004606d44e490a9032e024403890c721b63e649c283790fed02464e4809116ba2d1c59592790916410c86190e9078e2c32011c04b0d220aa404b832505564cfc000832b0c4a178c3d6827112ca170c02386d50d3e0a7c22b8a8b1122008ca14862d045a01c4219844f96ba2d0c5708b47165620bc57b4433a08e1454834432b8d220aa4a1f86da864b00042e186910c66196c92e863d009a0c8421984468003170c98785f30c0618147d787ad18b600041928f2d015e0a9c0038090864b1a44380918d089d000634890210b861eb462d859306560c942ce844f0daa14943a087ef000116762e1930f0be61eb462d83250d22180c3028faf0e023cb40488007055246342ce45f38d22186c98945cf8a4a4c022e5c6030c0a0cb22d1c605057e4bea2ced1071e4e11ec884409191fa234c4f589a9012227322b6d0112a6a11cc2b6913e8abb3cbc2399110800343ac8239069218e436c0008f988347438c859902720fa44442ae8f448213068c0844593858a43c445442afaca210f448382ae8b23048c0908be28b1f47bc43481ea8ab707bc02780f30ab509363a1824d07631bcc1d8457fa3de138a252c33b0949000e2bf8003000e09c4a95457f9146000c19d96448af73f8c047400398ca000caff969313fa2dda001c0032bfd15de504837b87a2289a02fc05f14510a0629b837a845300b400c8280825b1c5c4498f5323aa04b402c9294822b025c1148c32817b02f418a87a08223044410881150ba915962ff9477062e))))) (q (q (q (ReplayFast.packedGroup 6 0x479c671807d812e0f545ff406981ba347a030c3d519c500d619b96712b4900ce01a80970bfe00cc030809100e101860308097006a00cc4d7403580d200d438d88f12716540401985ff00fa024c0bb84b9063d024e01a8069264a1aec2ff95b52b7a23c4133820b2af501f601a85ff264a1aec47895b50bb6175c10580692b7a55ea034c0690bb617fc01a95b50e3600cc03e908d0bad01f601a87d900d21c6c03e86ed0df6063c210407d806a17fcada871b00664234a8c4069806a4c942ff95012b7a4f5c47884eb0fb201a403e81ad052613ba03ec0610f8501a62ff8035264a1aecae988f10fb251140b481d320e213ac07980f72a0201a406c837900c2025cada871b0cc600cc381853f0b5208242af961d0226408c8cf827d072610dc85481bd08a6214c17c807d03f60a3c3c687b509da1da478e80932181018601a95bd0bfe4c9435d806111e21f64a22826720e2176c37f95b50e3600cc8be80b712862ecc1c2838b077219fa05bc03522fa018437f88f10e364c9435d87d9288a41c4ade85ff04ce035c07980692b6a00cc32681690dfa4d6404b8add053a562a034c0f90fb1018601a86ff0bfe56d49eb85db0c02082ca98818f0bad00d647885ff0fb2068403080350e2a226c18d80690d9a1b3c2928fad041604c2034c0350bfe1f640d0839e806b01843ec81a1006a034435e85db006a1f640d085ff03fa04c40e181c704461ba4075403580c21f6447885cf11e201843ec922f0bb654040818355021e24d40d080330bfe16ec0cf81390de61ba438e873d0ba654648fe935b00d202dc0d78263030618349a8844501b25ac4b598207006a3f9c871907d1f463d140ef850a806b13b42fc881f0ec200d476381d71da501a605b81af2a9201a406086bc83473b1c7f0846d1fcd04e63ec81a10271067e3ec81a10de204e2034c489245e025c34f806926a2249403882b30546559c1258f4303461a0c22d8dd0816f122434f81b101ee01a49a8892500e2559c53380b682071f6408795010bfe16d410490e1262901862ff803328ee1bcc2ed85d30de21f640d088f10392250c994810300024d444928493096e0182081c5ff0e92043c0e4894325b217fc3a4803328ee1bcca8c820b0206176c2e986e90fb2068425c91fd0fda089c2a5819e839317fc3a4803328ee1bcca8c820b0206072401582278bb617fc37985d30dd21f640d0950104c61fb4a158d96834317fc2ed84f309f20f2a087c7d92a0217fc2ed810f03fa147409c86f30dd2098a09cc5650d7a51da087c1390bb617fc08787d9034251dc27c822304cd06863ec95010bfe176c37985d3012e068477342238bfe1d1c2b2947704161a9435e41a19e1a16a48dc4139aa021f64ad380330bfe176c09c86f30dd2174cad584f304c61fb424c81a12652067c000852a83431f642ed85ff0de6174c27995ab11e21cf462889370a09067e04b80330bfe1d24994810306120c4ca2d82290565056670981419d1e11b474341398fb251dc27c85650bfe1d1c2ed810f0272082c352849a82731f64a3b84f90aca17fc24d81318bfe07f413340bd87ba312a05bc2a302ca336465e8131107e0eba030d6410cbd00ce05b80610bfe176c3ec8033027216143a483ed2bba172405e413980661f6405b85ff0bb604e405f85c9017a099a09cc139016e018436141398fb217fc47886cf01f248bc7ad811c80671f642ff8033080a1d1c3a4830b01f20ec2019c1d30fb2540405b80610bfe4f141fa88f10bb618341f695dd07d655ec06c85c901f203dc0798125080e06840d695c702720564992835509320b1c01695c500663d5c7a28f191eb23ad47878f07153a13b403e91ce806700cc0cf822713721a3c0a0419f8a3241f2019c03300723e720acc1392a0223c41f580b70bfe0fb4abd87d900c2577407c8407035a04942e49071278a1cf40ac87c304e658720acc5db0fb2018405b95dd01e607bc09c85d1024a17fc2e4907101f2250c9e286ff294e08d437e801706b904e63ec8061016e5774a8088f107d617fc1f6957b01f2101c0d68209077a16d205bc0610bfe176c06a80c301a61f64279851d09f20934ae540618bfe176c14f80610272174c05b84f30fb102de03088f1033e0ad2030c29f059617fc9e283f511e218342dd81d3020e4f240e1828507d6511409280612af61ac4a7395a7101a101c06c81ad2b8e056438d812d0e9a5acc54e80b7044609be83e907508da3bd205bc7a70f3e1d5440e85f70bf2401c05b831c82b3176c2ff81590ba623c49e4829f03860a141f593c500c255ec3cb8125288a41c44a18f8f0e661c0c1374273aad212620acc10711e217fc9e4829f03860a141f593c500c255ec3588407035a1e5c092847f1286176c37686f30a7e1254139815909360bac00b86e480c3176c0308eea833f176c0cf9190856b176c2ff829f0272174c24c802b039202fc3008f5b02f504e6379854702721d1a14fc5ff0bb654642eb85850a8a45cc27f8498850b10140a286b084ff1444919842f277212c212acf1318e508f698d92c683ab0f3c0ea422d87ba06020ecc18107b628320eac0970301073ea9393e88373519499e88e50c0a4c7c4254181826a28d402f89a10301017e02f81351469017e02f8a3d000e09c42bb41898e2e385a0c0c9f107be11bc504416f91de274c9194135826a) (ReplayFast.packedGroup 6 0x934092810301d6093499c81250b5a15f40db823500f6060445d928f0246176c4d18912846b4ce409285ad0afa1bfc14a9629046a225476a88aa846b04a44d183dd119506de075824d2672169c09288c51219040e14a949281d703ac11a824d012e4ce42be807f020609a40db88a70a7217c492188151016476c13141b7847a0a5404181b722b64ce42d8932307ba23220dbc81510160f3c30b833912aa14e42f881b6847b01fc0418181122214e42f89243047a2054480880b074e06dc1334103820609a648983cf12b1040e99c85ab077e040c1e7826c8207040c40a880b122209a4486426d82062054405895312aa09a62f8840d04cf3fe419c410380fe020c97a915b135903ae4eb8097020603aa131c6170671096e1e783d111a9093604b824c846b025c11a824d92560f3c4b74235812e1bfc11a807b28023b5a11ac097052a1bfca0088be844f337c1e78097181d088e04b88f8843b177c8c841618c6e4aa40b042198d2648c208fc9af023e3cf20e1c0b9160903d68f780f500f106e62f6886683330f3c1b396350252071a0bec0c1249904e6222844b00a64222076c17d01da0054aac407d83020f3c09c4055944a16445748129159100be2c6819900fa01540dc86dd005e3fc20dcc19900fa01540388e750b1a55747f841998b1a025c1a8807d00aa06642be95f88333066402a96890b3222ca03ec07d033b025c39094b523c501f604b807d0b1204d6081802080fb01f406e809700aa15f42cf80211b8626f41ed83dd178e2ce409a87d68333102c1ed9306826b150c2a08269038501f604b80550afa04d41d28199098a17ac03e87d68333015404b8143098904d604b87f507aa455a02ac13528ea15f40ce80550331054e08381b880ab54fc2f180970386007caad8657265e4f1c2a180550372054a0cec0970afa1c84760910503860f6c13883c8826b2a5404b813507aa086209ad475043a440404b81350e163fc4880821d0afa041c5314135acd6025c2f186310afa1c948bb886f10da092c419864902ba0d84083819d0269087612d80970433169409a4215812e067a0a7d093047a16fc0a7420f86160852103c20713de283c10c8a18840f08743558ab483b31a5477141899eda023a09cca4f03b2293409c80610b02081c0c0818914aa0a0c52c4207827201840198a5103b2293429b81c7024a29244c389dd2bda2e8c52c8a4b1f4229520ecc13900c2071c2d38097027201840c084c9072a0f6c0838a0c827304e452c81d9041e295a0ecca4f038e227c1118a552a063fe452d81d90d324bb4aa7833b112629345258427040d088e0e3822314b6089c5258377141a09344198857046909367b6809704a2060211ac1c721ee185c52442278446296c31881c70b0e20ec9e1869f10723cac41685ef209d088e0e3889f1ff21eac34a81d8841f293c11a822714a2293c31b8223149e18340e3889f1eee083c34f808b1495089e5278227046b29541488a4b038e0ddc50682cf07b6296caf88180844f178447682238436296a110d1a70931076650681c703b20f5c1d98a48841f0abc7b8420794b206041ee89f5247a0764245809914a1072604b83c2838f297404b81c714aa13249ee80b8838f297404b818107b613242b18381141906261ed85630f82283209cc0970729038e07186ff22e1038e50a80e3142604e441c880511dd04e69e68a1e81c7038c51085a703124f4450e8a0b068e04e40e38831284e109cae486f307aa472c50741c78e1e18bc01993a1142d04e60c48a1d0e1e116c31785a7142210bc28893c3106220e43e5883d0fce1c54968848123961a9c3548a0f04fe04e422e40e381c6071c3498a11143e18c41d58a0b068e285438981c9069e284c2d38fae8393200c3fe88370ea648cc29a8a1d0312284a0e3c0e3251e22641af87370bca179c2f185db2d562844ac38a13142e532c401883724661eac50e40e38d2a038c2f187ed1c2d038e37f80cf0d2a191c1af81c7088a0ccc36d852501c6188493d845504ae47bc4db807881c71bfc07141c786664462049c63b0125070e90a800682432cc421784312d562c840908c1e8147105c05141bd8e1612fa0d0c0332ba901162ef8044833f000c639418f84164d8a0b5c26d0aa505a6380878882731c4c0b5413184e211bc003411392822574188899e821f250434c846f006a49c4a014103879e0182010c0eb18be3a9c0108c5d0b06141c62b8221017103ae753802118ba13c42c14021811e3a9c075802123ba317a010c10318ae03ac2c18ea70e42008434d94350c1e06042d2869f0e521b1443a41038b06070462c80eb1d4e160c4ca91dd0576290c62f40eb9d4e160c0758c570206317c0e08995041e3162081c58301d6315c753832f132a09c4a4740eb97d21afc75380b918be1bfc62080eb0206309438a934b03020eb40b385110a4e40b2081c5830bd24642075cc410506045205bc7ff10260a02049c7172caa1972010c093184a233c62c842f0041024e62f8c410e1630940478c5d01261a7c30740218042317a049c6310e4a09d42bd409192160bac39b8561273d01f617f81ec80c3024468f8061012e2ffc1ee8b0300fa338c1c0858280d3119ca2c863d2851018604b8bff00c2025c5ff934f012e346c0348d1f13fa024a034cd1b075601a2049cbff01720182034c0690123)) (q (ReplayFast.packedGroup 6 0xf4a001c0971566021c1f683e92ade000c02fc04f000e09dc008804512ca0eec1ab82a900be1cdc034881b026607440d8406984ca09dc0428701012e2b7c32c40038022013c003826504ee021c1f4956f010a092c03480030e02025c56f942880d300440358743009e001c1328277010e0fa4ab7808507da092c390863b0caa000c9809639257e03dc03485b904ad02163808097264617ac8b086570ca615a4086949480d701148d1806a8007025c042872910de21d443b8757105a026c140800281371f1c3908199068e58c2035c04f010e1d043e2806b008a0fa4380956f07da0fac00382770e420fd4056819b020a00bc04d93230e7216cc93f80a103ca04f2050c5b322923b440a8409b8e6e017a043c04f2236001a042c0db079e076a008c25f009e0214003801100021c6c38080450bce5204b2b811d00be4c7c9ab93c90e7e1012042c04f003e0042021c5e50e3a1e2c313812d0c060dba008c25f009e0214149871d0e36011404b83f503a62684b1896730b0658d4008808f0bea021c1e88bfb00862ff2043cb6d16d6122c0de401183aa0f3c1a383db0a6e00445cf40858e36025cb39804f15662684215404f809e0fb4202832f0155017e0f793e103e5013e9ee80b90226021c050804f008a017c05b8eeb07d6021406b809b0c461cdc062890a816f0514305874680bf4f740509689005e025c38380b7010e142405c80450e4621b440381352366580c1e78beb189a310c963805e818b0fac775920f28fe539a05bc0870a124f7405c80a1009e45ec37485ed1832029c022802f0e5221bc43b882d016e18542f786230e8d02de6ee80b70229021e0438680812343bc3a3408781424f7405c804f008a025c04280910186021c04680a7020e4e3c017872710de1fa440980c5079e01842b58d22820f4c047fd40c580423134001808f25fe309a043c04f008a188c39b83eb065e23a490793b4810b021c0428fc703dd024602780450d62539c203809b01f60aac04840a1809e01149ca80ab018a02849e486030d6256bc20240a1809e02ac0628107272a011430f81d701423bac7be40a1a7ba02e402793950156041c30f80c5008a075c7ad884b0142029c2f380970dd21fb41738269080e0b8c0bd8f91080a0eec27c84f523de0accae29293072e023c1e78d22818b0fb434040aba7ba04da040c94f0271013e9ee80b90945011602280c5012e013c4fe81c2809f025c5598045818a025c9ee80b916e2011406280970102013c9ee80b90c12181c14c85e10bde00cc202840707d61cfca73809b2912173409a80ab12161ccc1ce40ab805e4e3c04d82ab01f614248d94081808a01ae0358964809f17842d04045809e05a406293c50172025c02286f30dd21c1c38d802f0e4621bc58288450bc252348128489079e02aa022c04f02d201149e280b9018a025c3a387430d3e2c14040939102e9020634f803301021ad4b43802f0e4621d41e7851a82eb178405c80c50066539c04d958d02360f3c0308c8119ee1c341a3872510de21d43e3875706ce41dc1258c631a4901162ef919102ea0112027c169278a02e406280971236013c2ef9191008b1bb437480450baa1d1c3a194e7066a4d7424b889c809f4f1405c8097018a2fac38680330042013c61a85950e46310c43787ff012e30d41a78c26809f025c0478169278a02e406287032b6208240018489005e15cc630871b0102013a0b4c0c5278a04de05c8113812e2dc2062c11300661c842d780c5077600bc88440c5a7ba031438081372802195c08987210bc200cc4d085b307ee025ca2688ed04ee09941ae816906aa149c2a94137812e2acc13880c58e02031400341138226138400341138bba1c0408992971279044e39081130bba556c09b825f0a7e1c04a0086570c7d044e01985b681573494690939b1a45008e011833d0225008e00086910db6008c07b80ab21b24fe437896372851008e01186910db61b5427c92bb11ea01a2011c691216e008c1de811280470adc01182b88227044c10f42af8da23bfa14fcdbb054618dc6c48dbb274a36ba14ac2a501250a4e348932304bd0a3e85785671e0d0a162568bf685030084a1785f484fb025c61e8271203101ee03d8550840301ec100427580f6493a139c07b188d09b603d877084d34b4c943936484cf180c1f140bd812e02f2131cff90542098a106d3cf27ad082e105820d1135098e38a961084b7408c2a482c8849b14a4833897c847b1c5439691d527ae1acc30f95852c1d08d604b8eb0842b346404b8f3e840b025c0e241d78182030ca3d41d587b619020e3c1c705aa0b6473141c79ca20b4472941a7880a4a020a9c1a7212a00ac1c887030dfe16d2091c82f1779046685e900520b242cc7e990b9040a18440eb410f8e2a025c12040c58bbe49d204cc0991a61013e1938498801f179c37986fb05620314007804e818b150c2f381530aae03140f640eb83aa071a03fc4cf273e07cc085811880f701ec081807f10de025c07588452612048a04cc3cf042901fe03f886e81070004087407f812e01fc12d809711b60f6c482407f812e3b6434c8097102601fc0419323013208d41e7895325ea256211ac07f0106243497a8912836f055c38189b0820700bc394407b80f6040a091c12712cd040e04b86c712120f3448240eb92c20f3c48c407b81d6) (ReplayFast.packedGroup 6 0x2f474c40c781d211b40638e8681d3384c06dc2ad1ced031e381823321e1031672e82d51cd102f60ff85b4817302e438288dc81730324013845f0e061c04399873502be02ec19983730a560aa492240b78e6a1ccc3828e131c9e3a640c8818b094e042471f4071aa0a01c2058c411018e1bac37480f9245e0c1c1a140ab9d2e384c9228461014311dc743409b8556196a022c04500bd021e06e8003010b025cb004045808a01a6252801e808b007c0228003012e021447c95ff01d201a2042c01f008a000c04b91ed026a580447c844100d501a608188750eae23e4b00899d0fc6109c034824b051601ae14283d503b901a6081886f106606247b6923a808b017c00f8045005e01a4035805f012e007c01785e72ab602148c2844529864742042c05f003e4e5401995d303ae13ac02f85e70e42025c2da857f090901ae1d493950bce556c00d8e77221245ec2228e7722f6574c01981d709d610a40da816b09f6565ca70406980be011400f82bf2ba6006cabf80010066025c117947a80bf000c254404f8bca057a021c09729023c1200fc003043d006e02780690e2a1c74022871b0546007c00d80331e42017c383806b1db6010c28e85231f7a577404380850b6a187c3a492e507fd021e65e8dd91ba2503c5e540858b024d12021c01b00d201ac2f2871b010a0474313873f00850216034801b00d614843498f330e7607f2035c71d008a007c02787150e360a8c04d801b00663c8402f87070a6201ac042878f068e0d8c1a68cbc80d733440bc8dd0809f1c5438e8045003e017c04b804e80d31c74022801f003600cc38a8f210e360a8c02f80970e0e1ba403486bf00d6319c62a808f183a09541eb8b79010e4804a728c2e80d7011470280450546026c019809700d60d1c3c784351eea02ac0508d9e8157025c043d17b023d01ae02293ac80d3006c374806b22e201a2042c033008a10c419f93d90ffa1c440b2406b8e2a1c74022801f00be025c035804f9896013c633406b80361c7402287150066007c790870700d201ac6fb8df519b20e841a3885a80d71c5438e80450036007c02f806b02ca32f41418cd080d7006c37480cf0e2a1c74022871b0546007c04d805f068e14c414680bd168501a638a80970e3a01147ba401f8036000402f8033012e1c5438e871b05463c840348df7033e33646ed86370e221ff400f834f1b4101a6034801f803e006a034c08500361c5404b8069011e2f6c3e089a680d31c5400d8033010a3c8438d82a3012e1c74383808700d201ac5bc4069810e1a8431b803301560d1c430884923064e6c15d9455132a048c03440ab971a1f0425a40878066021c9d680a18c6e0d1c430884901424e6a043c09716f21f044d74085803600cc38a8f210e360a8c04b871d0e0e0f6c5f98c55011e18dc00f8c2f091623cc60440699bc6116c191405f8e2a01a402f848c80d3017c04b80031e29017e02f813100d101ae00d801f0f821c7438a8097119a5a248f780ed01d6055c096818c80d31c5404b8c3d0036017c3e08eee80bf006c01980970e2a1c7438d870700be0a8c7908c3d1b5a32c46da862f068e218c37388610f9a206442480691fba36ec61e83471b5e5a2476d80eb1b120a7c8e68fc122d901a638a848d00bf000c111401b8e3a006c022c00300e1006e042801b0dd20874087401b8e2a1c74378801b19623294022805f19a1011638a871d197a1c6c0b782a280371c5438d82a30036011408a8dc91b2a01a42558de6808b021c02287150e360a8c03480ab0a6a0f3c0358d2681571c5402283cf1a15021e02287151149021638a8085010e37246d68dc11b1e49246ec4087810a1c5438d82a300361c743838087196233246608ca50be20db2050c3d506e9021e04380850e2a006c0508daf1b121c5438d8707076e3cc46dd40a1810e021438a871b054602846c8850f08b60962050c715008a021c2f88347010a1c6c151801b0e0e47cc31b8d9f016210e2043c045010a1c54790871b0546006c38381151b2a021c31b8dea810f0d1c2bc40858e2a011438d82a300361c7438380850136028404381151bce0a0c6f540a19e4236b465e8dc1068e1c443738fb70ffa2064213854f023604ac5a181f1283d021e38a871b0546021404d80450e3a021c05083491911028638a871b0546021404d80870e3a32c466085f11e42011400d80970e0e218c3738fb7258220244028427091215d49a08451037e10940658240813718bc31b8df2810f01141a380850e2a3c8438d82a3282220148f98daf11de377a042c6970e2a16bc79080450e360a8c00d871d0e0e1bc4043808529e650a4334827d084e15343fe9345197a06546ec40879e42021c6e48cc91bd6116c1a3838c810f3c840438cbd1bb20d1c0b040878a2e086c6dd837f1bc502166fb8ded19b2376c6f28637068e47ca035c62f068e50449a1880506ca4d02034c6f100bf55240874045812e1c541208715012e30f400d8044809f0a0c04740458e2a1c6c15180970de25524633862f189614d438e8bf30e0e30241a591d280371c546d1401187e2051a007cc2f079e33f2003c09715bd000e0278131009e025c00189a11565000e9ee801b0006013c00380110e02011402f85e304be595c007823b0109017e9ee801b009e000c00380450e42021c1f6825f0bce212cb2b931f00be))) (q (q (ReplayFast.packedGroup 6 0x199425d4073806e39dc06381a90e6a07cc0388073035e017437f87030e0a09441d483bb187a2b8460e8e1526b202f402b406380b6389c71582d91ec5017637f87030e0a2f141708e350b022f2a02bc05b1cfa39bc1fc8e4c807b1c043819552806f018c02e80571c2611cc23c847b006e00f42908e8a80c7015c7098037015202aa02ed4a500af015c0628e0e80af02dc02b805d018a4a7c742405d816200dc02e852101b5017638187010dfe02e202bc0b70bde1c0437f870300ae1114766803d08ee11b42988e8b0c3e3c041ad403d8e021c0c222803d1d99015e05b86ff0e06015c766806308ee11b402e8e8a80c73b34381803d816e1bfc01e805d8c3e16ba02bc4a1016e016c38086ff0e061c1403d8e8d1cd6015c30f84c70b72387c0c184af05960b643ee8e5680af1c0c37f85af006e016c39986d70e061c0439a815f016e392402e8e89082a4c8402b894f01f6387c71880632332077c056405d816e39243068e8b006e016c39986d71cd60394250805d0d7e137c8ca87f904021d0473c407b8e021c0c8c287330e6a057c02e80b7006e016c23880db0a42086472580df0f0e3a4401684e700f6396407081830316492c71d407b805a392c02d8e6d016e00dc35f87010e0a543416b807b233239ea070ce4b00b639b4073805d016e00dc35f925300f61d9473d875523320c5c17b82d7058a399206fce4b00b639b405b87010e0610549908057129e388407d8e331cb246640c881df049e39ea06dc7030f2a3a6205bc0370e021c0c05880b7018a036c76684450a42139206dc0c5016e036c9348e9881b74aec05840c58e061c0406286ff016200dc3ba8444818b02c401b8e870f461c0c38086ff0a4202e205ec581097502de39a86ff0e0602dc0588703006e1bfc2d785210e02111470480b9808a14c205bce0f0c4a368a058c0370157016cb0b403d9d023a0c2388e08806f384c01b8e970ebe00f402d82b280e71c0437f8703138a36d201ec0371d2e01cc01e82cb025e016c7388e5d059a39a201ec0b100e6016c709803d016e4574b29838f00b600dc02e8e711cfe38fc101827301563a7a05bc07300b600dc70980e7007a39c472e8e69248a02ac20d8e9f05823a4a058c07300b60ae2050c7010dfe1c140508d7880e71d7c709403d807a00dc70980730cee3a5c74f80b11cba0a7473b40b18d820bf4380870308ee3a1c22290fb09421f7c7114073806e4912031d5551cb100f602d8e708073016c0e38e1d1c320b3470d4037807200dc7098e5d1d3202a405c4037806e00e402d9653007a17bc37487431c2615f401c84f900b61c043818e711cba0acc0318141088a131c05b84a109fa388a031c6770f0a00b4233403d80721bfc3818705008a3a7427b92fd0c3e16e42978b9911163dd201bce1300c600f4039803900b60ae4159829700b639c473f80370e6a1ccc72781a703f20fe40c181ad248e078425340ad80b639ac73c8e492342387a031c0391cb900f6056803901623a6401c805b0e021c0c05c8e031c0e382c17d806308d6382422284b3098e12847068df909ce00f406f82d910e607e46fe40b980b61c0437f87030e6611e42398e811cd6111426384a105e6387c16c84af030607d2058cdff1cae11cc72d40af8e06067477040ad9c263a64054c4f5253249a2039ce7f01521cd4399849d1c2600e40398e5c815300e47098e5d1cfe016c73884051c9e0fe405480739d1e01cc0a040a98e06088c38091891d0e10b40b18d388143094460e40739c2600dc02d8e7105f61cd438087030e66393c0fc807309ce3a4c99084150966388c22680e1094d01ce709805b1ce2039413a8473016d00e673b8039053a1ba43758059242e19fc37f80710546199c27c86bd062e1d1c0608e8f1c2614bc239861f1d3101c638180448073056473b8e871c2649a474c84f50dd61ba414e80390cf6119201cc0390dfe1c0c38281531c7e01c42dc860d1c9e062c11689b880e3016c7388e6105f2039402e8183125201cc7278e7f0eba07dc3a0826d1d3a13a48cf8e9280b7036c70987350dd61ba439980ad00e2127402d80a1054219ea050c05b014211e405687350e6601c411890fb233e02a44f387050172134427a95e1230200ac381801902b601b437480af029a208c3a1405b815a1ccc8cf873500e208c487d84d1230200ac37680a913ce0b74adc82e5018a1c0c00c870502b6102424e86630cee39842538e4500b639a2054c0ad0e66467c39a8071046243ec2689181011a1c0438282290151028605687350e6601c411890fb1d0d01c63808703088a02b403886af014101c606386ff0e0a0ccc19e80711ee902860508e96815f1bfc0b940ad80da02b438086ff0e06050422284a11d1e491423984c71d32388c1b885b4815b1c0437586e90e061c1416580ad04520aa44a7829b2146118c0ac40ad859602f405680db1c2602a6057918100323ef495d80f90dfe1c0c06280c7030649a474c85af0c3e388c74e8e4f015252cc0fd81d32a7602c2063c6ff0e0627842da8e98818b00e401b8e54815f036c711921902b102b605e8e230596036c92280f10e6a1ccc8cf90fb09a202b40578019253a1bfc38193c90b5e08da05ec0c50596031c05e8e8f060a588c8c040bd818e023439a87010dfe1c0c3998e971d1e08c42228e8708ee14c423a8e1302ba) (ReplayFast.packedGroup 6 0x14e00f803b0d36014c05280a7013e015402c89bb05d9016600f803b06be029c433405586be100a029c01f00760d7c34d88e90372007c34d84db005a5882028c5e929b64eea027c32f0295010e21391868083092c679832f247100ee0018097020621bc419818904962114047801f0c624f2c213810110cd00c62e98036802705b401b4011804e081c005400f8f820cbc202933b077a27f404b8039272a179c043800700660fb407283eb0c46003c0eb80d7011a56f4151827f0131001e69383cf012e319a002c011000e0014009825c800b3ebc2d691ef0b4e001438a80970e5e016a013c027006211a47d1909705b2438a018d0df1f3a0b648484027a1ca426c16c8fa68017420483a846920f9001e7d780310b4e002c38a80530756001a005c02700623ebc04b85ad2b8e169c8d5800b03d500c67d780310022169c2d6800500661c5402080c1041e010c027929f016600fc02891970d2e01548e48315007501568c28715012e0fbc3a080b70896005c1ae80e72b7e018a028c0a1009f010c0208faf0b4e0044018861b0c0616b401980c10e2a1db4027919f093e006403c825c809f025c0ab853b090e006422f825c80873ebc2d380110062186c30185ad012e010c2bf811e80873ebc018861b0b5a025c03f80de80833ebc2d380110f7200c430d86030c0a16b4019809701ae009c04e804100fe123a020c09d09a60104759919c8063479c018403ba4420acc05180e080630044002809727923c12008c0111f5e169c2d6861f1e561c5404b815709f2187c31080310216156c0554031812e055c3a3803326e6188a008cfaf0c3e3cac01380110d9a02b2008cfaf0c3e1c540028f2b004e13e4018804325d2132c0084031a72a55e47be4027800a1c5404b800d8e5e3c12005c033041603bc06640059f5e001400582ab22f9002e00282710b4e025c2d680050016188403d924100661c5407d800d012e11148c280f10d36013c0bb835c801b1c54005861f0e8e00148be829d006616b42d38621004e01ec16580310b5a025c2d381570e2a187c3a3917d25160a3c0c396b301c6048479d901f223a00347ce40318b4e025c2d6815700660014005861f0c421c543a381a3004f3cac27c869f00f600dc38a809704f64aec8cf9181020a19c49eb92df1d66063ca9292410a5603640138f631fee3f447f68fc31fc200ec04a40279662048454393270b7a44ba005c00b002709ecade811c8017169c2d68005012e002c2f3807b2481002e00285a700160ba403d805105ca0b7c2f2861b1dfe030c1a987150b4e0014011825d00ba02c414e856f073d002e00280330e2a169c07d800b04ba111402c91850bca1a6c187400b84e2001600583311f5e002c2d6812d0026186c79580330b4e179c31087150e8e009c28191a72b7a137406987150e8e025c2f381570bca1cdc8be83ab04d609748a5875125160a849778445235607ec5998055030e533c077811901fa00c400282891efe09d2013c0970e6e0dcc1078715076a03e4013810f05e1009e8f78ee904b9004e00980c90c0604aa009c5a70b5a04bc00980272ada117c098844704ba187c29586cf1e5504c634d846f009d04be10780d70c0a04ae18d80730d36556c09580d728b653da095cf2b09f2140c095812d855a45f2095c5a706a5002e00595e50e2a0bac095812d0c4a169c18d8033021d04b6302826682573ebc2d38033001603041758715021d002e0058fae8247035c9b393f08017002c30d8f2b0c42179c2f282250bc604ac222825d2b5209ea005cfaf0b5a169c8f7812300661c5411e83ab0015048e7d780db0b4e16b48f7812b088a0044091825d2b7a09ea095c0330e2a0eac0e0800b80160aca091d1ef088a047e12e811d8e2a025c1d580f881c716b40c085a701c62cc2008c61f01e61074295400b80160042021c00b0085001e0058006822b002c193411380160f9a087c00b04b5043600591bc8213002c22441078016073a082c00b2b1d03ee005819281f3002c24a40f180164a9a076c00b048903a6005824881cf002c30e40e580164092070c00b0d45037e005916e819f002c06740db80164642063c00b22a501960058064818b002c14340bd801619d205bc00b2a4d02c600592c4815f002c08640ad80165202055c00b25a502a600582428143002c25e407b80164a1a039c00b0e7101c600586fc80c7005c00c864480bb002c0d9405b9e0a179c2714057801640743514039801645ea01bc0370072081201bd1e7006d00f621d844306b100e61ea8234806f025c01c8eb1006e39ca01cc097038a00de0018214801739dc01b87350e66031c0d484a7018e39dc1dd87030446031c73b8037007a1ccc02d803907760ea415282ed059606a40d281af030601c437f8705017a39347378e3d1cbe002c73e935924c626ba01ec2ab006d00e601b8e77018e06a40d780710e021bfc381803900ae2f5c5e28431007a02f474c403d8e6a389c71a8e2f015e00f43154057806e39dc06381a90e6a00e490e81ed07760ea4038805b00ae389c7158e2501420b341fc8e2926b238b202bc0371cee031c0d48735007248740f683bb075206bc03886ff0e061c1472e80a100ae02f4a10405780b639bc02b82cd26b2399a01cc0371cee031c0d481af00e21cd437f870303e6017401c806300e6391c70c8e5b03be)) (q (ReplayFast.packedGroup 6 0x1a2005c06100fe022c025400180020eac01740079d7e15a42d785b1035e4752000c001005e1c54396888f005e1c548ea802f0076002c0008097000e226c8d1801103b2240a008c001008d001e01787150e5a00bc38a8023000e025c00890ab1e6a0424949952900c600a2008c02f007616ac24880070e2a09ec0058001009e0ab4ab682ab23de01e400b80150032171c1cc94b90b1e3cd41268010809f00bc01d8491000e09ec000825d008f277c126403ba3ce00ba005c02f0e2a1cb40178715022600ec3c0800100a2002c8e4956f008e1b64126872f0921011e196936a8017001c017871500ba14fc0138113009e08243a080510d6e1e049d180230bba176406391bf03a6035c2d581110076015c13d8001012e3cb400540278152051a005c2b3008e03dc03a8109004e045c286800b081e017c1be90a11f1a4684843405f970a2e0c5bf8291171101760178001111d014601780012bd2223a027c715012e0454110403b822607640008695007600bc38a8781049a0524b2f403b805e1c543c0830d0fb6171c11c803b113618240ec8089024603dc344403b822600bc38a80ed0fb6171c1618089047200ec26b874126b2124434a85450442175c2f08333055d00ee38a878129ce318c07995a4805f025c017403386920d1c021402f815600bc0524007809e47a401d954d000e08341a283e90d6655cc019871b27ae0004a1686d909ee4984075809701f205fc2db8257020e0632027c61700771acc0038ceb043d001e10693d700a2001c3038f2c800f01441068f2d00664f5c02f930f0d2a1cdc8f480512562540c2f7871b0002025c2808985067a098c01b802b000e000c217848b009e492477d850f010a01b401d805704a24262027c021009e0174128938c80bf1eac028c0330d66000405d80c90a521b4c06480bb23d2025c34a95dd120500ce0198333012e0cf448140338d261acc36a4001818a001404b800100d200cc1ed806a8067001404b802f019e021a000c051003600140008003006600dc01586310916026402f87430bde170440a87f12785017e0028033006e00ac245800100061a7c359945700be02b2028c033006e0014000800300a21a7c35980ad0056122ca2b805f908e1fc49194051800a025ca9f8695011a54fc34a80512afe1d14aee83410d910146307953f0d2a0004002871b015a1c1c01980370056000c3188097246620c442193a5014e0144aba85392456010a028c06d079e01fa01ac097015500be34a802f001e0cdcad2907922321494157402f806a0cdc04183f50d2a017c07585b900ce00bc0e9803900e602e4222805103d2079c8f7904a80a30cdc86e898f07ea0b2c6318f9b05560a7479b90ad00de0af2017c12500be263c01a80670b720cdc0418695011e055c039802f1fbe111426680810826130c63182ab073500be0928003086201441ee802e806b5adc01a805f8776508a01ad403006a017c63191ef066e0acc11f927080bf500c90880358d2a59ac01a405d80f640cc02e400780d20f5402f40038006001a056c003054502ae00182d2814f000ca0d40a580060902051c00305dd02860018252813f000c1b4409d8006078a04cc0031e410256001932a811f000c503408d80063dd2043c003135d02160018dac80ff000c68a407b80063722036c003189501ae0018bbc80d3000c617405f8006350202ec0031b29016e0018b2a80b3000c5af405580063022029c00317e501460018c3c809f000c5e8404b800633f2022c0031a61010e0018c888083000c685403b80062f2a017c003166d00ae001802a805b045424c402b9a5e025c09340038006017a00ec53f006d000e0348003003a0212014c35d00e1007606e93dd020621bc4198097003a517c7674025a62a00da00fc4d900e1007600f801d012e000c0ee8c0a803f025c00e83f500d5007601d801d1fd200ec1ee810310de2114318801f10663db412593cb084e040400e8aff079e00ea00ec03b020621bc4228833003e009400e863127963db41ea8427049604041e7800315f10076012803b020621bc00f801d0c960f3c014401d804a040c43787ff11de007401d801f02360f3c683802900864c52014c041161100961ee803a803b00ec1e7803b01ba040c43780290236192c125801f003a1a6c1ea802519be0e8c0274025804a00a408d803b020621bc318864b006e21b438585390059009601d810310de007c0228025110500a600f810310de00ec022802506be20cc014803b0056011400f810310de00941af80b510a218c401d835f1fe214cc01d810310da1c2c016c3610ea500ae00f810310de00ec022802506be20cc7b68850804b17a405381f3014e17a4419869b0236192c1259621005a136c21393cb0081007606e801f020621bc01d801d023600bc325824b004900a621393cb10a10096024804b03560b6a00ec029020621bc3ff8037003a00ec012802b003e191c00a844b0196221a025c69b01e900a60128015005200ec1af810310de20cc00f869b00a2109c9e5935310a10096036810310ea1f9443788330096109c02693cb00a600bc241802d004a00ec06e83cf1a22116c694815529a5014e081886f007620cc9e587ff006e00741e789691a0e0e0ca6e404b820621bc3ff8037003a00ec419801f0d36014c125804b04c23db41e780511a0d) (q (ReplayFast.packedGroup 6 0x401d8041005a00340018007002a025c270800b0082014c016805b0012001401d800f01f20974009954a801b00540208053005a016c004803b012e003c00380f900224fd4356804300264a6a004c0190076025c029800f000e03e400a8041005a0024008805127ea599c0e0802322f2010c005929b04d623040154009802a010401680530076025c007800701f20004270800b003609ac001c003001a1944004401b800e005400c809709c2002c020802d0076014c00780f9000200a402c80710a2e4d3200cc007012e0062002c097000e001400cd2ed00bd001604b800510ba00ca009c55f030d003e02980d501a600c40254007802e003c04b803b00260134003803d23de013c957855501da0bac02f401380a600ec00b83ad000e025c007803d0abe061c03e400f802e001c0298001002a00ec00c801b04ba44c40078013003a009403280bd0ce602ba009c01500020064003809700a6006c12e852706d617a4137803b002650ec33e869f0d7205c429782b301e6092c02b801f25be01741f28060803700d403a4019800e025c0298663002a00ec02a91ef009e55b403380132876007c07682eb1f1601b47c4905920ba08ac82b40138df255a4851400780de000c00385eb00a6025c01d8107016e422a003c041005a014c000803b000e00e4022843f0026038401382b300e6018c0344013808200b40298001007600fc06080bf00d1001e010801b04ba47bc02340038042006c12e804100a6000400a803b0026000c017801d006e006400340038076014c0098015001e084c001404780a6025c01d85e909a60454023853d0026566400e802503de01dc024810d0b89006e0298001002a006c0be86bd00d500ae7c5806c802300ac008402380460042006c00d0021019e152801080ab0ab4008404f85560042021c29d002100d635c8501008500a601a8067009e0c6200cc0c100d1004e02a80d30031003e009800e800700a40014075823a000a039c20f000501c6009840080df004c254406d8026081a035c01309ae000a00cc019000501a600987d480cf004c20f4065802611f4001406380261042030c01310bd017e009890280bb004c31c405ba816000a02cc01308310156009928c80a70eac001405189aa000a027c0132a3d012e9f58002808f469c0014045a156000a021cf2b000501067d78002807b49ec001403b8e2a000a01ac013044d00ce0098acc8063004c1f9402d8b56000a015c00305560a52011c00305420a9c049402184f6000a002c3d90046000c0c080050042085c1d580130006089c0c0871517be0eb40b38ffe80470f04001401b80061c547754017a7f6000a00ac0050005004e8f38002802345f4001400fa51a016c92b92ce8017000c01185268007025c05280970006036c2f680a08007025c052800b079e00d4b4480eb0022000c007860d0b66019c00d89fd075a000404b801700a6059c293902a8023025c01e800a8007002c04b803d006a000c00885eb2646050c8588013004a04fc9ab896480270044001800f000217ac0a181ed037618340284011812e025400540038016025c04a800b012e004400988570f9a000c075800b079e003c2c580350c1a002c0008097033e005c3a785ef278a014c1a591cd07c21a32009c003001e00d42f580eb0b16002c0008097108a00b400e83cf033e1d3c2f7802b00624f1400a4003a64603ac41487cf104e211401a800b012e0f3c0528699000600ac31880130d160f144fe80328027025c000819f006a002c34f80130c1e0f84019cf4100a500b6409800f0be240cc01540138d3e1a8402c8744801f025c0558097002600b40078020805b0f3c005c013006a013c04b805500960004022802b00c2144c023802d015a017431b86a1100620acb4480eb0066010403f800b0b1600744cd874f091217bc01840338252165c95081cb0076556c001402d8056012c023807f00020114030851300be01944168063008217ac0018631012e01544fe96890066010c075814f0b1600743a785ef0059019604b80550fa20cbc4fe96890066010c3b180ea80c7000c318809700aa501429a8805282227f4021405f80fe0184aad92ed0076027c85a405d8eae49440564051813a014202dc091259d016638d80ac802f008400b819e80a3161c4e5404f812e0014007c00f0141011e04b80a0807b0f3c0364013812e0292006d56d088647bc21d9021001a53742f5813a801b00fc155844301361bc495791ef0182091c175809700190026004803d002500268f785eb007a07ccab6843b088615640048065015256b201ed549007e030c060956d08864abc8f782a50556026c39b90ed058e03a401e804700560724202804f273e4fbc0f995cd0342157c3a0827901fd013eab682ab08860a94aa4803f01820b1c074803d009e011e01f80c1017e1cbc04987d48027025c8be8443036e00fc06190ed017e47bc190843d0056004c023819700b60164245851121fd004e075803f017e55b48f78321087a0074038803d25ba065c009805b00b208442888fd7201a0614831402991364fac01480d1259d00c60178030809f025c0514015802a00b638d874300621ae401640478b76073201bc609006d00ee2f08036805f177401b400d801a028a014c0012bcd0066000839e802f144c034401589124e6c0564011879e) (ReplayFast.packedGroup 0 0xb8001008200542d84001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32441 : (runProg 6 (evenMask 217) (s32441,get4 s32441 0) p32441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7211,(R u1 Z5 1)⟩,⟨(R u7 Z720 7),Z4746,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5334 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2431,Z5978,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R (R (R Z7481 u52 52) u80 80) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,Z4861,Z915,Z915⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z5425 u93 93),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R Z2664 u116 116),Z6602,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4255,(R Z7755 u28 28),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R Z4971 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5543 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6811,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4436 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),Z5212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2244 36),(R Z5708 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3415,(R Z6940 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,Z7273,(R u65 Z27 65)⟩,⟨Z780,Z4781,Z780,Z780⟩,⟨(R u65 Z1703 65),(R Z5364 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2491,Z6082,Z2491,Z2491⟩⟩,⟨⟨Z290,Z3998,(R (R Z7586 u52 52) u116 116),Z290⟩,⟨(R u84 Z1001 84),(R Z4885 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,(R Z5460 u117 117),Z1924,Z1924⟩,⟨Z2826,Z6713,Z2826,Z2826⟩⟩,⟨⟨Z452,(R Z4298 u117 117),(R (R Z7806 u52 52) u116 116),Z452⟩,⟨(R Z1207 u20 20),Z5002,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2070,(R Z5572 u93 93),Z2070,Z2070⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z575,Z4534,Z575,Z575⟩,⟨Z1423,(R Z5232 u93 93),Z1423,Z1423⟩,⟨(R u36 Z2260 36),Z5750,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3470,Z7019,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7355 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z4803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5383 u107 107),Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R Z6234 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4068 u93 93),(R Z7645 u28 28),(R u71 Z321 71)⟩,⟨Z1046,Z4932,Z1046,Z1046⟩,⟨Z1960,Z5486,Z1960,Z1960⟩,⟨Z2888,Z6741,Z2888,Z2888⟩⟩,⟨⟨Z478,(R Z4353 u117 117),(R (R Z7832 u52 52) u116 116),Z478⟩,⟨Z1228,(R Z5026 u107 107),Z1228,Z1228⟩,⟨(R u121 Z2117 121),Z5606,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3257 127),Z6865,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z621,(R Z4603 u107 107),Z621,Z621⟩,⟨(R u84 Z1440 84),Z5269,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5794 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z7064,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R (R Z7446 u28 28) u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z4828,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z5403,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2612 u116 116),(R (R Z6442 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4204,Z7715,(R u7 Z338 7)⟩,⟨Z1109,Z4950,Z1109,Z1109⟩,⟨(R u7 Z1984 7),(R Z5513 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z6780 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z497,(R Z4399 u93 93),Z497,Z497⟩,⟨(R u30 Z1293 30),Z5193,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2180,Z5625,Z2180,Z2180⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z664 30),Z4698,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1553,Z5316,Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R Z5832 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3653,(R (R Z7150 u52 52) u116 116),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R Z7249 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4768,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5338 u93 93),Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z5998,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3931,(R (R Z7510 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z935,Z4865,Z935,Z935⟩,⟨Z1871,(R Z5429 u93 93),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6630,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4263,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R Z4975 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z5548 u93 93),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z550,Z4447,Z550,Z550⟩,⟨Z1370,Z5217,Z1370,Z1370⟩,⟨Z2248,Z5715,Z2248,Z2248⟩,⟨Z3424,(R (R (R Z6944 u52 52) u80 80) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7281 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z811,Z4786,Z811,Z811⟩,⟨(R u36 Z1715 36),Z5368,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6122,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z294,Z4018,(R (R (R Z7595 u28 28) u52 52) u116 116),Z294⟩,⟨(R u84 Z1008 84),Z4891,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,Z5467,Z1937,Z1937⟩,⟨Z2832,Z6720,Z2832,Z2832⟩⟩,⟨⟨Z456,Z4306,Z7812,Z456⟩,⟨(R u84 Z1213 84),Z5009,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),(R (R Z5577 u93 93) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6848,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R u84 Z1428 84),(R Z5238 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2281,(R (R Z5757 u107 107) u117 117),Z2281,Z2281⟩,⟨Z3475,(R (R Z7032 u52 52) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3806,Z7372,(R u65 Z63 65)⟩,⟨Z859,(R Z4813 u93 93),Z859,Z859⟩,⟨(R Z1761 u100 100),(R Z5387 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6322 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u107 107),(R (R Z7665 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4937,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6749 u80 80),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z482,(R Z4371 u93 93),(R (R Z7844 u52 52) u116 116),Z482⟩,⟨(R u57 Z1242 57),Z5036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u107 107),Z5611,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6869,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z646 u93 93),Z4622,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1464,(R Z5279 u107 107),Z1464,Z1464⟩,⟨(R Z2321 u61 61),(R Z5800 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3570,(R Z7074 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4832,Z897,Z897⟩,⟨(R u36 Z1819 36),(R Z5408 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2633,(R (R Z6486 u52 52) u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z342 7),(R Z4219 u107 107),(R Z7735 u28 28),(R u7 Z342 7)⟩,⟨Z1121,Z4956,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6785 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z509,(R (R Z4408 u93 93) u117 117),Z509,Z509⟩,⟨Z1317,Z5198,Z1317,Z1317⟩,⟨Z2187,Z5632,Z2187,Z2187⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨Z696,(R Z4711 u117 117),Z696,Z696⟩,⟨(R u127 Z1586 127),Z5320,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2391 126),(R Z5847 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7254 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4773,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5344,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6018,Z2463,Z2463⟩⟩,⟨⟨Z267,Z3955,(R (R Z7544 u52 52) u116 116),Z267⟩,⟨(R u84 Z947 84),(R Z4870 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z5436,Z1899,Z1899⟩,⟨(R u126 Z2809 126),Z6654,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4279 u107 107),(R (R Z7780 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z4981,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2042 36),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),(R Z6829 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,(R Z4453 u117 117),Z557,Z557⟩,⟨Z1377,(R Z5224 u93 93),Z1377,Z1377⟩,⟨Z2252,Z5730,Z2252,Z2252⟩,⟨Z3430,(R (R Z6980 u52 52) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R (R Z7290 u52 52) u116 116),Z35⟩,⟨(R u1 Z823 1),Z4791,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1726 36),(R Z5373 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2512 57),Z6142,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z298,Z4030,Z7615,Z298⟩,⟨(R (R u84 Z1018 84) u116 116),Z4922,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5471,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z6725,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z465,(R Z4314 u93 93),(R (R Z7817 u52 52) u116 116),Z465⟩,⟨(R u84 Z1220 84),Z5015,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2082 u100 100),(R Z5584 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3120 u128 128),Z6856,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z593 u80 80),Z4566,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1432,(R Z5243 u117 117),Z1432,Z1432⟩,⟨(R (R Z2290 u100 100) u107 107),Z5768,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3495,Z7048,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,Z7380,(R u65 Z67 65)⟩,⟨Z882,(R Z4818 u93 93),Z882,Z882⟩,⟨Z1765,(R Z5393 u117 117),Z1765,Z1765⟩,⟨Z2592,Z6354,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R (R Z7683 u52 52) u116 116),(R u71 Z330 71)⟩,⟨Z1079,Z4942,Z1079,Z1079⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨Z2920,Z6760,Z2920,Z2920⟩⟩,⟨⟨Z486,(R Z4380 u93 93),(R (R Z7852 u52 52) u116 116),Z486⟩,⟨(R u57 Z1254 57),Z5042,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5615,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,(R (R Z6876 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),Z4655,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5296,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2339,(R Z5805 u107 107),Z2339,Z2339⟩,⟨Z3578,(R (R (R Z7080 u52 52) u80 80) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3860,(R Z7464 u80 80),(R u36 Z159 36)⟩,⟨(R u84 Z903 84),Z4836,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1825 36),(R Z5413 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2651,(R (R Z6526 u52 52) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),Z4228,(R Z7744 u28 28),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),Z4961,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5533 u93 93) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6789 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z518,(R Z4416 u93 93),Z518,Z518⟩,⟨(R Z1337 u94 94),Z5202,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),Z4735,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u127 Z1598 127),Z5324,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2402,(R Z5857 u117 117),Z2402,Z2402⟩,⟨Z3672,Z7164,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7267,(R u65 Z23 65)⟩,⟨Z774,Z4777,Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5348 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6046,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z272,Z3984,Z7552,Z272⟩,⟨Z969,Z4876,Z969,Z969⟩,⟨(R Z1920 u117 117),Z5440,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R (R Z6694 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4291,Z7799,(R u65 Z431 65)⟩,⟨Z1182,Z4986,Z1182,Z1182⟩,⟨(R u36 Z2048 36),(R Z5564 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3048 121),(R (R Z6837 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4514,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1390,(R Z5228 u93 93),Z1390,Z1390⟩,⟨(R u36 Z2256 36),(R Z5739 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3446,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R Z7300 u80 80),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4795 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5378 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2524 57),Z6202,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4057,(R (R Z7625 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4927,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,(R (R Z5477 u107 107) u117 117),Z1954,Z1954⟩,⟨(R u127 Z2868 127),Z6732,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z472,Z4329,(R (R Z7825 u52 52) u116 116),Z472⟩,⟨Z1224,(R Z5022 u107 107),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5602,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6860,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z598 u80 80),(R Z4590 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1436,Z5260,Z1436,Z1436⟩,⟨(R Z2294 u100 100),Z5781,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R (R (R Z7421 u52 52) u80 80) u116 116),(R u65 Z71 65)⟩,⟨(R Z886 u20 20),(R (R Z4822 u93 93) u117 117),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1771 36),Z5398,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2607 u116 116),Z6382,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z334,Z4196,(R Z7694 u28 28),Z334⟩,⟨Z1088,Z4946,Z1088,Z1088⟩,⟨Z1975,Z5506,Z1975,Z1975⟩,⟨(R (R Z2929 u116 116) u128 128),Z6771,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z490,(R Z4391 u93 93),Z490,Z490⟩,⟨(R u121 Z1276 121),Z5048,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5620 u107 107),Z2171,Z2171⟩,⟨Z3337,(R (R Z6883 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z657,Z4675,Z657,Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5303 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2346 u125 125),(R (R Z5812 u107 107) u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3613,(R Z7133 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3864,(R Z7470 u80 80),(R Z189 u100 100)⟩,⟨Z907,Z4854,Z907,Z907⟩,⟨(R u36 Z1833 36),(R Z5421 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2660 u116 116),Z6574,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4243,(R Z7750 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),(R Z4966 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z5538 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z6802,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4429,Z540,Z540⟩,⟨Z1341,Z5206,Z1341,Z1341⟩,⟨Z2213,Z5641,Z2213,Z2213⟩,⟨Z3388,(R (R Z6936 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4740,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5330 u93 93),Z1614,Z1614⟩,⟨(R Z2425 u63 63),Z5954,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3689,(R Z7178 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R (R Z7213 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z722 7),(R Z4747 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5335 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z5986,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3895,(R (R (R Z7484 u52 52) u80 80) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z4862,Z917,Z917⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5426 u93 93),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z398 1),Z4256,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R Z4972 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5544 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6812,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z546,Z4437,Z546,Z546⟩,⟨(R Z1365 u28 28),(R Z5213 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z5710,Z2245,Z2245⟩,⟨Z3417,(R Z6941 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7274,(R u65 Z28 65)⟩,⟨Z782,Z4782,Z782,Z782⟩,⟨(R u65 Z1704 65),Z5365,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2501 u128 128),(R (R Z6094 u52 52) u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z291,Z4006,(R Z7592 u28 28),Z291⟩,⟨(R u84 Z1002 84),Z4886,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z5461,Z1925,Z1925⟩,⟨Z2828,Z6715,Z2828,Z2828⟩⟩,⟨⟨Z453,(R Z4299 u117 117),Z7808,Z453⟩,⟨(R u84 Z1209 84),(R Z5003 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2071,(R (R Z5573 u93 93) u117 117),Z2071,Z2071⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6844 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z576,Z4535,Z576,Z576⟩,⟨(R u84 Z1425 84),(R Z5233 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2261,(R Z5754 u107 107),Z2261,Z2261⟩,⟨Z3471,(R (R Z7020 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R Z7356 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z4806,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,(R Z5384 u107 107),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6266,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4072,(R Z7646 u28 28),(R u71 Z322 71)⟩,⟨Z1050,(R Z4933 u117 117),Z1050,Z1050⟩,⟨Z1961,Z5489,Z1961,Z1961⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6743,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z479,(R Z4354 u117 117),(R (R Z7835 u52 52) u116 116),Z479⟩,⟨Z1232,(R Z5027 u107 107),Z1232,Z1232⟩,⟨(R u121 Z2119 121),(R Z5608 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6866,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,(R Z4610 u107 107),Z629,Z629⟩,⟨Z1443,Z5270,Z1443,Z1443⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5796 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,(R (R Z7066 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R (R Z7448 u28 28) u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),(R Z4829 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5404 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z4211,(R (R Z7716 u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1112,(R Z4952 u93 93),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z5514 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6782 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,(R Z4400 u93 93),Z499,Z499⟩,⟨Z1296,(R Z5194 u93 93),Z1296,Z1296⟩,⟨Z2183,Z5626,Z2183,Z2183⟩,⟨Z3355,(R (R Z6899 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z683,Z4699,Z683,Z683⟩,⟨Z1554,Z5317,Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z5833 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3654,Z7153,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7250 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4769,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5341,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u107 107),Z6002,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3935,(R (R Z7520 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z938 u20 20),Z4866,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,Z5432,Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z6634,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4271,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z4976 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2035 36),(R Z5549 u93 93),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3021 57),Z6821,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z551,Z4448,Z551,Z551⟩,⟨Z1372,(R Z5218 u117 117),Z1372,Z1372⟩,⟨Z2249,(R Z5719 u107 107),Z2249,Z2249⟩,⟨Z3425,(R (R Z6957 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,Z7283,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4788,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R Z5369 u117 117),Z1720,Z1720⟩,⟨(R (R Z2506 u80 80) u128 128),Z6126,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z295,Z4019,Z7607,Z295⟩,⟨(R u84 Z1010 84),(R Z4894 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5468,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2838,(R Z6721 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z459,Z4307,(R (R Z7813 u52 52) u116 116),Z459⟩,⟨(R u84 Z1215 84),Z5010,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2079 u100 100),(R Z5579 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3107,Z6849,Z3107,Z3107⟩⟩,⟨⟨Z587,(R Z4554 u107 107),Z587,Z587⟩,⟨(R u84 Z1429 84),Z5240,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2284,(R Z5758 u107 107),Z2284,Z2284⟩,⟨Z3488,(R (R Z7034 u52 52) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7373,(R u65 Z64 65)⟩,⟨Z864,(R Z4815 u93 93),Z864,Z864⟩,⟨(R Z1762 u100 100),(R Z5388 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6330 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z4091,(R (R Z7671 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1076,(R Z4938 u93 93),Z1076,Z1076⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6754 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,(R Z4372 u93 93),(R (R Z7846 u52 52) u116 116),Z483⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨Z3317,(R (R Z6872 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z647,Z4631,Z647,Z647⟩,⟨(R Z1473 u61 61),(R Z5283 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2325,(R Z5802 u107 107),Z2325,Z2325⟩,⟨Z3572,(R Z7075 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R (R (R Z7459 u52 52) u80 80) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z4833,Z899,Z899⟩,⟨(R u36 Z1820 36),Z5409,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2634 u52 52),Z6506,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4220 u107 107),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R Z4957 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5518 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z6786 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z512,(R Z4412 u93 93),Z512,Z512⟩,⟨Z1322,(R Z5199 u107 107),Z1322,Z1322⟩,⟨Z2188,Z5633,Z2188,Z2188⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4716 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u127 Z1588 127),Z5321,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2393 126),(R Z5848 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3663,Z7159,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),Z4774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5345,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z6022 u52 52) u116 116),Z2472,Z2472⟩⟩,⟨⟨Z268,Z3963,Z7547,Z268⟩,⟨(R u84 Z948 84),(R Z4871 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1902,Z5437,Z1902,Z1902⟩,⟨(R u126 Z2812 126),(R (R Z6666 u52 52) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4283,Z7783,(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z4982 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R (R Z5556 u93 93) u107 107),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z6831,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R Z4455 u117 117),Z559,Z559⟩,⟨Z1378,(R Z5225 u93 93),Z1378,Z1378⟩,⟨(R u36 Z2253 36),Z5732,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3437,(R (R Z6990 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R (R Z7297 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4792,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1727 36),Z5375,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u57 Z2515 57),Z6150,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4038,(R (R Z7616 u52 52) u116 116),(R u7 Z306 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4923 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1951,(R Z5473 u107 107),Z1951,Z1951⟩,⟨(R u127 Z2856 127),Z6728,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z467,(R Z4315 u93 93),(R (R Z7821 u52 52) u116 116),Z467⟩,⟨(R u84 Z1221 84),Z5016,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨(R u126 Z3204 126),Z6857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z594 u80 80),Z4571,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1433,Z5244,Z1433,Z1433⟩,⟨(R Z2291 u107 107),Z5772,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3498,Z7049,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R (R Z7381 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z883,(R Z4819 u93 93),Z883,Z883⟩,⟨(R u36 Z1767 36),Z5394,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2593,Z6358,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z331 71),Z4116,(R (R Z7685 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u30 Z1081 30),(R Z4943 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1972,(R Z5499 u117 117),Z1972,Z1972⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z6762 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z487,(R Z4383 u93 93),Z487,Z487⟩,⟨(R u121 Z1265 121),(R Z5043 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5617 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,Z6878,Z3325,Z3325⟩⟩,⟨⟨Z652,Z4662,Z652,Z652⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5298,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2342 u125 125),(R (R Z5807 u107 107) u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3579,(R (R Z7105 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z7465 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),Z4849,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1827 36),Z5415,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2652,(R Z6542 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z364 71),Z4231,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),(R Z4962 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5534 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6790 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z519,Z4425,Z519,Z519⟩,⟨Z1338,Z5203,Z1338,Z1338⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z3384,Z6927,Z3384,Z3384⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4736,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1600 u93 93),Z5325,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2406,(R Z5858 u117 117),Z2406,Z2406⟩,⟨Z3674,(R (R Z7165 u52 52) u116 116),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7268,(R u65 Z24 65)⟩,⟨Z776,Z4778,Z776,Z776⟩,⟨(R u65 Z1698 65),Z5349,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,Z6054,Z2481,Z2481⟩⟩,⟨⟨Z287,Z3986,(R (R Z7559 u52 52) u116 116),Z287⟩,⟨(R u84 Z997 84),Z4878,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1921 u117 117),Z5441,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),Z6698,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,Z4292,Z7800,Z440⟩,⟨Z1197,(R Z4987 u117 117),Z1197,Z1197⟩,⟨Z2054,(R Z5566 u93 93),Z2054,Z2054⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6840 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z570 u28 28),Z4526,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1391,(R Z5229 u93 93),Z1391,Z1391⟩,⟨(R u36 Z2257 36),Z5740,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3447,Z7012,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R Z7302 u80 80),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z4796,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,Z5379,Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6214,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4059,(R (R Z7628 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1023,(R Z4928 u107 107),Z1023,Z1023⟩,⟨Z1955,(R Z5478 u107 107),Z1955,Z1955⟩,⟨(R u127 Z2869 127),(R Z6733 u80 80),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z473,Z4331,Z7827,Z473⟩,⟨(R u84 Z1225 84),(R Z5023 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2097 57),Z5603,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3254 127),(R (R Z6861 u52 52) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z4594 u107 107),Z599,Z599⟩,⟨(R u84 Z1437 84),(R Z5264 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,(R Z5784 u117 117),Z2295,Z2295⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R (R (R Z7432 u52 52) u80 80) u116 116),Z88⟩,⟨(R Z887 u20 20),(R Z4823 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1773 36),(R Z5399 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2608 u116 116),Z6386,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4199 u93 93),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u30 Z1090 30),Z4947,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1976,(R Z5510 u93 93),Z1976,Z1976⟩,⟨(R (R Z2930 u116 116) u128 128),Z6772,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z491,(R Z4392 u93 93),Z491,Z491⟩,⟨(R u121 Z1277 121),Z5049,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R (R Z5621 u107 107) u117 117),Z2173,Z2173⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u30 Z658 30),Z4682,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5308 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2377 126),(R Z5814 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3620,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3866,(R Z7471 u80 80),Z194⟩,⟨Z908,(R Z4855 u117 117),Z908,Z908⟩,⟨(R u36 Z1836 36),(R (R Z5422 u93 93) u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2661 u116 116),Z6582,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4247,(R Z7751 u28 28),(R Z386 u80 80)⟩,⟨(R u7 Z1137 7),(R Z4968 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5539 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4431,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1355,(R Z5208 u93 93),Z1355,Z1355⟩,⟨Z2214,(R Z5643 u117 117),Z2214,Z2214⟩,⟨Z3390,(R Z6937 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),(R Z4742 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),(R (R Z5331 u93 93) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2426 u63 63),Z5958,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3696,(R (R Z7192 u28 28) u80 80),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R (R Z7225 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u7 Z723 7),Z4748,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5336 u93 93) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2437 127),(R Z5990 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3911,(R (R (R Z7486 u52 52) u80 80) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z928,Z4863,Z928,Z928⟩,⟨(R (R u36 Z1843 36) u52 52),(R (R Z5427 u93 93) u117 117),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2731,Z6614,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z401 1),(R Z4259 u93 93),(R Z7759 u28 28),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R Z4973 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z5545 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6813,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z547,Z4440,Z547,Z547⟩,⟨Z1368,Z5215,Z1368,Z1368⟩,⟨Z2246,Z5712,Z2246,Z2246⟩,⟨Z3418,(R Z6942 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7275,(R u65 Z29 65)⟩,⟨Z783,Z4784,Z783,Z783⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6110 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z292,(R Z4014 u107 107),(R Z7593 u28 28),Z292⟩,⟨(R u84 Z1004 84),Z4887,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z5462,Z1928,Z1928⟩,⟨Z2829,(R Z6716 u80 80),Z2829,Z2829⟩⟩,⟨⟨Z454,(R Z4300 u117 117),Z7809,Z454⟩,⟨Z1210,Z5006,Z1210,Z1210⟩,⟨Z2076,(R Z5574 u93 93),Z2076,Z2076⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6845 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4542,Z580,Z580⟩,⟨Z1426,Z5236,Z1426,Z1426⟩,⟨(R u36 Z2262 36),(R Z5755 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3472,(R (R Z7025 u52 52) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R Z7357 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4808,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),(R Z5385 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2556 u117 117),(R (R Z6286 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4083,(R Z7647 u28 28),(R u71 Z324 71)⟩,⟨(R Z1072 u117 117),Z4934,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5490 u117 117),Z1962,Z1962⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6744,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z480,(R Z4355 u117 117),(R (R Z7838 u52 52) u116 116),Z480⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5609,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z6867 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z632,(R Z4614 u107 107),Z632,Z632⟩,⟨(R u30 Z1449 30),Z5275,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5797 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7072 u28 28) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R (R Z7449 u28 28) u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z4830,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5405,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2629,Z6474,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),Z4215,(R (R Z7725 u52 52) u116 116),(R u7 Z340 7)⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5515 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R Z4403 u93 93),Z500,Z500⟩,⟨(R u30 Z1305 30),Z5195,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2185,Z5629,Z2185,Z2185⟩,⟨Z3357,(R Z6907 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z685,Z4703,Z685,Z685⟩,⟨Z1559,(R Z5318 u107 107),Z1559,Z1559⟩,⟨(R u126 Z2388 126),Z5835,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3656,Z7154,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3721,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z4770 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5342,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6006,Z2454,Z2454⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z7539,Z247⟩,⟨(R Z940 u20 20),(R Z4868 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5433,Z1893,Z1893⟩,⟨(R (R Z2743 u54 54) u61 61),Z6638,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4275,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z4977 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2036 36),(R (R Z5552 u93 93) u107 107),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4450,Z553,Z553⟩,⟨Z1373,Z5220,Z1373,Z1373⟩,⟨(R u36 Z2250 36),(R Z5720 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3427,(R (R Z6969 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R (R Z7285 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4789,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1723 36),Z5370,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2507,Z6134,Z2507,Z2507⟩⟩,⟨⟨Z296,Z4022,Z7608,Z296⟩,⟨(R u84 Z1013 84),Z4901,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5469 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),Z6723,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z461,Z4308,Z7814,Z461⟩,⟨Z1217,(R Z5012 u107 107),Z1217,Z1217⟩,⟨Z2080,(R (R Z5581 u93 93) u117 117),Z2080,Z2080⟩,⟨(R (R Z3118 u116 116) u128 128),Z6851,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z588,(R Z4555 u107 107),Z588,Z588⟩,⟨Z1430,Z5241,Z1430,Z1430⟩,⟨Z2287,(R Z5759 u107 107),Z2287,Z2287⟩,⟨Z3489,(R Z7038 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3809,(R (R Z7375 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z871,(R Z4816 u93 93),Z871,Z871⟩,⟨Z1763,Z5391,Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6334 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z4094,Z7674,(R u71 Z328 71)⟩,⟨Z1077,Z4939,Z1077,Z1077⟩,⟨Z1968,(R Z5495 u117 117),Z1968,Z1968⟩,⟨Z2907,Z6757,Z2907,Z2907⟩⟩,⟨⟨Z484,(R Z4378 u93 93),(R (R Z7849 u52 52) u116 116),Z484⟩,⟨(R u57 Z1250 57),(R Z5038 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5613 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6874,Z3319,Z3319⟩⟩,⟨⟨(R Z649 u93 93),Z4644,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5287,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2334,(R (R Z5803 u107 107) u117 117),Z2334,Z2334⟩,⟨Z3574,(R Z7077 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7461 u80 80),Z141⟩,⟨(R u84 Z901 84),(R Z4834 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1822 36),Z5410,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2635 u52 52),Z6514,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4224,(R Z7741 u28 28),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z4959,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5519 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),(R Z6787 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z514,(R Z4414 u93 93),Z514,Z514⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨Z2196,(R Z5634 u117 117),Z2196,Z2196⟩,⟨Z3376,Z6923,Z3376,Z3376⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4722,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u127 Z1589 127),Z5322,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2394 126),Z5850,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,(R (R Z7161 u52 52) u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7265,(R u65 Z21 65)⟩,⟨Z770,(R Z4775 u107 107),Z770,Z770⟩,⟨(R u65 Z1692 65),Z5346,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6038,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z3975,Z7549,Z269⟩,⟨(R u84 Z950 84),(R (R Z4872 u107 107) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1908,Z5438,Z1908,Z1908⟩,⟨(R u126 Z2813 126),Z6674,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4286,(R (R Z7789 u52 52) u116 116),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z4984,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2046,(R (R Z5557 u93 93) u107 107),Z2046,Z2046⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6833,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z561,(R Z4456 u117 117),Z561,Z561⟩,⟨Z1379,(R (R Z5226 u93 93) u107 107),Z1379,Z1379⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨Z3441,(R Z6993 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z7298 u80 80),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4793,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,Z5376,Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z6154,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4042,Z7618,(R u7 Z314 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4924,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1952,(R Z5475 u107 107),Z1952,Z1952⟩,⟨(R u127 Z2859 127),(R (R Z6729 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z469,(R Z4316 u93 93),Z7823,Z469⟩,⟨Z1222,(R Z5017 u117 117),Z1222,Z1222⟩,⟨(R u57 Z2086 57),(R Z5599 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z6858,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z595 u80 80),Z4582,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1434 84),Z5245,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5777,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3500,(R (R Z7051 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R (R Z7393 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z884,(R Z4820 u93 93),Z884,Z884⟩,⟨(R u36 Z1768 36),Z5395,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2596,Z6370,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z332 71),Z4191,(R Z7689 u28 28),(R u71 Z332 71)⟩,⟨Z1082,Z4944,Z1082,Z1082⟩,⟨Z1973,(R Z5503 u117 117),Z1973,Z1973⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6764 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z488,(R (R Z4387 u93 93) u107 107),Z488,Z488⟩,⟨(R u121 Z1270 121),Z5044,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z5618 u107 107),Z2164,Z2164⟩,⟨Z3326,(R (R Z6879 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5299 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2344 u125 125),(R Z5809 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3595,(R Z7130 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3862,(R (R (R Z7466 u52 52) u80 80) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z905 84),(R Z4850 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1829 36),(R Z5418 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2657,(R Z6554 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z4235,(R Z7748 u28 28),(R u71 Z366 71)⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5535 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z6791 u52 52) u80 80) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z4427,Z522,Z522⟩,⟨(R Z1339 u94 94),(R Z5204 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2210,(R Z5639 u117 117),Z2210,Z2210⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),(R Z4737 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5327 u93 93),Z1606,Z1606⟩,⟨Z2408,Z5860,Z2408,Z2408⟩,⟨Z3675,(R (R Z7168 u52 52) u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,Z7269,(R u65 Z25 65)⟩,⟨Z777,Z4779,Z777,Z777⟩,⟨(R u65 Z1700 65),Z5350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z6058,Z2482,Z2482⟩⟩,⟨⟨Z288,Z3990,(R (R Z7562 u52 52) u116 116),Z288⟩,⟨(R u84 Z998 84),Z4883,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1922 u117 117),Z5454,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2821 u117 117),(R (R Z6702 u52 52) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z443,Z4295,(R (R Z7801 u52 52) u116 116),Z443⟩,⟨(R Z1203 u20 20),Z4988,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R (R Z5568 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6841 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z571 u28 28),Z4530,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1421,(R Z5230 u93 93),Z1421,Z1421⟩,⟨Z2258,Z5741,Z2258,Z2258⟩,⟨Z3449,(R (R Z7014 u52 52) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7303 u80 80),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z4797,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z5380,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6218,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4060,(R (R Z7630 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1032,Z4930,Z1032,Z1032⟩,⟨Z1956,(R Z5479 u107 107),Z1956,Z1956⟩,⟨(R Z2874 u117 117),(R Z6738 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z476,Z4342,(R (R Z7828 u52 52) u116 116),Z476⟩,⟨(R u84 Z1226 84),(R Z5024 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2099 57),(R Z5604 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3255 127),Z6863,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z609,(R Z4596 u107 107),Z609,Z609⟩,⟨(R u84 Z1438 84),Z5266,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z5786,Z2310,Z2310⟩,⟨Z3524,Z7061,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R (R (R Z7442 u52 52) u80 80) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),(R Z4824 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1791,Z5400,Z1791,Z1791⟩,⟨(R Z2610 u116 116),(R (R Z6394 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4200 u93 93),Z7708,(R u7 Z336 7)⟩,⟨Z1105,(R Z4948 u117 117),Z1105,Z1105⟩,⟨Z1977,(R Z5511 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6774,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z492,(R Z4395 u93 93),Z492,Z492⟩,⟨(R Z1282 u93 93),(R Z5052 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2175,(R Z5622 u107 107),Z2175,Z2175⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨(R u30 Z660 30),Z4683,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5313 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2380 126),Z5817,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3642,Z7145,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R (R (R Z7472 u52 52) u80 80) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z4856,Z909,Z909⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5423 u93 93),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2662 u116 116),Z6586,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z4969 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5540 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6807,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4434 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨Z2242,(R Z5647 u117 117),Z2242,Z2242⟩,⟨Z3412,(R Z6938 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4744,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z5332 u93 93),Z1637,Z1637⟩,⟨Z2429,(R Z5970 u80 80),Z2429,Z2429⟩,⟨Z3707,(R Z7198 u80 80),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R (R Z7246 u52 52) u116 116),(R u1 Z10 1)⟩,⟨(R u7 Z725 7),Z4749,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5337 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2441 127),Z5994,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3923,(R (R Z7499 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z932,(R Z4864 u117 117),Z932,Z932⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5428 u93 93),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2735,(R (R Z6622 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z402 1),(R Z4260 u93 93),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z4974 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,(R (R Z5547 u93 93) u117 117),Z2024,Z2024⟩,⟨Z3018,(R (R Z6816 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z548,Z4445,Z548,Z548⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨(R u36 Z2247 36),(R Z5713 u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3422,(R Z6943 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R (R Z7276 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z784,(R Z4785 u93 93),Z784,Z784⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨(R (R Z2504 u80 80) u128 128),Z6114,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z293,(R Z4015 u107 107),(R Z7594 u28 28),Z293⟩,⟨(R u84 Z1007 84),Z4889,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z5464 u107 107),Z1931,Z1931⟩,⟨Z2831,Z6718,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4303,(R (R Z7810 u52 52) u116 116),Z455⟩,⟨Z1212,Z5007,Z1212,Z1212⟩,⟨(R Z2077 u100 100),(R Z5575 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z582,Z4543,Z582,Z582⟩,⟨Z1427,Z5237,Z1427,Z1427⟩,⟨Z2280,(R Z5756 u107 107),Z2280,Z2280⟩,⟨Z3473,(R (R Z7029 u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3805,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4809 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),(R (R Z5386 u107 107) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2560,(R Z6294 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),(R Z4086 u107 107),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4935,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,Z5491,Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z6746 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z481,(R Z4356 u117 117),(R (R Z7840 u52 52) u116 116),Z481⟩,⟨(R u57 Z1239 57),Z5034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6868,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z638,(R Z4616 u107 107),Z638,Z638⟩,⟨Z1461,(R Z5278 u107 107),Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5799 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z7073 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R (R Z7450 u28 28) u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z4831,Z895,Z895⟩,⟨(R Z1817 u107 107),Z5406,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2632,Z6478,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z4216,(R (R Z7728 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1118,Z4955,Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z5516 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6784 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z503,(R (R Z4407 u93 93) u117 117),Z503,Z503⟩,⟨(R (R Z1312 u28 28) u58 58),Z5197,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2186,Z5630,Z2186,Z2186⟩,⟨Z3372,(R (R Z6915 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z687,(R Z4710 u117 117),Z687,Z687⟩,⟨Z1585,Z5319,Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z5841,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3658,(R (R Z7156 u52 52) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R Z7253 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),Z4771,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1668 1),(R Z5343 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2461,Z6014,Z2461,Z2461⟩⟩,⟨⟨Z263,Z3947,Z7541,Z263⟩,⟨(R Z942 u20 20),(R Z4869 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,(R Z5434 u107 107),Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6646 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4277 u107 107),(R (R Z7774 u52 52) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z4980,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2041 36),(R (R Z5553 u93 93) u107 107),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),(R (R Z6827 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,Z4451,Z555,Z555⟩,⟨Z1375,(R Z5222 u93 93),Z1375,Z1375⟩,⟨(R u36 Z2251 36),(R Z5723 u107 107),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3428,Z6976,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R (R Z7288 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u1 Z819 1),(R Z4790 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1724 36),Z5371,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z297,Z4024,(R (R Z7610 u52 52) u116 116),Z297⟩,⟨(R u84 Z1017 84),Z4921,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5470,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),Z6724,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z462,(R Z4313 u93 93),(R (R Z7815 u52 52) u116 116),Z462⟩,⟨(R u84 Z1219 84),Z5014,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2081 u100 100),(R (R Z5582 u93 93) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6854 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z592,Z4562,Z592,Z592⟩,⟨(R u84 Z1431 84),Z5242,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5766,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3491,(R Z7043 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7379,(R u65 Z66 65)⟩,⟨Z873,(R (R Z4817 u93 93) u107 107),Z873,Z873⟩,⟨(R Z1764 u100 100),Z5392,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6342 u52 52) u80 80) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R (R Z7680 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u30 Z1078 30),Z4941,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1969,Z5496,Z1969,Z1969⟩,⟨Z2914,Z6759,Z2914,Z2914⟩⟩,⟨⟨Z485,(R Z4379 u93 93),(R (R Z7851 u52 52) u116 116),Z485⟩,⟨(R u57 Z1251 57),Z5039,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5614,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z6875,Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),Z4654,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5292,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2336,(R Z5804 u107 107),Z2336,Z2336⟩,⟨Z3575,(R Z7078 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3859,(R Z7463 u80 80),(R u36 Z156 36)⟩,⟨(R u84 Z902 84),Z4835,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1823 36),(R Z5412 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2637 u52 52),Z6518,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R Z7743 u28 28),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z4960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5532 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6788 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z515,(R Z4415 u93 93),Z515,Z515⟩,⟨(R Z1336 u94 94),Z5201,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2198,Z5635,Z2198,Z2198⟩,⟨Z3378,Z6924,Z3378,Z3378⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4734,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u127 Z1597 127),(R Z5323 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3671,Z7163,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7266,(R u65 Z22 65)⟩,⟨Z771,Z4776,Z771,Z771⟩,⟨(R u65 Z1694 65),Z5347,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6042 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3976,(R (R Z7550 u52 52) u116 116),Z270⟩,⟨(R u84 Z952 84),(R Z4874 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1919,(R Z5439 u117 117),Z1919,Z1919⟩,⟨(R u126 Z2815 126),(R (R Z6682 u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4287,Z7798,(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z4985,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2047 36),(R Z5560 u93 93),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,Z4464,Z564,Z564⟩,⟨Z1389,(R Z5227 u93 93),Z1389,Z1389⟩,⟨Z2255,Z5738,Z2255,Z2255⟩,⟨Z3445,(R Z6994 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7299 u80 80),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z4794,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,Z5377,Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R (R Z6162 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,Z7624,(R u7 Z316 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4926,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1953,(R Z5476 u107 107),Z1953,Z1953⟩,⟨(R u127 Z2860 127),Z6731,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z470,Z4318,Z7824,Z470⟩,⟨Z1223,Z5019,Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z5601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6859,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z597 u80 80),Z4584,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1435 84),Z5258,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5779 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3501,(R Z7058 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R (R (R Z7409 u52 52) u80 80) u116 116),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R Z4821 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1770 36),Z5397,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2605,Z6374,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z333 71),Z4192,(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨(R u30 Z1087 30),Z4945,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1974,(R Z5504 u117 117),Z1974,Z1974⟩,⟨(R Z2928 u128 128),(R Z6769 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z489,(R (R Z4388 u93 93) u107 107),Z489,Z489⟩,⟨(R u121 Z1271 121),Z5045,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,(R Z5619 u107 107),Z2166,Z2166⟩,⟨Z3335,(R (R Z6881 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5301,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2345 u125 125),(R (R Z5811 u107 107) u117 117),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3596,(R Z7132 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3863,(R Z7469 u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),Z4852,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1831 36),(R Z5420 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2658,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),(R Z4239 u117 117),(R Z7749 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z4964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5536 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6800,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z525,Z4428,Z525,Z525⟩,⟨(R Z1340 u94 94),Z5205,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2212,Z5640,Z2212,Z2212⟩,⟨Z3386,(R Z6935 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4738,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),(R Z5329 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2424 u63 63),(R Z5869 u117 117),(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3677,(R (R Z7170 u52 52) u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3753,(R (R Z7270 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z779,(R Z4780 u117 117),Z779,Z779⟩,⟨(R u65 Z1701 65),Z5363,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2485,Z6074,Z2485,Z2485⟩⟩,⟨⟨Z289,(R Z3996 u93 93),(R (R Z7564 u52 52) u116 116),Z289⟩,⟨(R u84 Z999 84),Z4884,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1923 u117 117),Z5459,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,(R (R Z6710 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z444,(R Z4297 u117 117),Z7803,Z444⟩,⟨(R Z1205 u20 20),Z4989,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2064,(R Z5570 u93 93),Z2064,Z2064⟩,⟨(R u121 Z3059 121),(R Z6842 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z574,Z4531,Z574,Z574⟩,⟨(R u84 Z1422 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u36 Z2259 36),(R Z5748 u117 117),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3469,Z7018,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R Z7354 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4800,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5382 u107 107),Z1756,Z1756⟩,⟨(R u121 Z2542 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4067 u93 93),(R (R Z7641 u52 52) u116 116),(R u71 Z320 71)⟩,⟨Z1044,Z4931,Z1044,Z1044⟩,⟨Z1957,(R Z5484 u117 117),Z1957,Z1957⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨Z477,Z4351,(R (R Z7830 u52 52) u116 116),Z477⟩,⟨(R u84 Z1227 84),(R (R Z5025 u107 107) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2115 121),Z5605,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3256 127),Z6864,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z620,(R Z4600 u107 107),Z620,Z620⟩,⟨Z1439,(R Z5268 u107 107),Z1439,Z1439⟩,⟨Z2313,(R Z5790 u107 107),Z2313,Z2313⟩,⟨Z3545,Z7063,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R (R Z7445 u28 28) u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z4827,Z889,Z889⟩,⟨(R (R Z1813 u100 100) u107 107),Z5401,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2611,Z6434,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z337 7),Z4203,(R (R Z7710 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1108,Z4949,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R Z5512 u93 93) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z496,(R Z4396 u93 93),Z496,Z496⟩,⟨Z1288,Z5054,Z1288,Z1288⟩,⟨Z2177,(R Z5623 u107 107),Z2177,Z2177⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4695 u117 117),Z663,Z663⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5314,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2382 126),Z5826,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3651,Z7148,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R (R (R Z7477 u52 52) u80 80) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R Z4859 u107 107),Z910,Z910⟩,⟨(R u36 Z1840 36),(R Z5424 u93 93),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R Z2663 u116 116),(R (R Z6594 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4253,(R Z7754 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z4970 u93 93) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5542 u93 93) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6810,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4435 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1363 u28 28),Z5211,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R Z5648 u117 117),Z2243,Z2243⟩,⟨Z3413,(R Z6939 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4745,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5333 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u127 Z2430 127),Z5974,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3708,(R (R (R Z7200 u52 52) u80 80) u116 116),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32441 ok32441)
